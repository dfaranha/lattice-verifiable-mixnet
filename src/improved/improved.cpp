/**
 * @file
 *
 * The improved [ABGS23] scheme end to end, stages 1 to 3 (PLAN-IMPROVED.md),
 * with MSGS voters, MIXERS = 4 mix servers, PARTIES = 4 trustees and NCAND
 * candidates:
 *
 *   1. Arithmetic: products in R_q through the CRT-NTT against the schoolbook
 *      reference and GMP.
 *   2. Key generation without a dealer: each trustee samples (s_j, e_j), posts
 *      H(b_j), then b_j and its LNP key proof; everybody reads them from
 *      bytes, checks the hashes and the proofs, and adds b = sum_j b_j.
 *   3. Casting: each voter encrypts a one-hot vote under b and proves the
 *      ballot with LNP, bound to the election and to the voter; the board
 *      reads every ballot from bytes and checks its proof.
 *   4. Mixing: mixer t reads L_{t-1} from bytes (L_0 the accepted ballots),
 *      re-encrypts every ciphertext, applies one permutation of the whole
 *      list, posts L_t and its proof (batches of MIX_BATCH, linked by
 *      commitments to the running product); everybody verifies them.
 *   5. Threshold decryption: each trustee reads L_4, posts d_j = <u, s_j> +
 *      E'_j for each ciphertext, with E'_j from its PRF, and an LNP proof per
 *      batch of DEC_BATCH; everybody reads the entries from bytes, verifies
 *      every proof, combines w = v - sum_j d_j, decodes and counts. Decryption
 *      with the whole key s = sum_j s_j is the test oracle.
 *
 * Then the key proofs, the ballots, the mixing proofs (changed outputs, a
 * replaced ballot, a duplicated input, randomness past R1, [BLM25]'s swap of
 * CRT components) and the decryption proofs are attacked.
 */

#include <malloc.h>
#include <climits>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <vector>
#include <gmp.h>
#include <sys/random.h>
#include <sys/resource.h>
#include <algorithm>

#include "test.h"
#include "improved/scheme.hpp"
#include "improved/mixlnp.h"

using namespace imp;

#ifndef MSGS
#define MSGS 	64
#endif
#ifndef NCAND
#define NCAND 	8
#endif
#if NCAND < 1 || NCAND >= 256
#error "improved: a vote is one bit of m in {0,1}^256, and the tests use NCAND + 1 (NCAND from 1 to 255)"
#endif
#define PARTIES 4
#define MIXERS 4

static double now(void) {
	struct timespec ts;
	clock_gettime(CLOCK_MONOTONIC, &ts);
	return ts.tv_sec + 1e-9 * ts.tv_nsec;
}

static void entropy(void *buf, size_t len) {
	if (getrandom(buf, len, 0) != (ssize_t) len) {
		fprintf(stderr, "ERROR: could not read entropy\n");
		abort();
	}
}

static uint64_t uniform_below(uint64_t n) {
	uint64_t x, lim = UINT64_MAX - UINT64_MAX % n;
	do {
		entropy(&x, sizeof(x));
	} while (x >= lim);
	return x % n;
}

static void rq_random(poly & a) {
	for (int i = 0; i < N; i++) {
		a.c[i] = uniform_below(Q);
	}
}

/* The test of [BLM25]'s attack: a square root of -1 mod q (q = 5 mod 8). */
static uint64_t powmod(uint64_t a, uint64_t e) {
	uint64_t r = 1;
	while (e) {
		if (e & 1) {
			r = (uint64_t) ((u128) r * a % Q);
		}
		a = (uint64_t) ((u128) a * a % Q);
		e >>= 1;
	}
	return r;
}

static uint64_t sqrt_minus_one(void) {
	for (uint64_t g = 2;; g++) {
		if (powmod(g, (Q - 1) / 2) == Q - 1) {
			return powmod(g, (Q - 1) / 4);
		}
	}
}

/* X^256 + 1 = (X^128 - a)(X^128 + a): x mod (X^128 -+ a) = lo +- a hi. Swap
 * the components mod (X^128 - a) of x and y. */
static void crt_swap(poly & x, poly & y, uint64_t a) {
	const uint64_t inv2 = (Q + 1) / 2, inv2a = powmod((uint64_t) ((u128) 2 * a % Q), Q - 2);
	for (int k = 0; k < N / 2; k++) {
		uint64_t ax = (uint64_t) ((u128) a * x.c[k + N / 2] % Q);
		uint64_t ay = (uint64_t) ((u128) a * y.c[k + N / 2] % Q);
		uint64_t x1 = rq_addc(x.c[k], ax), x2 = rq_subc(x.c[k], ax);
		uint64_t y1 = rq_addc(y.c[k], ay), y2 = rq_subc(y.c[k], ay);
		/* x' = (x1, y2), y' = (y1, x2) */
		x.c[k] = (uint64_t) ((u128) rq_addc(x1, y2) * inv2 % Q);
		x.c[k + N / 2] = (uint64_t) ((u128) rq_subc(x1, y2) * inv2a % Q);
		y.c[k] = (uint64_t) ((u128) rq_addc(y1, x2) * inv2 % Q);
		y.c[k + N / 2] = (uint64_t) ((u128) rq_subc(y1, x2) * inv2a % Q);
	}
}

static bool ct_same(const ct_t & a, const ct_t & b) {
	for (int e = 0; e < K; e++) {
		if (!rq_equal(a.u[e], b.u[e])) {
			return false;
		}
	}
	return rq_equal(a.v, b.v);
}

/* The flawed check: compressions x = sum_e gamma_e c_e in R_q with ring
 * challenges, and prod (rho - x) over each list. True if they agree. */
static bool ring_check(const std::vector < ct_t > &a, const std::vector < ct_t > &b) {
	poly gamma[K + 1], rho, pa, pb, x, t;

	for (int e = 0; e <= K; e++) {
		rq_random(gamma[e]);
	}
	rq_random(rho);
	rq_zero(pa);
	pa.c[0] = 1;
	pb = pa;
	for (size_t i = 0; i < a.size(); i++) {
		for (int side = 0; side < 2; side++) {
			const ct_t & c = side == 0 ? a[i] : b[i];
			rq_mul(x, gamma[K], c.v);
			for (int e = 0; e < K; e++) {
				rq_mul(t, gamma[e], c.u[e]);
				rq_add(x, x, t);
			}
			rq_sub(t, rho, x);
			if (side == 0) {
				rq_mul(pa, pa, t);
			} else {
				rq_mul(pb, pb, t);
			}
		}
	}
	return rq_equal(pa, pb);
}

/* The context a key proof is bound to: the election and the trustee. */
#define CTX_BYTES 	(16 + 16 + 4)
static void key_ctx(uint8_t ctx[CTX_BYTES], const uint8_t eid[16], int j) {
	memcpy(ctx, "improved/key/---", 16);
	memcpy(ctx + 16, eid, 16);
	for (int b = 0; b < 4; b++) {
		ctx[32 + b] = (uint8_t) ((uint32_t) j >> (8 * b));
	}
}

/* The context a ballot proof is bound to: the election and the voter. */
static void ballot_ctx(uint8_t ctx[CTX_BYTES], const uint8_t eid[16], int voter) {
	memcpy(ctx, "improved/vote/--", 16);
	memcpy(ctx + 16, eid, 16);
	for (int b = 0; b < 4; b++) {
		ctx[32 + b] = (uint8_t) ((uint32_t) voter >> (8 * b));
	}
}

/* a b in Z_q[X]/(X^N + 1) with GMP, the second reference. */
static void mul_gmp(poly & r, const poly & a, const poly & b) {
	mpz_t acc[N], t, q;

	mpz_inits(t, q, nullptr);
	mpz_set_ui(q, Q);
	for (int i = 0; i < N; i++) {
		mpz_init(acc[i]);
	}
	for (int i = 0; i < N; i++) {
		for (int j = 0; j < N; j++) {
			mpz_set_ui(t, a.c[i]);
			mpz_mul_ui(t, t, b.c[j]);
			if (i + j < N) {
				mpz_add(acc[i + j], acc[i + j], t);
			} else {
				mpz_sub(acc[i + j - N], acc[i + j - N], t);
			}
		}
	}
	for (int i = 0; i < N; i++) {
		mpz_mod(acc[i], acc[i], q);
		r.c[i] = mpz_get_ui(acc[i]);
		mpz_clear(acc[i]);
	}
	mpz_clears(t, q, nullptr);
}

static void test_arith(void) {
	poly a, b, c, d, e;

	TEST_BEGIN("products in R_q agree with the schoolbook reference") {
		rq_random(a);
		rq_random(b);
		rq_mul(c, a, b);
		rq_mul_naive(d, a, b);
		TEST_ASSERT(rq_equal(c, d), end);
	} TEST_END;

	TEST_ONCE("products in R_q agree with GMP, and at the extremes") {
		for (int k = 0; k < 4; k++) {
			for (int i = 0; i < N; i++) {
				/* random; all q - 1; all 1; q - 1 and 0 alternating */
				a.c[i] = k == 0 ? uniform_below(Q) : k == 1 ? Q - 1 : k == 2 ? 1 : (i & 1) * (Q - 1);
				b.c[i] = k == 0 ? uniform_below(Q) : Q - 1 - (k == 2 ? 0 : (i & 1));
			}
			rq_mul(c, a, b);
			mul_gmp(d, a, b);
			rq_mul_naive(e, a, b);
			TEST_ASSERT(rq_equal(c, d) && rq_equal(d, e), end);
		}
		/* X^255 X = X^256 = -1 */
		rq_zero(a);
		rq_zero(b);
		a.c[255] = 1;
		b.c[1] = 1;
		rq_mul(c, a, b);
		rq_zero(d);
		d.c[0] = Q - 1;
		TEST_ASSERT(rq_equal(c, d), end);
	} TEST_END;

	TEST_ONCE("A x, A^T x and inner products agree with the reference") {
		uint8_t rho[32];
		static params_t pp;
		vec x, y, r1, r2;

		entropy(rho, sizeof(rho));
		setup(pp, rho);
		for (int i = 0; i < K; i++) {
			rq_random(x[i]);
			rq_random(y[i]);
		}
		mat_mul(r1, pp.A, x);
		mat_mul_t(r2, pp.A, x);
		for (int i = 0; i < K; i++) {
			poly s1, s2, t;
			rq_zero(s1);
			rq_zero(s2);
			for (int j = 0; j < K; j++) {
				rq_mul_naive(t, pp.a[i][j], x[j]);
				rq_add(s1, s1, t);
				rq_mul_naive(t, pp.a[j][i], x[j]);
				rq_add(s2, s2, t);
			}
			TEST_ASSERT(rq_equal(s1, r1[i]) && rq_equal(s2, r2[i]), end);
		}
		poly ip, ip2, t;
		std::array < ntt_pre, K > yh;
		inner(ip, x, y);
		vec_pre(yh, y);
		inner_pre(ip2, x, yh);
		rq_zero(c);
		for (int j = 0; j < K; j++) {
			rq_mul_naive(t, x[j], y[j]);
			rq_add(c, c, t);
		}
		TEST_ASSERT(rq_equal(ip, c) && rq_equal(ip2, c), end);
		/* A = XOF(rho) is a function of rho, and of nothing else */
		static params_t pp2;
		setup(pp2, rho);
		TEST_ASSERT(memcmp(pp.a, pp2.a, sizeof(pp.a)) == 0, end);
		rho[0] ^= 1;
		setup(pp2, rho);
		TEST_ASSERT(memcmp(pp.a, pp2.a, sizeof(pp.a)) != 0, end);
	} TEST_END;

	TEST_ONCE("ring elements read back from their bytes, and only canonical ones") {
		std::vector < uint8_t > out;
		const uint8_t *p;

		for (int k = 0; k < 3; k++) {
			out.clear();
			for (int i = 0; i < N; i++) {
				a.c[i] = k == 0 ? uniform_below(Q) : k == 1 ? Q - 1 : 0;
			}
			put_poly(out, a);
			TEST_ASSERT(out.size() == POLY_BYTES, end);
			p = out.data();
			TEST_ASSERT(get_poly(b, p, out.data() + out.size()) && rq_equal(a, b)
					&& p == out.data() + out.size(), end);
		}
		/* q^256 or more is not an encoding; 2^9264 - 1 is far past it */
		std::fill(out.begin(), out.end(), 0xFF);
		p = out.data();
		TEST_ASSERT(!get_poly(b, p, out.data() + out.size()), end);
		/* nor is a short input */
		p = out.data();
		TEST_ASSERT(!get_poly(b, p, out.data() + out.size() - 1), end);
	} TEST_END;
  end:
	return;
}

static void test(void) {
	static params_t pp;
	static share_t sh[PARTIES];
	static pubkey_t pk;
	static ct_t ct[MSGS];
	static rand_t rnd[MSGS];
	static uint8_t vote_m[MSGS][N], plain[N];
	static std::vector < uint8_t > proof[MSGS], board[MSGS], keyentry[PARTIES],
			keyproof[PARTIES];
	/* threshold decryption: per trustee, partial decryptions, their noise,
	 * the published entries (one per batch), and what is read back */
	static const int NB = (MSGS + DEC_BATCH - 1) / DEC_BATCH;
	static vec bread[PARTIES];
	static ct_t bct[MSGS];
	static poly dpart[PARTIES][MSGS], dread[PARTIES][MSGS];
	static int64_t flood[PARTIES][MSGS][N];
	static std::vector < uint8_t > decentry[PARTIES][NB], decproof[PARTIES][NB];
	int count_oracle[NCAND + 1] = { }, flood_restarts = 0;
	int64_t eps_max = 0;
	double flood_sd = 0;
	size_t dec_proof_bytes = 0, dec_proof_max = 0;
	double t_pdec[PARTIES] = { }, t_dprove[PARTIES] = { },
			t_dverify[PARTIES] = { }, t_combine = 0;
	uint8_t rho[32], eid[16], ctx[CTX_BYTES], commit[PARTIES][HASH_BYTES];
	int votes[MSGS], count[NCAND + 1] = { }, expect[NCAND + 1] = { };
	int key_restarts = 0, rand_restarts = 0;
	bool ok;
	size_t proof_bytes = 0, proof_max = 0, ct_bytes = 0, key_bytes = 0,
			keyproof_bytes = 0;
	double t0, t_keygen = 0, t_keyproof = 0, t_keycheck = 0, t_cast, t_board = 0,
			t_dec = 0;
	double t_reenc[MIXERS] = { }, t_mprove[MIXERS] = { }, t_mverify[MIXERS] = { };
	int mix_restarts = 0;

	entropy(rho, sizeof(rho));
	entropy(eid, sizeof(eid));
	setup(pp, rho);

	/* Key generation. Each trustee samples its share, commits to H(b_j) and
	 * then, with all hashes posted, publishes b_j and its proof. */
	for (int j = 0; j < PARTIES; j++) {
		t0 = now();
		key_restarts += keygen_share(sh[j], pp);
		key_commit(commit[j], sh[j].b, eid, j);
		t_keygen += now() - t0;
	}
	ok = true;
	for (int j = 0; j < PARTIES; j++) {
		t0 = now();
		key_ctx(ctx, eid, j);
		ok &= key_prove(keyproof[j], pp, sh[j], ctx, sizeof(ctx));
		keyentry[j].clear();
		put_key(keyentry[j], sh[j].b, keyproof[j]);
		t_keyproof += now() - t0;
		key_bytes += keyentry[j].size() - keyproof[j].size();
		keyproof_bytes += keyproof[j].size();
	}

	TEST_ONCE("every trustee proves its key share") {
		TEST_ASSERT(ok, end);
	} TEST_END;

	vec b;
	TEST_ONCE("every key proof verifies from bytes and matches its hash") {
		ok = true;
		t0 = now();
		for (int j = 0; j < PARTIES; j++) {
			vec bj;
			std::vector < uint8_t > pf;
			uint8_t h[HASH_BYTES];

			ok &= get_key(bj, pf, keyentry[j]);
			key_commit(h, bj, eid, j);
			ok &= memcmp(h, commit[j], HASH_BYTES) == 0;
			key_ctx(ctx, eid, j);
			ok &= key_verify(pf, pp, bj, ctx, sizeof(ctx));
			bread[j] = bj;
			if (j == 0) {
				b = bj;
			} else {
				for (int i = 0; i < K; i++) {
					rq_add(b[i], b[i], bj[i]);
				}
			}
		}
		t_keycheck = now() - t0;
		TEST_ASSERT(ok, end);
	} TEST_END;
	pubkey_from(pk, b);

	TEST_ONCE("a key proof does not verify for another trustee's b_j") {
		key_ctx(ctx, eid, 0);
		TEST_ASSERT(!key_verify(keyproof[0], pp, sh[1].b, ctx, sizeof(ctx)), end);
		/* nor for its own b_j under another trustee's index */
		key_ctx(ctx, eid, 1);
		TEST_ASSERT(!key_verify(keyproof[0], pp, sh[0].b, ctx, sizeof(ctx)), end);
	} TEST_END;

	TEST_ONCE("a key proof does not verify for a changed b_j or another election") {
		vec bj = sh[0].b;
		uint8_t eid2[16];

		bj[3].c[17] = rq_addc(bj[3].c[17], 1);
		key_ctx(ctx, eid, 0);
		TEST_ASSERT(!key_verify(keyproof[0], pp, bj, ctx, sizeof(ctx)), end);
		memcpy(eid2, eid, 16);
		eid2[0] ^= 1;
		key_ctx(ctx, eid2, 0);
		TEST_ASSERT(!key_verify(keyproof[0], pp, sh[0].b, ctx, sizeof(ctx)), end);
	} TEST_END;

	TEST_ONCE("a key share past K/2 cannot be proven") {
		static share_t big;
		std::vector < uint8_t > pf;

		big = sh[0];
		/* ||(s, e)||_2^2 > KEY_L2SQ, b_j recomputed so the equation holds */
		big.s[0][0] += 3400;
		vec sv, ev;
		for (int i = 0; i < K; i++) {
			rq_from_i64(sv[i], big.s[i]);
			rq_from_i64(ev[i], big.e[i]);
		}
		mat_mul(big.b, pp.A, sv);
		for (int i = 0; i < K; i++) {
			rq_add(big.b[i], big.b[i], ev[i]);
		}
		key_ctx(ctx, eid, 0);
		TEST_ASSERT(!key_prove(pf, pp, big, ctx, sizeof(ctx)), end);
	} TEST_END;

	/* Casting. The votes are the test oracle. */
	t0 = now();
	ok = true;
	for (int i = 0; i < MSGS; i++) {
		votes[i] = (int) uniform_below(NCAND);
		make_vote(vote_m[i], votes[i]);
		rand_restarts += sample_rand(rnd[i]);
		encrypt(ct[i], pp, pk, rnd[i], vote_m[i]);
		ballot_ctx(ctx, eid, i);
		ok &= ballot_prove(proof[i], pp, pk, ct[i], rnd[i], vote_m[i], NCAND,
				ctx, sizeof(ctx));
		board[i].clear();
		put_ballot(board[i], ct[i], proof[i]);
		proof_bytes += proof[i].size();
		proof_max = std::max(proof_max, proof[i].size());
		ct_bytes += board[i].size() - proof[i].size();
	}
	t_cast = now() - t0;

	TEST_ONCE("every voter proves its ballot") {
		TEST_ASSERT(ok, end);
	} TEST_END;

	TEST_ONCE("the board accepts every ballot, read from its bytes") {
		ok = true;
		t0 = now();
		for (int i = 0; i < MSGS; i++) {
			ct_t c;
			std::vector < uint8_t > pf;

			ok &= get_ballot(c, pf, board[i]);
			ballot_ctx(ctx, eid, i);
			ok &= ballot_verify(pf, pp, pk, c, NCAND, ctx, sizeof(ctx));
		}
		t_board = now() - t0;
		TEST_ASSERT(ok, end);
	} TEST_END;

	TEST_ONCE("a ballot proof does not verify for another voter") {
		ballot_ctx(ctx, eid, 1);
		TEST_ASSERT(!ballot_verify(proof[0], pp, pk, ct[0], NCAND, ctx, sizeof(ctx)), end);
		/* nor another voter's proof for this voter's ciphertext */
		ballot_ctx(ctx, eid, 0);
		TEST_ASSERT(MSGS < 2 || !ballot_verify(proof[1], pp, pk, ct[0], NCAND, ctx,
				sizeof(ctx)), end);
	} TEST_END;

	TEST_ONCE("a ballot proof does not verify in another election") {
		uint8_t eid2[16];
		memcpy(eid2, eid, 16);
		eid2[15] ^= 0x80;
		ballot_ctx(ctx, eid2, 0);
		TEST_ASSERT(!ballot_verify(proof[0], pp, pk, ct[0], NCAND, ctx, sizeof(ctx)), end);
	} TEST_END;

	TEST_ONCE("a ballot changed after its proof is rejected") {
		ct_t c = ct[0];
		/* v + Delta X^j: the same randomness, now the vote plus another */
		int j = (votes[0] + 1) % NCAND;
		c.v.c[j] = rq_addc(c.v.c[j], DELTA);
		ballot_ctx(ctx, eid, 0);
		TEST_ASSERT(!ballot_verify(proof[0], pp, pk, c, NCAND, ctx, sizeof(ctx)), end);
		c = ct[0];
		c.u[6].c[200] = rq_addc(c.u[6].c[200], 1);
		TEST_ASSERT(!ballot_verify(proof[0], pp, pk, c, NCAND, ctx, sizeof(ctx)), end);
		/* and the proof from its bytes with one bit flipped */
		std::vector < uint8_t > pf = proof[0];
		pf[pf.size() / 2] ^= 0x10;
		TEST_ASSERT(!ballot_verify(pf, pp, pk, ct[0], NCAND, ctx, sizeof(ctx)), end);
	} TEST_END;

	TEST_ONCE("a ballot for two candidates cannot be proven") {
		uint8_t m[N];
		rand_t r;
		ct_t c;
		std::vector < uint8_t > pf;

		make_vote(m, 0);
		m[1] = 1;
		sample_rand(r);
		encrypt(c, pp, pk, r, m);
		ballot_ctx(ctx, eid, 0);
		TEST_ASSERT(!ballot_prove(pf, pp, pk, c, r, m, NCAND, ctx, sizeof(ctx)), end);
		/* nor any other non-binary or out-of-range plaintext */
		make_vote(m, 0);
		m[0] = 2;
		encrypt(c, pp, pk, r, m);
		TEST_ASSERT(!ballot_prove(pf, pp, pk, c, r, m, NCAND, ctx, sizeof(ctx)), end);
	} TEST_END;

	TEST_ONCE("a ballot for a candidate past the last is rejected") {
		/* Candidate NCAND, proven as a ballot of an election with one more:
		 * a valid proof of that other statement, which the board refuses. */
		uint8_t m[N];
		rand_t r;
		ct_t c;
		std::vector < uint8_t > pf;

		make_vote(m, NCAND);
		sample_rand(r);
		encrypt(c, pp, pk, r, m);
		ballot_ctx(ctx, eid, 0);
		TEST_ASSERT(!ballot_prove(pf, pp, pk, c, r, m, NCAND, ctx, sizeof(ctx)), end);
		TEST_ASSERT(ballot_prove(pf, pp, pk, c, r, m, NCAND + 1, ctx, sizeof(ctx)), end);
		TEST_ASSERT(ballot_verify(pf, pp, pk, c, NCAND + 1, ctx, sizeof(ctx)), end);
		TEST_ASSERT(!ballot_verify(pf, pp, pk, c, NCAND, ctx, sizeof(ctx)), end);
	} TEST_END;

	TEST_ONCE("a ballot with randomness over R1 cannot be proven") {
		uint8_t m[N];
		rand_t r;
		ct_t c;
		std::vector < uint8_t > pf;
		int64_t s = 0;

		make_vote(m, 0);
		sample_rand(r);
		for (int i = 0; i < NR; i++) {
			for (int x = 0; x < N; x++) {
				s += r.r[i][x] * r.r[i][x];
			}
		}
		/* raise one coefficient of r0 until ||r||_2^2 = RAND_L2SQ + 1 or more */
		int64_t c0 = r.r[2 * K][0];
		int64_t need = RAND_L2SQ + 1 - (s - c0 * c0);
		r.r[2 * K][0] = (int64_t) ceil(sqrt((double) need));
		encrypt(c, pp, pk, r, m);
		ballot_ctx(ctx, eid, 0);
		TEST_ASSERT(!ballot_prove(pf, pp, pk, c, r, m, NCAND, ctx, sizeof(ctx)), end);
		/* and one just at the bound is */
		r.r[2 * K][0] = 0;
		s -= c0 * c0;
		r.r[2 * K][0] = (int64_t) floor(sqrt((double) (RAND_L2SQ - s)));
		encrypt(c, pp, pk, r, m);
		TEST_ASSERT(ballot_prove(pf, pp, pk, c, r, m, NCAND, ctx, sizeof(ctx)), end);
		TEST_ASSERT(ballot_verify(pf, pp, pk, c, NCAND, ctx, sizeof(ctx)), end);
	} TEST_END;

	TEST_ONCE("a ballot whose randomness does not give it cannot be proven") {
		std::vector < uint8_t > pf;
		rand_t r = rnd[0];
		r.r[0][0] += 1;
		ballot_ctx(ctx, eid, 0);
		TEST_ASSERT(!ballot_prove(pf, pp, pk, ct[0], r, vote_m[0], NCAND, ctx, sizeof(ctx)), end);
	} TEST_END;

	/* Decryption with the whole key, s = sum_j s_j. */
	std::array < ntt_pre, K > skh;
	{
		vec s;
		for (int i = 0; i < K; i++) {
			int64_t x[N];
			for (int c = 0; c < N; c++) {
				x[c] = 0;
				for (int j = 0; j < PARTIES; j++) {
					x[c] += sh[j].s[i][c];
				}
			}
			rq_from_i64(s[i], x);
		}
		vec_pre(skh, s);
	}

	TEST_ONCE("a blank ballot is proven, accepted and decrypts to blank") {
		uint8_t m[N];
		rand_t r;
		ct_t c;
		std::vector < uint8_t > pf;

		make_vote(m, -1);
		sample_rand(r);
		encrypt(c, pp, pk, r, m);
		ballot_ctx(ctx, eid, 0);
		TEST_ASSERT(ballot_prove(pf, pp, pk, c, r, m, NCAND, ctx, sizeof(ctx)), end);
		TEST_ASSERT(ballot_verify(pf, pp, pk, c, NCAND, ctx, sizeof(ctx)), end);
		decrypt(plain, c, skh);
		TEST_ASSERT(vote_of(plain, NCAND) == -1, end);
	} TEST_END;

	TEST_ONCE("every ballot decrypts to its vote, read from the board") {
		/* with the whole key: the test oracle */
		ok = true;
		t0 = now();
		for (int i = 0; i < MSGS; i++) {
			ct_t c;
			std::vector < uint8_t > pf;
			ok &= get_ballot(c, pf, board[i]);
			decrypt(plain, c, skh);
			ok &= memcmp(plain, vote_m[i], N) == 0;
			int j = vote_of(plain, NCAND);
			count_oracle[j < 0 ? NCAND : j]++;
		}
		t_dec = now() - t0;
		TEST_ASSERT(ok, end);
	} TEST_END;

	/* Mixing. L_0 is the accepted ballots; mixer t reads L_{t-1} from bytes,
	 * re-encrypts and permutes it, posts L_t and its proof. */
	static std::vector < ct_t > L[MIXERS + 1];
	static std::vector < uint8_t > Lbytes[MIXERS + 1], mixproof[MIXERS];
	static std::vector < int > mperm[MIXERS];
	static std::vector < rand_t > mrand[MIXERS];
	static mix_timing_t mtm[MIXERS];

	L[0].resize(MSGS);
	for (int i = 0; i < MSGS; i++) {
		std::vector < uint8_t > pf;
		get_ballot(L[0][i], pf, board[i]);
	}
	put_list(Lbytes[0], L[0]);
	ok = true;
	for (int t = 1; t <= MIXERS; t++) {
		std::vector < ct_t > in;

		ok &= get_list(in, MSGS, Lbytes[t - 1]);
		t0 = now();
		mix_restarts += mix_shuffle(L[t], mperm[t - 1], mrand[t - 1], pp, pk, in);
		t_reenc[t - 1] = now() - t0;
		t0 = now();
		ok &= mix_prove(mixproof[t - 1], pp, pk, in, L[t], mperm[t - 1],
				mrand[t - 1], eid, t, true, &mtm[t - 1]);
		t_mprove[t - 1] = now() - t0;
		Lbytes[t].clear();
		put_list(Lbytes[t], L[t]);
	}

	TEST_ONCE("every mixer re-encrypts, permutes and proves its list") {
		TEST_ASSERT(ok, end);
	} TEST_END;

	TEST_ONCE("every mixer's proof verifies, lists and proof from bytes") {
		ok = true;
		for (int t = 1; t <= MIXERS; t++) {
			std::vector < ct_t > in, out;

			t0 = now();
			ok &= get_list(in, MSGS, Lbytes[t - 1]) && get_list(out, MSGS, Lbytes[t]);
			ok &= mix_verify(mixproof[t - 1], pp, pk, in, out, eid, t);
			t_mverify[t - 1] = now() - t0;
		}
		TEST_ASSERT(ok, end);
	} TEST_END;

	TEST_ONCE("<gamma, c' - Enc_0(r')> is linear in r' as the statement says") {
		/* <gamma^tau, c'_i> - ct(sum_j Gt^tau_j w_j) = <gamma^tau, c_perm(i)>,
		 * and the linear part is <gamma^tau, Enc_0(r')>, for every tau */
		mix_chal_t ch;
		std::vector < p128 > Gtv((size_t) MIX_T * MIX_NW);
		p128 (*Gt)[MIX_NW] = reinterpret_cast < p128 (*)[MIX_NW] > (Gtv.data());
		uint64_t xo[MIX_T], xi[MIX_T], lin[MIX_T], e[MIX_T];
		uint8_t H0[32];
		ct_t z;
		uint8_t zero[N] = { };

		entropy(H0, sizeof(H0));
		mix_challenges(ch, H0);
		mix_gt(Gt, ch, pp, pk);
		ok = true;
		for (int i = 0; i < MSGS; i++) {
			mix_compress(xo, ch, L[1][i]);
			mix_compress(xi, ch, L[0][mperm[0][i]]);
			mix_lin(lin, Gt, mrand[0][i]);
			encrypt(z, pp, pk, mrand[0][i], zero);
			mix_compress(e, ch, z);
			for (int tau = 0; tau < MIX_T; tau++) {
				ok &= rq_subc(xo[tau], lin[tau]) == xi[tau];
				ok &= e[tau] == lin[tau];
			}
		}
		TEST_ASSERT(ok, end);
	} TEST_END;

	/* The attacks run on a list of MIX_BATCH + 4 ballots (two batches, the
	 * second padded) so that each forged proof is cheap; an honest mix of it
	 * is the starting point. */
	{
	const int NA = std::min(MSGS, MIX_BATCH + 4);
	std::vector < ct_t > inA(L[0].begin(), L[0].begin() + NA), outA;
	std::vector < int > permA;
	std::vector < rand_t > rA;
	std::vector < uint8_t > pA;

	mix_shuffle(outA, permA, rA, pp, pk, inA);

	TEST_ONCE("a mixer that changes one output is rejected") {
		std::vector < ct_t > out = outA;
		std::vector < uint8_t > pf;

		TEST_ASSERT(mix_prove(pA, pp, pk, inA, outA, permA, rA, eid, 1), end);
		TEST_ASSERT(mix_verify(pA, pp, pk, inA, outA, eid, 1), end);
		out[NA - 1].v.c[3] = rq_addc(out[NA - 1].v.c[3], 1);
		/* the honest proof for the changed list */
		TEST_ASSERT(!mix_verify(pA, pp, pk, inA, out, eid, 1), end);
		/* an honest prover refuses it, a forged proof does not verify */
		TEST_ASSERT(!mix_prove(pf, pp, pk, inA, out, permA, rA, eid, 1), end);
		TEST_ASSERT(mix_prove(pf, pp, pk, inA, out, permA, rA, eid, 1, false), end);
		TEST_ASSERT(!mix_verify(pf, pp, pk, inA, out, eid, 1), end);
	} TEST_END;

	TEST_ONCE("a mixer that replaces a ballot with its own is rejected") {
		std::vector < ct_t > out = outA;
		std::vector < rand_t > r = rA;
		std::vector < uint8_t > pf;
		uint8_t m[N];

		/* output 0 becomes the mixer's own vote, with its randomness as
		 * the witness: a valid ciphertext, but no input's re-encryption */
		make_vote(m, (votes[permA[0]] + 1) % NCAND);
		sample_rand(r[0]);
		encrypt(out[0], pp, pk, r[0], m);
		TEST_ASSERT(!mix_prove(pf, pp, pk, inA, out, permA, r, eid, 1), end);
		TEST_ASSERT(mix_prove(pf, pp, pk, inA, out, permA, r, eid, 1, false), end);
		TEST_ASSERT(!mix_verify(pf, pp, pk, inA, out, eid, 1), end);
	} TEST_END;

	TEST_ONCE("a mixer that duplicates one input and drops another is rejected") {
		std::vector < ct_t > out = outA;
		std::vector < int > perm = permA;
		std::vector < uint8_t > pf;

		/* output 1 re-encrypts output 0's input; input perm[1] is dropped;
		 * every output is a re-encryption of some input */
		perm[1] = perm[0];
		reencrypt(out[1], pp, pk, inA[perm[1]], rA[1]);
		TEST_ASSERT(!mix_prove(pf, pp, pk, inA, out, perm, rA, eid, 1), end);
		TEST_ASSERT(mix_prove(pf, pp, pk, inA, out, perm, rA, eid, 1, false), end);
		TEST_ASSERT(!mix_verify(pf, pp, pk, inA, out, eid, 1), end);
	} TEST_END;

	TEST_ONCE("re-encryption randomness over R1 cannot be proven") {
		std::vector < ct_t > out = outA;
		std::vector < rand_t > r = rA;
		std::vector < uint8_t > pf;

		/* twice the honest randomness: ||2 r'||_2^2 = 4 ||r'||_2^2 > R1^2
		 * for any r' of norm above R1 / 2 (honest ones are near 0.8 R1) */
		for (int e = 0; e < NR; e++) {
			for (int c = 0; c < N; c++) {
				r[0].r[e][c] *= 2;
			}
		}
		TEST_ASSERT(l2sq128(&r[0].r[0][0], NR * N) > RAND_L2SQ, end);
		reencrypt(out[0], pp, pk, inA[permA[0]], r[0]);
		TEST_ASSERT(!mix_prove(pf, pp, pk, inA, out, permA, r, eid, 1), end);
		TEST_ASSERT(!mix_prove(pf, pp, pk, inA, out, permA, r, eid, 1, false), end);
		/* the honest proof does not cover it either */
		TEST_ASSERT(!mix_verify(pA, pp, pk, inA, out, eid, 1), end);
	} TEST_END;

	TEST_ONCE("the [BLM25] CRT-component swap passes a ring check, not ours") {
		/* X^256 + 1 = (X^128 - a)(X^128 + a) mod q, a^2 = -1. Outputs 0
		 * and 1 re-encrypt the inputs perm[0] and perm[1] with the component
		 * mod (X^128 - a) of every ring element swapped between them. Then c''_i = c'_i - Enc_0(r'_i) is no longer a permutation
		 * of the inputs, but componentwise it is one, which any R_q-linear
		 * compression with ring challenges cannot see. */
		std::vector < ct_t > out = outA, cpp(NA);
		std::vector < uint8_t > pf;
		uint64_t a = sqrt_minus_one();
		uint8_t zero[N] = { };

		{
			/* the mixer re-encrypts the two mixed inputs honestly */
			ct_t m0 = inA[permA[0]], m1 = inA[permA[1]];
			for (int e = 0; e <= K; e++) {
				poly &x = e < K ? m0.u[e] : m0.v;
				poly &y = e < K ? m1.u[e] : m1.v;
				crt_swap(x, y, a);
			}
			reencrypt(out[0], pp, pk, m0, rA[0]);
			reencrypt(out[1], pp, pk, m1, rA[1]);
		}
		for (int i = 0; i < NA; i++) {
			ct_t z;
			encrypt(z, pp, pk, rA[i], zero);
			for (int e = 0; e < K; e++) {
				rq_sub(cpp[i].u[e], out[i].u[e], z.u[e]);
			}
			rq_sub(cpp[i].v, out[i].v, z.v);
		}
		/* not a permutation of the inputs */
		bool found = false;
		for (int j = 0; j < NA; j++) {
			found |= ct_same(cpp[0], inA[j]);
		}
		TEST_ASSERT(!found, end);
		/* the ring-valued check of [ABGS23] passes */
		TEST_ASSERT(ring_check(inA, cpp), end);
		/* ours does not: the products over Z_p differ in every repetition */
		{
			mix_chal_t ch;
			uint8_t H0[32];
			uint64_t Px[MIX_T], Py[MIX_T], x[MIX_T];
			bool same = false;

			entropy(H0, sizeof(H0));
			mix_challenges(ch, H0);
			for (int tau = 0; tau < MIX_T; tau++) {
				Px[tau] = Py[tau] = 1;
			}
			for (int i = 0; i < NA; i++) {
				mix_compress(x, ch, inA[i]);
				for (int tau = 0; tau < MIX_T; tau++) {
					Px[tau] = (uint64_t) ((u128) Px[tau] * rq_subc(ch.rho[tau], x[tau]) % Q);
				}
				mix_compress(x, ch, cpp[i]);
				for (int tau = 0; tau < MIX_T; tau++) {
					Py[tau] = (uint64_t) ((u128) Py[tau] * rq_subc(ch.rho[tau], x[tau]) % Q);
				}
			}
			for (int tau = 0; tau < MIX_T; tau++) {
				same |= Px[tau] == Py[tau];
			}
			TEST_ASSERT(!same, end);
		}
		/* and the mixer cannot prove it */
		TEST_ASSERT(!mix_prove(pf, pp, pk, inA, out, permA, rA, eid, 1), end);
		TEST_ASSERT(mix_prove(pf, pp, pk, inA, out, permA, rA, eid, 1, false), end);
		TEST_ASSERT(!mix_verify(pf, pp, pk, inA, out, eid, 1), end);
	} TEST_END;

	TEST_ONCE("a mixing proof does not verify for another mixer, list or election") {
		uint8_t eid2[16];
		std::vector < ct_t > out = L[1];

		/* mixer 1's proof as mixer 2's */
		TEST_ASSERT(!mix_verify(mixproof[0], pp, pk, L[0], L[1], eid, 2), end);
		/* for mixer 2's lists */
		TEST_ASSERT(!mix_verify(mixproof[0], pp, pk, L[1], L[2], eid, 1), end);
		/* with two outputs swapped */
		std::swap(out[0], out[MSGS - 1]);
		TEST_ASSERT(MSGS < 2 || !mix_verify(mixproof[0], pp, pk, L[0], out, eid, 1), end);
		/* in another election */
		memcpy(eid2, eid, 16);
		eid2[5] ^= 1;
		TEST_ASSERT(!mix_verify(mixproof[0], pp, pk, L[0], L[1], eid2, 1), end);
		/* the attack list's proof for the full list's first mixer */
		TEST_ASSERT(!mix_verify(pA, pp, pk, L[0], L[1], eid, 1), end);
	} TEST_END;

	TEST_ONCE("a mixing proof with a byte appended is refused") {
		std::vector < uint8_t > pf = pA;
		std::vector < ct_t > out;

		pf.push_back(0);
		TEST_ASSERT(!mix_verify(pf, pp, pk, inA, outA, eid, 1), end);
		pf.resize(pA.size() - 1);
		TEST_ASSERT(!mix_verify(pf, pp, pk, inA, outA, eid, 1), end);
		/* and a list with a byte appended is refused */
		std::vector < uint8_t > lb = Lbytes[1];
		lb.push_back(0);
		TEST_ASSERT(!get_list(out, MSGS, lb), end);
	} TEST_END;

	}

	/* Threshold decryption. Each trustee reads the last mixer's list L_4,
	 * posts its partial decryptions batch by batch with a proof of each. */
	{
		std::vector < ct_t > l4;
		get_list(l4, MSGS, Lbytes[MIXERS]);
		for (int i = 0; i < MSGS; i++) {
			bct[i] = l4[i];
		}
	}
	ok = true;
	for (int j = 0; j < PARTIES; j++) {
		std::array < ntt_pre, K > sp;

		t0 = now();
		share_pre(sp, sh[j]);
		for (int i = 0; i < MSGS; i++) {
			flood_restarts += partial_decrypt(dpart[j][i], flood[j][i], sh[j], sp,
					eid, bct[i]);
		}
		t_pdec[j] = now() - t0;
		t0 = now();
		for (int b = 0; b < NB; b++) {
			int n = std::min(DEC_BATCH, MSGS - b * DEC_BATCH);
			ok &= dec_prove(decproof[j][b], pp, sh[j], &bct[b * DEC_BATCH],
					&dpart[j][b * DEC_BATCH], &flood[j][b * DEC_BATCH], n, eid, j, b);
			decentry[j][b].clear();
			put_dec(decentry[j][b], &dpart[j][b * DEC_BATCH], n, decproof[j][b]);
			dec_proof_bytes += decproof[j][b].size();
			dec_proof_max = std::max(dec_proof_max, decproof[j][b].size());
		}
		t_dprove[j] = now() - t0;
	}

	TEST_ONCE("every trustee proves its partial decryptions") {
		TEST_ASSERT(ok, end);
	} TEST_END;

	TEST_ONCE("every trustee's decryption proofs verify from bytes") {
		ok = true;
		for (int j = 0; j < PARTIES; j++) {
			t0 = now();
			for (int b = 0; b < NB; b++) {
				int n = std::min(DEC_BATCH, MSGS - b * DEC_BATCH);
				std::vector < uint8_t > pf;
				ok &= get_dec(&dread[j][b * DEC_BATCH], n, pf, decentry[j][b]);
				ok &= dec_verify(pf, pp, bread[j], &bct[b * DEC_BATCH],
						&dread[j][b * DEC_BATCH], n, eid, j, b);
			}
			t_dverify[j] = now() - t0;
		}
		TEST_ASSERT(ok, end);
	} TEST_END;

	TEST_ONCE("the partial decryptions combine to every vote") {
		/* L_4 is permuted: each combination is checked against the
		 * whole-key decryption of the same ciphertext, and the tally below
		 * against the votes cast */
		uint8_t plain2[N];
		ok = true;
		t0 = now();
		for (int i = 0; i < MSGS; i++) {
			poly d[PARTIES];
			for (int j = 0; j < PARTIES; j++) {
				d[j] = dread[j][i];
			}
			eps_max = std::max(eps_max, combine(plain, bct[i], d, PARTIES));
			t_combine += now() - t0;
			decrypt(plain2, bct[i], skh);
			t0 = now();
			ok &= memcmp(plain, plain2, N) == 0;
			int v = vote_of(plain, NCAND);
			ok &= v >= -1;
			count[v < 0 ? NCAND : v]++;
		}
		t_combine += now() - t0;
		TEST_ASSERT(ok, end);
		/* and the noise is within the proven bound */
		TEST_ASSERT(4 * (uint64_t) eps_max < Q, end);
	} TEST_END;

	TEST_ONCE("the tally is the votes cast") {
		for (int i = 0; i < MSGS; i++) {
			expect[votes[i]]++;
		}
		TEST_ASSERT(memcmp(count, expect, sizeof(count)) == 0, end);
		TEST_ASSERT(memcmp(count_oracle, expect, sizeof(count)) == 0, end);
	} TEST_END;

	TEST_ONCE("the same ciphertext gets the same flooding noise") {
		int64_t E[N];
		poly d;
		std::array < ntt_pre, K > sp;

		share_pre(sp, sh[0]);
		partial_decrypt(d, E, sh[0], sp, eid, bct[0]);
		TEST_ASSERT(memcmp(E, flood[0][0], sizeof(E)) == 0 && rq_equal(d, dpart[0][0]), end);
		/* and a different one for another trustee, election or ciphertext */
		uint8_t eid2[16];
		memcpy(eid2, eid, 16);
		eid2[3] ^= 4;
		partial_decrypt(d, E, sh[0], sp, eid2, bct[0]);
		TEST_ASSERT(memcmp(E, flood[0][0], sizeof(E)) != 0, end);
		TEST_ASSERT(memcmp(flood[1][0], flood[0][0], sizeof(E)) != 0, end);
		TEST_ASSERT(MSGS < 2 || memcmp(flood[0][1], flood[0][0], sizeof(E)) != 0, end);
	} TEST_END;

	TEST_ONCE("the flooding noise has mean 0 and width sigma_f") {
		/* over all PARTIES * MSGS * N coefficients drawn: at MSGS = 10 the
		 * standard errors are 1% of sigma_f (mean) and 0.7% (width) */
		long double s1 = 0, s2 = 0, n = (long double) PARTIES * MSGS * N;
		for (int j = 0; j < PARTIES; j++) {
			for (int i = 0; i < MSGS; i++) {
				for (int x = 0; x < N; x++) {
					s1 += flood[j][i][x];
					s2 += (long double) flood[j][i][x] * flood[j][i][x];
				}
			}
		}
		long double mean = s1 / n, sd = sqrtl(s2 / n - mean * mean);
		flood_sd = (double) sd;
		TEST_ASSERT(fabsl(mean) < 0.05L * SIGMA_F, end);
		TEST_ASSERT(fabsl(sd / SIGMA_F - 1) < 0.03L, end);
	} TEST_END;

	TEST_ONCE("a partial decryption off by one is rejected") {
		int n = std::min(DEC_BATCH, MSGS);
		std::vector < poly > d(dread[0], dread[0] + n);
		std::vector < uint8_t > pf;

		d[n - 1].c[5] = rq_addc(d[n - 1].c[5], 1);
		TEST_ASSERT(!dec_verify(decproof[0][0], pp, bread[0], bct, d.data(), n,
				eid, 0, 0), end);
		/* and cannot be proven */
		TEST_ASSERT(!dec_prove(pf, pp, sh[0], bct, d.data(), flood[0], n, eid, 0, 0), end);
	} TEST_END;

	TEST_ONCE("flooding noise over B_E cannot be proven") {
		static int64_t E[DEC_BATCH][N];
		int n = std::min(DEC_BATCH, MSGS);
		std::vector < poly > d(dpart[0], dpart[0] + n);
		std::vector < uint8_t > pf;
		std::array < ntt_pre, K > sp;
		poly e;

		/* raise E'_0[0] until ||E'_0||_2^2 = B_E^2 + 1 or more, with d_0
		 * recomputed so that the equation holds and only the norm fails */
		memcpy(E, flood[0], (size_t) n * sizeof(E[0]));
		E[0][0] = 0;
		i128 rest = l2sq128(E[0], N), room = FLOOD_L2SQ - rest;
		int64_t x = (int64_t) sqrtl((long double) room);
		while ((i128) x * x > room) {
			x--;
		}
		while ((i128) (x + 1) * (x + 1) <= room) {
			x++;
		}
		share_pre(sp, sh[0]);
		E[0][0] = x + 1;
		inner_pre(d[0], bct[0].u, sp);
		rq_from_i64(e, E[0]);
		rq_add(d[0], d[0], e);
		TEST_ASSERT(l2sq128(E[0], N) > FLOOD_L2SQ, end);
		TEST_ASSERT(!dec_prove(pf, pp, sh[0], bct, d.data(), E, n, eid, 0, 0), end);
		/* and one just at the bound is proven and accepted */
		E[0][0] = x;
		inner_pre(d[0], bct[0].u, sp);
		rq_from_i64(e, E[0]);
		rq_add(d[0], d[0], e);
		TEST_ASSERT(l2sq128(E[0], N) <= FLOOD_L2SQ, end);
		TEST_ASSERT(dec_prove(pf, pp, sh[0], bct, d.data(), E, n, eid, 0, 0), end);
		TEST_ASSERT(dec_verify(pf, pp, bread[0], bct, d.data(), n, eid, 0, 0), end);
	} TEST_END;

	TEST_ONCE("a decryption proof does not verify for another trustee") {
		int n = std::min(DEC_BATCH, MSGS);
		/* its own b_j and d's under another trustee's index */
		TEST_ASSERT(!dec_verify(decproof[0][0], pp, bread[0], bct, dread[0], n,
				eid, 1, 0), end);
		/* trustee 1's b_j and d's under trustee 1's index */
		TEST_ASSERT(!dec_verify(decproof[0][0], pp, bread[1], bct, dread[1], n,
				eid, 1, 0), end);
	} TEST_END;

	TEST_ONCE("a decryption proof does not verify for another batch") {
		int n = std::min(DEC_BATCH, MSGS);
		/* the same entries under another batch index */
		TEST_ASSERT(!dec_verify(decproof[0][0], pp, bread[0], bct, dread[0], n,
				eid, 0, 1), end);
		/* nor for the next batch's entries (if any) under its own index */
		TEST_ASSERT(NB < 2 || !dec_verify(decproof[0][0], pp, bread[0],
				&bct[DEC_BATCH], &dread[0][DEC_BATCH],
				std::min(DEC_BATCH, MSGS - DEC_BATCH), eid, 0, 1), end);
		/* nor for fewer entries of the same batch */
		TEST_ASSERT(n < 2 || !dec_verify(decproof[0][0], pp, bread[0], bct,
				dread[0], n - 1, eid, 0, 0), end);
		/* nor in another election */
		uint8_t eid2[16];
		memcpy(eid2, eid, 16);
		eid2[9] ^= 2;
		TEST_ASSERT(!dec_verify(decproof[0][0], pp, bread[0], bct, dread[0], n,
				eid2, 0, 0), end);
	} TEST_END;

	TEST_ONCE("a decryption proof does not verify for another ciphertext") {
		int n = std::min(DEC_BATCH, MSGS);
		std::vector < ct_t > c(bct, bct + n);
		std::vector < poly > d(dread[0], dread[0] + n);
		std::array < ntt_pre, K > sp;
		int64_t E[N];
		uint8_t m[N];
		rand_t r;

		/* a fresh ciphertext in place of the first, its partial decryption
		 * honestly computed: a true statement, but not the one proven */
		make_vote(m, 0);
		sample_rand(r);
		encrypt(c[0], pp, pk, r, m);
		share_pre(sp, sh[0]);
		partial_decrypt(d[0], E, sh[0], sp, eid, c[0]);
		TEST_ASSERT(!dec_verify(decproof[0][0], pp, bread[0], c.data(), d.data(),
				n, eid, 0, 0), end);
		/* the first ciphertext with another v (not in the relation, only
		 * in the context) */
		c[0] = bct[0];
		d[0] = dread[0][0];
		c[0].v.c[0] = rq_addc(c[0].v.c[0], DELTA);
		TEST_ASSERT(!dec_verify(decproof[0][0], pp, bread[0], c.data(), d.data(),
				n, eid, 0, 0), end);
		/* two entries swapped */
		if (n >= 2) {
			c[0] = bct[1];
			c[1] = bct[0];
			d[0] = dread[0][1];
			d[1] = dread[0][0];
			TEST_ASSERT(!dec_verify(decproof[0][0], pp, bread[0], c.data(),
					d.data(), n, eid, 0, 0), end);
		}
	} TEST_END;

	TEST_ONCE("a decryption entry with a byte appended is refused") {
		int n = std::min(DEC_BATCH, MSGS);
		std::vector < uint8_t > in = decentry[0][0], pf;
		std::vector < poly > d(n);

		in.push_back(0);
		TEST_ASSERT(!get_dec(d.data(), n, pf, in) || !dec_verify(pf, pp, bread[0],
				bct, d.data(), n, eid, 0, 0), end);
		/* and one with a byte cut off */
		in.resize(decentry[0][0].size() - 1);
		TEST_ASSERT(!get_dec(d.data(), n, pf, in) || !dec_verify(pf, pp, bread[0],
				bct, d.data(), n, eid, 0, 0), end);
		/* and the entry as published still is accepted */
		TEST_ASSERT(get_dec(d.data(), n, pf, decentry[0][0]) && dec_verify(pf, pp,
				bread[0], bct, d.data(), n, eid, 0, 0), end);
	} TEST_END;

	printf("\n    %d voters, %d trustees, %d candidates; tally:", MSGS, PARTIES,
			NCAND);
	for (int j = 0; j < NCAND; j++) {
		printf(" %d", count[j]);
	}
	printf(" (blank %d)\n", count[NCAND]);
	printf("    restarts: key shares %d (of %d), ballot randomness %d (of %d)\n",
			key_restarts, PARTIES, rand_restarts, MSGS);
	printf("    timing, per trustee: key share and H(b_j) %.2f ms; key proof "
			"%.2f ms; check one trustee's entry %.2f ms\n",
			1e3 * t_keygen / PARTIES, 1e3 * t_keyproof / PARTIES,
			1e3 * t_keycheck / PARTIES);
	printf("    timing, per ballot: cast (sample, encrypt, prove) %.2f ms; "
			"board check (read, verify) %.2f ms; read and decrypt %.3f ms\n",
			1e3 * t_cast / MSGS, 1e3 * t_board / MSGS, 1e3 * t_dec / MSGS);
	printf("    sizes: ciphertext (u, v) %zu B; ballot proof %.1f B on average, "
			"%zu B at most (bound %zu B); ballot %.1f B = %.2f KB\n",
			ct_bytes / MSGS, (double) proof_bytes / MSGS, proof_max,
			imp_proof_len(IMP_BALLOT), (double) (ct_bytes + proof_bytes) / MSGS,
			(ct_bytes + proof_bytes) / 1000.0 / MSGS);
	printf("    sizes, per trustee: H(b_j) %zu B; b_j %zu B; key proof %.1f B "
			"(bound %zu B)\n", HASH_BYTES, key_bytes / PARTIES,
			(double) keyproof_bytes / PARTIES, imp_proof_len(IMP_KEY));
	printf("    threshold decryption, %d batch(es) of up to %d per trustee "
			"(the last padded); flooding restarts %d (of %d); empirical width "
			"of E' %.5g = %.4f sigma_f\n", NB, DEC_BATCH, flood_restarts,
			PARTIES * MSGS, flood_sd, flood_sd / SIGMA_F);
	for (int j = 0; j < PARTIES; j++) {
		printf("    timing, trustee %d: partial decryptions %.3f ms per ballot; "
				"prove %.2f s per batch, %.2f ms per ballot; verify %.2f s per "
				"batch, %.2f ms per ballot\n", j, 1e3 * t_pdec[j] / MSGS,
				t_dprove[j] / NB, 1e3 * t_dprove[j] / MSGS, t_dverify[j] / NB,
				1e3 * t_dverify[j] / MSGS);
	}
	printf("    timing: combine and decode %.3f ms per ballot; whole-key "
			"decryption (oracle) %.3f ms per ballot\n", 1e3 * t_combine / MSGS,
			1e3 * t_dec / MSGS);
	printf("    sizes, per trustee: partial decryption %zu B per ballot; proof "
			"%.1f B per batch on average, %zu B at most (bound %zu B); per ballot "
			"%.1f B + %.1f B = %.2f KB\n", POLY_BYTES,
			(double) dec_proof_bytes / (PARTIES * NB), dec_proof_max,
			imp_proof_len(IMP_DEC), (double) POLY_BYTES,
			(double) dec_proof_bytes / (PARTIES * MSGS),
			(POLY_BYTES + (double) dec_proof_bytes / (PARTIES * MSGS)) / 1000.0);
	printf("    mixing: %d mixers, batches of %d (%d per mixer, the last %s); "
			"randomness restarts %d (of %d)\n", MIXERS, MIX_BATCH,
			mix_batches(MSGS), MSGS % MIX_BATCH ? "padded" : "full",
			mix_restarts, MIXERS * MSGS);
	for (int t = 0; t < MIXERS; t++) {
		const int nb = mix_batches(MSGS);
		printf("    timing, mixer %d: re-encrypt and permute %.2f ms per ballot; "
				"prove %.2f s per batch, %.1f ms per ballot (tA1 %.2f s, "
				"challenges and products %.2f s, LNP %.2f s in all); verify %.2f s "
				"per batch, %.1f ms per ballot\n", t + 1,
				1e3 * t_reenc[t] / MSGS, t_mprove[t] / nb, 1e3 * t_mprove[t] / MSGS,
				mtm[t].commit, mtm[t].chal, mtm[t].prove, t_mverify[t] / nb,
				1e3 * t_mverify[t] / MSGS);
	}
	{
		const int nb = mix_batches(MSGS);
		size_t all = 0, cb = (size_t) (nb - 1) * POLY_BYTES;
		for (int t = 0; t < MIXERS; t++) {
			all += mixproof[t].size();
		}
		double per = (double) all / MIXERS;
		double lnp = (per - cb - 4.0 * nb) / nb;
		printf("    sizes, per mixer: list %zu B (%zu B per ciphertext); proof "
				"%.0f B: %.0f B per batch proof (LaZer's estimate %zu B) and %zu B "
				"of boundary commitments; per ballot %.1f B = %.2f KB (proof) + "
				"%.2f KB (ciphertext)\n", Lbytes[1].size(), Lbytes[1].size() / MSGS,
				per, lnp, imp_mix_proof_estimate(), cb, per / MSGS, per / MSGS / 1000.0,
				Lbytes[1].size() / 1000.0 / MSGS);
		printf("    the note's estimate: 11.11 KB per ballot per mixer for the "
				"re-encryption proof alone (lin-codegen at DELTA 1.0044, without "
				"the grand product); here %.2f KB at DELTA 1.0036 with the note's "
				"argument over Z_p (%d repetitions; branch improved, one repetition "
				"over F_{p^64}: 14.85 KB)\n", per / MSGS / 1000.0, MIX_T);
	}
	{
		struct rusage ru;
		getrusage(RUSAGE_SELF, &ru);
		printf("    peak memory %.2f GB\n", ru.ru_maxrss / 1048576.0);
	}
	printf("    correctness: max ||eps||_inf = %lld = 2^%.2f; q/4 = %.0f = 2^%.2f "
			"(%.4f%% of it); proven bound 2KR + R + 4 B_E = %.6g (R = 5 R1)\n",
			(long long) eps_max, log2((double) eps_max), Q / 4.0, log2(Q / 4.0),
			100.0 * eps_max / (Q / 4.0), 2 * KEY_K * MIX_R + MIX_R + 4.0 * FLOOD_BE);
  end:
	return;
}

int main(void) {
	setvbuf(stdout, NULL, _IONBF, 0);
	/* LaZer's large temporaries were mmapped and unmapped on every proof
	 * (13 million page faults, 21 s of system time at 64 votes): keep them
	 * on the heap and do not give the heap back between proofs. */
	mallopt(M_MMAP_THRESHOLD, 32 << 20);
	mallopt(M_TRIM_THRESHOLD, INT_MAX);	/* mallopt takes an int */
	mallopt(M_TOP_PAD, 256 << 20);
	rq_init();
	imp_lnp_setup();
	imp_mix_setup();

	printf("\n** Tests of the improved scheme, stages 1-3 (keys, ballots, "
			"mixing, threshold decryption):\n\n");
	test_arith();
	test();
	return test_failures() != 0;
}
