/**
 * @file
 *
 * The improved [ABGS23] scheme end to end, stages 1 and 2 (PLAN-IMPROVED.md),
 * with MSGS voters, PARTIES = 4 trustees and NCAND candidates:
 *
 *   1. Arithmetic: products in R_q through the CRT-NTT against the schoolbook
 *      reference and GMP.
 *   2. Key generation without a dealer: each trustee samples (s_j, e_j), posts
 *      H(b_j), then b_j and its LNP key proof; everybody reads them from
 *      bytes, checks the hashes and the proofs, and adds b = sum_j b_j.
 *   3. Casting: each voter encrypts a one-hot vote under b and proves the
 *      ballot with LNP, bound to the election and to the voter; the board
 *      reads every ballot from bytes and checks its proof.
 *   4. Threshold decryption: each trustee reads the ballots from the board,
 *      posts d_j = <u, s_j> + E'_j for each, with E'_j from its PRF, and an
 *      LNP proof per batch of DEC_BATCH; everybody reads the entries from
 *      bytes, verifies every proof, combines w = v - sum_j d_j, decodes and
 *      counts. Decryption with the whole key s = sum_j s_j is the test oracle.
 *
 * Then the key proofs, the ballots and the decryption proofs are attacked.
 */

#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <vector>
#include <gmp.h>
#include <sys/random.h>

#include "test.h"
#include "improved/scheme.hpp"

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

	/* Threshold decryption. Each trustee reads the ballots from the board,
	 * posts its partial decryptions batch by batch with a proof of each. */
	for (int i = 0; i < MSGS; i++) {
		std::vector < uint8_t > pf;
		get_ballot(bct[i], pf, board[i]);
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
		ok = true;
		t0 = now();
		for (int i = 0; i < MSGS; i++) {
			poly d[PARTIES];
			for (int j = 0; j < PARTIES; j++) {
				d[j] = dread[j][i];
			}
			eps_max = std::max(eps_max, combine(plain, bct[i], d, PARTIES));
			ok &= memcmp(plain, vote_m[i], N) == 0;
			int v = vote_of(plain, NCAND);
			ok &= v >= -1;
			count[v < 0 ? NCAND : v]++;
		}
		t_combine = now() - t0;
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
	printf("    correctness: max ||eps||_inf = %lld = 2^%.2f; q/4 = %.0f = 2^%.2f "
			"(%.4f%% of it); proven bound 2KR + R + 4 B_E = %.6g (R = 5 R1)\n",
			(long long) eps_max, log2((double) eps_max), Q / 4.0, log2(Q / 4.0),
			100.0 * eps_max / (Q / 4.0), 2 * KEY_K * MIX_R + MIX_R + 4.0 * FLOOD_BE);
  end:
	return;
}

int main(void) {
	setvbuf(stdout, NULL, _IONBF, 0);
	rq_init();
	imp_lnp_setup();

	printf("\n** Tests of the improved scheme, stages 1-2 (keys, ballots, "
			"threshold decryption):\n\n");
	test_arith();
	test();
	return test_failures() != 0;
}
