/**
 * @file
 *
 * The improved scheme (include/improved/scheme.hpp): keys, ballots, partial
 * decryptions, their LNP statements, combining, decryption with the whole key
 * (a test oracle), and bytes. The flooding noise is src/improved/flood.cpp.
 */

#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <gmp.h>
#include <sys/random.h>

#include "improved/scheme.hpp"

/* The discrete Gaussian sampler of src/sample_z_small.c (COSAC), compiled as
 * C++; its randomness is the AES stream of src/fastrandombytes.cpp, keyed
 * from the operating system. */
int64_t sample_z(const double center, const double sigma);

namespace imp {

void setup(params_t & pp, const uint8_t rho[32]) {
	ntt t;

	rq_init();
	memcpy(pp.rho, rho, 32);
	for (int i = 0; i < K; i++) {
		for (int j = 0; j < K; j++) {
			imp_xof_poly(pp.a[i][j].c, rho, (uint8_t) i, (uint8_t) j);
			rq_ntt(t, pp.a[i][j]);
			rq_pre(pp.A.a[i][j], t);
		}
	}
}

/* ---------------------------------------------------------------------- */
/* Keys                                                                   */
/* ---------------------------------------------------------------------- */

static void vec_from_i64(vec & r, const int64_t x[K][N]) {
	for (int i = 0; i < K; i++) {
		rq_from_i64(r[i], x[i]);
	}
}

static int64_t l2sq(const int64_t *x, size_t n) {
	int64_t s = 0;
	for (size_t i = 0; i < n; i++) {
		s += x[i] * x[i];
	}
	return s;
}

/* b = A s + e. */
static void key_compute(vec & b, const params_t & pp, const int64_t s[K][N],
		const int64_t e[K][N]) {
	vec sv, ev;

	vec_from_i64(sv, s);
	vec_from_i64(ev, e);
	mat_mul(b, pp.A, sv);
	for (int i = 0; i < K; i++) {
		rq_add(b[i], b[i], ev[i]);
	}
}

int keygen_share(share_t & sh, const params_t & pp) {
	int restarts = 0;

	for (;;) {
		for (int i = 0; i < K; i++) {
			for (int c = 0; c < N; c++) {
				sh.s[i][c] = sample_z(0.0, SIGMA_SHARE);
				sh.e[i][c] = sample_z(0.0, SIGMA_SHARE);
			}
		}
		if (l2sq(&sh.s[0][0], K * N) + l2sq(&sh.e[0][0], K * N) <= KEY_L2SQ) {
			break;
		}
		restarts++;
	}
	key_compute(sh.b, pp, sh.s, sh.e);
	if (getrandom(sh.kappa, sizeof(sh.kappa), 0) != (ssize_t) sizeof(sh.kappa)) {
		fprintf(stderr, "ERROR: could not read entropy\n");
		abort();
	}
	return restarts;
}

void key_commit(uint8_t h[HASH_BYTES], const vec & b, const uint8_t eid[16],
		int j) {
	static const uint8_t label[] = "improved/keycommit";
	std::vector < uint8_t > bytes;
	uint8_t jb[4];

	for (int i = 0; i < 4; i++) {
		jb[i] = (uint8_t) ((uint32_t) j >> (8 * i));
	}
	put_vec(bytes, b);
	const uint8_t *in[] = { label, eid, jb, bytes.data() };
	const size_t len[] = { sizeof(label) - 1, 16, 4, bytes.size() };
	imp_shake128(h, HASH_BYTES, 4, in, len);
}

/* The key statement [A | I] (s, e) - b = 0: A at (row, col) is entry (row,
 * col) of the coefficient array, rows * cols elements of N. */
static void key_statement(std::vector < int64_t > &A, std::vector < int64_t > &t,
		const params_t & pp, const vec & b) {
	const int cols = IMP_KEY_COLS;

	A.assign((size_t) IMP_KEY_ROWS * cols * N, 0);
	t.assign((size_t) IMP_KEY_ROWS * N, 0);
	for (int i = 0; i < K; i++) {
		for (int j = 0; j < K; j++) {
			rq_to_i64(&A[((size_t) i * cols + j) * N], pp.a[i][j]);
		}
		A[((size_t) i * cols + K + i) * N] = 1;
		for (int c = 0; c < N; c++) {
			t[(size_t) i * N + c] = rq_centre(rq_subc(0, b[i].c[c]));
		}
	}
}

bool key_prove(std::vector < uint8_t > &proof, const params_t & pp,
		const share_t & sh, const uint8_t *ctx, size_t ctxlen) {
	std::vector < int64_t > A, t, w((size_t) IMP_KEY_COLS * N);
	vec b;
	size_t len;

	/* LaZer's prover does not check the statement: refuse a false one. */
	if (l2sq(&sh.s[0][0], K * N) + l2sq(&sh.e[0][0], K * N) > KEY_L2SQ) {
		return false;
	}
	key_compute(b, pp, sh.s, sh.e);
	for (int i = 0; i < K; i++) {
		if (!rq_equal(b[i], sh.b[i])) {
			return false;
		}
	}
	key_statement(A, t, pp, sh.b);
	memcpy(&w[0], &sh.s[0][0], sizeof(sh.s));
	memcpy(&w[(size_t) K * N], &sh.e[0][0], sizeof(sh.e));
	proof.resize(imp_proof_len(IMP_KEY));
	int ok = imp_prove(IMP_KEY, proof.data(), &len, A.data(), t.data(), w.data(), ctx,
			ctxlen);
	proof.resize(ok ? len : 0);
	return ok == 1;
}

bool key_verify(const std::vector < uint8_t > &proof, const params_t & pp,
		const vec & b, const uint8_t *ctx, size_t ctxlen) {
	std::vector < int64_t > A, t;

	key_statement(A, t, pp, b);
	return imp_verify(IMP_KEY, proof.data(), proof.size(), A.data(), t.data(),
			ctx, ctxlen) == 1;
}

void pubkey_from(pubkey_t & pk, const vec & b) {
	pk.b = b;
	vec_pre(pk.bh, b);
}

/* ---------------------------------------------------------------------- */
/* Ballots                                                                */
/* ---------------------------------------------------------------------- */

int sample_rand(rand_t & r) {
	int restarts = 0;

	for (;;) {
		for (int i = 0; i < NR; i++) {
			for (int c = 0; c < N; c++) {
				r.r[i][c] = sample_z(0.0, SIGMA_R);
			}
		}
		if (l2sq(&r.r[0][0], (size_t) NR * N) <= RAND_L2SQ) {
			break;
		}
		restarts++;
	}
	return restarts;
}

void make_vote(uint8_t m[N], int j) {
	memset(m, 0, N);
	if (j >= 0) {
		m[j] = 1;
	}
}

void encrypt(ct_t & c, const params_t & pp, const pubkey_t & pk,
		const rand_t & r, const uint8_t m[N]) {
	vec r2;
	poly t;

	for (int i = 0; i < K; i++) {
		rq_from_i64(r2[i], r.r[i]);
	}
	mat_mul_t(c.u, pp.A, r2);
	for (int i = 0; i < K; i++) {
		rq_from_i64(t, r.r[K + i]);
		rq_add(c.u[i], c.u[i], t);
	}
	inner_pre(c.v, r2, pk.bh);
	rq_from_i64(t, r.r[2 * K]);
	rq_add(c.v, c.v, t);
	for (int i = 0; i < N; i++) {
		if (m[i]) {
			c.v.c[i] = rq_addc(c.v.c[i], DELTA);
		}
	}
}

/* Columns of the ballot statement: r2, r1, r0, m, m', u'. */
#define COL_R0 	(2 * K)
#define COL_M 	(2 * K + 1)
#define COL_M2 	(2 * K + 2)
#define COL_U2 	(2 * K + 3)

static void ballot_statement(std::vector < int64_t > &A,
		std::vector < int64_t > &t, const params_t & pp, const pubkey_t & pk,
		const ct_t & c, int ncand) {
	const int cols = IMP_BALLOT_COLS;
	auto at = [&](int row, int col) { return &A[((size_t) row * cols + col) * N]; };

	A.assign((size_t) IMP_BALLOT_ROWS * cols * N, 0);
	t.assign((size_t) IMP_BALLOT_ROWS * N, 0);
	/* A^T r2 + r1 - u = 0 */
	for (int i = 0; i < K; i++) {
		for (int j = 0; j < K; j++) {
			rq_to_i64(at(i, j), pp.a[j][i]);
		}
		at(i, K + i)[0] = 1;
		for (int x = 0; x < N; x++) {
			t[(size_t) i * N + x] = rq_centre(rq_subc(0, c.u[i].c[x]));
		}
	}
	/* <b, r2> + r0 + Delta m - v = 0 */
	for (int j = 0; j < K; j++) {
		rq_to_i64(at(K, j), pk.b[j]);
	}
	at(K, COL_R0)[0] = 1;
	at(K, COL_M)[0] = rq_centre(DELTA);
	for (int x = 0; x < N; x++) {
		t[(size_t) K * N + x] = rq_centre(rq_subc(0, c.v.c[x]));
	}
	/* m - u' = 0 */
	at(K + 1, COL_M)[0] = 1;
	at(K + 1, COL_U2)[0] = -1;
	/* X^(N - ncand) m - m' = 0; for ncand = N, X^0 */
	at(K + 2, COL_M)[(N - ncand) % N] = 1;
	at(K + 2, COL_M2)[0] = -1;
}

int vote_of(const uint8_t m[N], int ncand) {
	int j = -1;

	for (int i = 0; i < N; i++) {
		if (m[i] > 1) {
			return -2;
		}
		if (m[i] == 1) {
			if (j >= 0 || i >= ncand) {
				return -2;
			}
			j = i;
		}
	}
	return j;
}

bool ballot_prove(std::vector < uint8_t > &proof, const params_t & pp,
		const pubkey_t & pk, const ct_t & c, const rand_t & r,
		const uint8_t m[N], int ncand, const uint8_t *ctx, size_t ctxlen) {
	std::vector < int64_t > A, t, w((size_t) IMP_BALLOT_COLS * N, 0);
	ct_t c2;
	size_t len;
	int j;

	/* LaZer's prover does not check the statement: refuse a witness that is
	 * not of the form proven, or that does not give c. */
	if (ncand < 1 || ncand > N) {
		return false;
	}
	if (l2sq(&r.r[0][0], (size_t) NR * N) > RAND_L2SQ) {
		return false;
	}
	j = vote_of(m, ncand);
	if (j == -2) {
		return false;
	}
	encrypt(c2, pp, pk, r, m);
	for (int i = 0; i < K; i++) {
		if (!rq_equal(c2.u[i], c.u[i])) {
			return false;
		}
	}
	if (!rq_equal(c2.v, c.v)) {
		return false;
	}
	ballot_statement(A, t, pp, pk, c, ncand);
	memcpy(&w[0], &r.r[0][0], sizeof(r.r));
	if (j >= 0) {
		w[(size_t) COL_M * N + j] = 1;
		w[(size_t) COL_U2 * N + j] = 1;
		/* m' = X^(N - ncand) X^j = X^(N - ncand + j), j < ncand */
		w[(size_t) COL_M2 * N + (N - ncand + j) % N] = 1;
	}
	proof.resize(imp_proof_len(IMP_BALLOT));
	int ok = imp_prove(IMP_BALLOT, proof.data(), &len, A.data(), t.data(), w.data(),
			ctx, ctxlen);
	proof.resize(ok ? len : 0);
	return ok == 1;
}

bool ballot_verify(const std::vector < uint8_t > &proof, const params_t & pp,
		const pubkey_t & pk, const ct_t & c, int ncand, const uint8_t *ctx,
		size_t ctxlen) {
	std::vector < int64_t > A, t;

	if (ncand < 1 || ncand > N) {
		return false;
	}
	ballot_statement(A, t, pp, pk, c, ncand);
	return imp_verify(IMP_BALLOT, proof.data(), proof.size(), A.data(),
			t.data(), ctx, ctxlen) == 1;
}

/* ---------------------------------------------------------------------- */
/* Threshold decryption                                                   */
/* ---------------------------------------------------------------------- */

void share_pre(std::array < ntt_pre, K > &r, const share_t & sh) {
	vec s;
	vec_from_i64(s, sh.s);
	vec_pre(r, s);
}

int partial_decrypt(poly & d, int64_t E[N], const share_t & sh,
		const std::array < ntt_pre, K > &sh_pre, const uint8_t eid[16],
		const ct_t & c) {
	poly e;
	int restarts = flood_noise(E, sh.kappa, eid, c);

	inner_pre(d, c.u, sh_pre);
	rq_from_i64(e, E);
	rq_add(d, d, e);
	return restarts;
}

/* The decryption statement over R_q, witness (s_j, e_j, E'_0, ..., E'_{B-1}):
 *
 *   rows 0..6       A s_j + e_j - b_j = 0
 *   row 7 + i       <u_i, s_j> + E'_i - d_i = 0, i < B
 *
 * entries i >= n padded with u_i = 0, d_i = 0. */
static void dec_statement(std::vector < int64_t > &A, std::vector < int64_t > &t,
		const params_t & pp, const vec & bj, const ct_t * c, const poly * d,
		int n) {
	const int cols = IMP_DEC_COLS;
	auto at = [&](int row, int col) { return &A[((size_t) row * cols + col) * N]; };

	A.assign((size_t) IMP_DEC_ROWS * cols * N, 0);
	t.assign((size_t) IMP_DEC_ROWS * N, 0);
	for (int i = 0; i < K; i++) {
		for (int j = 0; j < K; j++) {
			rq_to_i64(at(i, j), pp.a[i][j]);
		}
		at(i, K + i)[0] = 1;
		for (int x = 0; x < N; x++) {
			t[(size_t) i * N + x] = rq_centre(rq_subc(0, bj[i].c[x]));
		}
	}
	for (int i = 0; i < DEC_BATCH; i++) {
		at(K + i, 2 * K + i)[0] = 1;
		if (i >= n) {
			continue;
		}
		for (int j = 0; j < K; j++) {
			rq_to_i64(at(K + i, j), c[i].u[j]);
		}
		for (int x = 0; x < N; x++) {
			t[(size_t) (K + i) * N + x] = rq_centre(rq_subc(0, d[i].c[x]));
		}
	}
}

/* The context of a decryption proof: the election, the trustee, the batch,
 * the number of entries and a hash of the batch's ciphertexts (u, v) and
 * partial decryptions, in their canonical bytes. */
#define DEC_CTX_BYTES 	(16 + 16 + 4 + 4 + 4 + HASH_BYTES)
static void dec_ctx(uint8_t ctx[DEC_CTX_BYTES], const ct_t * c,
		const poly * d, int n, const uint8_t eid[16], int j, int batch) {
	static const uint8_t label[] = "improved/dec/batch";
	std::vector < uint8_t > bytes;
	uint32_t w[3] = { (uint32_t) j, (uint32_t) batch, (uint32_t) n };

	memcpy(ctx, "improved/dec/---", 16);
	memcpy(ctx + 16, eid, 16);
	for (int k = 0; k < 3; k++) {
		for (int b = 0; b < 4; b++) {
			ctx[32 + 4 * k + b] = (uint8_t) (w[k] >> (8 * b));
		}
	}
	for (int i = 0; i < n; i++) {
		put_vec(bytes, c[i].u);
		put_poly(bytes, c[i].v);
		put_poly(bytes, d[i]);
	}
	const uint8_t *in[] = { label, bytes.data() };
	const size_t len[] = { sizeof(label) - 1, bytes.size() };
	imp_shake128(ctx + 44, HASH_BYTES, 2, in, len);
}

bool dec_prove(std::vector < uint8_t > &proof, const params_t & pp,
		const share_t & sh, const ct_t * c, const poly * d,
		const int64_t (*E)[N], int n, const uint8_t eid[16], int j, int batch) {
	std::vector < int64_t > A, t, w((size_t) IMP_DEC_COLS * N, 0);
	std::array < ntt_pre, K > sh_pre;
	uint8_t ctx[DEC_CTX_BYTES];
	vec b;
	size_t len;

	/* LaZer's prover does not check the statement: refuse a false one. */
	if (n < 1 || n > DEC_BATCH) {
		return false;
	}
	if (l2sq(&sh.s[0][0], K * N) + l2sq(&sh.e[0][0], K * N) > KEY_L2SQ) {
		return false;
	}
	key_compute(b, pp, sh.s, sh.e);
	for (int i = 0; i < K; i++) {
		if (!rq_equal(b[i], sh.b[i])) {
			return false;
		}
	}
	share_pre(sh_pre, sh);
	for (int i = 0; i < n; i++) {
		poly di, e;

		if (l2sq128(E[i], N) > FLOOD_L2SQ) {
			return false;
		}
		inner_pre(di, c[i].u, sh_pre);
		rq_from_i64(e, E[i]);
		rq_add(di, di, e);
		if (!rq_equal(di, d[i])) {
			return false;
		}
	}
	dec_statement(A, t, pp, sh.b, c, d, n);
	dec_ctx(ctx, c, d, n, eid, j, batch);
	memcpy(&w[0], &sh.s[0][0], sizeof(sh.s));
	memcpy(&w[(size_t) K * N], &sh.e[0][0], sizeof(sh.e));
	for (int i = 0; i < n; i++) {
		memcpy(&w[(size_t) (2 * K + i) * N], E[i], N * sizeof(int64_t));
	}
	proof.resize(imp_proof_len(IMP_DEC));
	int ok = imp_prove(IMP_DEC, proof.data(), &len, A.data(), t.data(), w.data(), ctx,
			sizeof(ctx));
	proof.resize(ok ? len : 0);
	return ok == 1;
}

bool dec_verify(const std::vector < uint8_t > &proof, const params_t & pp,
		const vec & bj, const ct_t * c, const poly * d, int n,
		const uint8_t eid[16], int j, int batch) {
	std::vector < int64_t > A, t;
	uint8_t ctx[DEC_CTX_BYTES];

	if (n < 1 || n > DEC_BATCH) {
		return false;
	}
	dec_statement(A, t, pp, bj, c, d, n);
	dec_ctx(ctx, c, d, n, eid, j, batch);
	return imp_verify(IMP_DEC, proof.data(), proof.size(), A.data(), t.data(),
			ctx, sizeof(ctx)) == 1;
}

/* 1 if the centred coefficient x lies outside (-q/4, q/4). */
static inline uint8_t decode(uint64_t x) {
	int64_t y = rq_centre(x);
	uint64_t a = (uint64_t) (y < 0 ? -y : y);
	return 4 * a < Q ? 0 : 1;
}

int64_t combine(uint8_t m[N], const ct_t & c, const poly * d, int parties) {
	poly w = c.v;
	int64_t eps = 0;

	for (int j = 0; j < parties; j++) {
		rq_sub(w, w, d[j]);
	}
	for (int i = 0; i < N; i++) {
		m[i] = decode(w.c[i]);
		int64_t e = rq_centre(m[i] ? rq_subc(w.c[i], DELTA) : w.c[i]);
		eps = std::max(eps, e < 0 ? -e : e);
	}
	return eps;
}

/* ---------------------------------------------------------------------- */
/* Decryption with the whole key                                          */
/* ---------------------------------------------------------------------- */

void decrypt(uint8_t m[N], const ct_t & c, const std::array < ntt_pre, K > &sh) {
	poly w;

	inner_pre(w, c.u, sh);
	rq_sub(w, c.v, w);
	for (int i = 0; i < N; i++) {
		m[i] = decode(w.c[i]);
	}
}

/* ---------------------------------------------------------------------- */
/* Bytes                                                                  */
/* ---------------------------------------------------------------------- */

void put_poly(std::vector < uint8_t > &out, const poly & a) {
	mpz_t x;
	size_t n = 0, at = out.size();

	/* x = sum_i a_i q^i, little-endian bytes, zero-padded to POLY_BYTES. */
	mpz_init2(x, 8 * POLY_BYTES + 64);
	for (int i = N - 1; i >= 0; i--) {
		mpz_mul_ui(x, x, Q);
		mpz_add_ui(x, x, a.c[i]);
	}
	out.resize(at + POLY_BYTES, 0);
	mpz_export(&out[at], &n, -1, 1, 0, 0, x);
	mpz_clear(x);
}

bool get_poly(poly & a, const uint8_t *&in, const uint8_t *end) {
	static mpz_t bound;
	static bool init = false;
	mpz_t x;
	bool ok;

	if (!init) {
		mpz_init(bound);
		mpz_ui_pow_ui(bound, Q, N);
		init = true;
	}
	if ((size_t) (end - in) < POLY_BYTES) {
		return false;
	}
	mpz_init(x);
	mpz_import(x, POLY_BYTES, -1, 1, 0, 0, in);
	in += POLY_BYTES;
	ok = mpz_cmp(x, bound) < 0;
	for (int i = 0; i < N; i++) {
		a.c[i] = mpz_fdiv_q_ui(x, x, Q);
	}
	mpz_clear(x);
	return ok;
}

void put_vec(std::vector < uint8_t > &out, const vec & a) {
	for (int i = 0; i < K; i++) {
		put_poly(out, a[i]);
	}
}

bool get_vec(vec & a, const uint8_t *&in, const uint8_t *end) {
	bool ok = true;
	for (int i = 0; i < K && ok; i++) {
		ok = get_poly(a[i], in, end);
	}
	return ok;
}

void put_ballot(std::vector < uint8_t > &out, const ct_t & c,
		const std::vector < uint8_t > &proof) {
	put_vec(out, c.u);
	put_poly(out, c.v);
	out.insert(out.end(), proof.begin(), proof.end());
}

bool get_ballot(ct_t & c, std::vector < uint8_t > &proof,
		const std::vector < uint8_t > &in) {
	const uint8_t *p = in.data(), *end = in.data() + in.size();

	if (!get_vec(c.u, p, end) || !get_poly(c.v, p, end)) {
		return false;
	}
	proof.assign(p, end);
	return true;
}

void put_key(std::vector < uint8_t > &out, const vec & b,
		const std::vector < uint8_t > &proof) {
	put_vec(out, b);
	out.insert(out.end(), proof.begin(), proof.end());
}

bool get_key(vec & b, std::vector < uint8_t > &proof,
		const std::vector < uint8_t > &in) {
	const uint8_t *p = in.data(), *end = in.data() + in.size();

	if (!get_vec(b, p, end)) {
		return false;
	}
	proof.assign(p, end);
	return true;
}

void put_dec(std::vector < uint8_t > &out, const poly * d, int n,
		const std::vector < uint8_t > &proof) {
	for (int i = 0; i < n; i++) {
		put_poly(out, d[i]);
	}
	out.insert(out.end(), proof.begin(), proof.end());
}

bool get_dec(poly * d, int n, std::vector < uint8_t > &proof,
		const std::vector < uint8_t > &in) {
	const uint8_t *p = in.data(), *end = in.data() + in.size();

	for (int i = 0; i < n; i++) {
		if (!get_poly(d[i], p, end)) {
			return false;
		}
	}
	proof.assign(p, end);
	return true;
}

}                               /* namespace imp */
