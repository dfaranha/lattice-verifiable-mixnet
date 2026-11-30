/**
 * @file
 *
 * Mixing (include/improved/scheme.hpp, PLAN-IMPROVED.md "Stage 3: design"
 * and "improved-zq: the note's shuffle argument"): re-encryption and one
 * permutation of the whole list, and the proof that the output is a
 * re-encryption-permutation of the input: the note's shuffle argument over
 * Z_p, MIX_T = 7 repetitions, each ciphertext compressed to the scalar
 * <gamma^tau, c> on its coefficient vector, scalar running products, in
 * batches of MIX_BATCH outputs linked by commitments to the running products
 * of the 7 repetitions. The LNP proofs are src/improved/mixlnp.c (LaZer's
 * toolbox).
 *
 * R_p^(128) here: an element is 128 coefficients in [0, p). A product is a
 * product in R_q (degree 256) of the elements a(X^2), b(X^2), which is
 * (ab)(X^2) since (X^2)^128 = -1. An element a of R_q is (a_0, a_1) with
 * a = a_0(X^2) + X a_1(X^2), a_t[k] = a[2k + t].
 */

#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <sys/random.h>

#include "improved/scheme.hpp"
#include "improved/mixlnp.h"

namespace imp {

static_assert(MIX_BATCH == IMP_MIX_BATCH && MIX_DEG == IMP_MIX_DEG
		&& MIX_NW == IMP_MIX_NW && MIX_LAMC == IMP_MIX_LAMC, "mixlnp.h");
static_assert(2 * MIX_DEG == N && MIX_NW == 2 * NR, "r' is 30 elements of degree 128");

/* Elements of a ciphertext, of degree 128: u (2K) and v (2). */
static constexpr int NC = 2 * (K + 1);

/* ---------------------------------------------------------------------- */
/* R_p^(128)                                                              */
/* ---------------------------------------------------------------------- */

static void embed(poly & r, const p128 & a) {
	for (int k = 0; k < MIX_DEG; k++) {
		r.c[2 * k] = a.c[k];
		r.c[2 * k + 1] = 0;
	}
}

static void extract(p128 & r, const poly & a) {
	for (int k = 0; k < MIX_DEG; k++) {
		r.c[k] = a.c[2 * k];
	}
}

void p128_zero(p128 & a) {
	memset(a.c, 0, sizeof(a.c));
}

void p128_one(p128 & a) {
	p128_zero(a);
	a.c[0] = 1;
}

void p128_add(p128 & r, const p128 & a, const p128 & b) {
	for (int k = 0; k < MIX_DEG; k++) {
		r.c[k] = rq_addc(a.c[k], b.c[k]);
	}
}

void p128_sub(p128 & r, const p128 & a, const p128 & b) {
	for (int k = 0; k < MIX_DEG; k++) {
		r.c[k] = rq_subc(a.c[k], b.c[k]);
	}
}

void p128_mul(p128 & r, const p128 & a, const p128 & b) {
	poly x, y, z;

	embed(x, a);
	embed(y, b);
	rq_mul(z, x, y);
	extract(r, z);
}

/* sigma: Y -> Y^{-1}, (sigma a)_0 = a_0, (sigma a)_k = -a_{128-k}. */
void p128_sigma(p128 & r, const p128 & a) {
	p128 t;

	t.c[0] = a.c[0];
	for (int k = 1; k < MIX_DEG; k++) {
		t.c[k] = rq_subc(0, a.c[MIX_DEG - k]);
	}
	r = t;
}

bool p128_equal(const p128 & a, const p128 & b) {
	return memcmp(a.c, b.c, sizeof(a.c)) == 0;
}

/* Y a. */
static void mul_y(p128 & r, const p128 & a) {
	p128 t;

	t.c[0] = rq_subc(0, a.c[MIX_DEG - 1]);
	for (int k = 1; k < MIX_DEG; k++) {
		t.c[k] = a.c[k - 1];
	}
	r = t;
}

void split(p128 & a0, p128 & a1, const poly & a) {
	for (int k = 0; k < MIX_DEG; k++) {
		a0.c[k] = a.c[2 * k];
		a1.c[k] = a.c[2 * k + 1];
	}
}

/* The 16 elements of degree 128 of a ciphertext. */
static void ct_pieces(p128 C[NC], const ct_t & c) {
	for (int e = 0; e < K; e++) {
		split(C[2 * e], C[2 * e + 1], c.u[e]);
	}
	split(C[2 * K], C[2 * K + 1], c.v);
}

/* A uniform element from a SHAKE128 stream, by rejection on 37 bits. */
static void p128_from_stream(p128 & a, void *st) {
	const uint64_t mask = (1ULL << 37) - 1;
	uint8_t buf[5 * 32];
	int n = 0;

	while (n < MIX_DEG) {
		imp_shake128_read(st, buf, sizeof(buf));
		for (size_t b = 0; b + 5 <= sizeof(buf) && n < MIX_DEG; b += 5) {
			uint64_t x = (uint64_t) buf[b] | (uint64_t) buf[b + 1] << 8
					| (uint64_t) buf[b + 2] << 16 | (uint64_t) buf[b + 3] << 24
					| (uint64_t) buf[b + 4] << 32;
			x &= mask;
			if (x < Q) {
				a.c[n++] = x;
			}
		}
	}
}

/* ---------------------------------------------------------------------- */
/* Challenges, compression and the statement                              */
/* ---------------------------------------------------------------------- */

/* The commitment key of the boundary commitments, from a fixed seed. */
static void boundary_key(p128 ac[MIX_LAMC], p128 bc[MIX_LAMC]) {
	static const uint8_t seed[32] = "improved/mix/boundary key, v1";
	static p128 a[MIX_LAMC], b[MIX_LAMC];
	static bool done = false;
	poly t;

	if (!done) {
		for (int j = 0; j < MIX_LAMC; j++) {
			/* two uniform elements of degree 128 from one of degree 256 */
			imp_xof_poly(t.c, seed, 0xC0, (uint8_t) j);
			memcpy(a[j].c, t.c, sizeof(a[j].c));
			memcpy(b[j].c, t.c + MIX_DEG, sizeof(b[j].c));
		}
		done = true;
	}
	memcpy(ac, a, sizeof(a));
	memcpy(bc, b, sizeof(b));
}

/* A uniform element of Z_p from a SHAKE128 stream, 37-bit rejection. */
static uint64_t zp_from_stream(void *st) {
	const uint64_t mask = (1ULL << 37) - 1;
	uint8_t b[5];

	for (;;) {
		imp_shake128_read(st, b, sizeof(b));
		uint64_t x = (uint64_t) b[0] | (uint64_t) b[1] << 8 | (uint64_t) b[2] << 16
				| (uint64_t) b[3] << 24 | (uint64_t) b[4] << 32;
		x &= mask;
		if (x < Q) {
			return x;
		}
	}
}

void mix_challenges(mix_chal_t & ch, const uint8_t H0[32]) {
	static const uint8_t label[] = "improved-zq/mix/challenges";
	const uint8_t *in[] = { label, H0 };
	const size_t len[] = { sizeof(label) - 1, 32 };
	void *st = imp_shake128_open(2, in, len);

	for (int tau = 0; tau < MIX_T; tau++) {
		ch.rho[tau] = zp_from_stream(st);
		for (int k = 0; k < NC; k++) {
			p128_from_stream(ch.gamma[tau][k], st);
		}
	}
	imp_shake128_close(st);
}

/* <a, b> on coefficient vectors, mod p. */
static uint64_t dot(const p128 & a, const p128 & b) {
	u128 s = 0;

	for (int k = 0; k < MIX_DEG; k++) {
		s += (u128) a.c[k] * b.c[k];
	}
	return (uint64_t) (s % Q);
}

void mix_compress(uint64_t x[MIX_T], const mix_chal_t & ch, const ct_t & c) {
	p128 C[NC];

	ct_pieces(C, c);
	for (int tau = 0; tau < MIX_T; tau++) {
		u128 s = 0;
		for (int k = 0; k < NC; k++) {
			s += dot(ch.gamma[tau][k], C[k]);
		}
		x[tau] = (uint64_t) (s % Q);
	}
}

/* Entry (t, s) of the 2 x 2 matrix over R^(128) of the product by c in R_q:
 * ((c_0, Y c_1), (c_1, c_0)). */
static void block(p128 & r, const poly & c, int t, int s) {
	p128 c0, c1;

	split(c0, c1, c);
	if (t == s) {
		r = c0;
	} else if (t == 1) {
		r = c1;
	} else {
		mul_y(r, c1);
	}
}

/*
 * G_j = sum_k gs_k M_kj, M the matrix of Enc_0 over R^(128): u = A^T r2 + r1
 * (rows 0..2K-1), v = <b, r2> + r0 (rows 2K, 2K+1); columns r2 (2K), r1
 * (2K), r0 (2).
 */
static void lin_map(p128 G[MIX_NW], const p128 gs[MIX_NC], const params_t & pp,
		const pubkey_t & pk) {
	p128 m, t;

	for (int e = 0; e < K; e++) {
		for (int sc = 0; sc < 2; sc++) {
			int j = 2 * e + sc;
			p128_zero(G[j]);
			/* u_f = sum_e A[e][f] r2_e: rows (f, t) */
			for (int f = 0; f < K; f++) {
				for (int tr = 0; tr < 2; tr++) {
					block(m, pp.a[e][f], tr, sc);
					p128_mul(t, gs[2 * f + tr], m);
					p128_add(G[j], G[j], t);
				}
			}
			/* v = sum_e b_e r2_e: rows (2K + t) */
			for (int tr = 0; tr < 2; tr++) {
				block(m, pk.b[e], tr, sc);
				p128_mul(t, gs[2 * K + tr], m);
				p128_add(G[j], G[j], t);
			}
		}
	}
	/* r1 and r0: identity blocks */
	for (int j = 0; j < 2 * K + 2; j++) {
		G[2 * K + j] = gs[j];
	}
}

/* <gamma, C> = ct(sigma(gamma) C): Gt^tau_j = sum_k sigma(gamma^tau_k) M_kj. */
void mix_gt(p128 Gt[MIX_T][MIX_NW], const mix_chal_t & ch, const params_t & pp,
		const pubkey_t & pk) {
	p128 gs[MIX_NC];

	for (int tau = 0; tau < MIX_T; tau++) {
		for (int k = 0; k < NC; k++) {
			p128_sigma(gs[k], ch.gamma[tau][k]);
		}
		lin_map(Gt[tau], gs, pp, pk);
	}
}

/* The pieces of r' (degree 128), centred int64. */
static void rand_pieces(int64_t *w, const rand_t & r) {
	for (int e = 0; e < NR; e++) {
		for (int k = 0; k < MIX_DEG; k++) {
			w[(size_t) (2 * e) * MIX_DEG + k] = r.r[e][2 * k];
			w[(size_t) (2 * e + 1) * MIX_DEG + k] = r.r[e][2 * k + 1];
		}
	}
}

static void p128_from_i64(p128 & a, const int64_t *x) {
	for (int k = 0; k < MIX_DEG; k++) {
		a.c[k] = rq_reduce(x[k]);
	}
}

/* ct(a b) for b short: a_0 b_0 - sum_{t >= 1} a_t b_{128 - t}. */
static int64_t ct_mul(const p128 & a, const int64_t *b) {
	__int128 s = (__int128) a.c[0] * b[0];

	for (int t = 1; t < MIX_DEG; t++) {
		s -= (__int128) a.c[t] * b[MIX_DEG - t];
	}
	int64_t r = (int64_t) (s % (__int128) Q);
	return r < 0 ? r + (int64_t) Q : r;
}

/* ct(sum_j Gt^tau_j w_j) = <gamma^tau, Enc_0(r')>. */
void mix_lin(uint64_t r[MIX_T], const p128 Gt[MIX_T][MIX_NW], const rand_t & rr) {
	std::vector < int64_t > w((size_t) MIX_NW * MIX_DEG);

	rand_pieces(w.data(), rr);
	for (int tau = 0; tau < MIX_T; tau++) {
		uint64_t s = 0;
		for (int j = 0; j < MIX_NW; j++) {
			s = rq_addc(s, (uint64_t) ct_mul(Gt[tau][j], &w[(size_t) j * MIX_DEG]));
		}
		r[tau] = s;
	}
}
/* ---------------------------------------------------------------------- */
/* Hashes                                                                 */
/* ---------------------------------------------------------------------- */

static void put_u32(std::vector < uint8_t > &out, uint32_t x) {
	for (int b = 0; b < 4; b++) {
		out.push_back((uint8_t) (x >> (8 * b)));
	}
}

static void put_raw(std::vector < uint8_t > &out, const uint64_t *c, size_t n) {
	size_t at = out.size();
	out.resize(at + 8 * n);
	for (size_t i = 0; i < n; i++) {
		for (int b = 0; b < 8; b++) {
			out[at + 8 * i + b] = (uint8_t) (c[i] >> (8 * b));
		}
	}
}

/* H of a list: its coefficients, canonical in [0, q). */
static void hash_list(uint8_t h[32], const std::vector < ct_t > &L) {
	static const uint8_t label[] = "improved/mix/list";
	std::vector < uint8_t > bytes;

	put_u32(bytes, (uint32_t) L.size());
	for (const ct_t & c : L) {
		for (int e = 0; e < K; e++) {
			put_raw(bytes, c.u[e].c, N);
		}
		put_raw(bytes, c.v.c, N);
	}
	const uint8_t *in[] = { label, bytes.data() };
	const size_t len[] = { sizeof(label) - 1, bytes.size() };
	imp_shake128(h, 32, 2, in, len);
}

/* H0 = H(eid, t, n, H(L_{t-1}), H(L_t), tA1_1, ..., tA1_nb). */
static void hash_H0(uint8_t H0[32], const std::vector < ct_t > &in,
		const std::vector < ct_t > &out, const std::vector < std::vector < uint8_t > > &ta1,
		const uint8_t eid[16], int t) {
	static const uint8_t label[] = "improved/mix/H0";
	std::vector < uint8_t > bytes(eid, eid + 16);
	uint8_t h[32];

	put_u32(bytes, (uint32_t) t);
	put_u32(bytes, (uint32_t) in.size());
	put_u32(bytes, (uint32_t) ta1.size());
	hash_list(h, in);
	bytes.insert(bytes.end(), h, h + 32);
	hash_list(h, out);
	bytes.insert(bytes.end(), h, h + 32);
	for (const auto & a : ta1) {
		bytes.insert(bytes.end(), a.begin(), a.end());
	}
	const uint8_t *inp[] = { label, bytes.data() };
	const size_t len[] = { sizeof(label) - 1, bytes.size() };
	imp_shake128(H0, 32, 2, inp, len);
}

/* The hash a batch proof starts from: H0, the batch and its boundaries. */
static void hash_batch(uint8_t hb[32], const uint8_t H0[32], int b, int nreal,
		const p128 Cprev[2], const p128 Cnext[2]) {
	static const uint8_t label[] = "improved/mix/batch";
	std::vector < uint8_t > bytes(H0, H0 + 32);

	put_u32(bytes, (uint32_t) b);
	put_u32(bytes, (uint32_t) nreal);
	for (int i = 0; i < 2; i++) {
		put_raw(bytes, Cprev[i].c, MIX_DEG);
	}
	for (int i = 0; i < 2; i++) {
		put_raw(bytes, Cnext[i].c, MIX_DEG);
	}
	const uint8_t *in[] = { label, bytes.data() };
	const size_t len[] = { sizeof(label) - 1, bytes.size() };
	imp_shake128(hb, 32, 2, in, len);
}

/* ---------------------------------------------------------------------- */
/* Re-encryption                                                          */
/* ---------------------------------------------------------------------- */

double mix_now(void) {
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

static uint32_t uniform_below(uint32_t n) {
	uint32_t x, lim = UINT32_MAX - UINT32_MAX % n;
	do {
		entropy(&x, sizeof(x));
	} while (x >= lim);
	return x % n;
}

void reencrypt(ct_t & r, const params_t & pp, const pubkey_t & pk,
		const ct_t & c, const rand_t & rr) {
	uint8_t zero[N];
	ct_t e;

	memset(zero, 0, sizeof(zero));
	encrypt(e, pp, pk, rr, zero);
	for (int i = 0; i < K; i++) {
		rq_add(r.u[i], c.u[i], e.u[i]);
	}
	rq_add(r.v, c.v, e.v);
}

int mix_shuffle(std::vector < ct_t > &out, std::vector < int > &perm,
		std::vector < rand_t > &r, const params_t & pp, const pubkey_t & pk,
		const std::vector < ct_t > &in) {
	const int n = (int) in.size();
	int restarts = 0;

	/* a uniform permutation (Fisher-Yates): output i is input perm[i] */
	perm.resize(n);
	for (int i = 0; i < n; i++) {
		perm[i] = i;
	}
	for (int i = n - 1; i > 0; i--) {
		std::swap(perm[i], perm[uniform_below((uint32_t) i + 1)]);
	}
	out.resize(n);
	r.resize(n);
	for (int i = 0; i < n; i++) {
		restarts += sample_rand(r[i]);
		reencrypt(out[i], pp, pk, in[perm[i]], r[i]);
	}
	return restarts;
}

/* ---------------------------------------------------------------------- */
/* The proof                                                              */
/* ---------------------------------------------------------------------- */

static int64_t l2sq_rand(const rand_t & r) {
	int64_t s = 0;
	for (int e = 0; e < NR; e++) {
		for (int k = 0; k < N; k++) {
			s += r.r[e][k] * r.r[e][k];
		}
	}
	return s;
}

static bool ct_equal(const ct_t & a, const ct_t & b) {
	for (int i = 0; i < K; i++) {
		if (!rq_equal(a.u[i], b.u[i])) {
			return false;
		}
	}
	return rq_equal(a.v, b.v);
}

static void flat(std::vector < int64_t > &out, const p128 *a, int n) {
	out.resize((size_t) n * MIX_DEG);
	for (int i = 0; i < n; i++) {
		for (int k = 0; k < MIX_DEG; k++) {
			out[(size_t) i * MIX_DEG + k] = (int64_t) a[i].c[k];
		}
	}
}

/* The public parts of a batch statement. */
struct batch_pub {
	std::vector < int64_t > Gt, a, ac, bc, Cp, Cn;
	uint8_t real[MIX_BATCH];
	imp_mix_stmt st;
};

/* x'^tau - rho^tau for the outputs of batch b (0 for a padded slot). */
static void batch_pub_make(batch_pub & bp, const p128 Gt[MIX_T][MIX_NW],
		const std::vector < std::array < uint64_t, MIX_T > > &xo, const mix_chal_t & ch,
		int b, int nreal, const p128 Cprev[2], const p128 Cnext[2]) {
	p128 ac[MIX_LAMC], bc[MIX_LAMC];

	boundary_key(ac, bc);
	flat(bp.Gt, &Gt[0][0], MIX_T * MIX_NW);
	bp.a.assign((size_t) MIX_T * MIX_BATCH, 0);
	for (int tau = 0; tau < MIX_T; tau++) {
		for (int k = 0; k < nreal; k++) {
			bp.a[(size_t) tau * MIX_BATCH + k] =
					(int64_t) rq_subc(xo[b * MIX_BATCH + k][tau], ch.rho[tau]);
		}
	}
	flat(bp.ac, ac, MIX_LAMC);
	flat(bp.bc, bc, MIX_LAMC);
	flat(bp.Cp, Cprev, 2);
	flat(bp.Cn, Cnext, 2);
	for (int k = 0; k < MIX_BATCH; k++) {
		bp.real[k] = k < nreal;
	}
	bp.st.Gt = bp.Gt.data();
	bp.st.a = bp.a.data();
	bp.st.real = bp.real;
	bp.st.ac = bp.ac.data();
	bp.st.bc = bp.bc.data();
	bp.st.Cprev = bp.Cp.data();
	bp.st.Cnext = bp.Cn.data();
}

static uint64_t mulq(uint64_t a, uint64_t b) {
	return (uint64_t) ((u128) a * b % Q);
}

/* Pi^tau = prod_j (rho^tau - x^tau_j), and the compressions x' of the
 * outputs. */
static void public_side(uint64_t Pi[MIX_T], std::vector < std::array < uint64_t, MIX_T > > &xo,
		const mix_chal_t & ch, const std::vector < ct_t > &in,
		const std::vector < ct_t > &out) {
	uint64_t x[MIX_T];

	for (int tau = 0; tau < MIX_T; tau++) {
		Pi[tau] = 1;
	}
	for (const ct_t & c : in) {
		mix_compress(x, ch, c);
		for (int tau = 0; tau < MIX_T; tau++) {
			Pi[tau] = mulq(Pi[tau], rq_subc(ch.rho[tau], x[tau]));
		}
	}
	xo.resize(out.size());
	for (size_t i = 0; i < out.size(); i++) {
		mix_compress(xo[i].data(), ch, out[i]);
	}
}

/* The 7 scalars s^tau packed as sum_tau s^tau Y^tau. */
static void pack(p128 & r, const uint64_t s[MIX_T]) {
	p128_zero(r);
	for (int tau = 0; tau < MIX_T; tau++) {
		r.c[tau] = s[tau];
	}
}

/* The boundary commitments C_0 = (0, sum_tau Y^tau) and C_nb = (0,
 * sum_tau Pi^tau Y^tau). */
static void boundary_ends(p128 C0[2], p128 Cn[2], const uint64_t Pi[MIX_T]) {
	uint64_t one[MIX_T];

	for (int tau = 0; tau < MIX_T; tau++) {
		one[tau] = 1;
	}
	p128_zero(C0[0]);
	pack(C0[1], one);
	p128_zero(Cn[0]);
	pack(Cn[1], Pi);
}

static size_t list_bytes(size_t n) {
	return n * (K + 1) * POLY_BYTES;
}

int mix_batches(int n) {
	return (n + MIX_BATCH - 1) / MIX_BATCH;
}

bool mix_prove(std::vector < uint8_t > &proof, const params_t & pp,
		const pubkey_t & pk, const std::vector < ct_t > &in,
		const std::vector < ct_t > &out, const std::vector < int > &perm,
		const std::vector < rand_t > &r, const uint8_t eid[16], int t,
		bool check, mix_timing_t * tm) {
	const int n = (int) in.size(), nb = mix_batches(n);
	const size_t W = (size_t) MIX_BATCH * MIX_NW * MIX_DEG, MU = (size_t) MIX_LAMC * MIX_DEG;
	std::vector < std::vector < uint8_t > > ta1(nb);
	std::vector < std::vector < int64_t > > mu(nb + 1, std::vector < int64_t > (MU, 0));
	std::vector < std::array < uint8_t, 32 > > s2seed(nb);
	std::vector < int64_t > w(W);
	std::vector < std::array < uint64_t, MIX_T > > xo, P(n + 1);
	mix_chal_t ch;
	std::vector < p128 > Gtv((size_t) MIX_T * MIX_NW);
	p128 (*Gt)[MIX_NW] = reinterpret_cast < p128 (*)[MIX_NW] > (Gtv.data());
	p128 tt, ac[MIX_LAMC], bc[MIX_LAMC];
	uint64_t Pi[MIX_T], lin[MIX_T];
	std::vector < std::array < p128, 2 > > C(nb + 1);
	uint8_t H0[32];
	double t0;

	imp_mix_setup();
	if (n < 1 || (int) out.size() != n || (int) perm.size() != n || (int) r.size() != n) {
		return false;
	}
	for (int i = 0; i < n; i++) {
		/* LaZer cannot write a negative norm slack: no proof past R1 */
		if (l2sq_rand(r[i]) > RAND_L2SQ || perm[i] < 0 || perm[i] >= n) {
			return false;
		}
	}
	if (check) {
		std::vector < char > seen(n, 0);
		for (int i = 0; i < n; i++) {
			ct_t e;
			if (seen[perm[i]]) {
				return false;
			}
			seen[perm[i]] = 1;
			reencrypt(e, pp, pk, in[perm[i]], r[i]);
			if (!ct_equal(e, out[i])) {
				return false;
			}
		}
	}
	t0 = mix_now();
	/* 1. tA1 of every batch, before the challenges */
	for (int b = 1; b < nb; b++) {
		for (size_t c = 0; c < MU; c++) {
			mu[b][c] = (int64_t) uniform_below(3) - 1;
		}
	}
	for (int b = 0; b < nb; b++) {
		entropy(s2seed[b].data(), 32);
		std::fill(w.begin(), w.end(), 0);
		for (int k = 0; k < MIX_BATCH && b * MIX_BATCH + k < n; k++) {
			rand_pieces(&w[(size_t) k * MIX_NW * MIX_DEG], r[b * MIX_BATCH + k]);
		}
		ta1[b].resize(imp_mix_ta1_bytes());
		if (!imp_mix_commit(ta1[b].data(), w.data(), mu[b].data(), mu[b + 1].data(),
				s2seed[b].data())) {
			return false;
		}
	}
	if (tm) {
		tm->commit += mix_now() - t0;
	}
	t0 = mix_now();
	/* 2. the challenges */
	hash_H0(H0, in, out, ta1, eid, t);
	mix_challenges(ch, H0);
	mix_gt(Gt, ch, pp, pk);
	/* 3. the running products of the 7 repetitions, from the witness:
	 * P^tau_{i+1} = P^tau_i (rho^tau - y^tau_i), y = x' - <gamma, Enc_0(r')> */
	public_side(Pi, xo, ch, in, out);
	P[0].fill(1);
	for (int i = 0; i < n; i++) {
		mix_lin(lin, Gt, r[i]);
		for (int tau = 0; tau < MIX_T; tau++) {
			uint64_t y = rq_subc(xo[i][tau], lin[tau]);
			P[i + 1][tau] = mulq(P[i][tau], rq_subc(ch.rho[tau], y));
		}
	}
	if (check) {
		for (int tau = 0; tau < MIX_T; tau++) {
			if (P[n][tau] != Pi[tau]) {
				return false;
			}
		}
	}
	/* 4. the boundary commitments */
	boundary_key(ac, bc);
	boundary_ends(C[0].data(), C[nb].data(), Pi);
	for (int b = 1; b < nb; b++) {
		p128 m;
		p128_zero(C[b][0]);
		pack(C[b][1], P[b * MIX_BATCH].data());
		for (int j = 0; j < MIX_LAMC; j++) {
			p128_from_i64(m, &mu[b][(size_t) j * MIX_DEG]);
			p128_mul(tt, ac[j], m);
			p128_add(C[b][0], C[b][0], tt);
			p128_mul(tt, bc[j], m);
			p128_add(C[b][1], C[b][1], tt);
		}
	}
	if (tm) {
		tm->chal += mix_now() - t0;
	}
	/* 5. the batch proofs; the proof: C_1 .. C_{nb-1}, then each batch's
	 * length (4 bytes) and LNP proof */
	proof.clear();
	for (int b = 1; b < nb; b++) {
		poly c;
		memcpy(c.c, C[b][0].c, sizeof(C[b][0].c));
		memcpy(c.c + MIX_DEG, C[b][1].c, sizeof(C[b][1].c));
		put_poly(proof, c);
	}
	std::vector < uint8_t > buf(imp_mix_proof_max());
	for (int b = 0; b < nb; b++) {
		const int nreal = std::min(MIX_BATCH, n - b * MIX_BATCH);
		std::vector < int64_t > Pf((size_t) IMP_MIX_NP);
		batch_pub bp;
		uint8_t hb[32];
		size_t len;

		t0 = mix_now();
		std::fill(w.begin(), w.end(), 0);
		for (int k = 0; k < nreal; k++) {
			rand_pieces(&w[(size_t) k * MIX_NW * MIX_DEG], r[b * MIX_BATCH + k]);
		}
		/* P^tau before each slot of the batch, and after the last; a padded
		 * slot keeps the product */
		for (int tau = 0; tau < MIX_T; tau++) {
			for (int k = 0; k <= MIX_BATCH; k++) {
				int i = b * MIX_BATCH + std::min(k, nreal);
				Pf[(size_t) tau * (MIX_BATCH + 1) + k] = (int64_t) P[i][tau];
			}
		}
		batch_pub_make(bp, Gt, xo, ch, b, nreal, C[b].data(), C[b + 1].data());
		hash_batch(hb, H0, b, nreal, C[b].data(), C[b + 1].data());
		if (!imp_mix_prove(buf.data(), &len, w.data(), mu[b].data(), mu[b + 1].data(),
				Pf.data(), s2seed[b].data(), &bp.st, hb, check)) {
			return false;
		}
		/* the proof's tA1 is the one hashed into the challenges */
		if (memcmp(buf.data(), ta1[b].data(), ta1[b].size()) != 0) {
			return false;
		}
		put_u32(proof, (uint32_t) len);
		proof.insert(proof.end(), buf.begin(), buf.begin() + len);
		if (tm) {
			tm->prove += mix_now() - t0;
		}
	}
	std::fill(w.begin(), w.end(), 0);
	for (auto & m : mu) {
		std::fill(m.begin(), m.end(), 0);
	}
	return true;
}

bool mix_verify(const std::vector < uint8_t > &proof, const params_t & pp,
		const pubkey_t & pk, const std::vector < ct_t > &in,
		const std::vector < ct_t > &out, const uint8_t eid[16], int t) {
	const int n = (int) in.size(), nb = mix_batches(n);
	const size_t n1 = imp_mix_ta1_bytes();
	std::vector < std::array < p128, 2 > > C(nb + 1);
	std::vector < std::vector < uint8_t > > ta1(nb);
	std::vector < std::pair < size_t, size_t > > at(nb);
	const uint8_t *p = proof.data(), *end = proof.data() + proof.size();
	std::vector < std::array < uint64_t, MIX_T > > xo;
	mix_chal_t ch;
	std::vector < p128 > Gtv((size_t) MIX_T * MIX_NW);
	p128 (*Gt)[MIX_NW] = reinterpret_cast < p128 (*)[MIX_NW] > (Gtv.data());
	uint64_t Pi[MIX_T];
	uint8_t H0[32];

	imp_mix_setup();
	if (n < 1 || (int) out.size() != n) {
		return false;
	}
	/* read: C_1 .. C_{nb-1}, then the batch proofs */
	for (int b = 1; b < nb; b++) {
		poly c;
		if (!get_poly(c, p, end)) {
			return false;
		}
		memcpy(C[b][0].c, c.c, sizeof(C[b][0].c));
		memcpy(C[b][1].c, c.c + MIX_DEG, sizeof(C[b][1].c));
	}
	for (int b = 0; b < nb; b++) {
		uint32_t len = 0;
		if (end - p < 4) {
			return false;
		}
		for (int i = 0; i < 4; i++) {
			len |= (uint32_t) p[i] << (8 * i);
		}
		p += 4;
		if (len <= n1 || len > (size_t) (end - p)) {
			return false;
		}
		at[b] = std::make_pair((size_t) (p - proof.data()), (size_t) len);
		ta1[b].assign(p, p + n1);
		p += len;
	}
	if (p != end) {
		return false;
	}
	hash_H0(H0, in, out, ta1, eid, t);
	mix_challenges(ch, H0);
	mix_gt(Gt, ch, pp, pk);
	public_side(Pi, xo, ch, in, out);
	boundary_ends(C[0].data(), C[nb].data(), Pi);
	for (int b = 0; b < nb; b++) {
		const int nreal = std::min(MIX_BATCH, n - b * MIX_BATCH);
		batch_pub bp;
		uint8_t hb[32];

		batch_pub_make(bp, Gt, xo, ch, b, nreal, C[b].data(), C[b + 1].data());
		hash_batch(hb, H0, b, nreal, C[b].data(), C[b + 1].data());
		if (!imp_mix_verify(proof.data() + at[b].first, at[b].second, &bp.st, hb)) {
			return false;
		}
	}
	return true;
}

void put_list(std::vector < uint8_t > &out, const std::vector < ct_t > &L) {
	out.reserve(out.size() + list_bytes(L.size()));
	for (const ct_t & c : L) {
		put_vec(out, c.u);
		put_poly(out, c.v);
	}
}

bool get_list(std::vector < ct_t > &L, size_t n, const std::vector < uint8_t > &in) {
	const uint8_t *p = in.data(), *end = in.data() + in.size();

	if (in.size() != list_bytes(n)) {
		return false;
	}
	L.resize(n);
	for (size_t i = 0; i < n; i++) {
		if (!get_vec(L[i].u, p, end) || !get_poly(L[i].v, p, end)) {
			return false;
		}
	}
	return p == end;
}

}                               /* namespace imp */
