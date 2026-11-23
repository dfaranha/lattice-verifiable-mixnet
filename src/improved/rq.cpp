/**
 * @file
 *
 * R_q = Z_q[X]/(X^256 + 1), q = 78029075837, through negacyclic NTTs modulo
 * two 62-bit primes and the CRT (include/improved/rq.hpp).
 */

#include <cstdio>
#include <cstdlib>
#include <cstring>

#include "improved/rq.hpp"

namespace imp {

static const uint64_t P[2] = { P1, P2 };

/* zeta[i][k] = psi^brv8(k), its Shoup quotient, and the inverse twiddles,
 * for k = 1 .. 255; ninv = 256^-1 mod P_i. */
static uint64_t zeta[2][N], zetas[2][N], izeta[2][N], izetas[2][N];
static uint64_t ninv[2], ninvs[2];
/* P1^-1 mod P2, for the CRT. */
static uint64_t p1inv, p1invs;
static bool ready = false;

static inline uint64_t mulmod(uint64_t a, uint64_t b, uint64_t p) {
	return (uint64_t) ((u128) a * b % p);
}

static uint64_t powmod(uint64_t a, uint64_t e, uint64_t p) {
	uint64_t r = 1;
	while (e) {
		if (e & 1) {
			r = mulmod(r, a, p);
		}
		a = mulmod(a, a, p);
		e >>= 1;
	}
	return r;
}

static inline uint64_t shoup(uint64_t w, uint64_t p) {
	return (uint64_t) (((u128) w << 64) / p);
}

/* a w mod p for a < 2^64, w < p < 2^62, ws = shoup(w, p). */
static inline uint64_t mulshoup(uint64_t a, uint64_t w, uint64_t ws, uint64_t p) {
	uint64_t h = (uint64_t) (((u128) a * ws) >> 64);
	uint64_t r = a * w - h * p;
	return r >= p ? r - p : r;
}

static inline uint64_t addp(uint64_t a, uint64_t b, uint64_t p) {
	uint64_t r = a + b;
	return r >= p ? r - p : r;
}

static inline uint64_t subp(uint64_t a, uint64_t b, uint64_t p) {
	return a >= b ? a - b : a + p - b;
}

static unsigned brv8(unsigned x) {
	unsigned r = 0;
	for (int i = 0; i < 8; i++) {
		r = (r << 1) | ((x >> i) & 1);
	}
	return r;
}

void rq_init(void) {
	const uint64_t psi[2] = { PSI1, PSI2 };

	if (ready) {
		return;
	}
	for (int i = 0; i < 2; i++) {
		uint64_t p = P[i];
		if (p % 512 != 1 || powmod(psi[i], 256, p) != p - 1) {
			fprintf(stderr, "imp::rq_init: psi is not a primitive 512th root\n");
			abort();
		}
		uint64_t ipsi = powmod(psi[i], p - 2, p);
		for (unsigned k = 0; k < (unsigned) N; k++) {
			zeta[i][k] = powmod(psi[i], brv8(k), p);
			izeta[i][k] = powmod(ipsi, brv8(k), p);
			zetas[i][k] = shoup(zeta[i][k], p);
			izetas[i][k] = shoup(izeta[i][k], p);
		}
		ninv[i] = powmod(N, p - 2, p);
		ninvs[i] = shoup(ninv[i], p);
	}
	p1inv = powmod(P1 % P2, P2 - 2, P2);
	p1invs = shoup(p1inv, P2);
	ready = true;
}

/* Cooley-Tukey, natural order in, bit-reversed out: a(X) -> a(psi^(2 brv(j) + 1)). */
static void fwd(uint64_t a[N], int i) {
	const uint64_t p = P[i];
	unsigned k = 1;

	for (int len = N / 2; len >= 1; len >>= 1) {
		for (int start = 0; start < N; start += 2 * len) {
			uint64_t z = zeta[i][k], zs = zetas[i][k];
			k++;
			for (int j = start; j < start + len; j++) {
				uint64_t t = mulshoup(a[j + len], z, zs, p);
				a[j + len] = subp(a[j], t, p);
				a[j] = addp(a[j], t, p);
			}
		}
	}
}

/* Gentleman-Sande, the inverse of fwd, scaled by 1/N. */
static void inv(uint64_t a[N], int i) {
	const uint64_t p = P[i];
	unsigned k = N - 1;

	for (int len = 1; len <= N / 2; len <<= 1) {
		for (int start = N - 2 * len; start >= 0; start -= 2 * len) {
			uint64_t z = izeta[i][k], zs = izetas[i][k];
			k--;
			for (int j = start; j < start + len; j++) {
				uint64_t x = a[j], y = a[j + len];
				a[j] = addp(x, y, p);
				a[j + len] = mulshoup(subp(x, y, p), z, zs, p);
			}
		}
	}
	for (int j = 0; j < N; j++) {
		a[j] = mulshoup(a[j], ninv[i], ninvs[i], p);
	}
}

void rq_zero(poly & a) {
	memset(a.c, 0, sizeof(a.c));
}

void rq_add(poly & r, const poly & a, const poly & b) {
	for (int j = 0; j < N; j++) {
		r.c[j] = rq_addc(a.c[j], b.c[j]);
	}
}

void rq_sub(poly & r, const poly & a, const poly & b) {
	for (int j = 0; j < N; j++) {
		r.c[j] = rq_subc(a.c[j], b.c[j]);
	}
}

void rq_scale(poly & r, const poly & a, int64_t c) {
	uint64_t cc = rq_reduce(c);
	for (int j = 0; j < N; j++) {
		r.c[j] = (uint64_t) ((u128) a.c[j] * cc % Q);
	}
}

void rq_from_i64(poly & r, const int64_t x[N]) {
	for (int j = 0; j < N; j++) {
		r.c[j] = rq_reduce(x[j]);
	}
}

void rq_to_i64(int64_t x[N], const poly & a) {
	for (int j = 0; j < N; j++) {
		x[j] = rq_centre(a.c[j]);
	}
}

bool rq_equal(const poly & a, const poly & b) {
	return memcmp(a.c, b.c, sizeof(a.c)) == 0;
}

void rq_ntt(ntt & r, const poly & a) {
	/* a.c[j] < q < P2 < P1: already reduced modulo both. */
	for (int i = 0; i < 2; i++) {
		memcpy(r.v[i], a.c, sizeof(a.c));
		fwd(r.v[i], i);
	}
}

void rq_pre(ntt_pre & r, const ntt & a) {
	for (int i = 0; i < 2; i++) {
		for (int j = 0; j < N; j++) {
			r.v[i][j] = a.v[i][j];
			r.s[i][j] = shoup(a.v[i][j], P[i]);
		}
	}
}

void rq_intt(poly & r, const ntt & a) {
	uint64_t x[2][N];
	const u128 PP = (u128) P1 * P2;

	for (int i = 0; i < 2; i++) {
		memcpy(x[i], a.v[i], sizeof(x[i]));
		inv(x[i], i);
	}
	for (int j = 0; j < N; j++) {
		/* X = x1 + P1 h, h = (x2 - x1) / P1 mod P2, X in [0, P1 P2). */
		uint64_t x1 = x[0][j], x1r = x1 >= P2 ? x1 - P2 : x1;
		uint64_t h = mulshoup(subp(x[1][j], x1r, P2), p1inv, p1invs, P2);
		u128 X = (u128) x1 + (u128) P1 * h;
		i128 s = X > PP / 2 ? (i128) X - (i128) PP : (i128) X;
		r.c[j] = rq_reduce(s);
	}
}

void ntt_zero(ntt & a) {
	memset(a.v, 0, sizeof(a.v));
}

void ntt_mul_acc(ntt & acc, const ntt & a, const ntt_pre & b) {
	for (int i = 0; i < 2; i++) {
		const uint64_t p = P[i];
		for (int j = 0; j < N; j++) {
			acc.v[i][j] = addp(acc.v[i][j],
					mulshoup(a.v[i][j], b.v[i][j], b.s[i][j], p), p);
		}
	}
}

void ntt_mul_acc(ntt & acc, const ntt & a, const ntt & b) {
	for (int i = 0; i < 2; i++) {
		const uint64_t p = P[i];
		for (int j = 0; j < N; j++) {
			acc.v[i][j] = addp(acc.v[i][j], mulmod(a.v[i][j], b.v[i][j], p), p);
		}
	}
}

void rq_mul(poly & r, const poly & a, const poly & b) {
	ntt x, y, z;

	rq_ntt(x, a);
	rq_ntt(y, b);
	ntt_zero(z);
	ntt_mul_acc(z, x, y);
	rq_intt(r, z);
}

void rq_mul_naive(poly & r, const poly & a, const poly & b) {
	/* Coefficients in [0, q): a product is below 2^73, a column of 256 of
	 * them below 2^81, so the positive and negative parts fit in u128. */
	static u128 pos[N], neg[N];

	memset(pos, 0, sizeof(pos));
	memset(neg, 0, sizeof(neg));
	for (int i = 0; i < N; i++) {
		for (int j = 0; j < N; j++) {
			u128 t = (u128) a.c[i] * b.c[j];
			if (i + j < N) {
				pos[i + j] += t;
			} else {
				neg[i + j - N] += t;
			}
		}
	}
	for (int j = 0; j < N; j++) {
		uint64_t x = (uint64_t) (pos[j] % Q), y = (uint64_t) (neg[j] % Q);
		r.c[j] = rq_subc(x, y);
	}
}

void mat_mul(vec & r, const matrix & A, const vec & x) {
	ntt xh[K], acc;

	for (int j = 0; j < K; j++) {
		rq_ntt(xh[j], x[j]);
	}
	for (int i = 0; i < K; i++) {
		ntt_zero(acc);
		for (int j = 0; j < K; j++) {
			ntt_mul_acc(acc, xh[j], A.a[i][j]);
		}
		rq_intt(r[i], acc);
	}
}

void mat_mul_t(vec & r, const matrix & A, const vec & x) {
	ntt xh[K], acc;

	for (int j = 0; j < K; j++) {
		rq_ntt(xh[j], x[j]);
	}
	for (int i = 0; i < K; i++) {
		ntt_zero(acc);
		for (int j = 0; j < K; j++) {
			ntt_mul_acc(acc, xh[j], A.a[j][i]);
		}
		rq_intt(r[i], acc);
	}
}

void inner(poly & r, const vec & x, const vec & y) {
	ntt xh, yh, acc;

	ntt_zero(acc);
	for (int j = 0; j < K; j++) {
		rq_ntt(xh, x[j]);
		rq_ntt(yh, y[j]);
		ntt_mul_acc(acc, xh, yh);
	}
	rq_intt(r, acc);
}

void vec_pre(std::array < ntt_pre, K > &r, const vec & y) {
	ntt t;
	for (int j = 0; j < K; j++) {
		rq_ntt(t, y[j]);
		rq_pre(r[j], t);
	}
}

void inner_pre(poly & r, const vec & x, const std::array < ntt_pre, K > &y) {
	ntt xh, acc;

	ntt_zero(acc);
	for (int j = 0; j < K; j++) {
		rq_ntt(xh, x[j]);
		ntt_mul_acc(acc, xh, y[j]);
	}
	rq_intt(r, acc);
}

}                               /* namespace imp */
