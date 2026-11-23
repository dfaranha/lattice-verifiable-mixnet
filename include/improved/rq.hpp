/**
 * @file
 *
 * Arithmetic of the improved scheme: R_q = Z_q[X]/(X^256 + 1) for the prime
 *
 *   q = 78029075837 = 2^36.18,
 *
 * the modulus of params.sage --proofs lnp --no-return-codes (results/
 * params_no_rc.md of the design note), and module vectors of rank K = 7.
 *
 * q = 5 mod 8, so X^256 + 1 splits into only two factors mod q and R_q has
 * no NTT of its own. A product is computed exactly over Z instead and then
 * reduced mod q: with coefficients in [0, q), every coefficient of a sum of up
 * to 2^8 products of ring elements lies in (-2^8 N q^2, 2^8 N q^2), below
 * 2^89 in absolute value, so it is fixed by its residues modulo two 62-bit
 * primes P1, P2 = 1 mod 512 (P1 P2 > 2^123), each with a negacyclic NTT of
 * degree 256. Multiplication: NTT mod P1 and mod P2, pointwise products
 * (accumulated in the NTT domain for inner products), inverse NTT, CRT to the
 * integer in (-P1 P2 / 2, P1 P2 / 2), reduction mod q. rq_mul_naive is the
 * schoolbook reference the tests compare against.
 *
 * A coefficient is a uint64_t in [0, q). Single-threaded.
 */

#ifndef IMPROVED_RQ_HPP
#define IMPROVED_RQ_HPP

#include <array>
#include <cstddef>
#include <cstdint>
#include <vector>

namespace imp {

typedef unsigned __int128 u128;
typedef __int128 i128;

static constexpr int N = 256;
static constexpr int K = 7;
static constexpr uint64_t Q = 78029075837ULL;
/* Bits of a coefficient, and floor(log2 q). */
static constexpr int Q_BITS = 37;
static_assert((Q >> (Q_BITS - 1)) == 1, "Q_BITS is q's width");
/* Delta = round(q / 2); q is odd, so (q + 1) / 2. */
static constexpr uint64_t DELTA = (Q + 1) / 2;

/* The NTT primes, 1 mod 512, below 2^62, and a primitive 512th root of unity
 * modulo each (checked by rq_init). */
static constexpr uint64_t P1 = 4611686018427379201ULL;
static constexpr uint64_t P2 = 4611686018427366401ULL;
static constexpr uint64_t PSI1 = 409530867512150121ULL;
static constexpr uint64_t PSI2 = 4092997593478381742ULL;

/** An element of R_q, coefficients in [0, q). */
struct poly {
	uint64_t c[N];
};

/** A vector of R_q^K. */
typedef std::array < poly, K > vec;

/** An element in the NTT domain: its residues mod P1 and mod P2. */
struct ntt {
	uint64_t v[2][N];
};

/** An NTT-domain element with Shoup's quotients, for a fixed operand. */
struct ntt_pre {
	uint64_t v[2][N];
	uint64_t s[2][N];
};

/** Precompute the twiddles; call once. Aborts if the constants are wrong. */
void rq_init(void);

/* Reduction of a signed integer mod q, and the centred representative of a
 * coefficient, in (-q/2, q/2]. */
static inline uint64_t rq_reduce(i128 x) {
	i128 r = x % (i128) Q;
	return (uint64_t) (r < 0 ? r + (i128) Q : r);
}

static inline int64_t rq_centre(uint64_t x) {
	return x > Q / 2 ? (int64_t) x - (int64_t) Q : (int64_t) x;
}

static inline uint64_t rq_addc(uint64_t a, uint64_t b) {
	uint64_t r = a + b;
	return r >= Q ? r - Q : r;
}

static inline uint64_t rq_subc(uint64_t a, uint64_t b) {
	return a >= b ? a - b : a + Q - b;
}

void rq_zero(poly & a);
void rq_add(poly & r, const poly & a, const poly & b);
void rq_sub(poly & r, const poly & a, const poly & b);
/** r = a * c for an integer constant c, mod q. */
void rq_scale(poly & r, const poly & a, int64_t c);
/** An element from signed coefficients. */
void rq_from_i64(poly & r, const int64_t x[N]);
/** The centred coefficients of a. */
void rq_to_i64(int64_t x[N], const poly & a);
bool rq_equal(const poly & a, const poly & b);

/** Forward NTT of a (coefficients in [0, q)). */
void rq_ntt(ntt & r, const poly & a);
/** Shoup's quotients of an NTT-domain element. */
void rq_pre(ntt_pre & r, const ntt & a);
/** Inverse NTT, CRT and reduction mod q. */
void rq_intt(poly & r, const ntt & a);
void ntt_zero(ntt & a);
/** acc += a * b, pointwise. */
void ntt_mul_acc(ntt & acc, const ntt & a, const ntt_pre & b);
void ntt_mul_acc(ntt & acc, const ntt & a, const ntt & b);

/** r = a b in R_q, through the NTT. */
void rq_mul(poly & r, const poly & a, const poly & b);
/** r = a b in R_q, schoolbook over 128-bit integers: the reference. */
void rq_mul_naive(poly & r, const poly & a, const poly & b);

/** The public matrix A in R_q^{K x K}, kept in the NTT domain. */
struct matrix {
	ntt_pre a[K][K];
};

/** r = A x. */
void mat_mul(vec & r, const matrix & A, const vec & x);
/** r = A^T x. */
void mat_mul_t(vec & r, const matrix & A, const vec & x);
/** <x, y> = sum_i x_i y_i. */
void inner(poly & r, const vec & x, const vec & y);
/** The same with y fixed and precomputed (a public or secret key). */
void inner_pre(poly & r, const vec & x, const std::array < ntt_pre, K > &y);
void vec_pre(std::array < ntt_pre, K > &r, const vec & y);

}                               /* namespace imp */

#endif
