/**
 * @file
 *
 * The improved [ABGS23] scheme, stage 1: MLWE (Regev-style) encryption over
 * R_q^7, R_q = Z_q[X]/(X^256 + 1), key generation without a dealer, and the
 * voter's verifiable encryption (pq-evoting-sok/improved-scheme/
 * improved-scheme.tex, "Key generation (no dealer)" and "Casting"), with the
 * parameters of the plain-LNP stack without return codes (params.sage
 * --proofs lnp --no-return-codes, results/params_no_rc.md):
 *
 *   N = 256, k = 7, q = 78029075837, sigma_s = 107.073 (shares sigma_s / 2),
 *   sigma_r = 4.7322, R1 = 376.53, K = 6781.9.
 *
 *   pk     b = sum_j b_j, b_j = A s_j + e_j, A = XOF(rho) in R_q^{7 x 7}
 *   ct     u = A^T r2 + r1, v = <b, r2> + r0 + Delta m, Delta = round(q / 2)
 *   dec    v - <u, s> = Delta m + eps, each coefficient 0 in (-q/4, q/4)
 *
 * Decryption here uses the whole key s = sum_j s_j, for testing only; the
 * trustees' partial decryptions are stage 2.
 */

#ifndef IMPROVED_SCHEME_HPP
#define IMPROVED_SCHEME_HPP

#include <cstdint>
#include <vector>

#include "improved/rq.hpp"
#include "improved/lnp.h"

namespace imp {

/* params.sage, scheme(a, k = 7, ks = 32) for --proofs lnp --no-return-codes,
 * printed to full precision (results/params_no_rc.md rounds them). */
static constexpr double SIGMA_S = 107.07304346369526;
static constexpr double SIGMA_SHARE = SIGMA_S / 2;
static constexpr double SIGMA_R = 4.73215791628526;
static constexpr double R1 = 376.5290266733803;
static constexpr double KEY_K = 6781.875541637123;
/* The rejection bounds, squared and rounded down: what the proofs show. */
static constexpr int64_t KEY_L2SQ = IMP_KEY_L2SQ;	/* floor((K/2)^2) */
static constexpr int64_t RAND_L2SQ = IMP_RAND_L2SQ;	/* floor(R1^2) */
static_assert(KEY_L2SQ <= (KEY_K / 2) * (KEY_K / 2)
		&& KEY_L2SQ + 1 > (KEY_K / 2) * (KEY_K / 2), "KEY_L2SQ is floor((K/2)^2)");
static_assert(RAND_L2SQ <= R1 * R1 && RAND_L2SQ + 1 > R1 * R1,
		"RAND_L2SQ is floor(R1^2)");
/* Ring elements of the randomness (r2, r1, r0). */
static constexpr int NR = 2 * K + 1;

/** Bytes of a ring element packed in base q: ceil(256 log2(q) / 8). */
static constexpr size_t POLY_BYTES = 1158;
static constexpr size_t HASH_BYTES = 32;

/** Public parameters: the seed rho and A = XOF(rho). */
struct params_t {
	uint8_t rho[32];
	poly a[K][K];			/* A, coefficients */
	matrix A;				/* A, NTT domain */
};

/** A trustee's key share and its public b_j. */
struct share_t {
	int64_t s[K][N], e[K][N];
	vec b;
};

/** The public key b, with its NTT for encryption. */
struct pubkey_t {
	vec b;
	std::array < ntt_pre, K > bh;
};

/** The randomness (r2, r1, r0) of one encryption. */
struct rand_t {
	int64_t r[NR][N];		/* r2 = r[0..K-1], r1 = r[K..2K-1], r0 = r[2K] */
};

struct ct_t {
	vec u;
	poly v;
};

void setup(params_t & pp, const uint8_t rho[32]);

/* Key generation. keygen_share samples (s_j, e_j) from D_{sigma_s/2},
 * again while ||(s_j, e_j)||_2^2 > KEY_L2SQ, and computes b_j; returns the
 * number of restarts. */
int keygen_share(share_t & sh, const params_t & pp);
/** H(b_j), bound to the election and the trustee. */
void key_commit(uint8_t h[HASH_BYTES], const vec & b, const uint8_t eid[16], int j);
/** Proof that b_j = A s_j + e_j with ||(s_j, e_j)||_2^2 <= KEY_L2SQ. */
bool key_prove(std::vector < uint8_t > &proof, const params_t & pp,
		const share_t & sh, const uint8_t *ctx, size_t ctxlen);
bool key_verify(const std::vector < uint8_t > &proof, const params_t & pp,
		const vec & b, const uint8_t *ctx, size_t ctxlen);
void pubkey_from(pubkey_t & pk, const vec & b);

/* Encryption. sample_rand draws (r2, r1, r0) from D_{sigma_r}, again while
 * ||r||_2^2 > RAND_L2SQ; returns the restarts. */
int sample_rand(rand_t & r);
/** (u, v) for a binary m (m[i] in {0, 1}). */
void encrypt(ct_t & c, const params_t & pp, const pubkey_t & pk,
		const rand_t & r, const uint8_t m[N]);
/** m with bit j set, or none for j < 0 (a blank vote). */
void make_vote(uint8_t m[N], int j);

/**
 * The ballot proof: (u, v) encrypts m under (r2, r1, r0) with ||r||_2^2 <=
 * RAND_L2SQ, m binary with at most one 1, at a position below ncand, bound to
 * ctx. Refuses (false, no proof) if the witness is not of that form or does
 * not give c.
 */
bool ballot_prove(std::vector < uint8_t > &proof, const params_t & pp,
		const pubkey_t & pk, const ct_t & c, const rand_t & r,
		const uint8_t m[N], int ncand, const uint8_t *ctx, size_t ctxlen);
bool ballot_verify(const std::vector < uint8_t > &proof, const params_t & pp,
		const pubkey_t & pk, const ct_t & c, int ncand, const uint8_t *ctx,
		size_t ctxlen);

/* Decryption with the whole key s = sum_j s_j (testing only). */
void decrypt(uint8_t m[N], const ct_t & c, const std::array < ntt_pre, K > &sh);
/** The candidate a plaintext votes for, -1 for blank, -2 if not a vote. */
int vote_of(const uint8_t m[N], int ncand);

/* Bytes. Ring elements are packed in base q, POLY_BYTES each; a reader
 * refuses a short input or a non-canonical encoding. */
void put_poly(std::vector < uint8_t > &out, const poly & a);
bool get_poly(poly & a, const uint8_t *&in, const uint8_t *end);
void put_vec(std::vector < uint8_t > &out, const vec & a);
bool get_vec(vec & a, const uint8_t *&in, const uint8_t *end);

/** A ballot as published: u, v, then the proof (the rest of the entry). */
void put_ballot(std::vector < uint8_t > &out, const ct_t & c,
		const std::vector < uint8_t > &proof);
bool get_ballot(ct_t & c, std::vector < uint8_t > &proof,
		const std::vector < uint8_t > &in);

/** A trustee's key entry: b_j then its proof. */
void put_key(std::vector < uint8_t > &out, const vec & b,
		const std::vector < uint8_t > &proof);
bool get_key(vec & b, std::vector < uint8_t > &proof,
		const std::vector < uint8_t > &in);

}                               /* namespace imp */

#endif
