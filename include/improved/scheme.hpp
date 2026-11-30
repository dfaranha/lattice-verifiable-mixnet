/**
 * @file
 *
 * The improved [ABGS23] scheme, stages 1 and 2: MLWE (Regev-style) encryption
 * over R_q^7, R_q = Z_q[X]/(X^256 + 1), key generation without a dealer, the
 * voter's verifiable encryption and threshold decryption with flooding
 * (pq-evoting-sok/improved-scheme/improved-scheme.tex, "Key generation (no
 * dealer)", "Casting", "Decryption and tally" and "Without LaBRADOR"), with
 * the parameters of the plain-LNP stack without return codes (params.sage
 * --proofs lnp --no-return-codes, results/params_no_rc.md):
 *
 *   N = 256, k = 7, q = 78029075837, sigma_s = 107.073 (shares sigma_s / 2),
 *   sigma_r = 4.7322, R1 = 376.53, K = 6781.9, sigma_f = 1.80475e8,
 *   B_E = 4870432825 (exact l2).
 *
 *   pk     b = sum_j b_j, b_j = A s_j + e_j, A = XOF(rho) in R_q^{7 x 7}
 *   ct     u = A^T r2 + r1, v = <b, r2> + r0 + Delta m, Delta = round(q / 2)
 *   d_j    <u, s_j> + E'_j, E'_j <- D_{sigma_f}^N from PRF(kappa_j, eid || c),
 *          again while ||E'_j||_2 > B_E; no rounding
 *   dec    v - sum_j d_j = Delta m + eps, each coefficient 0 in (-q/4, q/4)
 *
 * decrypt() uses the whole key s = sum_j s_j and is kept as a test oracle.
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
/* The flooding width and the bound on E' (params.sage, scheme(k = 7, ks =
 * 32), lnp stack, printed to full precision): sigma_f = max of conditions (2)
 * and (4), B_E = ceil(rho sigma_f), rho = 26.98668 the l2 tail for 2^-128 over
 * the election. Correctness: 2 K R + R + 4 B_E <= q/4 (R = 5 R1). */
static constexpr double SIGMA_F = 180475451.60137343;
static constexpr int64_t FLOOD_BE = IMP_FLOOD_BE;
static constexpr i128 FLOOD_L2SQ = (i128) FLOOD_BE * FLOOD_BE;
static constexpr double MIX_R = 5 * R1;
static_assert(2 * KEY_K * MIX_R + MIX_R + 4.0 * FLOOD_BE <= Q / 4.0,
		"decryption never fails: 2KR + R + 4 B_E <= q/4");
/* Partial decryptions per proof. */
static constexpr int DEC_BATCH = IMP_DEC_BATCH;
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

/** A trustee's key share, its public b_j and its PRF key (never published). */
struct share_t {
	int64_t s[K][N], e[K][N];
	vec b;
	uint8_t kappa[32];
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
 * again while ||(s_j, e_j)||_2^2 > KEY_L2SQ, computes b_j and draws kappa_j
 * from the operating system; returns the number of restarts. */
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

/* ---------------------------------------------------------------------- */
/* Threshold decryption                                                   */
/* ---------------------------------------------------------------------- */

/** ||x||_2^2 over 128 bits. */
i128 l2sq128(const int64_t *x, size_t n);

/**
 * E'_{j,c} from PRF(kappa_j, eid || c): D_{sigma_f}^N, again (from the same
 * stream) while ||E'||_2 > B_E (src/improved/flood.cpp). Returns the restarts.
 */
int flood_noise(int64_t E[N], const uint8_t kappa[32], const uint8_t eid[16],
		const ct_t & c);

/** s_j in the NTT domain, for partial decryptions. */
void share_pre(std::array < ntt_pre, K > &r, const share_t & sh);

/** d = <u, s_j> + E'_{j,c}, with E' (the witness of the proof) in E. */
int partial_decrypt(poly & d, int64_t E[N], const share_t & sh,
		const std::array < ntt_pre, K > &sh_pre, const uint8_t eid[16],
		const ct_t & c);

/**
 * The proof of one batch of n <= DEC_BATCH partial decryptions of trustee j:
 *
 *   b_j = A s_j + e_j,            ||(s_j, e_j)||_2^2 <= KEY_L2SQ,
 *   <u_i, s_j> + E'_i = d_i,      ||E'_i||_2 <= B_E,     i < n,
 *
 * one LNP statement (lazer/improved_dec.py) bound to (eid, j, batch, n) and a
 * hash of the batch's ciphertexts (u, v) and partial decryptions. A batch of
 * n < DEC_BATCH is padded with u_i = 0, d_i = 0, E'_i = 0, which prover and
 * verifier fill in alike. Refuses (false, no proof) if the witness does not
 * satisfy the statement.
 */
bool dec_prove(std::vector < uint8_t > &proof, const params_t & pp,
		const share_t & sh, const ct_t * c, const poly * d,
		const int64_t (*E)[N], int n, const uint8_t eid[16], int j, int batch);
bool dec_verify(const std::vector < uint8_t > &proof, const params_t & pp,
		const vec & bj, const ct_t * c, const poly * d, int n,
		const uint8_t eid[16], int j, int batch);

/**
 * w = v - sum_j d_j, decoded coefficient by coefficient (0 in (-q/4, q/4), 1
 * otherwise). Returns ||w - Delta m||_inf, the decryption noise.
 */
int64_t combine(uint8_t m[N], const ct_t & c, const poly * d, int parties);

/* Decryption with the whole key s = sum_j s_j (testing only). */
void decrypt(uint8_t m[N], const ct_t & c, const std::array < ntt_pre, K > &sh);
/** The candidate a plaintext votes for, -1 for blank, -2 if not a vote. */
int vote_of(const uint8_t m[N], int ncand);

/* ---------------------------------------------------------------------- */
/* Mixing (src/improved/mix.cpp; PLAN-IMPROVED.md, "Stage 3: design" and   */
/* "improved-zq: the note's shuffle argument")                            */
/* ---------------------------------------------------------------------- */

/* The ring of the mixing proof, R_p^(128) = Z_p[Y]/(Y^128 + 1), and the
 * batches: as include/improved/mixlnp.h. */
static constexpr int MIX_DEG = 128;
static constexpr int MIX_BATCH = 16;
static constexpr int MIX_NW = 30;		/* r' as elements of degree 128 */
static constexpr int MIX_LAMC = 17;	/* the boundary commitments' randomness */
static constexpr int MIX_NC = 2 * (K + 1);	/* a ciphertext, in degree 128 */
static constexpr int MIX_T = 7;		/* repetitions of the argument over Z_p */

/** An element of R_p^(128), coefficients in [0, q). */
struct p128 {
	uint64_t c[MIX_DEG];
};

/** The challenges of a mixing proof, per repetition tau: rho^tau in Z_p and
 * gamma^tau in Z_p^2048 (one coefficient per coefficient of a ciphertext,
 * as its 16 elements of degree 128). */
struct mix_chal_t {
	uint64_t rho[MIX_T];
	p128 gamma[MIX_T][MIX_NC];
};

/** Prover time by phase, seconds. */
struct mix_timing_t {
	double commit = 0, chal = 0, prove = 0;
};

void p128_zero(p128 & a);
void p128_one(p128 & a);
void p128_add(p128 & r, const p128 & a, const p128 & b);
void p128_sub(p128 & r, const p128 & a, const p128 & b);
void p128_mul(p128 & r, const p128 & a, const p128 & b);
/** sigma: Y -> Y^{-1}. */
void p128_sigma(p128 & r, const p128 & a);
bool p128_equal(const p128 & a, const p128 & b);
/** a = a_0(X^2) + X a_1(X^2). */
void split(p128 & a0, p128 & a1, const poly & a);

/** The challenges from the transcript hash H0. */
void mix_challenges(mix_chal_t & ch, const uint8_t H0[32]);
/** x^tau = <gamma^tau, c> on the coefficient vector of c, for tau < MIX_T. */
void mix_compress(uint64_t x[MIX_T], const mix_chal_t & ch, const ct_t & c);
/** Gt^tau_j = sum_k sigma(gamma^tau_k) M_kj (M: Enc_0 over degree 128), so
 * that <gamma^tau, Enc_0(r')> = ct(sum_j Gt^tau_j w_j), w the pieces of r'. */
void mix_gt(p128 Gt[MIX_T][MIX_NW], const mix_chal_t & ch, const params_t & pp,
		const pubkey_t & pk);
/** ct(sum_j Gt^tau_j w_j) = <gamma^tau, Enc_0(r')>, for tau < MIX_T. */
void mix_lin(uint64_t r[MIX_T], const p128 Gt[MIX_T][MIX_NW], const rand_t & rr);

/** r = c + Enc_0(r'). */
void reencrypt(ct_t & r, const params_t & pp, const pubkey_t & pk,
		const ct_t & c, const rand_t & rr);
/** A uniform permutation and fresh r' (rejected past R1): out[i] = in[perm[i]]
 * + Enc_0(r[i]). Returns the restarts of the randomness. */
int mix_shuffle(std::vector < ct_t > &out, std::vector < int > &perm,
		std::vector < rand_t > &r, const params_t & pp, const pubkey_t & pk,
		const std::vector < ct_t > &in);
/** Batches of a list of n. */
int mix_batches(int n);
double mix_now(void);

/**
 * Mixer t's proof that out is a re-encryption-permutation of in, bound to
 * (eid, t, in, out). With check, refuses (false, no proof) unless out[i] =
 * in[perm[i]] + Enc_0(r[i]) for a permutation perm; without, it runs the
 * prover on whatever it is given (for the tests: a false statement makes a
 * proof that does not verify). Always refuses r' past R1.
 */
bool mix_prove(std::vector < uint8_t > &proof, const params_t & pp,
		const pubkey_t & pk, const std::vector < ct_t > &in,
		const std::vector < ct_t > &out, const std::vector < int > &perm,
		const std::vector < rand_t > &r, const uint8_t eid[16], int t,
		bool check = true, mix_timing_t * tm = nullptr);
bool mix_verify(const std::vector < uint8_t > &proof, const params_t & pp,
		const pubkey_t & pk, const std::vector < ct_t > &in,
		const std::vector < ct_t > &out, const uint8_t eid[16], int t);

/** A list as posted: n ciphertexts (u, v); get_list refuses any other length. */
void put_list(std::vector < uint8_t > &out, const std::vector < ct_t > &L);
bool get_list(std::vector < ct_t > &L, size_t n, const std::vector < uint8_t > &in);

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

/** A trustee's batch as published: its n partial decryptions, then the proof. */
void put_dec(std::vector < uint8_t > &out, const poly * d, int n,
		const std::vector < uint8_t > &proof);
bool get_dec(poly * d, int n, std::vector < uint8_t > &proof,
		const std::vector < uint8_t > &in);

}                               /* namespace imp */

#endif
