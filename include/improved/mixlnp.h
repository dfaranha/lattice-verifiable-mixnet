/**
 * @file
 *
 * The LNP part of a mixer's proof (src/improved/mixlnp.c): one batch of
 * IMP_MIX_BATCH outputs, proven with LaZer's LNP toolbox (lnp_tbox_prove,
 * lnp_tbox_verify) driven directly, parameters lazer/improved_mix.h from
 * lazer/improved_mix.py (PLAN-IMPROVED.md, "Stage 3: design").
 *
 * Proof ring R = Z_Q[Y]/(Y^128 + 1), Q = p q' (p = IMP_Q, q' = IMP_MIX_QP).
 * The caller (src/improved/mix.cpp) works in R_p = Z_p[Y]/(Y^128 + 1) and
 * passes elements as IMP_MIX_DEG coefficients in [0, p), int64_t; this file
 * lifts every equation, times q', to R. The argument is the note's shuffle
 * argument over Z_p (branch improved-zq; PLAN-IMPROVED.md, "improved-zq: the
 * note's shuffle argument"): IMP_MIX_T repetitions, ciphertexts compressed to
 * scalars, scalar running products. Witness, per batch:
 *
 *   s1 = (w_0 .. w_{B-1}, mu_prev, mu_next)   w_k: IMP_MIX_NW elements, the
 *        re-encryption randomness of output slot k (zero for a padded slot);
 *        mu: IMP_MIX_LAMC ternary elements each,
 *   m  = (P^(tau)_k for tau < T, k = 0..B;    P^(tau)_k the product of
 *         g_0 .. g_{KEV-1})                   repetition tau before slot k, a
 *        constant ring element (m[tau (B + 1) + k]); g_r the garbage of the
 *        fold below, uniform mod p with constant coefficient 0.
 *
 * The constant-coefficient constraints (ct(f) = 0 mod p), with
 * ct(sigma(a) b) = <a, b> (coefficient vectors), sigma: Y -> Y^{-1}:
 *
 *   slot k, real, each tau: ct(m^tau_{k+1} + a^tau_k m^tau_k
 *                             - sum_j Gt^tau_j m^tau_k w_{k,j}) = 0
 *   each P element e, t = 1..127: coefficient t of m_e = 0 (m_e constant)
 *
 * are folded into KEV full ring equations with challenges mu_r from
 * hz = abdlop_hashcomm(hash, tA1, tB) (LNP's reduction, with independent
 * challenges per row: LaZer's own eval path reuses one challenge vector for
 * all its rows): q' (g_r + sum_e mu_{r,e} f_e - h_r) = 0, h_r published with
 * ct(h_r) = 0. The other equations are full ones:
 *
 *   slot k, padded, each tau: m^tau_{k+1} - m^tau_k = 0
 *   boundaries:  <ac, mu_prev> = Cprev[0],
 *                <bc, mu_prev> + sum_tau Y^tau m^tau_0 = Cprev[1],
 *                <ac, mu_next> = Cnext[0],
 *                <bc, mu_next> + sum_tau Y^tau m^tau_B = Cnext[1]
 *   norms:       ||w_k||_2^2 <= IMP_RAND_L2SQ, ||mu||_2^2 <= IMP_MIX_LAMC d
 *
 * A proof is tA1, the h_r (imp_mix_h_bytes(): coefficients 1..127, 37 bits
 * each), then the rest (tB, h, c, hint, z1, z21, z3), each LaZer-encoded as
 * src/lnp.c does; the tA1 part has the fixed length imp_mix_ta1_bytes() and
 * is computed before the challenges (imp_mix_commit).
 *
 * C, so that the C++ code calls it without compiling LaZer's headers.
 */

#ifndef IMPROVED_MIXLNP_H
#define IMPROVED_MIXLNP_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define IMP_MIX_DEG 	128
/* Outputs per proof, and the proof modulus's second prime (lazer/improved_mix.py). */
#define IMP_MIX_BATCH 	16
#define IMP_MIX_QP 		66293LL
/* Proof-ring elements of one randomness r' (15 elements of degree 256). */
#define IMP_MIX_NW 		30
/* Proof-ring elements of a boundary commitment's randomness. */
#define IMP_MIX_LAMC 	17
/* Repetitions of the argument over Z_p, and the rows of the fold. */
#define IMP_MIX_T 		7
#define IMP_MIX_KEV 	4
/* Committed running products of a batch: IMP_MIX_T (IMP_MIX_BATCH + 1). */
#define IMP_MIX_NP 		(IMP_MIX_T * (IMP_MIX_BATCH + 1))

/** A batch statement; all elements IMP_MIX_DEG coefficients in [0, p). */
typedef struct {
	const int64_t *Gt;		/* IMP_MIX_T IMP_MIX_NW elements, Gt[tau NW + j] */
	const int64_t *a;		/* IMP_MIX_T IMP_MIX_BATCH scalars in [0, p),
							 * a[tau B + k] = x'^tau_k - rho^tau */
	const uint8_t *real;	/* IMP_MIX_BATCH flags: 1 for a real slot, 0 padded */
	const int64_t *ac, *bc;	/* IMP_MIX_LAMC elements each */
	const int64_t *Cprev;	/* 2 elements */
	const int64_t *Cnext;	/* 2 elements */
} imp_mix_stmt;

/** Load the commitment key (abdlop_keygen from a fixed seed); call once. */
void imp_mix_setup(void);

/** Bytes of the tA1 part of a proof, of the h_r part, and an upper bound on
 * a whole proof. */
size_t imp_mix_ta1_bytes(void);
size_t imp_mix_h_bytes(void);
size_t imp_mix_proof_max(void);
/** The codegen's estimate of a batch proof's bytes. */
size_t imp_mix_proof_estimate(void);

/**
 * tA1 of a batch, encoded (imp_mix_ta1_bytes() bytes): the Ajtai commitment
 * to s1 = (w, mu_prev, mu_next) and its norm slacks, with s2 from s2seed.
 * w holds IMP_MIX_BATCH IMP_MIX_NW elements (centred or in [0, p)), mu_prev
 * and mu_next IMP_MIX_LAMC each. The caller checks the norms first; returns 0
 * if one is exceeded.
 */
int imp_mix_commit(uint8_t *ta1, const int64_t *w, const int64_t *mu_prev,
		const int64_t *mu_next, const uint8_t s2seed[32]);

/**
 * The proof of a batch, with the same (w, mu_prev, mu_next, s2seed) as
 * imp_mix_commit and the running products P (IMP_MIX_NP scalars in [0, p),
 * P[tau (IMP_MIX_BATCH + 1) + k]); hash
 * binds the batch (the caller's hash of the challenges' transcript, the batch
 * index and the boundary commitments). The caller checks the statement:
 * LaZer's prover does not (on a false one it makes a proof that does not
 * verify). Returns 0 if a norm is exceeded; else 1, the proof and its length
 * in *len (at most imp_mix_proof_max()). With check, the prover checks its
 * own proof against the verifier's norm bounds, the only part of the verifier
 * an honest proof can fail, and retries with fresh coins until it passes
 * (LaZer's toolbox is complete only with probability 1 - 2^-3); returns 0 if
 * none does;
 * without (the tests' forged proofs), it makes one proof and returns it.
 */
int imp_mix_prove(uint8_t *proof, size_t *len, const int64_t *w,
		const int64_t *mu_prev, const int64_t *mu_next, const int64_t *P,
		const uint8_t s2seed[32], const imp_mix_stmt *st, const uint8_t hash[32],
		int check);

/** 1 if the proof (exactly len bytes) verifies for the statement and hash. */
int imp_mix_verify(const uint8_t *proof, size_t len, const imp_mix_stmt *st,
		const uint8_t hash[32]);

#ifdef __cplusplus
}
#endif

#endif
