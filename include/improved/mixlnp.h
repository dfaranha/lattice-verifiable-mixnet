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
 * lifts every equation, times q', to R. Witness, per batch:
 *
 *   s1 = (w_0 .. w_{B-1}, mu_prev, mu_next)   w_i: IMP_MIX_NW elements, the
 *        re-encryption randomness of output slot i (zero for a padded slot);
 *        mu: IMP_MIX_LAMC ternary elements each,
 *   m  = (P_0, P_1, .., P_B)                  P_0 the product before the
 *        batch, P_i after slot i - 1 (indices from 0 below: m[k + 1] is the
 *        product after slot k).
 *
 * Statement (every equation mod p, proven times q' mod Q):
 *
 *   slot k, real:    m[k+1] + a_k m[k] - sum_j G_j m[k] w_{k,j}
 *                                      - sum_j H_j m[k] sigma(w_{k,j}) = 0
 *   slot k, padded:  m[k+1] - m[k] = 0
 *   boundaries:      <ac, mu_prev> = Cprev[0], <bc, mu_prev> + m[0] = Cprev[1],
 *                    <ac, mu_next> = Cnext[0], <bc, mu_next> + m[B] = Cnext[1]
 *   norms:           ||w_k||_2^2 <= IMP_RAND_L2SQ, ||mu||_2^2 <= IMP_MIX_LAMC d
 *
 * with sigma: Y -> Y^{-1}. A proof is tA1, then the rest (tB, h, c, hint,
 * z1, z21, z3), each LaZer-encoded as src/lnp.c does; the tA1 part has the
 * fixed length imp_mix_ta1_bytes() and is computed before the challenges
 * (imp_mix_commit).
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

/** A batch statement; all elements IMP_MIX_DEG coefficients in [0, p). */
typedef struct {
	const int64_t *G;		/* IMP_MIX_NW elements */
	const int64_t *H;		/* IMP_MIX_NW elements */
	const int64_t *a;		/* IMP_MIX_BATCH elements: comp(c'_k) - rho */
	const uint8_t *real;	/* IMP_MIX_BATCH flags: 1 for a real slot, 0 padded */
	const int64_t *ac, *bc;	/* IMP_MIX_LAMC elements each */
	const int64_t *Cprev;	/* 2 elements */
	const int64_t *Cnext;	/* 2 elements */
} imp_mix_stmt;

/** Load the commitment key (abdlop_keygen from a fixed seed); call once. */
void imp_mix_setup(void);

/** Bytes of the tA1 part of a proof, and an upper bound on a whole proof. */
size_t imp_mix_ta1_bytes(void);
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
 * imp_mix_commit and m = P (IMP_MIX_BATCH + 1 elements in [0, p)); hash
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
