/**
 * @file
 *
 * LaZer's LNP proofs for the improved scheme (src/improved/lnp.c): the
 * trustee's key proof, the voter's ballot proof and the trustee's proof of a
 * batch of partial decryptions, all linear relations
 *
 *   A w + t = 0 over R_q = Z_q[X]/(X^256 + 1), q = 78029075837,
 *
 * with norm conditions on parts of w, whose parameters lin-codegen.sage made
 * from lazer/improved_{key,ballot,dec}.py. The caller builds
 * A and t (src/improved/scheme.cpp); this file only hands them to LaZer. Ring
 * elements are passed as IMP_DEG coefficients, int64_t, centred mod q, an
 * element of A at index (row * cols + col) * IMP_DEG, of t at row * IMP_DEG,
 * of w at col * IMP_DEG.
 *
 * C, so that the C++ code calls it without compiling LaZer's headers. SHAKE128
 * is LaZer's, exported here for the scheme's XOF and hash.
 */

#ifndef IMPROVED_LNP_H
#define IMPROVED_LNP_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define IMP_DEG 	256
#define IMP_Q 		78029075837LL

/* Which relation. */
enum imp_rel {
	IMP_KEY = 0,		/* 7 x 14:  A s + e - b = 0, ||(s, e)||_2^2 <= IMP_KEY_L2SQ */
	IMP_BALLOT = 1,		/* 10 x 18: see lazer/improved_ballot.py */
	IMP_DEC = 2			/* (7 + B) x (14 + B), B = IMP_DEC_BATCH: see lazer/improved_dec.py */
};

/* Partial decryptions proven together, one proof per batch of this many. */
#define IMP_DEC_BATCH 	64

/* The statement shapes, as the .py files declare them. */
#define IMP_KEY_ROWS 	7
#define IMP_KEY_COLS 	14
#define IMP_BALLOT_ROWS 10
#define IMP_BALLOT_COLS 18
#define IMP_DEC_ROWS 	(7 + IMP_DEC_BATCH)
#define IMP_DEC_COLS 	(14 + IMP_DEC_BATCH)

/* The proven bounds, squared, as the .py files declare them. */
#define IMP_KEY_L2SQ 	11498458LL
#define IMP_RAND_L2SQ 	141774LL
/* B_E, the exact l2 bound on each flooding term E' (its square, 2^64.36,
 * does not fit 64 bits; lazer/improved_dec.py states B_E itself). */
#define IMP_FLOOD_BE 	4870432825LL

/* Initialise LaZer; call once. */
void imp_lnp_setup(void);

/* An upper bound on a proof's bytes; the encoding varies. */
size_t imp_proof_len(enum imp_rel rel);

/**
 * Prove A w + t = 0 with w satisfying rel's norm conditions, bound to ctx.
 * The caller must have checked that the statement holds and the witness is in
 * range: LaZer's prover does not, and on a false statement overruns the proof
 * buffer. Returns 1 and the length in *len, at most imp_proof_len(rel).
 */
int imp_prove(enum imp_rel rel, uint8_t *proof, size_t *len, const int64_t *A,
		const int64_t *t, const int64_t *w, const uint8_t *ctx, size_t ctxlen);

/** Verify a proof of A w + t = 0 for rel, bound to ctx. 1 if it verifies. */
int imp_verify(enum imp_rel rel, const uint8_t *proof, size_t len,
		const int64_t *A, const int64_t *t, const uint8_t *ctx, size_t ctxlen);

/** SHAKE128 of the concatenation of n inputs, squeezed to outlen bytes. */
void imp_shake128(uint8_t *out, size_t outlen, size_t n,
		const uint8_t *const in[], const size_t inlen[]);

/* SHAKE128 as a stream, for squeezing an amount not known in advance (the
 * flooding noise): open absorbs the n inputs, read squeezes the next outlen
 * bytes, close frees the state. */
void *imp_shake128_open(size_t n, const uint8_t *const in[], const size_t inlen[]);
void imp_shake128_read(void *st, uint8_t *out, size_t outlen);
void imp_shake128_close(void *st);

/**
 * A uniform element of Z_q[X]/(X^256 + 1) from SHAKE128(seed || i || j), by
 * rejection on 37-bit values: the entry (i, j) of A = XOF(rho).
 */
void imp_xof_poly(uint64_t out[IMP_DEG], const uint8_t seed[32], uint8_t i,
		uint8_t j);

#ifdef __cplusplus
}
#endif

#endif
