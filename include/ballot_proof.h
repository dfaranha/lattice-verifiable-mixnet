/**
 * @file
 *
 * The voter's proof that a ballot is well formed, on LaZer's linear proofs: a
 * BGV encryption (u, v) = (a r + 2 e1, b r + 2 e2 + m) of a vote m = X^j (or of
 * 0) with short randomness (r, e1, e2), bound to a context such as the
 * election and the voter.
 *
 * C, so that the C++ code can call it without compiling LaZer's headers:
 * elements of R_q are passed as their BALLOT_DEG coefficients, centred mod
 * q; q has 88 bits, so they are __int128.
 */

#ifndef BALLOT_PROOF_H
#define BALLOT_PROOF_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* The ring the ballots live in: DEGREE of common.h, which voting.cpp checks,
 * and params::poly_q's prime, 2^88 - 25 2^16 + 1, which voting.cpp checks
 * too. */
#define BALLOT_DEG 	4096
#define BALLOT_Q 	(((__int128) 1 << 88) - ((__int128) 25 << 16) + 1)

/* A vote for candidate j is X^(BALLOT_STRIDE j): the proof is stated over
 * LaZer's ring of degree 64, and these are the elements of R_q that lie in
 * one element of it. So there are at most BALLOT_MAXCAND candidates. */
#define BALLOT_STRIDE 	(BALLOT_DEG / 64)
#define BALLOT_MAXCAND 	64
/* The bounds the proof shows on the randomness (r, e1, e2): ||.||_2^2 at most
 * BALLOT_L2SQ, which is RAND_L2SQ of include/common.h, and each coefficient at
 * most BALLOT_LINF, RAND_INF there, which lazer/ballot.py declares as wlinf. */
#define BALLOT_L2SQ 	462672
#define BALLOT_LINF 	121

/* Initialise LaZer; call once before proving or verifying. */
void ballot_setup(void);

/* An upper bound on the size in bytes of a proof; its encoding varies. */
size_t ballot_proof_len(void);

/**
 * Prove that u = a r + 2 e1 and v = b r + 2 e2 + m with r, e1, e2 ternary and
 * short and m = X^(BALLOT_STRIDE j), j < ncand <= BALLOT_MAXCAND, or 0,
 * bound to ctx. Refuses (returns 0, no
 * proof) if the witness is not of that form or the equations do not hold.
 *
 * @param[out] proof		- room for ballot_proof_len() bytes.
 * @param[out] len			- the bytes written, at most that.
 * @return 1 if a proof was made, 0 otherwise.
 */
int ballot_prove(uint8_t *proof, size_t *len, const __int128 u[],
		const __int128 v[], const __int128 a[], const __int128 b[],
		const int64_t r[], const int64_t e1[], const int64_t e2[],
		const int64_t m[], int ncand, const uint8_t *ctx, size_t ctxlen);

/**
 * Verify a ballot proof for (u, v) under the public key (a, b), for an
 * election of ncand candidates, and the context ctx.
 *
 * @return 1 if it verifies, 0 otherwise.
 */
int ballot_verify(const uint8_t *proof, size_t len, const __int128 u[],
		const __int128 v[], const __int128 a[], const __int128 b[], int ncand,
		const uint8_t *ctx, size_t ctxlen);

#ifdef __cplusplus
}
#endif

#endif /* BALLOT_PROOF_H */
