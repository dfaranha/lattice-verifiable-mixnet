/**
 * @file
 *
 * LaZer's LNP proofs for the improved scheme (include/improved/lnp.h). The
 * relations are stated over R_q = Z_q[X]/(X^256 + 1) itself, which lin-codegen
 * lowers to LaZer's ring of degree 64 (R_q = R_64[X]/(X^4 - Y), witness
 * elements split into 4 each; norms and binarity are coefficient-wise, so
 * they carry over unchanged). The parameters are lazer/improved_key.h,
 * lazer/improved_ballot.h and lazer/improved_dec.h.
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "lazer.h"
#include "../../lazer/improved_key.h"
#include "../../lazer/improved_ballot.h"
#include "../../lazer/improved_dec.h"
#include "improved/lnp.h"
#include "lnp_norms.h"

#define D 	IMP_DEG

static const uint8_t ppseed_key[32] = "improved key proof, LaZer v1";
static const uint8_t ppseed_ballot[32] = "improved ballot proof, LaZer v1";
static const uint8_t ppseed_dec[32] = "improved decryption proof, v1";

struct rel_info {
	const lin_params_struct *params;
	const uint8_t *ppseed;
	unsigned rows, cols;
};

static struct rel_info info(enum imp_rel rel) {
	struct rel_info r;

	if (rel == IMP_KEY) {
		r.params = imp_key;
		r.ppseed = ppseed_key;
		r.rows = IMP_KEY_ROWS;
		r.cols = IMP_KEY_COLS;
	} else if (rel == IMP_BALLOT) {
		r.params = imp_ballot;
		r.ppseed = ppseed_ballot;
		r.rows = IMP_BALLOT_ROWS;
		r.cols = IMP_BALLOT_COLS;
	} else {
		r.params = imp_dec;
		r.ppseed = ppseed_dec;
		r.rows = IMP_DEC_ROWS;
		r.cols = IMP_DEC_COLS;
	}
	return r;
}

void imp_lnp_setup(void) {
	lazer_init();
}

size_t imp_proof_len(enum imp_rel rel) {
	return lin_params_get_prooflen(info(rel).params);
}

static void set_poly(poly_ptr p, const int64_t *c) {
	for (int k = 0; k < D; k++) {
		int_set_i64(poly_get_coeff(p, k), c[k]);
	}
}

static void set_statement(polymat_t A, polyvec_t t, const int64_t *a,
		const int64_t *tt, unsigned rows, unsigned cols) {
	for (unsigned i = 0; i < rows; i++) {
		for (unsigned j = 0; j < cols; j++) {
			set_poly(polymat_get_elem(A, i, j), a + ((size_t) i * cols + j) * D);
		}
		set_poly(polyvec_get_elem(t, i), tt + (size_t) i * D);
	}
}

/* The checks of LaZer's verifier that an honest proof can fail. All others
 * hold for every proof lnp_tbox_prove outputs: the challenge is recovered
 * since dcompress_make_ghint's hints give HighBits(w + z) - HighBits(w), its
 * entries are centred below m/2, the norm of the low bits is the bound of
 * abdlop_prove's own rejection loop, and the zero coefficients of h and the
 * equations hold by construction. The bounds that are left are those of the
 * masked openings, which lnp_tbox_prove does not reject on: z1 in
 * lnp_quad_verify, z3 and z4 in __lnp_tbox_check_z34. After
 * lnp_tbox_encproof they are centred as encoded, and the Gaussian coder is
 * lossless, so these are the norms the verifier computes. */
int imp_lnp_norms_ok(const lnp_tbox_params_struct *params, polyvec_t z1,
		polyvec_t z3, polyvec_t z4) {
	abdlop_params_srcptr quad = params->quad_eval->quad_many;
	polyring_srcptr Rq = quad->ring;
	const unsigned d = polyring_get_deg(Rq);
	const unsigned nlimbs = int_get_nlimbs(polyring_get_mod(Rq));
	INT_T(l2sqr, 2 * nlimbs);
	INT_T(bnd, 2 * nlimbs);
	INT_T(linf, nlimbs);
	INT_T(tmp, 1);

	/* As lnp_quad_verify: 1.55^2 * 2^(2 log2stdev1) * 2 m1 d, with 1.55^2
	 * scaled by 400. */
	int_set_i64(tmp, 400);
	int_set_i64(bnd, 2 * quad->m1 * d * 962);
	int_lshift(bnd, bnd, 2 * quad->log2stdev1);
	int_div(bnd, tmp, bnd, tmp);
	polyvec_l2sqr(l2sqr, z1);
	if (!int_le(l2sqr, bnd)) {
		return 0;
	}
	if (params->nex > 0) {
		polyvec_l2sqr(l2sqr, z3);
		if (int_gt(l2sqr, params->Bz3sqr)) {
			return 0;
		}
	}
	if (params->nprime > 0) {
		polyvec_linf(linf, z4);
		if (int_gt(linf, params->Bz4)) {
			return 0;
		}
	}
	return 1;
}

#ifdef IMP_CHECK_NORMS
/* Validation builds: the norm checks and the verifier must agree. */
unsigned long imp_lnp_norms_checked, imp_lnp_norms_rejected;

void imp_lnp_norms_agree(int norms, int verifier) {
	imp_lnp_norms_checked++;
	imp_lnp_norms_rejected += !norms;
	if (norms != verifier) {
		fprintf(stderr, "imp_lnp_norms_ok says %d, the verifier %d\n", norms,
				verifier);
		abort();
	}
}

__attribute__((destructor)) static void imp_lnp_norms_report(void) {
	fprintf(stderr, "imp_lnp_norms_ok: %lu proofs, %lu rejected, all agreed "
			"with the verifier\n", imp_lnp_norms_checked, imp_lnp_norms_rejected);
}
#endif

/* How many proofs the prover makes before giving up (see imp_prove). */
#define IMP_PROVE_TRIES 32

int imp_prove(enum imp_rel rel, uint8_t *proof, size_t *len, const int64_t *a,
		const int64_t *tt, const int64_t *w, const uint8_t *ctx, size_t ctxlen) {
	struct rel_info r = info(rel);
	lin_prover_state_t P;
	polymat_t A;
	polyvec_t t, W;
	INT_T(q, 1);

	int_set_i64(q, IMP_Q);
	POLYRING_T(Rq, q, D);
	polymat_alloc(A, Rq, r.rows, r.cols);
	polyvec_alloc(t, Rq, r.rows);
	polyvec_alloc(W, Rq, r.cols);
	set_statement(A, t, a, tt, r.rows, r.cols);
	polyvec_set_coeffvec_i64(W, w);

	/* LaZer's proofs are complete only with probability 1 - 2^-4 (the
	 * codegen's "correctness error" line): an honest prover sometimes
	 * outputs a proof that does not verify, which lin_prover_prove_ctx does
	 * not report (5 of 80 decryption batches in a stress test, and one of a
	 * 1000-vote election's 64). So the prover checks its own proof and draws
	 * fresh coins until it verifies, as the protocol's aborts would. The
	 * check is the part of the public verifier that can fail (see
	 * imp_lnp_norms_ok), so this is ordinary rejection.
	 * IMP_PROVE_TRIES failures in a row happen with probability 2^-128. */
	int ok = 0;
	for (int k = 0; k < IMP_PROVE_TRIES && !ok; k++) {
		*len = imp_proof_len(rel);
		lin_prover_init(P, r.ppseed, r.params);
		lin_prover_set_statement(P, A, t);
		lin_prover_set_witness(P, W);
		lin_prover_prove_ctx(P, proof, len, NULL, ctx, ctxlen);
		ok = *len <= imp_proof_len(rel) && imp_lnp_norms_ok(
				P->lnp_state->state->params, P->lnp_state->state->z1,
				P->lnp_state->state->z3, P->lnp_state->state->z4);
		lin_prover_clear(P);
#ifdef IMP_CHECK_NORMS
		imp_lnp_norms_agree(ok, imp_verify(rel, proof, *len, a, tt, ctx,
				ctxlen));
#endif
	}

	polymat_free(A);
	polyvec_free(t);
	polyvec_free(W);
	return ok;
}

/* A verifier state per relation, kept while its statement matrix A stays the
 * same: the ballot relation's A is fixed for the election, and a decryption
 * batch's is the same for every trustee. LaZer keeps A only as Ds and Dm in
 * the state, and resets t, the statement hash and the decoded proof on every
 * verification, so only t is set again. */
static struct {
	int valid;
	int64_t *a;
	size_t alen;
	lin_verifier_state_t V;
} vcache[3];

int imp_verify(enum imp_rel rel, const uint8_t *proof, size_t len,
		const int64_t *a, const int64_t *tt, const uint8_t *ctx, size_t ctxlen) {
	struct rel_info r = info(rel);
	const size_t alen = (size_t) r.rows * r.cols * D;
	polyvec_t t;
	size_t used = len;
	int ok;
	INT_T(q, 1);

	/* The encoding's length varies; imp_proof_len bounds it. */
	if (len == 0 || len > imp_proof_len(rel)) {
		return 0;
	}
	int_set_i64(q, IMP_Q);
	POLYRING_T(Rq, q, D);
	polyvec_alloc(t, Rq, r.rows);
	for (unsigned i = 0; i < r.rows; i++) {
		set_poly(polyvec_get_elem(t, i), tt + (size_t) i * D);
	}
	if (!vcache[rel].valid || vcache[rel].alen != alen
			|| memcmp(vcache[rel].a, a, alen * sizeof(int64_t)) != 0) {
		polymat_t A;

		if (vcache[rel].valid) {
			lin_verifier_clear(vcache[rel].V);
			free(vcache[rel].a);
		}
		vcache[rel].a = malloc(alen * sizeof(int64_t));
		memcpy(vcache[rel].a, a, alen * sizeof(int64_t));
		vcache[rel].alen = alen;
		polymat_alloc(A, Rq, r.rows, r.cols);
		for (unsigned i = 0; i < r.rows; i++) {
			for (unsigned j = 0; j < r.cols; j++) {
				set_poly(polymat_get_elem(A, i, j), a + ((size_t) i * r.cols + j) * D);
			}
		}
		lin_verifier_init(vcache[rel].V, r.ppseed, r.params);
		lin_verifier_set_statement_A(vcache[rel].V, A);
		polymat_free(A);
		vcache[rel].valid = 1;
	}
	lin_verifier_set_statement_t(vcache[rel].V, t);
	ok = lin_verifier_verify_ctx(vcache[rel].V, proof, &used, ctx, ctxlen)
			&& used == len;
	polyvec_free(t);
	return ok;
}

void imp_shake128(uint8_t *out, size_t outlen, size_t n,
		const uint8_t *const in[], const size_t inlen[]) {
	shake128_state_t st;

	shake128_init(st);
	for (size_t i = 0; i < n; i++) {
		shake128_absorb(st, in[i], inlen[i]);
	}
	shake128_squeeze(st, out, outlen);
	shake128_clear(st);
}

void *imp_shake128_open(size_t n, const uint8_t *const in[],
		const size_t inlen[]) {
	shake128_state_ptr st = malloc(sizeof(shake128_state_struct));

	if (st == NULL) {
		abort();
	}
	shake128_init(st);
	for (size_t i = 0; i < n; i++) {
		shake128_absorb(st, in[i], inlen[i]);
	}
	return st;
}

void imp_shake128_read(void *st, uint8_t *out, size_t outlen) {
	shake128_squeeze((shake128_state_ptr) st, out, outlen);
}

void imp_shake128_close(void *st) {
	shake128_clear((shake128_state_ptr) st);
	free(st);
}

void imp_xof_poly(uint64_t out[IMP_DEG], const uint8_t seed[32], uint8_t i,
		uint8_t j) {
	static const uint8_t label[] = "improved/A";
	const uint64_t mask = (1ULL << 37) - 1;
	shake128_state_t st;
	uint8_t idx[2] = { i, j }, buf[5 * 64];
	int n = 0;

	shake128_init(st);
	shake128_absorb(st, label, sizeof(label) - 1);
	shake128_absorb(st, seed, 32);
	shake128_absorb(st, idx, 2);
	while (n < D) {
		shake128_squeeze(st, buf, sizeof(buf));
		for (size_t b = 0; b + 5 <= sizeof(buf) && n < D; b += 5) {
			uint64_t x = (uint64_t) buf[b] | (uint64_t) buf[b + 1] << 8
					| (uint64_t) buf[b + 2] << 16 | (uint64_t) buf[b + 3] << 24
					| (uint64_t) buf[b + 4] << 32;
			x &= mask;
			if (x < (uint64_t) IMP_Q) {
				out[n++] = x;
			}
		}
	}
	shake128_clear(st);
}
