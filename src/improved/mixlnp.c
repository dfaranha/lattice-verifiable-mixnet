/**
 * @file
 *
 * The LNP part of a mixer's proof (include/improved/mixlnp.h): LaZer's LNP
 * toolbox driven directly, as karuta-voting's shuffle does, because the
 * statement is quadratic (lin-codegen states linear relations only) and the
 * Ajtai commitment tA1 must be fixed before the challenges that define the
 * statement. abdlop_commit is deterministic in (s1, m, s2) and tA1 does not
 * depend on m, so imp_mix_commit computes tA1 with m = 0 and imp_mix_prove
 * recomputes it, with the same s2 (from s2seed), next to tB.
 *
 * The parameters lazer/improved_mix.h come from lazer/improved_mix.py through
 * the local copy lazer/codegen/lnp-tbox-codegen.sage (modulus pinned to
 * Q = p q', and karuta-voting's fix F1 to the extension rows).
 */

#include <stdlib.h>
#include <string.h>

#include "lazer.h"
#include "../../lazer/improved_mix.h"
#include "improved/lnp.h"
#include "improved/mixlnp.h"
#include "lnp_norms.h"

#define DD 		IMP_MIX_DEG
#define BT 		IMP_MIX_BATCH
#define NW 		IMP_MIX_NW
#define LAMC 	IMP_MIX_LAMC
/* s1 without LaZer's slack polynomials: w, mu_prev, mu_next. */
#define M1X 	(BT * NW + 2 * LAMC)
#define OFF_MUP (BT * NW)
#define OFF_MUN (BT * NW + LAMC)
/* Equations: one per slot and two per boundary commitment. */
#define NEQ 	(BT + 4)

#define P_ 		imp_mix
#define TBOX 	(imp_mix->tbox)

static const uint8_t ppseed[32] = "improved mix proof, LaZer tbox";
/* The length of an encoded tA1 (fixed: log2q - D bits per coefficient, and
 * the coder's end marker), measured once on zeros. */
static size_t ta1_len;
static size_t enc_ta1(uint8_t *out, polyvec_t tA1);
static polymat_t A1, A2prime, Bprime;
static int ready;

void imp_mix_setup(void) {
	polyring_srcptr Rq = TBOX->ring;

	if (ready) {
		return;
	}
	/* the generated parameters are those this file assumes */
	if (Rq->d != DD || TBOX->m1 - P_->Z != M1X || TBOX->l != BT + 1
			|| P_->Z != BT + 2 || P_->nbin != 0 || P_->nprime != 0) {
		abort();
	}
	polymat_alloc(A1, Rq, TBOX->kmsis, TBOX->m1);
	polymat_alloc(A2prime, Rq, TBOX->kmsis, TBOX->m2 - TBOX->kmsis);
	polymat_alloc(Bprime, Rq, TBOX->l + TBOX->lext, TBOX->m2 - TBOX->kmsis);
	abdlop_keygen(A1, A2prime, Bprime, ppseed, TBOX);
	{
		polyvec_t t;
		uint8_t *buf = calloc(1, (size_t) TBOX->kmsis * DD * 8 + 64);

		polyvec_alloc(t, Rq, TBOX->kmsis);
		polyvec_set_zero(t);
		ta1_len = enc_ta1(buf, t);
		polyvec_free(t);
		free(buf);
	}
	ready = 1;
}

/* The bit widths of the encoding, as src/lnp.c's _lnp_tbox_encproof. */
static unsigned log2q_(void) {
	return TBOX->ring->log2q;
}

static unsigned dcomp_D(void) {
	return P_->quad_eval->quad_many->dcompress->D;
}


size_t imp_mix_ta1_bytes(void) {
	return ta1_len;
}

size_t imp_mix_proof_estimate(void) {
	return P_->prooflen;
}

size_t imp_mix_proof_max(void) {
	/* the codegen's estimate, with room: the Gaussian parts vary */
	return imp_mix_ta1_bytes() + 2 * P_->prooflen + 4096;
}

/*----------------------------------------------------------------------------*/
/* One batch as LaZer polynomials                                             */
/*----------------------------------------------------------------------------*/

typedef struct {
	polyvec_t s1, s2, m, tA1, tA2, tB, h, z1, z21, hint, z3, z4;
	poly_t c;
} batch_t;

static void batch_alloc(batch_t *b) {
	polyring_srcptr Rq = TBOX->ring;

	polyvec_alloc(b->s1, Rq, TBOX->m1);
	polyvec_alloc(b->s2, Rq, TBOX->m2);
	polyvec_alloc(b->m, Rq, TBOX->l + TBOX->lext);
	polyvec_alloc(b->tA1, Rq, TBOX->kmsis);
	polyvec_alloc(b->tA2, Rq, TBOX->kmsis);
	polyvec_alloc(b->tB, Rq, TBOX->l + TBOX->lext);
	polyvec_alloc(b->h, Rq, P_->quad_eval->lambda / 2);
	polyvec_alloc(b->z1, Rq, TBOX->m1);
	polyvec_alloc(b->z21, Rq, TBOX->m2 - TBOX->kmsis);
	polyvec_alloc(b->hint, Rq, TBOX->kmsis);
	polyvec_alloc(b->z3, Rq, 256 / DD);
	polyvec_alloc(b->z4, Rq, 256 / DD);
	poly_alloc(b->c, Rq);
	polyvec_set_zero(b->s1);
	polyvec_set_zero(b->m);
	polyvec_set_zero(b->z4);
}

static void batch_free(batch_t *b) {
	/* the witness and s2 are secret */
	polyvec_set_zero(b->s1);
	polyvec_set_zero(b->s2);
	polyvec_set_zero(b->m);
	polyvec_free(b->s1);
	polyvec_free(b->s2);
	polyvec_free(b->m);
	polyvec_free(b->tA1);
	polyvec_free(b->tA2);
	polyvec_free(b->tB);
	polyvec_free(b->h);
	polyvec_free(b->z1);
	polyvec_free(b->z21);
	polyvec_free(b->hint);
	polyvec_free(b->z3);
	polyvec_free(b->z4);
	poly_free(b->c);
}

/* The element of R with coefficients a (int64_t, |a_i| < 2^62). */
static void set_poly(poly_ptr r, const int64_t *a) {
	poly_set_coeffvec_i64(r, a);
}

/* The element q' a of R, a in [0, p) coefficient-wise: centred mod Q. */
static void set_scaled(poly_ptr r, const int64_t *a) {
	const __int128 Q = (__int128) IMP_Q * IMP_MIX_QP;
	int64_t t[DD];

	for (int i = 0; i < DD; i++) {
		__int128 x = ((__int128) a[i] % IMP_Q + IMP_Q) % IMP_Q * IMP_MIX_QP;
		if (x > Q / 2) {
			x -= Q;
		}
		t[i] = (int64_t) x;
	}
	poly_set_coeffvec_i64(r, t);
}

/* -q' a. */
static void set_scaled_neg(poly_ptr r, const int64_t *a) {
	int64_t t[DD];

	for (int i = 0; i < DD; i++) {
		int64_t x = ((a[i] % IMP_Q) + IMP_Q) % IMP_Q;
		t[i] = x == 0 ? 0 : IMP_Q - x;
	}
	set_scaled(r, t);
}

/* The rows of the exact-norm statement i select (offset, n) of s1. */
static unsigned es_off(unsigned i) {
	return i < BT ? i * NW : (i == BT ? OFF_MUP : OFF_MUN);
}

/* The witness: s1 (with the binary expansion of each B_i^2 - ||v_i||^2 in
 * LaZer's slack polynomials), m = P (or 0), s2 from s2seed. 0 if a norm is
 * over its bound. */
static int batch_witness(batch_t *b, const int64_t *w, const int64_t *mu_prev,
		const int64_t *mu_next, const int64_t *P, const uint8_t s2seed[32]) {
	polyring_srcptr Rq = TBOX->ring;
	INT_T(lo, Rq->q->nlimbs);
	INT_T(hi, Rq->q->nlimbs);
	int ok = 1;

	polyvec_set_zero(b->s1);
	polyvec_set_zero(b->m);
	for (unsigned e = 0; e < BT * NW; e++) {
		set_poly(polyvec_get_elem(b->s1, e), w + (size_t) e * DD);
	}
	for (unsigned e = 0; e < LAMC; e++) {
		set_poly(polyvec_get_elem(b->s1, OFF_MUP + e), mu_prev + (size_t) e * DD);
		set_poly(polyvec_get_elem(b->s1, OFF_MUN + e), mu_next + (size_t) e * DD);
	}
	if (P != NULL) {
		for (unsigned e = 0; e < BT + 1; e++) {
			set_poly(polyvec_get_elem(b->m, e), P + (size_t) e * DD);
		}
	}
	for (unsigned z = 0; z < P_->Z; z++) {
		INT_T(l2sqr, 2 * Rq->q->nlimbs);
		INT_T(slack, 2 * Rq->q->nlimbs);
		polyvec_t v;

		polyvec_get_subvec(v, b->s1, es_off(z), P_->n[z], 1);
		polyvec_l2sqr(l2sqr, v);
		int_set(slack, P_->l2Bsqr[z]);
		int_sub(slack, slack, l2sqr);
		if (int_sgn(slack) < 0) {
			ok = 0;
			int_set_i64(slack, 0);
		}
		int_binexp(polyvec_get_elem(b->s1, M1X + z), NULL, slack);
	}
	int_set_i64(lo, -TBOX->nu);
	int_set_i64(hi, TBOX->nu);
	polyvec_urandom_bnd(b->s2, lo, hi, s2seed, 0);
	return ok;
}

/*----------------------------------------------------------------------------*/
/* The statement                                                              */
/*----------------------------------------------------------------------------*/

typedef struct {
	spolymat_t R2v[NEQ];
	spolymat_ptr R2[NEQ];
	spolyvec_t r1v[NEQ];
	spolyvec_ptr r1[NEQ];
	poly_t r0v[NEQ];
	poly_ptr r0[NEQ];
	/* Es[i] is a view into one band matrix (NW rows, 2 M1X columns, the
	 * identity at columns M1X .. M1X + NW - 1): LaZer takes each norm's
	 * selection as a dense n_i x m1 matrix, and B of them would take 1 GB */
	polymat_t band;
	polymat_t Esv[BT + 2];
	polymat_ptr Es[BT + 2], Em[BT + 2];
	/* an array of NULLs, not NULL: the verifier indexes it */
	polyvec_ptr v[BT + 2];
} stmt_t;

/* Positions in LaZer's vector (s1, sigma(s1), m, sigma(m)), where s1 has the
 * Z slack polynomials after the first M1X elements. */
static unsigned pos_s1(unsigned e) {
	return 2 * e;
}

static unsigned pos_m(unsigned e) {
	return 2 * (TBOX->m1 + e);
}

static void stmt_build(stmt_t *st, const imp_mix_stmt *in) {
	polyring_srcptr Rq = TBOX->ring;
	const unsigned n = 2 * (TBOX->m1 + P_->quad_eval->quad_many->l);
	int64_t one[DD];

	memset(one, 0, sizeof(one));
	one[0] = 1;
	for (unsigned e = 0; e < NEQ; e++) {
		st->R2[e] = NULL;
		spolyvec_alloc(st->r1v[e], Rq, n, n);
		st->r1[e] = st->r1v[e];
		poly_alloc(st->r0v[e], Rq);
		st->r0[e] = st->r0v[e];
		poly_set_zero(st->r0v[e]);
	}
	/* the slots */
	for (unsigned k = 0; k < BT; k++) {
		spolyvec_ptr r1 = st->r1[k];

		spolyvec_set_empty(r1);
		if (in->real[k]) {
			spolymat_ptr R2 = st->R2v[k];

			spolymat_alloc(R2, Rq, n, n, 2 * NW);
			spolymat_set_empty(R2);
			for (unsigned j = 0; j < NW; j++) {
				unsigned e = k * NW + j;
				/* -q' G_j m[k] w_{k,j}, -q' H_j m[k] sigma(w_{k,j}) */
				set_scaled_neg(spolymat_insert_elem(R2, pos_s1(e), pos_m(k)),
						in->G + (size_t) j * DD);
				set_scaled_neg(spolymat_insert_elem(R2, pos_s1(e) + 1, pos_m(k)),
						in->H + (size_t) j * DD);
			}
			R2->sorted = 0;
			spolymat_sort(R2);
			st->R2[k] = R2;
			/* q' a_k m[k] + q' m[k+1] */
			set_scaled(spolyvec_insert_elem(r1, pos_m(k)), in->a + (size_t) k * DD);
			set_scaled(spolyvec_insert_elem(r1, pos_m(k + 1)), one);
		} else {
			/* q' (m[k+1] - m[k]) */
			set_scaled_neg(spolyvec_insert_elem(r1, pos_m(k)), one);
			set_scaled(spolyvec_insert_elem(r1, pos_m(k + 1)), one);
		}
		r1->sorted = 0;
		spolyvec_sort(r1);
	}
	/* the boundary commitments: <ac, mu> = C[0], <bc, mu> + P = C[1] */
	for (unsigned side = 0; side < 2; side++) {
		const unsigned off = side == 0 ? OFF_MUP : OFF_MUN;
		const unsigned pm = side == 0 ? 0 : BT;
		const int64_t *C = side == 0 ? in->Cprev : in->Cnext;
		spolyvec_ptr ra = st->r1[BT + 2 * side];
		spolyvec_ptr rb = st->r1[BT + 2 * side + 1];

		spolyvec_set_empty(ra);
		spolyvec_set_empty(rb);
		for (unsigned j = 0; j < LAMC; j++) {
			set_scaled(spolyvec_insert_elem(ra, pos_s1(off + j)), in->ac + (size_t) j * DD);
			set_scaled(spolyvec_insert_elem(rb, pos_s1(off + j)), in->bc + (size_t) j * DD);
		}
		set_scaled(spolyvec_insert_elem(rb, pos_m(pm)), one);
		ra->sorted = 0;
		rb->sorted = 0;
		spolyvec_sort(ra);
		spolyvec_sort(rb);
		set_scaled_neg(st->r0[BT + 2 * side], C);
		set_scaled_neg(st->r0[BT + 2 * side + 1], C + DD);
	}
	/* the exact norms: Es[i] selects (es_off(i), n[i]) of s1; its entry
	 * (r, c) is band (r, M1X - es_off(i) + c), 1 iff c = es_off(i) + r */
	polymat_alloc(st->band, Rq, NW, 2 * M1X);
	polymat_set_zero(st->band);
	for (unsigned r = 0; r < NW; r++) {
		poly_set_one(polymat_get_elem(st->band, r, M1X + r));
	}
	for (unsigned i = 0; i < P_->Z; i++) {
		polymat_get_submat(st->Esv[i], st->band, 0, M1X - es_off(i), P_->n[i],
				M1X, 1, 1);
		st->Es[i] = st->Esv[i];
		st->Em[i] = NULL;
		st->v[i] = NULL;
	}
}

static void stmt_clear(stmt_t *st) {
	const unsigned n = 2 * (TBOX->m1 + P_->quad_eval->quad_many->l);

	for (unsigned e = 0; e < NEQ; e++) {
		/* LaZer's prover and verifier set the dimensions and the capacity
		 * (nelems_max) of the input equations to those of their own,
		 * larger, accumulators, without growing them; the free must see the
		 * capacity they were allocated with */
		if (st->R2[e] != NULL) {
			st->R2[e]->nrows = n;
			st->R2[e]->ncols = n;
			st->R2[e]->nelems_max = 2 * NW;
			spolymat_free(st->R2[e]);
		}
		st->r1v[e]->nelems_max = n;
		spolyvec_free(st->r1v[e]);
		poly_free(st->r0v[e]);
	}
	polymat_free(st->band);
}

/*----------------------------------------------------------------------------*/
/* Encoding, as src/lnp.c's _lnp_tbox_encproof (without z4: no approximate   */
/* infinity-norm proof), with tA1 in a part of its own, first                 */
/*----------------------------------------------------------------------------*/

static size_t enc_ta1(uint8_t *out, polyvec_t tA1) {
	coder_state_t cs;
	INT_T(mod, TBOX->ring->q->nlimbs);

	coder_enc_begin(cs, out);
	int_set_one(mod);
	int_lshift(mod, mod, log2q_() - dcomp_D());
	polyvec_fromcrt(tA1);
	polyvec_mod(tA1, tA1);
	polyvec_redp(tA1, tA1);
	coder_enc_urandom3(cs, tA1, mod, log2q_() - dcomp_D());
	coder_enc_end(cs);
	return coder_get_offset(cs) / 8;
}

static int dec_ta1(polyvec_t tA1, const uint8_t *in) {
	coder_state_t cs;
	INT_T(mod, TBOX->ring->q->nlimbs);
	int rc;

	coder_dec_begin(cs, in);
	int_set_one(mod);
	int_lshift(mod, mod, log2q_() - dcomp_D());
	rc = coder_dec_urandom3(cs, tA1, mod, log2q_() - dcomp_D());
	if (rc != 0 || coder_dec_end(cs) != 1) {
		return 0;
	}
	return coder_get_offset(cs) / 8 == imp_mix_ta1_bytes();
}

static size_t enc_rest(uint8_t *out, batch_t *b) {
	polyring_srcptr Rq = TBOX->ring;
	int_srcptr q = Rq->q;
	const unsigned log2omega = P_->quad_eval->quad_many->log2omega;
	const int64_t omega = P_->quad_eval->quad_many->omega;
	coder_state_t cs;
	INTVEC_T(coeffs, DD, q->nlimbs);
	INT_T(mod, q->nlimbs);

	coder_enc_begin(cs, out);
	polyvec_fromcrt(b->tB);
	polyvec_mod(b->tB, b->tB);
	polyvec_redp(b->tB, b->tB);
	coder_enc_urandom3(cs, b->tB, q, log2q_());
	polyvec_fromcrt(b->h);
	polyvec_mod(b->h, b->h);
	polyvec_redp(b->h, b->h);
	coder_enc_urandom3(cs, b->h, q, log2q_());
	int_set_i64(mod, 2 * omega + 1);
	poly_fromcrt(b->c);
	intvec_set(coeffs, poly_get_coeffvec(b->c));
	intvec_redp(coeffs, coeffs, mod);
	coder_enc_urandom(cs, coeffs, mod, log2omega);
	coder_enc_ghint3(cs, b->hint);
	polyvec_fromcrt(b->z1);
	polyvec_fromcrt(b->z21);
	polyvec_fromcrt(b->z3);
	polyvec_mod(b->z1, b->z1);
	polyvec_mod(b->z21, b->z21);
	polyvec_mod(b->z3, b->z3);
	polyvec_redc(b->z1, b->z1);
	polyvec_redc(b->z21, b->z21);
	polyvec_redc(b->z3, b->z3);
	coder_enc_grandom3(cs, b->z1, P_->quad_eval->quad_many->log2stdev1);
	coder_enc_grandom3(cs, b->z21, P_->quad_eval->quad_many->log2stdev2);
	coder_enc_grandom3(cs, b->z3, P_->log2stdev3);
	coder_enc_end(cs);
	return coder_get_offset(cs) / 8;
}

/* Decode the rest from in (padded with zeros by the caller past len); the
 * number of bytes it used in *used. */
static int dec_rest(batch_t *b, const uint8_t *in, size_t *used) {
	polyring_srcptr Rq = TBOX->ring;
	int_srcptr q = Rq->q;
	const unsigned log2omega = P_->quad_eval->quad_many->log2omega;
	const int64_t omega = P_->quad_eval->quad_many->omega;
	coder_state_t cs;
	INT_T(mod, q->nlimbs);

	coder_dec_begin(cs, in);
	if (coder_dec_urandom3(cs, b->tB, q, log2q_()) != 0) {
		return 0;
	}
	if (coder_dec_urandom3(cs, b->h, q, log2q_()) != 0) {
		return 0;
	}
	int_set_i64(mod, 2 * omega + 1);
	if (coder_dec_urandom2(cs, b->c, mod, log2omega) != 0) {
		return 0;
	}
	intvec_redc(poly_get_coeffvec(b->c), poly_get_coeffvec(b->c), mod);
	coder_dec_ghint3(cs, b->hint);
	coder_dec_grandom3(cs, b->z1, P_->quad_eval->quad_many->log2stdev1);
	coder_dec_grandom3(cs, b->z21, P_->quad_eval->quad_many->log2stdev2);
	coder_dec_grandom3(cs, b->z3, P_->log2stdev3);
	if (coder_dec_end(cs) != 1) {
		return 0;
	}
	*used = coder_get_offset(cs) / 8;
	return 1;
}

/*----------------------------------------------------------------------------*/
/* Prove and verify                                                           */
/*----------------------------------------------------------------------------*/

/* Proofs the mixer makes before giving up: 2^-3 per failure, so 43 in a
 * row happen with probability below 2^-128. */
#define IMP_MIX_PROVE_TRIES 43

int imp_mix_commit(uint8_t *ta1, const int64_t *w, const int64_t *mu_prev,
		const int64_t *mu_next, const uint8_t s2seed[32]) {
	batch_t b;
	int ok;

	batch_alloc(&b);
	ok = batch_witness(&b, w, mu_prev, mu_next, NULL, s2seed);
	if (ok) {
		abdlop_commit(b.tA1, b.tA2, b.tB, b.s1, b.m, b.s2, A1, A2prime,
				Bprime, TBOX);
		ok = enc_ta1(ta1, b.tA1) == imp_mix_ta1_bytes();
	}
	batch_free(&b);
	return ok;
}

int imp_mix_prove(uint8_t *proof, size_t *len, const int64_t *w,
		const int64_t *mu_prev, const int64_t *mu_next, const int64_t *P,
		const uint8_t s2seed[32], const imp_mix_stmt *in, const uint8_t hash[32],
		int check) {
	batch_t b;
	stmt_t st;
	uint8_t h[32], seed[32];
	size_t n1;

	batch_alloc(&b);
	if (!batch_witness(&b, w, mu_prev, mu_next, P, s2seed)) {
		batch_free(&b);
		return 0;
	}
	abdlop_commit(b.tA1, b.tA2, b.tB, b.s1, b.m, b.s2, A1, A2prime, Bprime,
			TBOX);
	stmt_build(&st, in);
	/* As in lnp.c's imp_prove: LaZer's toolbox proof is complete only with
	 * probability 1 - 2^-3 (the codegen's "correctness error" line), and
	 * lnp_tbox_prove does not report a proof that fails. The prover checks
	 * its own with the part of the public verifier that can fail
	 * (imp_lnp_norms_ok) and draws a fresh masking seed until it passes; the
	 * commitments (tA1, published before the challenges, and tB) stay as
	 * they are. */
	int ok = 0;
	for (int k = 0; k < IMP_MIX_PROVE_TRIES && !ok; k++) {
		memcpy(h, hash, 32);
		abdlop_hashcomm(h, b.tA1, b.tB, TBOX);
		bytes_urandom(seed, sizeof(seed));
		lnp_tbox_prove(h, b.tB, b.h, b.c, b.z1, b.z21, b.hint, b.z3, b.z4, b.s1,
				b.m, b.s2, b.tA2, A1, A2prime, Bprime, st.R2, st.r1, NEQ, NULL, NULL,
				NULL, 0, st.Es, st.Em, st.v, NULL, NULL, NULL, NULL, NULL, NULL, seed,
				P_);
		n1 = enc_ta1(proof, b.tA1);
		*len = n1 + enc_rest(proof + n1, &b);
		/* enc_rest left z1 and z3 centred as encoded; z4 is not used. */
		ok = *len <= imp_mix_proof_max()
				&& (!check || imp_lnp_norms_ok(P_, b.z1, b.z3, b.z4));
#ifdef IMP_CHECK_NORMS
		if (check) {
			imp_lnp_norms_agree(ok, imp_mix_verify(proof, *len, in, hash));
		}
#endif
	}
	stmt_clear(&st);
	batch_free(&b);
	return ok;
}

int imp_mix_verify(const uint8_t *proof, size_t len, const imp_mix_stmt *in,
		const uint8_t hash[32]) {
	const size_t n1 = imp_mix_ta1_bytes(), max = imp_mix_proof_max();
	uint8_t *buf;
	batch_t b;
	stmt_t st;
	uint8_t h[32];
	size_t used = 0;
	int ok;

	if (len <= n1 || len > max) {
		return 0;
	}
	/* LaZer's decoder does not know the length: give it zeros past the end,
	 * and then require that it used exactly len bytes */
	buf = calloc(1, max + 4096);
	if (buf == NULL) {
		abort();
	}
	memcpy(buf, proof, len);
	batch_alloc(&b);
	ok = dec_ta1(b.tA1, buf) && dec_rest(&b, buf + n1, &used) && n1 + used == len;
	free(buf);
	if (!ok) {
		batch_free(&b);
		return 0;
	}
	/* reduce, as src/lnp.c's lnp_verifier_verify */
	polyvec_mod(b.h, b.h);
	polyvec_redc(b.h, b.h);
	poly_mod(b.c, b.c);
	poly_redc(b.c, b.c);
	polyvec_mod(b.z1, b.z1);
	polyvec_redc(b.z1, b.z1);
	polyvec_mod(b.z21, b.z21);
	polyvec_redc(b.z21, b.z21);
	polyvec_mod(b.z3, b.z3);
	polyvec_redc(b.z3, b.z3);
	stmt_build(&st, in);
	memcpy(h, hash, 32);
	abdlop_hashcomm(h, b.tA1, b.tB, TBOX);
	ok = lnp_tbox_verify(h, b.h, b.c, b.z1, b.z21, b.hint, b.z3, b.z4, b.tA1,
			b.tB, A1, A2prime, Bprime, st.R2, st.r1, st.r0, NEQ, NULL, NULL, NULL,
			0, st.Es, st.Em, st.v, NULL, NULL, NULL, NULL, NULL, NULL, P_);
	stmt_clear(&st);
	batch_free(&b);
	return ok == 1;
}
