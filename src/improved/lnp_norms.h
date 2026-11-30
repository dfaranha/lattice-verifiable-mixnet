/**
 * @file
 *
 * The part of LaZer's toolbox verifier that an honest proof can fail, for the
 * provers in lnp.c and mixlnp.c (see imp_lnp_norms_ok in lnp.c).
 */

#ifndef IMPROVED_LNP_NORMS_H
#define IMPROVED_LNP_NORMS_H

#include "lazer.h"

/* Whether the masked openings z1, z3 and z4 of a proof are within the
 * verifier's bounds; they must be centred as lnp_tbox_encproof leaves them. */
int imp_lnp_norms_ok(const lnp_tbox_params_struct *params, polyvec_t z1,
		polyvec_t z3, polyvec_t z4);

#ifdef IMP_CHECK_NORMS
/* Validation builds: aborts if the norm checks and the verifier disagree. */
void imp_lnp_norms_agree(int norms, int verifier);
extern unsigned long imp_lnp_norms_checked, imp_lnp_norms_rejected;
#endif

#endif
