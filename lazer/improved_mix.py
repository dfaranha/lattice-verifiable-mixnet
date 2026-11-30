from math import sqrt
name = "imp_mix"
# A mixer's proof for one batch of Bt = 16 outputs of the improved scheme
# (src/improved/mix.cpp, src/improved/mixlnp.c; PLAN-IMPROVED.md, "Stage 3:
# design"), for lazer/codegen/lnp-tbox-codegen.sage, LaZer's LNP toolbox
# driven directly (quadratic relations; lin-codegen states only linear ones).
#
# Proof ring Z_Q[Y]/(Y^128 + 1), Q = p q', p = 78029075837 (the scheme's
# modulus), q' = 66293; both are 5 mod 8. Every relation mod p is proven as
# q' times it mod Q. Witness:
#   s1 = (w_1 .. w_Bt, mu_prev, mu_next): w_i the re-encryption randomness r'_i
#        (15 elements of R_p of degree 256 = 30 of degree 128), mu the
#        ternary randomness (17 elements) of the boundary commitments;
#   m  = (P^(tau)_0 .. P^(tau)_Bt for tau < 7, g_1 .. g_4): the running products
#        of the 7 repetitions of the note's shuffle argument over Z_p, each a
#        constant ring element (branch improved-zq, PLAN-IMPROVED.md,
#        "improved-zq: the note's shuffle argument"), and the 4 garbage
#        elements of the fold of the constant-coefficient constraints into
#        full ring equations; arbitrary mod p.
# Norms: ||w_i||_2^2 <= RAND_L2SQ = 141774 = floor(R1^2) for each output,
# ||mu||_2^2 <= 17 * 128 (always true for a ternary mu).
# The quadratic equations (the folded products and constancy constraints, the
# padded slots and the openings of the boundary commitments) are full ring
# equations of the caller's; the codegen only needs the sizes.
d = 128
p = 78029075837
qp = 66293
q_fixed = p * qp
log2q = 53          # replaced by log2(q_fixed) in the codegen (q_fixed set)
Bt = 16             # outputs per proof (IMP_MIX_BATCH)
lamc = 17           # ring elements of mu (MLWE(15, 2) at p, plus the 2 rows)
k = 256 // d
m1 = Bt * 15 * k + 2 * lamc
T = 7               # repetitions (IMP_MIX_T)
Kev = 4             # folded rows (IMP_MIX_KEV)
l = T * (Bt + 1) + Kev
n = [15 * k] * Bt + [lamc, lamc]
B = [sqrt(141774)] * Bt + [sqrt(lamc * d)] * 2
alpha = sqrt(Bt * 141774 + 2 * lamc * d)
nbin = 0
nprime = 0
Bprime = 0
# LaZer's default target, a root Hermite factor of 1.0044, is about 102 bits
# core-SVP; 1.0036 gives 128 or more.
DELTA_TARGET = 1.0036
