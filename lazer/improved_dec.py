from math import sqrt
vname = "imp_dec"
# A trustee's proof of a batch of B = 64 partial decryptions for the improved
# scheme (src/improved/lnp.c, src/improved/scheme.cpp), for LaZer's
# lin-codegen.sage, stated over R_q = Z_q[X]/(X^256 + 1), q = 78029075837,
# k = 7. Witness w = (s_j, e_j, E'_0, ..., E'_{B-1}), 2k + B = 78 elements:
#
#   A s_j + e_j - b_j = 0                    (k = 7 rows: the published key)
#   <u_i, s_j> + E'_i - d_i = 0              (B rows, one per ciphertext)
#
# with ||(s_j, e_j)||_2 <= K/2 (KEY_L2SQ = 11498458, as lazer/improved_key.py)
# and ||E'_i||_2 <= B_E = 4870432825 = 26.99 sigma_f, sigma_f = 1.80475e8
# (params.sage --proofs lnp --no-return-codes: B_E = ceil(rho sigma_f), the
# exact l2 bound of the note's "Without LaBRADOR"). A batch of fewer than B is
# padded with u_i = 0, d_i = 0, E'_i = 0.
deg   = 256
mod   = 78029075837
dim   = (71, 78)
wpart = [list(range(14))] + [[14 + i] for i in range(64)]
# B_E as an integer: lin-codegen squares it for the proven bound, and a float
# square would round B_E^2 (65 bits).
wl2   = [sqrt(11498458)] + [4870432825] * 64
wbin  = [0] * 65
# LaZer's default target, a root Hermite factor of 1.0044, is about 102 bits
# core-SVP (lattice-estimator); 1.0036 gives 128 or more.
DELTA_TARGET = 1.0036
# The proof ring's degree: 128, not lin-codegen's default 64 (this file is
# loaded after lin-codegen sets d, so it overrides it; the script allows 64 or
# 128). LaZer proves ||x||_2 <= B by writing B^2 - ||x||_2^2 in binary in the
# coefficients of one ring element (int_binexp in src/int.c), so B^2 must stay
# below 2^d. B_E^2 = 2^64.36: with d = 64 the prover writes past the element
# and crashes; with d = 128 it fits. Integer(), as k = deg/d must be an integer.
d = Integer(128)
