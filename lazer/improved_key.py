from math import sqrt
vname = "imp_key"
# A trustee's key proof for the improved scheme (src/improved/lnp.c), for
# LaZer's lin-codegen.sage, stated over R_q = Z_q[X]/(X^256 + 1) itself, q the
# scheme's prime 78029075837 = 2^36.18 (params.sage --proofs lnp
# --no-return-codes, k = 7); lin-codegen lowers it to LaZer's degree-64 ring.
# Witness w = (s_j, e_j), 2k = 14 elements:
#
#   A s_j + e_j - b_j = 0                    (k = 7 rows)
#
# with ||(s_j, e_j)||_2 <= K/2. The shares are drawn from D_{sigma_s/2},
# sigma_s = 107.073, and drawn again past ||(s_j, e_j)||_2^2 > KEY_L2SQ =
# 11498458 = floor((K/2)^2), K = 1.058 sqrt(2 k N) sigma_s = 6781.88.
deg   = 256
mod   = 78029075837
dim   = (7, 14)
wpart = [list(range(14))]
wl2   = [sqrt(11498458)]
wbin  = [0]
# LaZer's default target, a root Hermite factor of 1.0044, is about 102 bits
# core-SVP (lattice-estimator); 1.0036 gives 128 or more.
DELTA_TARGET = 1.0036
