from math import sqrt
vname = "lvm_ballot"
# The voter's proof of a well-formed ballot (src/ballot_proof.c), for LaZer's
# lin-codegen.sage, stated over LaZer's own ring R_64 = Z_q[Y]/(Y^64 + 1), q the
# BGV modulus (the prime 1428664771320348673 = 2^60.31). R_q of degree 4096 is
# R_64[X]/(X^64 - Y), an element a being sum_k X^k a_k(Y); a vote for candidate
# j is X^(64 j) = Y^j, in piece 0 alone. With p = 2 and witness
# w = (r_0..r_63, e1_0..e1_63, e2_0..e2_63, m, m', u'):
#
#   u_k = (a r)_k + 2 e1_k                   for k < 64
#   v_k = (b r)_k + 2 e2_k + [k = 0] m       for k < 64
#   0   = m - u'
#   0   = Y^(64 - NCAND) m - m'
#
# with (r, e1, e2) short, m and m' binary and ||u'|| <= 1, so that m is Y^j or
# 0, a vote for one candidate or none. The last row bounds j: R_64 is
# negacyclic, so Y^(64 - NCAND) Y^j is Y^(64 - NCAND + j), binary, when
# j < NCAND, and -Y^(j - NCAND), not binary, when j >= NCAND. NCAND is a
# coefficient of A, set at run time; the parameters here do not depend on it.
deg   = 64
mod   = 1428664771320348673
dim   = (130, 195)
wpart = [list(range(192)), [192, 193], [194]]
# (r, e1, e2) is drawn from D_sigma, sigma = SIGMA_R = 4.7792, and drawn again
# past ||(r, e1, e2)||^2 > RAND_L2SQ = 462672 = floor(R1^2), R1 = e^(1/4) sigma
# sqrt(3 * 4096) = 680.2, or a coefficient past RAND_INF = 121
# (include/common.h, scripts/flooding_params.py).
wl2   = [sqrt(462672), 0, 1]
wbin  = [0, 1, 0]
wlinf = 121
# LaZer's default target, a root Hermite factor of 1.0044, is about 102 bits
# core-SVP (lattice-estimator); 1.0036 gives 128 or more.
DELTA_TARGET = 1.0036
