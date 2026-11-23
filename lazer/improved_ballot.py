from math import sqrt
vname = "imp_ballot"
# The voter's ballot proof for the improved scheme (src/improved/lnp.c), for
# LaZer's lin-codegen.sage, stated over R_q = Z_q[X]/(X^256 + 1) itself, q =
# 78029075837, k = 7; lin-codegen lowers it to LaZer's degree-64 ring. With
# witness w = (r2 (k), r1 (k), r0, m, m', u'), 2k + 4 = 18 elements:
#
#   A^T r2 + r1 - u = 0                      (k rows)
#   <b, r2> + r0 + Delta m - v = 0           (1 row), Delta = round(q/2)
#   m - u' = 0
#   X^(256 - ncand) m - m' = 0
#
# with ||(r2, r1, r0)||_2 <= R1, m and m' binary and ||u'||_2 <= 1: a binary
# m equal to a u' of norm at most 1 is 0 or X^j, and X^(256 - ncand) X^j is
# binary only for j < ncand (negacyclic wrap), so m is a vote for one of the
# first ncand candidates or blank. ncand is a coefficient of the statement,
# set at run time. (r2, r1, r0) is drawn from D_{sigma_r}, sigma_r = 4.7322,
# and drawn again past ||r||_2^2 > RAND_L2SQ = 141774 = floor(R1^2), R1 =
# e^(1/4) sigma_r sqrt((2k + 1) N) = 376.53.
deg   = 256
mod   = 78029075837
dim   = (10, 18)
wpart = [list(range(15)), [15, 16], [17]]
wl2   = [sqrt(141774), 0, 1]
wbin  = [0, 1, 0]
# LaZer's default target, a root Hermite factor of 1.0044, is about 102 bits
# core-SVP (lattice-estimator); 1.0036 gives 128 or more.
DELTA_TARGET = 1.0036
