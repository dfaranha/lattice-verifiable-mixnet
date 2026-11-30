# Plan: the improved [ABGS23] scheme, plain-LNP stack (branch `improved`)

*2026-11-23. Branch `improved`, off `flooding` (d3ed063). Implements the design note
`pq-evoting-sok/improved-scheme/improved-scheme.pdf` (and its `params.sage`), which the SoK only
estimates so far. `flooding` stays as the "[ABGS23] with flooding" data point; this branch is a
different scheme.*

## Scope (decided 2026-11-23)

- **The plain-LNP server-proof stack** of the note ("Without LaBRADOR", `params.sage --proofs lnp`):
  every proof is a LaZer LNP proof, as the other codebases' ballot proofs. The batched
  LaBRADOR stack is left for later: it needs LaBRADOR at a 44-48-bit proof modulus, and the note
  says LaZer's LaBRADOR supports 2^38 today (its "What remains", item 2).
- **No signatures and no return codes** in the main comparison: no other codebase in the SoK
  has them. They can be added and measured separately.
- 4 mix servers and 4 decryption servers, 8 candidates as elsewhere; parameters for
  V_max = 200 000 as in the note, so the same parameters serve every benchmark size.

## Parameters (`params.sage --proofs lnp --no-return-codes`, results/params_no_rc.md)

| symbol | value |
|---|---|
| N, k | 256, 7 (MLWE dimension 1792) |
| q | 78029075837 = 2^36.18, q = 5 mod 8 (X^256 + 1 splits into 2 factors) |
| sigma_s | 107.073 (key; shares sigma_s / 2) |
| sigma_r | 4.7322 (randomness of encryptions and re-encryptions) |
| sigma_f | 1.80475e8 = 2^27.43 (flooding) |
| B_E | 4870432825 = 26.99 sigma_f, exact l2 bound on E' |
| R1, R, K | 376.53, 1882.65 = 5 R1, 6781.9 |
| rounding | none (LNP stack) |
| correctness | 2KR + R + 4 B_E <= q/4 |
| security | 155.3 bits (key, randomness, virtual shares), 161.5 (fresh ciphertext), core-SVP |
| sizes per ballot | voter 9.26 + 33.24 KB; per mixer 9.26 + 11.11 KB; per decryption server 1.16 + 2.85 KB; key proof 34.32 KB per server, once |

## Stages

| # | Stage | Work |
|---|---|---|
| 1 | Encryption, keys, ballots **(done, see below)** | MLWE arithmetic for N = 256 and this q; key generation without a dealer (commit to H(b_j), reveal b_j, LNP proof of b_j = A s_j + e_j with norm <= K/2); voter encryption with Gaussian randomness rejected at R1; the LaZer ballot proof (exact l2 on r, binary m), bound to (eid, voter, u, v) |
| 2 | Decryption **(done, see below)** | E' from a PRF keyed per server, rejected at ||E'||_2 <= B_E; partial decryptions; LNP proofs in batches of 64 (share relation, its norm, the decryption equation, exact l2 on E'); combining and decoding |
| 3 | Mixing **(done, see below)** | re-encryption with LNP exact-l2 bounds; the grand-product shuffle argument over Z_q (7 repetitions, ciphertexts compressed to scalars, running products); batches of 64 |
| 4 | Tests and measurements **(done 2026-11-24)** | 1000 votes on alice at `3649805`: 42 of 42 checks at 64, 256 and 1000 votes; 156.4 KiB (160.1 KB) a vote, 1 h 5 min, 2.47 GB; details in ~/projects/mixnets/BENCHMARKS.md, "2026-11-24: the SoK's improved scheme, implemented" |

## Stage 1: done (2026-11-23)

`make improved` (`make CONFIG="-DMSGS=... -DNCAND=..." improved`), a binary of its own:
`src/improved/{rq,scheme,lnp,improved}.*`, `include/improved/`, LaZer parameters
`lazer/improved_{key,ballot}.{py,h,log}` (lin-codegen, `DELTA_TARGET = 1.0036`).

- R_q: CRT to two 62-bit NTT primes (q = 5 mod 8 has no NTT), tested against schoolbook and GMP.
  A = SHAKE128("improved/A" || rho || i || j), 37-bit rejection. Ring elements packed in base q,
  1158 B each.
- Parameters from `params.sage` (`scheme(k = 7, ks = 32)`, `--proofs lnp --no-return-codes`) at full
  precision; proven bounds KEY_L2SQ = floor((K/2)^2) = 11498458, RAND_L2SQ = floor(R1^2) = 141774.
  The note's "2k + 1 = 13" is for k = 6: here r has 15 ring elements (R1 = e^(1/4) sigma_r sqrt(15 N)).
- Ballot proof: one LNP statement over R_q (lowered by lin-codegen to degree 64), witness
  (r2, r1, r0, m, m', u'), rows u, v, m - u' = 0, X^(256 - NCAND) m - m' = 0; m, m' binary,
  ||u'||_2 <= 1: m is X^j for j < NCAND or blank (the vote for candidate j sets bit j).
  Context: (eid, voter). Key proof context: (eid, trustee); H(b_j) bound to (eid, j).
- Sizes at 128-bit LNP (DELTA 1.0036): ballot proof 35.9 KB measured (lin-codegen 36.34 KiB bound),
  key proof 36.1 KB (36.39 KiB); the note's 33.24 / 34.32 KB are lin-codegen at LaZer's default
  DELTA 1.0044 (~102 bits) without the one-hot rows (reproduced: 32.46 / 33.52 KiB; at 1.0036 the
  note's ballot relation is 34.69 KiB, so one-hot costs 1.65 KiB). Ciphertext 9264 B.
- Decryption with the whole key (testing only), tally checked. Stage 2 replaces it.

## Stage 2: done (2026-11-24)

Threshold decryption with flooding, in the same binary: `src/improved/flood.cpp` (PRF and sampler),
`dec_*`, `partial_decrypt`, `combine` in `src/improved/scheme.cpp`, LaZer parameters
`lazer/improved_dec.{py,h,log}`. Whole-key `decrypt` stays as the test oracle only.

- sigma_f = 180475451.60137343 and B_E = 4870432825 from `params.sage` (`scheme(k = 7, ks = 32)`,
  lnp stack, no return codes) at full precision; margin q/4 - (2KR + R + 4 B_E) = 46.6 (static_assert).
- kappa_j: 32 bytes from getrandom at key generation, never published. E'_{j,c} = COSAC
  (src/sample_z_small.c's double-precision algorithm, centre 0) driven by SHAKE128("improved/flood/1"
  || kappa_j || eid || u || v), resampled from the same stream while ||E'||_2^2 > B_E^2 (128-bit
  integers). SHAKE128, not SHAKE256: LaZer only has SHAKE128; it is a PRF at 128 bits with a 256-bit key.
- d_{j,c} = <u, s_j> + E' in R_q, published as a full ring element (1158 B).
- Proof per trustee per batch of 64: one LNP statement over R_q, witness (s_j, e_j, E'_0..E'_63),
  rows A s_j + e_j = b_j and <u_i, s_j> + E'_i = d_i; ||(s_j, e_j)||_2^2 <= KEY_L2SQ, each
  ||E'_i||_2 <= B_E. Context (eid, j, batch, n) and SHAKE128 of the batch's (u, v, d). A partial last
  batch is padded with u = 0, d = 0, E' = 0 (verifier pads alike), so it costs a full proof.
- **LaZer limit:** the exact l2 proof writes B^2 - ||x||^2 in binary into one ring element of
  the proof ring, so B^2 < 2^d. B_E^2 = 2^64.36 > 2^64: with lin-codegen's default d = 64 the prover
  writes past the element and segfaults (int_binexp). `improved_dec.py` sets d = 128 (allowed by
  lin-codegen; LaZer's lin prover supports 64 and 128). No LaZer change. The note's 2.85 KB was
  a lin-codegen size at d = 64, never run.
- lin-codegen (DELTA 1.0036, d = 128): 205.36 KiB per batch, proof modulus 2^95, knowledge error
  2^-127 under MSIS(15, 215, 2^61.45), MLWE(37, 22, [-1,1]), root Hermite factors 1.003594 /
  1.003530, repetition rate 12.06. Measured 205.6 KB per batch = 3.21 KB per ballot (+ 1.16 KB d).
  For comparison at d = 64 (does not run): 182.66 KiB at 1.0036, 177.65 KiB at 1.0044 (2.84 KB per
  ballot, the note's 2.85 KB reproduced); d = 128 at 1.0044: 201.22 KiB.
- Tests: 32 (21 of stage 1 + 11), all pass at MSGS = 64 and MSGS = 100 (one full batch and one
  padded batch of 36). Honest noise max ||eps||_inf = 2^30.5, about 8% of q/4.
- Timings (i7-10510U, not alice, one core): prove 7-13 s per batch, verify 5.4 s per batch; partial
  decryption 0.6 ms per ballot; peak memory 0.67 GB at MSGS = 64.

## Stage 3: design of the mixing proof (2026-11-24, before coding)

Written before the code, as asked; the measured numbers are in "Stage 3: done" below.

**Why not lin-codegen.** lin-codegen proves `A w + t = 0` over R_q, linear over the ring.
The grand product needs (i) products of two committed values, P_{i-1} y_i, and (ii) a
compression of each ciphertext that mixes its CRT components. Over R_q, q = 5 mod 8, X^256 + 1
has two factors, and any R-linear map acts on them separately: that is exactly [BLM25]'s attack
(swap one component between two ciphertexts). A map that mixes them needs the automorphism
sigma: X -> X^{-1} (which swaps the two factors) or coefficient extraction, neither of which is
R-linear. So lin-codegen can express neither the products nor a sound compression. LaZer's
**LNP toolbox** (`lnp_tbox_prove` / `lnp_tbox_verify`, `src/lnp-tbox.c`, parameters from
`scripts/lnp-tbox-codegen.sage`) proves, for a committed (s1 short, m arbitrary), quadratic
equations over R_Q in the vector (s1, sigma(s1), m, sigma(m)), exact l2 norms on parts of s1, and
binarity: everything the argument needs. We drive it directly, as karuta-voting's shuffle does.
No change to LaZer; the codegen is a local copy (`lazer/codegen/`, see below).

**Rings and moduli.** The proof ring is R_Q^(d) = Z_Q[Y]/(Y^128 + 1), d = 128, with
**Q = p q'**, p = 78029075837 the scheme's modulus and q' a 16-bit prime, both = 5 mod 8 (LNP
needs each factor to split Y^128 + 1 into two). A relation f = 0 mod p is proven as q' f = 0
mod Q, which holds iff f = 0 mod p: no quotient witnesses and no bound on the size of m
(the note's "Statements modulo q live in Q_pi = q q'"). An element a of R_p (degree 256) is two
elements of R^(128): a = a_0(X^2) + X a_1(X^2); a product by a public c is the 2 x 2 matrix
((c_0, Y c_1), (c_1, c_0)). A ciphertext (u, v) is 16 elements C_0..C_15 of R_p^(128); the
randomness r' (15 elements of R_p) is 30 elements w_0..w_29; Enc_0 is a 16 x 30 matrix M over
R_p^(128) (from A^T, b^T and identities), C'' = C' - M w.

**Compression and challenges (one repetition, over a field of size p^64).** In R_p^(128) = F_1 x
F_2, F_i = F_{p^64}, sigma swaps F_1 and F_2. For a ciphertext c,

    comp(c) = sum_k gamma_k C_k + delta_k sigma(C_k)   in R_p^(128),

with gamma, delta in (R_p^(128))^16 and rho in R_p^(128) from the Fiat-Shamir hash. The F_1
component of comp(c) is <(gamma^(1), delta^(1)), V(c)>, where V(c) = (C_k mod f_1, sigma(C_k)
mod f_1)_k in F_1^32 is an injective Z_p-linear image of the whole coefficient vector (sigma(C)
mod f_1 is C mod f_2, mapped to F_1). With x_i = comp(c_i) (public) and y_i = comp(c''_i) =
comp(c'_i) - sum_j (G_j w_{i,j} + H_j sigma(w_{i,j})), G_j = sum_k gamma_k M_kj,
H_j = sum_k delta_k sigma(M_kj) (linear in the committed w), the polynomial
prod_i (X - <Y, V(c_i)>) - prod_i (X - <Y, V(c''_i)>) in F_1[X, Y_1..Y_32] is zero iff the
multisets {c_i} and {c''_i} agree (F_1[X, Y] is a UFD, the factors are distinct irreducibles), and
it has degree n. Schwartz-Zippel over F_1 at the uniform (rho^(1), gamma^(1), delta^(1)): a
mixer whose output is not a re-encryption-permutation passes with probability at most
n / p^64 < 2^-2290 per challenge, so **one repetition** replaces the note's seven over Z_p (which
needed (n/p)^7 = 2^-130). Ring-valued challenges without sigma would be [BLM25]'s flaw; the
test suite runs that attack against both.

**The argument.** Mixer t, input L_{t-1} = (c_1..c_n), output L_t = (c'_1..c'_n), c'_i =
c_{pi(i)} + Enc_0(r'_i), ||r'_i||_2^2 <= RAND_L2SQ, one permutation pi of the whole list.
Outputs in batches of B = 16 (positions bB+1..bB+B; the last batch padded).

1. Commit: for each batch b, the LNP toolbox's Ajtai commitment tA1_b to s1_b = (w of the
   batch's B outputs, mu_{b-1}, mu_b) (and LaZer's slack polynomials for the exact norms), with
   fresh s2_b: computed early with `abdlop_commit` (m = 0; tA1 does not depend on m), as in
   karuta-voting. mu_b in {-1,0,1}^(17 d) is the randomness of the boundary commitment C_b;
   mu_0 = mu_nb = 0.
2. Challenges: (gamma, delta, rho) = XOF(H0), H0 = H(eid, t, n, L_{t-1}, L_t, tA1_1, ..., tA1_nb).
3. Running products over the whole list: P_0 = 1, P_i = P_{i-1} (rho - y_i), so P_n =
   prod_j (rho - x_j) =: Pi (the verifier computes Pi from L_{t-1}).
4. Boundary commitments, for b = 1..nb-1: C_b = (<a_c, mu_b>, <b_c, mu_b> + P_{bB}) in
   R_p^(128)^2 with a_c, b_c in (R_p^(128))^17 from a fixed seed (BDLOP over R_p, one Ajtai row).
   C_0 = (0, 1) and C_nb = (0, Pi) are computed by the verifier, never sent.
5. Proof of batch b: LNP toolbox, witness s1 = (w_b (30B), mu_{b-1}, mu_b), m = (P_prev,
   P_{bB+1}, ..., P_{bB+B}) (l = B + 1), and the statement, every equation times q' mod Q:
   - for a real slot i: P_i - rho P_{i-1} + x'_i P_{i-1} - sum_j G_j P_{i-1} w_{i,j}
     - sum_j H_j P_{i-1} sigma(w_{i,j}) = 0 (x'_i = comp(c'_i), P_{prev} for the first slot);
     60 quadratic terms (m x s1 and m x sigma(s1)), 2 linear; for a padded slot P_i - P_{i-1} = 0
     (and w_i = 0);
   - C_{b-1} opens to P_prev: <a_c, mu_{b-1}> = C_{b-1}^A, <b_c, mu_{b-1}> + P_prev = C_{b-1}^B;
   - C_b opens to the last P: <a_c, mu_b> = C_b^A, <b_c, mu_b> + P_{bB+B} = C_b^B;
   - exact l2: ||w_i||_2^2 <= RAND_L2SQ for each slot (B statements), ||mu||_2^2 <= 17 d (2).
   Fiat-Shamir: H(H0, b, C_{b-1}, C_b) then LaZer's `abdlop_hashcomm` (tA1_b, tB_b), then the
   toolbox's own challenges.
6. Published: L_t, C_1..C_{nb-1}, and per batch the LNP proof (tA1, tB, h, c, hint, z1, z21, z3),
   encoded as LaZer's `lnp.c` does. The verifier decodes all proofs, computes H0 from their tA1,
   the challenges, Pi, C_0, C_nb, and checks every batch proof.

**Soundness.** (a) Per batch, LNP knowledge soundness (error 2^-127 under the codegen's MSIS)
gives s1_b, m_b satisfying every equation mod p and the exact norms. (b) s1_b is the opening of
tA1_b, unique under MSIS, and tA1_b is hashed into H0: w_b, hence every c''_i, is fixed before
(gamma, delta, rho). Without this the mixer could pick short r' after the challenges (the
compressed equation y_i = target is a SIS instance with 256 equations in 3840 unknowns, easy).
(c) Openings of C_b in proofs b and b+1: <a_c, mu - mu'> = 0 with ||mu - mu'|| <= 2 sqrt(17 d),
an MSIS(1, 17, 2^6.54) instance at p (root Hermite factor 1.0016), so mu = mu' and the two
P's agree mod p. C_0 forces mu_0 = 0 (else a short MSIS solution) and P_prev = 1 in batch 1;
C_nb forces the last P = Pi. (d) The chain then gives prod_i (rho - y_i) = Pi = prod_j (rho - x_j)
in R_p, in particular in F_1, and Schwartz-Zippel (above) gives multiset equality: c'_i -
Enc_0(r'_i) = c_{pi(i)} for a bijection pi with ||r'_i||_2^2 <= RAND_L2SQ, exactly the relation.
A cheating mixer can retry by changing tA1 (grinding H0): q_H n / p^64, negligible; the bound is
the LNP knowledge error per batch.

**Zero-knowledge.** The LNP proofs are simulatable under the codegen's MLWE (the hiding of
tA1, tB). C_b is a BDLOP commitment over R_p with mu ternary of dimension 17 d = 2176 and two
rows: MLWE(15, 2, [-1, 1]) at p, root Hermite factor 1.0034 (LaZer's estimator, the same rule
as the toolbox's own kmlwe; 14 gives 1.00363, above the target). P_{bB} itself never appears in the clear: it would reveal the
product over the inputs that went into the first bB outputs. Nothing else is published.

**Deviations from the note, and why.**
- One repetition over F_{p^64} (sigma-twisted ring compression) instead of seven over Z_p:
  stronger (2^-2290 vs 2^-130 per challenge) and cheaper (one running product per ballot).
- Running products are ring elements committed in the BDLOP part (one tB row per ballot) and r'
  is proven by exact l2, not bit decompositions: the note's bit-level witness is for the
  LaBRADOR stack; the plain-LNP stack proves exact l2 directly.
- No ||r'||_inf <= 127 check: the proof does not need it (the correctness bound uses l2).
- **Batches of B = 16, not 64.** The toolbox takes each exact-norm selection as a dense
  n_i x m1 matrix (and copies its automorphism), so the memory of a batch proof grows with B^2:
  a dense polynomial of the proof ring takes 4 KB with its CRT form, and at B = 16 the
  selections and LaZer's copies took 2.1 GB (1 GB of it ours, then shared through one band
  matrix); B = 64 would need about 16 GB. lin-codegen avoids this with index lists, but it
  cannot state the argument. The batches are still linked into one permutation of the whole list.
- The codegen is a local copy of LaZer's (`lazer/codegen/`, from the shared checkout at
  d8e6219) with: the modulus pinned to Q = p q' (a composite q was not usable: its log2q1 path
  fails), karuta-voting's F1 (the extension rows lext without the approximate infinity proof),
  DELTA_TARGET honoured when the parameter file is loaded directly, and the report printed.

## Stage 3: done (2026-11-24)

Four mixers in the same binary: `src/improved/mix.cpp` (re-encryption, permutation, R_p^(128),
compression, challenges, running products, boundary commitments, bytes), `src/improved/mixlnp.c`
(LaZer's toolbox: commit, prove, verify, encoding), `include/improved/mixlnp.h`, parameters
`lazer/improved_mix.{py,h,log}` from the local codegen `lazer/codegen/` (`cd lazer/codegen &&
sage lnp-tbox-codegen.sage ../improved_mix.py`; LaZer's estimator is found through LAZER_DIR,
default the shared checkout). The trustees now decrypt L_4.

- Codegen (B = 16, d = 128, Q = p q' = 2^52.20, q' = 66293, DELTA 1.0036): m1 = 514 + 18 slack,
  l = 17, m2 = 57, lambda = 8, D = 18; knowledge error 2^-127 under MSIS(11, 571, 2^38.97)
  (root Hermite 1.003587), simulatable under MLWE(21, 36, [-1, 1]) (1.003458); stdev1 =
  1.55 2^20; repetition rate 7.6; estimate 241.4 KiB per batch.
- Measured: 236.8 KB per batch proof (tA1 6161 B of it), 3474 B of boundary commitments per
  mixer at 64 ballots: **14.85 KB per ballot per mixer** (+ 9.26 KB ciphertext). The note's
  11.11 KB is lin-codegen at DELTA 1.0044 for the re-encryption alone; lin-codegen for that
  relation at b = 16 gives 215.6 KiB at 1.0036 (212.97 KiB at 1.0044) = 13.5 KiB = 13.8 KB per
  ballot, so the grand product (one BDLOP row and one s2 element per ballot, the two mu of the
  boundaries, the quadratic garbage) costs about 1 KB per ballot on top.
- Timing (i7-10510U, one core): re-encrypt 1.2 ms per ballot; prove 7-8 s per batch (~0.5 s
  per ballot); verify 5.0 s per batch (~0.31 s per ballot). Peak memory 1.83 GB (the toolbox's
  dense norm selections; ours share one band matrix).
- LaZer quirk handled (no change to LaZer): `lnp_tbox_prove` / `lnp_tbox_verify` overwrite
  nrows, ncols and nelems_max of the input equations with those of their accumulators;
  `stmt_clear` restores them before freeing (else `spolymat_free` reads past the array).
- Tests: 42 (32 of stages 1-2 + 10): every mixer proves and verifies from bytes; the
  compression's linear map against Enc_0; a changed output, a replaced ballot, a duplicated
  input with a dropped one (prover refuses; a forged proof does not verify); r' past R1 cannot
  be proven; [BLM25]'s swap of the CRT components mod X^128 -+ a between two re-encrypted inputs
  passes the ring-valued check of [ABGS23] (products equal) but not ours (products differ, forged
  proof rejected); a proof for another mixer, list (also two outputs swapped) or election, and
  one with a byte appended or cut, are refused. All 42 pass at MSGS = 64 and MSGS = 100.
- MSGS = 100: 7 batches per mixer (the last holds 4 and is padded, so costs a full proof):
  16.65 KB per ballot per mixer; prove 7.5-10.3 s per batch, verify 5.0 s per batch; peak 1.84 GB.
- Batch size: B = 32 would give 445.5 KiB per batch (13.9 KiB per ballot) but about twice the
  memory; B = 8 gives 135.2 KiB (16.9 KiB per ballot) at roughly a third of it.

## Completeness: every prover checks its own proof (2026-11-24, `3649805`)

LaZer's codegen headers say "statistically complete with correctness error >= 1 - 2^(-4)" (key,
ballot, decryption) and "1 - 2^(-3)" (mixing): an honest prover sometimes outputs a proof that does
not verify, and neither `lin_prover_prove_ctx` nor `lnp_tbox_prove` reports it. The first 1000-vote
run on alice (`afec78d`, `logs-2026-11-24-improved/improved-1000.log`) failed on one of its 64
decryption batch proofs, 31 of 32 checks up to there; a stress test of 80 full decryption batches
had 5 failures (6%). `imp_prove` and `imp_mix_prove` now verify their proof with the public verifier
and draw fresh coins until it verifies (32 and 43 tries: 2^-128 to fail them all; the mixing proof
keeps its pre-committed tA1 and tB), and `key_prove`, `ballot_prove`, `dec_prove` report a prover
that gives up. The check is the verifier's, on the published proof, so this is the protocol's own
abort-and-restart. After the fix: 80 of 80 batches in the stress test, 42 of 42 checks at MSGS = 40.
Every proof now costs one verification more to make.

**What fails.** With LaZer's diagnostics enabled (a copy built with its commented-out `XXX ...
failed` prints restored) and AddressSanitizer, 30 decryption batches: no memory error; 7 honest
proofs rejected, every one by "z3 norm bound check failed", the norm bound on the masked response
of the exact-l2 sub-proof (its Johnson-Lindenstrauss projection), each followed by a proof that
verifies. So the failures are LaZer's stated completeness error, about one in 16 for this statement
(whose witness E' has norm about 2^31), and the retry is the right remedy. The other codebases'
LaZer ballot proofs do not retry either and accepted every one of 1000 ballots: their witnesses are
far shorter. One thing not explained: the `-O2` diagnostic build aborted once with "corrupted
double-linked list" in `lin_prover_clear`, after 4 and 14 batches in two runs; neither
AddressSanitizer (33 batches) nor the release build (80 + 80 batches) reproduces it.

## improved-zq: the note's shuffle argument (2026-11-30, design before coding)

*Branch `improved-zq` (worktree `lattice-verifiable-mixnet-improved-zq`), a copy of `improved`
at 022fd5b. It replaces the mixing proof of `improved` (sigma-twisted ring compression, one
repetition over F_{p^64}) with the note's "Shuffle argument over Z_q" (7 repetitions,
ciphertexts compressed to scalars on their coefficient vectors, scalar running products), so
that the two can be compared. Everything else stays: re-encryption, the exact l2 bound on r'
(LaZer's toolbox, as above), batches of B = 16 outputs linked by boundary commitments, tA1
before the challenges, the provers' self-check and retry, the ballot and decryption parts.*

**What has to be stated.** For each repetition tau = 0..6, gamma^(tau) in Z_p^{2048} (one
coefficient per coefficient of a ciphertext (u, v), 8 N = 2048 at k = 7) and rho^(tau) in Z_p:
x^(tau)_i = <gamma^(tau), c_i> (public), y^(tau)_i = <gamma^(tau), c''_i>, c''_i = c'_i -
Enc_0(r'_i), and P^(tau)_0 = 1, P^(tau)_i = P^(tau)_{i-1} (rho^(tau) - y^(tau)_i), P^(tau)_n =
prod_j (rho^(tau) - x^(tau)_j). In the proof ring R = Z_Q[Y]/(Y^128 + 1) (Q = p q' as before), a
ciphertext is 16 elements C_0..C_15 and gamma is 16 elements g_0..g_15; for a, b in R,
<a, b> (coefficient vectors) = ct(sigma(a) b), ct the constant coefficient, sigma: Y -> Y^{-1}.
So

    y_i = x'_i - ct(sum_j Gt_j w_{i,j}),   Gt_j = sum_k sigma(g_k) M_kj

(M the 16 x 30 matrix of Enc_0 over R, w_{i,j} the 30 pieces of r'_i): **the compression is
the constant coefficient of an R-linear function of the committed w**. Without sigma on the
witness: the sigma is on the public gamma.

**Scalars as constant ring elements.** Each P^(tau)_i of a batch is a ring element m_e of
the BDLOP part m with m_e = P^(tau)_i (a constant). A product of two committed scalars
P_{i-1} * y_i is then ct(m_{i-1} * sum_j Gt_j w_{i,j}), a quadratic term m x s1 of the
toolbox, **provided m_{i-1} is constant**: otherwise its other coefficients enter the constant
coefficient of the product (sum_t m_t (Gt w)_{-t}) and a cheater can set them to anything.
So the statement also says that every committed P is constant mod p (127 linear constraints
on each). This cannot be a ring equation (the solutions of A m + B sigma(m) = 0 form a module
over the real subring, constants do not), so these are constant-coefficient ("eval")
constraints too. Packing several scalars per element does not work for the products: the
toolbox's quadratic forms ct(a x y), ct(a x sigma(y)) are Hankel / Toeplitz in the
coefficients (256 dimensions per pair), and a product of a packed coefficient with a
compression needs a rank-one form. So: **one ring element of m per P, 7 (B + 1) per batch**.

**Why not LaZer's eval equations.** `lnp_tbox_prove` / `lnp_tbox_verify` take eval equations
(R2prime, r1prime, r0prime, M) and fold them with LNP's lambda/2 garbage polynomials h_i. But
`__schwartz_zippel_accumulate2` (src/lnp-tbox.c, unchanged since LaZer's first commit) draws
one vector V of 2M challenges and adds the same combination to every one of the lambda/2
accumulators: the lambda/2 checks are copies of one, and all eval equations together get two
Z_Q constraints (the constant and the Y^64 coefficient). LNP's error q1^{-lambda} becomes about
q1^{-2}: 2^-32 for equations that can fail mod q' = 66293, p^{-2} = 2^-72.4 for ours (scaled by
q', they can only fail mod p). The older `lnp-tboxXXX.c` (not compiled) drew per-accumulator
challenges; `lnp-quad-eval.c` does too. Not 128 bits, so **the shuffle's own eval constraints
do not go through LaZer's eval path**. (LaZer's own norm-proof equations, which every LaZer
proof of every codebase uses, including `improved`'s exact l2 bounds, go through this path; that
is a LaZer issue to report, unchanged here: both branches carry it equally.)

**Our own reduction to ring equations (LNP's trick, with independent challenges).** All the
shuffle's eval constraints of a batch, f_1(s) .. f_E(s) (each "ct(f(s)) = 0 mod p"), are folded
into K = 4 **full** ring equations, which LaZer proves exactly (`lnp_quad_many` folds full
equations with uniform challenges in R_Q: error p^{-64} per CRT factor):

- the prover adds K garbage elements g_1..g_K to m: uniform mod p with ct(g_r) = 0;
- after tA1 and tB are fixed (hz = `abdlop_hashcomm`(H(H0, b, C_{b-1}, C_b), tA1, tB)), the
  challenges mu_{r,e} in Z_p (one per scalar constraint) are SHAKE128("improved-zq/eval" || hz);
- the prover publishes h_r = g_r + sum_e mu_{r,e} f_e(s) mod p, with ct(h_r) = 0 (encoded
  without its constant coefficient: 127 coefficients, 37 bits each);
- the statement gets the full equations q' (g_r + sum_e mu_{r,e} f_e(s) - h_r) = 0 mod Q, and
  the toolbox's hash starts from H(hz, h_1..h_K).

The constraints folded: per real slot k and repetition tau,
ct(m^(tau)_{k+1} + (x'^(tau)_k - rho^(tau)) m^(tau)_k - sum_j Gt^(tau)_j m^(tau)_k w_{k,j}); per
committed P element e and coefficient t = 1..127, its coefficient t. The second family is one
term per element, sigma(nu_{r,e}) m_e with nu_{r,e} = (0, mu_{r,e,1}, .., mu_{r,e,127}), since
ct(sigma(nu) m) = <nu, m>. Soundness of the fold: m and g_r are fixed by tB, s1 by tA1, both
hashed into hz; if some constraint fails mod p, ct(sum_e mu_{r,e} f_e(s)) is a non-zero linear
form in the uniform mu_r and must equal -ct(g_r), fixed before: probability 1/p per r, p^{-4} =
2^-144.7 for the K = 4 rows (times the hash queries of a grinding prover). Zero-knowledge:
h_r is uniform among elements with ct = 0 whatever the witness (g_r is, and is hidden in tB).
Cost: K rows of m (and of s2) and 4 x 588 B of h per batch.

**The batch statement (LaZer's toolbox, M = 0 eval equations; all full, times q' mod Q).**
Witness s1 = (w_0..w_{B-1}, mu_prev, mu_next) as before; m = (P^(tau)_k for tau < 7, k = 0..B;
g_1..g_4), l = 7 (B + 1) + 4 = 123.
- the K folded equations above (each: 7 x 16 x 30 quadratic terms m x s1, linear terms on every
  m element);
- a padded slot k: m^(tau)_{k+1} - m^(tau)_k = 0 for each tau (and w_k = 0, unproven as before);
- the boundaries: <a_c, mu_prev> = C_{b-1}^A, <b_c, mu_prev> + sum_tau Y^tau m^(tau)_0 =
  C_{b-1}^B, and the same for C_b with m^(tau)_B; the boundary commitment now hides the 7
  scalars P^(tau)_{bB} packed as the coefficients 0..6 of one element (a constant m^(tau)
  times Y^tau puts it at coefficient tau, and nothing else, because it is constant);
  C_0 = (0, sum_tau Y^tau), C_nb = (0, sum_tau Pi^(tau) Y^tau);
- exact l2: ||w_k||_2^2 <= RAND_L2SQ, ||mu||_2^2 <= 17 d, unchanged (LaZer's toolbox).
Codegen: the same local copy `lazer/codegen/lnp-tbox-codegen.sage` with l = 123 (it only needs
the sizes; our equations are full ones). Estimate: **356.4 KiB per batch** (MSIS(11, 677),
MLWE(21, 142), m2 = 163) against 241.4 KiB for `improved`'s statement (l = 17).

**Challenges.** H0 = H(eid, t, n, L_{t-1}, L_t, tA1_1..tA1_nb) as before; (gamma^(tau), rho^(tau))
for tau < 7 = SHAKE128("improved-zq/mix/challenges" || H0), uniform in Z_p by rejection.

**Soundness.** (a) Per batch: LaZer's knowledge soundness for the full equations and the norms
(the norms inherit the LaZer eval issue above, as in `improved`), and the fold (p^{-4}): every
committed P is constant mod p and every per-slot product relation holds mod p. (b) w_b is the
opening of tA1_b, hashed into H0: c''_i is fixed before gamma, rho. (c) The openings of C_b in
proofs b and b+1 agree (MSIS(1, 17) as before), so the 7 chains are continuous across batches,
start at 1 and end at Pi^(tau). (d) For each tau, prod_i (rho - <gamma, c''_i>) = prod_i (rho -
<gamma, c_i>) in Z_p; the polynomial prod_i (X - <Y, c_i>) - prod_i (X - <Y, c''_i>) in
Z_p[X, Y_1..Y_2048] (a UFD, irreducible distinct linear factors) is zero iff the multisets
agree and has degree n; Schwartz-Zippel gives n/p per repetition, (n/p)^7 for the seven
independent ones: 2^-130.0 at n = 200 000 (p = 2^36.18). Grinding H0 costs q_H (n/p)^7, the
note's level. [BLM25]'s CRT swap: the compression is Z_p-linear on the coefficient vector,
not R-linear, so a component swap changes the multiset of coefficient vectors and is caught.

**Zero-knowledge.** The toolbox proof (MLWE(21, 142) hiding of tA, tB), the h_r (uniform with
ct = 0), C_b (BDLOP over R_p, MLWE(15, 2) as before). The partial products stay hidden.

**Expected size.** Per batch 356.4 KiB (estimate) + 4 x 588 B of h_r; per ballot about
(356.4 KiB + 2.4 KB) / 16 + 1158 B / 16 = **23.1 KB per ballot per mixer**, against 14.85 KB:
seven committed scalars per ballot cost seven rows of tB (848 B each) and seven of s2 (z21,
about 240 B each), where `improved` commits one ring element per ballot for its one repetition
over F_{p^64}. Expected prove/verify a little slower than `improved` (larger m, the fold's 13 440
quadratic terms per batch).

## improved-zq: done (2026-11-30)

Implemented as designed above: `src/improved/mix.cpp` (7 challenge pairs, scalar compressions
<gamma^(tau), c>, Gt^(tau)_j = sum_k sigma(gamma^(tau)_k) M_kj, scalar running products, boundary
commitments to the 7 packed products), `src/improved/mixlnp.c` (constant P elements in m, the fold
into K = 4 full equations with its own challenges and the published h_r, padded slots and
boundaries as full equations; LaZer's eval path unused, M = 0), `include/improved/mixlnp.h`,
`lazer/improved_mix.{py,h}` (l = 123; the local codegen unchanged). No change to LaZer.

- Codegen: 356.4 KiB per batch (364 924 B), MSIS(11, 677, 2^38.97), MLWE(21, 142), m2 = 163,
  repetition rate 5.3, knowledge error 2^-127.
- Tests: 42 of 42 at MSGS = 40 and MSGS = 64. The mixing tests run the new argument; the
  linear-map test checks <gamma^(tau), c'_i> - ct(sum_j Gt^(tau)_j w_j) = <gamma^(tau), c_pi(i)> and
  = <gamma^(tau), Enc_0(r')> for every tau; the [BLM25] test checks that the Z_p products differ in
  every repetition (and the forged proof is rejected).
- Measured (i7-10510U, one core), MSGS = 64 (4 full batches): 355 017 B per batch proof (of which
  2350 B of h_r), 3474 B of boundary commitments: **22.24 KB per ballot per mixer** (+ 9.26 KB
  ciphertext), against 14.85 KB on `improved` (+50%). Prove 13.9-22.5 s per batch (0.87-1.41 s
  per ballot; `improved` 7-8 s, 0.45-0.72 s); verify 5.9-6.4 s per batch (0.37-0.40 s per
  ballot; `improved` 5.0 s, 0.31-0.33 s). Peak memory 2.29 GB (`improved` 1.83 GB).
  MSGS = 40 (2.5 batches, the last padded): 26.68 KB per ballot.
- Where the extra bytes go: 106 more rows of tB and s2 per batch (the 7 (B + 1) constant
  products and the 4 garbage elements, about 1.09 KB each), 2.35 KB of h_r. The prover time grows
  with the fold's 4 x 3360 quadratic terms. Halving K with LNP's Y^(d/2) trick (two constraints per
  garbage element) would save about 0.3 KB per ballot and half of those terms.
- LaZer finding (not fixed, LaZer unchanged): `__schwartz_zippel_accumulate2` in
  src/lnp-tbox.c adds one challenge combination to all lambda/2 accumulators, so the eval
  equations it handles (the caller's R2prime/r1prime/r0prime, and the toolbox's own beta3, beta4,
  upsilon, binary and l2 equations; the z3/z4 projections use per-accumulator challenges) get
  about q1^{-2} soundness instead of q1^{-lambda}. It affects every LaZer LNP proof
  (lin-codegen's prover calls the toolbox), on both branches alike; its consequence for the exact
  l2 bounds (cheating mod q' with probability 2^-32, mod p with 2^-72 here) is to be assessed.
