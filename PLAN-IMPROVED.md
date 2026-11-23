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
| 3 | Mixing | re-encryption with LNP exact-l2 bounds; the grand-product shuffle argument over Z_q (7 repetitions, ciphertexts compressed to scalars, running products); batches of 64 |
| 4 | Tests and measurements | attack tests as in the other codebases; 64/256/1000 votes on alice |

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
