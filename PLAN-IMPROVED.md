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
| 1 | Encryption, keys, ballots | MLWE arithmetic for N = 256 and this q; key generation without a dealer (commit to H(b_j), reveal b_j, LNP proof of b_j = A s_j + e_j with norm <= K/2); voter encryption with Gaussian randomness rejected at R1; the LaZer ballot proof (exact l2 on r, binary m), bound to (eid, voter, u, v) |
| 2 | Decryption | E' from a PRF keyed per server, rejected at ||E'||_2 <= B_E; partial decryptions; LNP proofs in batches of 64 (share relation, its norm, the decryption equation, exact l2 on E'); combining and decoding |
| 3 | Mixing | re-encryption with LNP exact-l2 bounds; the grand-product shuffle argument over Z_q (7 repetitions, ciphertexts compressed to scalars, running products); batches of 64 |
| 4 | Tests and measurements | attack tests as in the other codebases; 64/256/1000 votes on alice |
