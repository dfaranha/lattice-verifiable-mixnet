# Soundness of the repaired proof of shuffle

The soundness of the proof of shuffle in `src/shuffle.cpp` after its repair,
of the two sub-proofs it rests on (`src/pismall.cpp`, `src/pibnd.cpp`), and of
the proofs of re-encryption and decryption `src/voting.cpp` runs around it. This
is a **draft argument, not a reviewed result**; Section 11 lists what it does
not establish. Section numbers follow those the code comments cite.

| symbol | meaning | value |
| --- | --- | --- |
| `q` | modulus, prime (`include/zq.hpp`) | `2^88 - 25 * 2^16 + 1`, `floor(log2 q) = 87` |
| `N` | degree of `R_q = Z_q[x]/(x^N + 1)` | 4096 |
| `MSGS`, `LEVEL` | messages shuffled, target bits | 1000 in the paper's setting, 128 |
| `WIDTH, HEIGHT, SIZE` | BDLOP shape | 4, 1, 2 |
| `NONZERO`, `SIGMA_C` | `Pi_LIN` challenge weight, mask width | 9, `2^11` |
| `SHUFFLE_REPS`, `LIN_REPS` | passes; repetitions of each linear proof | 2, 2 (derived, `static_assert`ed) |
| `AEX_DEG`, `AEX_NR`, `ETA` | `Pi_SMALL` extension degree, non-residue, opened columns | 2, 5, 452 |
| `NTI` | columns of `Pi_BND` | 130 |

## 1. The attack

Bootle, Lyubashevsky and Merino-Gallardo (ePrint 2025/658) show that the proof
of shuffle of Aranha, Baum, Gjøsteen, Silde and Tunge (CT-RSA 2021), which this
mix-net extends, is not sound. It follows Neff and rests on

```
prod_i (a_i - X) = prod_i (b_i - X)   ==>   (a_i) is a permutation of (b_i)     (*)
```

which holds over a field but not over `R_q`, a product of fields: `(*)` holds
component by component, and the components' permutations need not agree. A mix
server can output a list that is a permutation of its input inside every CRT
component but not over `R_q`, and the proof verifies (test `CRT-mixed list is
not a permutation but passes Neff's product`; `crt_mix` swaps half the NTT slots
of two outputs). The code proved `prod a_i = prod b_i`, without even an
evaluation point. Independently, the verifier compared ring elements with
NFLlib's element-wise `operator==`, true when the sides agree in one slot; all
comparisons now use `util::equal` and `util::is_zero` (`include/util.hpp`), which
Lemma 5 needs, since a CRT-mixed list fails the last relation only in some slots.

## 2. The ring

`q = 1 mod 2N`, as the NTT requires, so `R_q ~= (Z_q)^N`, 4096 slots, and an
element is a unit exactly when no slot is zero (`poly_inverse`). The fixes of
the other affected implementations rest on [42, Corollary 1.2] (norm below
`q^(1/k)` implies invertible, for `k` factors), which is vacuous at `k = N`.
Short zero divisors exist: the test `the short zero divisor modulo p_1 is
invertible modulo q` carries a 0/1 polynomial of weight 19 that is a zero
divisor modulo a 44-bit NTT prime, found in seconds by meet-in-the-middle over
subset sums of powers of a primitive `2N`-th root. Modulo this `q` it is
invertible, but such elements still exist; the same search costs about `2^44`.
The encryption (`src/bgv.cpp`) needs no inversion or per-slot reasoning.

## 3. The fix: Lemma 5 with g(i) = i

Lemma 5 of ePrint 2025/658 replaces `(*)` with

```
prod (a_i + g(i) X1 - X2) = prod (b_i + sigma_i X1 - X2)                        (**)
```

with `g : [MSGS] -> D` injective, `D` a set whose pairwise differences are
units, and each `sigma_i in D` committed before `X1, X2`. We take `g(i) = i`, the
ring constant (`index_scalar`), and `D` the constants: over the field `Z_q`
distinct constants differ by a unit, and `static_assert(MSGS < q)` keeps the
`g(i)` distinct. Binary polynomials (Protocol 1 of ePrint 2025/658) or a ball of
small norm are admissible only through [42, Corollary 1.2], so not here; a short
*constant*, on the other hand, is a small integer. In `src/shuffle.cpp`:

1. `shuffle_commit_sigma`: the prover's first message commits to each `sigma_i`
   in `P_i`, under the original key, and proves with `pismall_const_prove` that
   each is a ring constant (Section 5). It is shared by every pass.
2. `shuffle_chal_hash`: `tau` (`X1`) and `mu` (`X2`) are hashed from the
   compressed input commitments, the `P_i`, the output list, `rho` and the pass
   index, so the `sigma_i` are fixed before the challenges.
3. `shuffle_factors`: the telescoping product argument runs on
   `a_i = m_i + g(i) tau - mu` and `b_i = _m_i + sigma_i tau - mu`.
4. `b_i` has a committed part, so each linear proof relates three commitments
   (`shuffle_coeffs`, `lin_prover`, `lin_verifier`):
   `coef[0] <msg of x> + coef[1] <msg of P> + coef[2] = <msg of D>`, with
   `coef[1] = raw * tau` carrying `sigma_i` and `coef[2]` everything public.
5. Everything after the first message runs `SHUFFLE_REPS` times (Section 6).

### 3.1 Why an accepting transcript is a permutation

Write `v_i` for the value committed in `P_i`, `m_i, _m_i` for the compressed
(Section 9) input and output messages, and `f^(k)` for `f` in slot `k`.
`Pi_SMALL` is an *exact* proof of knowledge: its extractor returns an opening
`(r_i, sigma_i)` of `P_i` with `r_i` ternary and `sigma_i` a constant, so
`v_i in Z_q` is the same in every slot (exactness over a prime `q`, Section
5.1). Each linear proof is 2-special-sound: two accepting transcripts differing
in `beta` give a short non-zero `c = beta - beta'` and openings satisfying the
relation multiplied by `c`.

**Lemma A.** Let `(r, sigma)` be the exact opening of `P_l` and `(r', sigma')`
the relaxed one with factor `c`. If MSIS over `R_q` is hard at norm
`||c r|| + ||r'||`, then `r' = c r` and `sigma' = c sigma`. *Proof.*
`A1 (c r) = c c1 = A1 r'`, and `c r - r'` is short (`||c||_1 <= 4 NONZERO`, `r`
ternary, `r'` within the verifier's bound), so it is zero; the message row gives
`sigma' = c sigma`. [] Section 8 argues this holds without assumption here, the
commitment being statistically binding.

**Lemma B.** For the residual `L_l` of relation `l` on the extracted openings,
`c L_l = 0`, so `L_l^(k) = 0` wherever `c^(k) != 0`; with `LIN_REPS` repetitions,
wherever some extracted `c_j` is non-zero.

**Lemma C.** In a slot `k` where the telescoping relations hold, with `tau, mu`
drawn after the commitments, the multisets `{(m_i^(k), i)}` and
`{(_m_i^(k), v_i)}` coincide except with probability `MSGS / q`. *Proof.* Both
sides of `prod a_i^(k) = prod b_i^(k)` are, as polynomials in two variables over
`Z_q`, products of `MSGS` linear factors; distinct ones agree at a uniform point
with probability at most `MSGS / q`. []

**Theorem.** If MSIS holds at the norm of Lemma A, the extracted challenge
differences do not all vanish in any slot, and every pass accepts, then there is
one permutation `pi` with `_m_i = m_{pi(i)}`, and `v_i = pi(i)`. *Proof.* The
relations hold in every slot (A, B); by C each slot has a bijection `psi_k` with
`(_m_i^(k), v_i) = (m_{psi_k(i)}^(k), psi_k(i))`, so `v_i = psi_k(i)`; the
indices are distinct and `v_i` is the same in every slot, so `psi_k` does not
depend on `k`. Hence `_m_i = m_{pi(i)}` over `R_q`, and `v_i in D` falls out. []

The second hypothesis is not discharged (Sections 7, 11). Tests: `shuffle proof
rejects the CRT-mixing attack`; `shuffle proof rejects CRT-mixed sigma` (the same
swap applied to the `sigma_i`, then not constants).

## 4. Zero knowledge

The prover publishes `s_0 = theta_0 - beta a_0 / b_0` and
`s_i = theta_i + (theta_{i-1} - s_{i-1}) a_i / b_i`; as `b_i` contains
`sigma_i = g(pi(i))`, `theta_i` alone hides the permutation (a short mask lets an
adversary guess `pi(0) = j`, rebuild `b_0` and test the implied `theta_0`). It is
uniform (`shuffle_theta`), as in CT-RSA 2021, so the `MSGS - 1` published `s_i`
are jointly uniform whatever the permutation, perfectly.

### 4.1 Masks of the sub-proofs, and provers that give up

* FLINT seeds deterministically, so `aex_rand_init` seeds the generator of
  `pismall`'s prover mask from the OS; the one inside `pismall_hash` is seeded
  from the transcript, as Fiat-Shamir requires (test `AEX proof does not repeat
  its mask`).
* Rejection sampling makes an opening independent of the witness; it does not
  keep it inside the verifier's bound, so the opening of a prover that gave up
  may verify *and* leak. `lin_prover` (`LIN_TRIES = 256`) and `pibnd_prover`
  (`PIBND_TRIES = 64`) bound their retries and report success; callers refuse a
  proof that failed (`pibnd_short_verify` checks the `complete` flag).

### 4.2 What a transcript reveals

No simulator is written; this is a review. The `P_i` and `D_i` are BDLOP
commitments, hiding under MLWE of rank 2 (one row of `A2` carries a message)
rather than the rank 1 estimated in Section 8; the `s_i` are uniform; the
`Pi_LIN` responses are `D_sigma` restricted to a halfspace (Section 8.1); the
sub-proofs have their own zero knowledge; challenges are hashes. Not hidden:

1. **Halfspace bits.** Each linear proof leaks the sign of `<z, v>` over the
   concatenation of its `3 LIN_REPS` openings, the bit Figure 2 with `b = 1`
   acknowledges. The randomness of a `P_i` is masked in every pass, so it enters
   `SHUFFLE_REPS` such bits. `Pi_BND`'s two-sided test leaks none.
2. **Aborts.** `simul_inverse` needs the product of the `b_i` invertible, which
   fails with probability about `N MSGS / q = 2^-66` a pass at `MSGS = 1000`,
   and depends on the `sigma_i`. `shuffle_prover_commit` tests it before any
   `D_i` is committed and `run()` rebuilds the whole first message (fresh `P_i`,
   so fresh `tau, mu` in every pass), up to `SHUFFLE_TRIES = 8` times.
3. **Timing.** Restarts depend on the masked norms and the event above: not in
   the transcript, but a side channel.

## 5. Membership: the sub-proofs

### 5.1 Pi_SMALL: each sigma_i is a ring constant

`pismall_const_prove` runs the amortized exact proof of `src/pismall.cpp`
(`-DPISMALL_R='(HEIGHT+1)' -DPISMALL_V='(WIDTH+1)'`, `TAU` the power of two at
or above `MSGS`, spare relations repeating the first) over all `MSGS`
commitments, on the commitment equation itself (`aex_scalar_matrix`):

```
row 0    P_i.c1 = r_0 + sum_j A1[0][j] r_{j+1}
row 1    P_i.c2 = sum_j A2[0][j] r_j + sigma_i
```

The witness is an opening of `P_i`, so no link between commitment schemes is
needed. `r` is `AEX_TER`; `sigma_i` is `AEX_SCALAR`: free at coefficient 0,
`{0}` elsewhere, whose identity `f = 0` is exact over any modulus; over the
prime `q` the other sets are exact too. Tests: `constant membership rejects a
non-constant`, `AEX proof rejects a witness that is not a constant`, `AEX proof
rejects a coefficient outside its set`. The shuffle runs no other membership
sub-proof.

### 5.4 Pi_BND, needed only for a composite modulus

With `q = p_1 p_2`, constants may differ by a multiple of `p_1`, a zero
divisor, and `Pi_SMALL`'s sets are exact only per CRT component; a norm bound on
the openings (`pibnd_short_prove`), argued modulo each prime under MSIS modulo
each `p_j`, closed that. With `q` prime it is not needed and not run; it is kept
as `CONFIG=-DSHUFFLE_PIBND=1` (same tests, plus `the norm bound leaves room for
the integer argument`, `2 B + 2N < q / 2`), with `ANEX_E_INF = TAU` since its
last row holds constants up to `MSGS`.

### 5.5 Pi_SMALL's parameters, against Lemma 2 of the AEx paper

* **Columns.** Code length `l = AEX_COLS = 16384`, message length
  `g' = 2N + ETA`; the proximity term `2 max((g / (l - ETA))^ETA,
  (1 - 2 (g - g') / 3l)^ETA)`, minimized over `g' <= g <= l`, is `2^-128.3`.
* **Algebraic term,** `18 TAU / q^AEX_DEG`. Challenges live in `GR(q,2)`, built
  as `Y^2 - AEX_NR` with `AEX_NR = 5` a non-residue modulo `q` (checked by a
  test), so `18 * 1024 / q^2`, about `2^-160`.
* **One pass** (`AEX_REPS = 1`). Lemma 2's bound is for the interactive
  protocol; with one pass there are no repetitions to bind under Fiat-Shamir.
  `aex_sample_I` derives the columns from the Merkle root and the openings, so a
  prover can re-roll the openings' masks to move the column set alone; what it
  then faces is the column term, `2^-128.3`.
* **Transcript.** `pismall_hash` absorbs the Merkle root, the prover's
  commitment to `d = -A s_0`, and the statement (`A` and every `t_i`).

## 6. The product argument and its repetitions

If `(**)` fails in a slot, a pass accepts only if the uniform challenge hits a
root of a degree-`MSGS` polynomial there: `MSGS / q`, about `2^-77` at
`MSGS = 1000`. `SHUFFLE_REPS = ceil(LEVEL / (floor(log2 q) - ceil(log2 MSGS)))
= 2` passes give `2^-154`. The failing slot is fixed before any challenge, so
the errors multiply, provided Fiat-Shamir binds the passes.

### 6.1 Binding the passes under Fiat-Shamir

Were each pass's challenges a hash of its own messages, a prover would grind
the passes one at a time, `SHUFFLE_REPS / eps` queries instead of
`eps^-SHUFFLE_REPS`; chaining passes does not help. Every challenge must depend
on every first message:

* **`tau, mu`.** The `P_i` and `Pi_SMALL` are sent once (`run()`) and every
  pass's `tau, mu` hash them. They can be shared although `rho` is per pass
  because they are committed under the original key: `lin_prover` and
  `lin_verifier` take a second key (`pkey`) for the middle commitment, sharing
  `A1` with the `rho`-compressed key. Re-rolling the `P_i` re-rolls every pass.
* **`beta`.** Every pass commits its `D_i` (`shuffle_prover_commit`) before
  `shuffle_beta_hash` draws every pass's `beta` from one hash of the statement,
  the `P_i`, every pass's `rho, tau, mu` and every `D_i`; only then are the
  `s_i` and linear proofs computed (`shuffle_respond_verify`).
* **`rho`** depends on the statement only (Section 9); **`Pi_LIN`'s** challenges
  are bound within each proof (Section 7.1).

## 7. The challenge sets

**Pi_LIN.** `bdlop_sample_chal` draws `beta` as the difference of two ternary
vectors of weight `NONZERO = 9`. After substituting the responses, the last check
of `lin_verifier` is `beta L = 0` for the residual
`L = coef[0] m_x + coef[1] m_p + coef[2] - m_x'`, so a relation false in one slot
passes exactly when `beta` vanishes there. The test `the challenge zero divisor
modulo p_1 is invertible modulo q` carries a legal `beta` (9 coefficients `+1`,
9 `-1`) that vanished in a slot modulo a 44-bit NTT prime; modulo `q` it is
invertible, and that no challenge difference is a zero divisor is **not
proven**, only about `2^44` harder to refute. Each instance is taken to be worth
about `1 / q`, **heuristically**; the proof has no extraction argument of its
own. `NONZERO` is not load-bearing for this (the set has more than `2^98`
elements, against the `2^87` that would matter); it sets `||beta r||`, hence
`SIGMA_C` and the width of every response.

**Pi_BND.** Baum et al. [8] prove the amortized proof for `C = {0,1}` (Theorem 1:
`n >= lambda + 2` columns, extracted `||s'|| <= 2B`) and `C = {0} u {+-X^j}`
(Theorem 2: slack `2 sqrt(d) B`). `pibnd_sample_c` draws uniform bits, the
`C_Bnd = {0,1}` of Figure 4 of the CCS 2023 paper, with `NTI = 130 >= kappa + 2`,
so a challenge difference is `+-1`. Theorem 2 would be about 13 times smaller,
but its factor `sqrt(d) = 64` would take `B_DDec` from `2^84.4` to `2^88.6`, past
`q / 2` (Section 8). `bdlop_open`, inside `pismall`, is called with factor one.

### 7.1 Repeating each linear proof

Each linear proof runs `LIN_REPS = ceil(LEVEL / floor(log2 q)) = 2` times.
`lin_hash` absorbs the statement, both keys and the first messages `u, t, tp,
_t` of every repetition, and `lin_chal` draws all challenges from that one hash,
so re-rolling any first message moves every challenge and a forged relation must
survive all of them: about `q^-2 = 2^-174` a relation, under the heuristic
above. Different relations have separate hashes, so a cheating prover, needing
one forged relation per pass, works on them separately: about
`SHUFFLE_REPS * 2^174` hash queries.

First messages are not sent: the verifier rebuilds `t = A1 z - beta c1`, its
analogues and `u` from the responses and challenges and checks their hash. One
rejection test covers a proof's `3 LIN_REPS` openings (Section 8.1), so an abort
re-rolls only that proof and `SIGMA_C` is unaffected.

## 8. Parameters: the modulus and the lattice estimates

Theorem 2 of the CCS 2023 paper needs `q > 2 (B_Dec + B_DDec)`. Its Appendix B
bounds `Pi_BND`'s slack as `B-hat_Bnd <= sqrt(2N) sigma-hat_Bnd <=
1.35 N sqrt(N) ||E||_inf`, for `B_DDec < 2^76.5`, omitting the `tau` statements
and `NTI` columns `S'C'` sums over. Theorem 1 of [8] requires
`sigma >= sqrt(ln 12 rho) s sqrt(l n)`, a factor `sqrt(tau NTI)`, which
`src/pibnd.cpp` carries (`SIGMA_ANEX`, `SIGMA_ANEX_HAT`). Instrumenting
`pibnd_rej_sampling` with `{0,1}` challenges, `tau` 16 -> 64 adds 1.03 bits to
`||S'C'||` and `NTI` 8 -> 32 adds 0.98, so `||S'C'|| ~ 0.49 B_Com sqrt(k N tau
NTI)`, past the paper's `sigma_Bnd` from `tau NTI = 2^13.9` on. Restored, at
`N = 4096`, `NTI = 130`, `tau = 1000`, decryption needs `q > 2^84.4`: hence 88 bits.

`pibnd_rej_sampling` takes `M` from the norm it masks, so no `sigma` is invalid;
a small one costs restarts. `sigma_Bnd` is about 86 times `||S'C'||` where
`0.954` suffices, so `B_DDec` is about six bits larger than needed. They are not
spent: that needs a tail bound on `||S'C'||` argued rather than fitted, a new
modulus and a fresh estimator run. At this looseness the halfspace test does not
pay: the term it removes is `12 ||S'C'|| / sigma = 0.14`, so the two-sided `M`
is 1.15 and acceptance 0.87, against 0.50, and no halfspace bit leaks. The rule
is which of `12 ||v|| / sigma` and `ln 2` is larger; `Pi_LIN` keeps the test.

| lattice estimator | `q = 2^78` (paper) | `q = 2^88` |
| --- | --- | --- |
| BGV, rank-1 RLWE, `n = 4096`, ternary secret, error `p` times ternary | `2^179.8` | `2^157.7` (dual hybrid, `beta = 429`) |
| BDLOP hiding, MLWE of rank `WIDTH - HEIGHT - SIZE = 1` | | `2^155.8` |
| BDLOP binding, SIS at `beta = 2^21.5` | | no solution exists |

The error `p e` is modelled as a discrete Gaussian of the same deviation.
**Binding is statistical:** the binding lattice has dimension `N WIDTH = 16384`
and determinant `q^(N HEIGHT)`, so its shortest vector is around `2^27`, while
the verifier's bound on a masked opening was `2^21.5` when estimated and is now
lower (`bdlop_test_norm`: `8 SIGMA_C sqrt(N) = 2^20` per polynomial). Two
openings that short cannot differ, so the commitment needs no MSIS assumption.
BDLOP hides only while `WIDTH > HEIGHT + SIZE`, so `SIZE` stays 2.

### 8.1 Rejection sampling of the linear proof

`rej_accum` and `rej_decide` run Figure 2 of the CCS 2023 paper with `b = 1` on
the concatenation of a proof's `3 LIN_REPS` openings: reject when `<z, v> < 0`,
then accept with probability `exp((-2 <z, v> + ||v||^2) / 2 sigma^2) / M`, where
`M = exp(||v||^2 / 2 sigma^2)` is the smallest value dominating the ratio inside
the halfspace. Responses are then independent of the witness but for one
halfspace bit per proof. Without the halfspace test this `M` would not dominate
the two-sided ratio and the statistical HVZK of the paper's Theorem 8 would
fail. At `SIGMA_C = 2^11` the batched `||v||` measured about 1150 over nine
openings (`LIN_REPS = 3`): `M = 1.17`, acceptance 0.43; six openings now.

## 9. The compression by rho

`shuffle_compress` folds the `SIZE` components of each message as
`ms_i = sum_j rho_j m_{i,j}` (`rho_0 = 1`), and the proof is about the compressed
lists, so a change `Delta` to the output with `sum_j rho_j Delta_j = 0` is
invisible. `shuffle_rho_hash` derives `rho` from the input commitments, the
output list's *components* and the pass index, so a collision for one list is
not one for the list that induces it. The residual is `1 / q` a pass, `2^-174` over two; a prover cannot
move one pass's `rho` without changing the list, which moves all of them, so
this layer composes by construction. Test: `shuffle proof rejects a compression
collision`, built against the `rho` the honest list induces.

## 10. Proofs of re-encryption and decryption

**Re-encryption.** Each mix server publishes `P_i = [[E_i]]` for the encryption
of zero `E_i = (a rho_i + p e1_i, b rho_i + p e2_i)` it adds to input `i`, and
one `Pi_SMALL` over all of them (`pismall_mix_prove`, `-DPISMALL_MIX`):

```
row 0    P_i.c1    = r_0 + sum_j A1[0][j] r_{j+1}
row 1    P_i.c2[0] = sum_j A2[0][j] r_j + a rho_i + p e1_i
row 2    P_i.c2[1] = sum_j A2[1][j] r_j + b rho_i + p e2_i
```

with `r, rho_i, e1_i, e2_i` ternary, at Section 5.5's parameters. The verifier
forms the shuffle's commitments `P_i + (0, c_i)` itself (`verifier_commitments`),
so a server cannot commit to `own - c_i` and open to a ciphertext of its choice
(test `a mix server that commits to other than a zero is rejected`). `Pi_SMALL`'s
commitment to `d` has three rows; it must bind but not hide, so the third row of
`A2` is from a public seed (`aex_A2x`) and the key keeps `SIZE = 2`.

**Decryption.** Trustee `j` publishes `S_j = [[s_j]]` and, for ciphertext
`(u_i, v_i)`, `t_ij = s_j u_i + p E_ij` with `E_ij` from `[0, BOUND_D)`,
`Y_ij = [[E_ij]]`, and:

* a linear proof that the openings of `S_j`, `Y_ij` satisfy `u_i s + p E = t_ij`
  (`dlin_prove`): two openings, the same `SIGMA_C`, batched rejection sampling,
  `LIN_REPS = 2` challenges from one hash, so Section 7's `1 / q` heuristic. Its
  hash binds the key, both commitments, `u_i`, `t_ij`, `i` and `j`;
* one `Pi_BND` over its `Y_ij` (`pibnd_dec_prove`, `-DPIBND_DEC`), `E_ij` the
  last row with infinity norm `BOUND_D`. It is relaxed: it gives Section 8's
  slack bound `sqrt(2N) sigma-hat`, about `2^79.7` at `MSGS = 1000`, which `q` is
  sized against. `sigma-hat ~ 2^73.2` is past the samplers' exact range, so that
  row is the convolution `z1 + K z2` of Micciancio and Walter (CRYPTO 2017, Thm
  3), `z1` of width `2^50`, `K = 2^44` (`pibnd_sample_wide`), within `2 eps` of
  the target as `2^50 >= sqrt(2) K eta_eps(Z)`, `eta_eps(Z) ~ 5.3` at `2^-128`.

`E_ij` is one-sided where the paper's is symmetric; the bound proven is the
same. Tests: `a trustee whose partial decryption is wrong is rejected`; `a
trustee whose noise is out of bounds is rejected` sets one coefficient to `2^84`
with a consistent share, so only `Pi_BND` can fail: the honest prover then gives
up, which is what the test observes, and the verifier's norm test is not
exercised separately.

## 11. What is not established

* **`Pi_LIN` has no extraction argument.** Its `1 / q` per instance is the
  heuristic that no challenge difference vanishes in a slot, and the Theorem of
  Section 3.1 assumes the extracted differences do not all vanish in any slot.
  Where they all do, the argument says nothing about the list: a hole of
  unknown size, not a few bits. Closing it needs a challenge set with invertible
  differences, or a bound on how many slots a short non-zero element can vanish
  in.
* **No simulator** is written (Section 4.2). Not reviewed: the linear proof
  beyond its challenge set and masking; the proof of Lemma 2 of the AEx paper.
* **`sigma_Bnd`** follows a fitted bound, not an argued one (Section 8).
* **The election.** Key generation is a dealer: nothing proves the `s_j` sum to
  the key behind `pk` or that the BGV key is well formed. Proofs of
  re-encryption are per server and per list, not bound to each other or to the
  server's index beyond their statement; `Pi_BND`'s hash binds its statement
  only; no hash of the mix servers or trustees takes an election identifier.
