# Lattice-based verifiable mix-net

[![CI](https://github.com/dfaranha/lattice-verifiable-mixnet/actions/workflows/ci.yml/badge.svg)](https://github.com/dfaranha/lattice-verifiable-mixnet/actions/workflows/ci.yml)

Code accompanying the paper "Verifiable Mix-Nets and Distributed Decryption for Voting from Lattice-Based Assumptions", accepted for publication at ACM CCS 2023.

### Soundness: this branch carries a partial fix

Bootle, Lyubashevsky and Merino-Gallardo, ["Efficient Verifiable Mixnets from
Lattices, Revisited"](https://eprint.iacr.org/2025/658), showed that the proof
of shuffle of Aranha, Baum, Gjøsteen, Silde and Tunge (CT-RSA 2021), which this
mix-net extends, is not sound: Neff's product identity does not imply a
permutation over a ring that is not a field, only a permutation inside each CRT
component, and the components need not agree.

The `fix-pkc` branch replaces that product with the one from Lemma 5 of their
paper, taking `g(i) = i`: differences of distinct indices are non-zero integers
smaller than `q`, hence units, which is what the lemma asks and which holds
however far the ring splits. A second, independent hole found along the way — every
equality the verifier checked was NFLlib's element-wise `operator==`, true as
soon as the two sides agree in one of the 8192 NTT slots — was fixed on `main`
and is inherited here.

**This is the `flooding` branch**, off `full-protocol`: the trustees' 2^40
noise drowning is replaced by Gaussian flooding analysed with adaptive
Hint-MLWE, sized by `scripts/flooding_params.py` for 200,000 ballots, and `q`
is the prime `1428664771320348673` (2^60.31) that this allows, rather than the
88-bit prime `2^88 - 25 * 2^16 + 1` of the `single-prime` branch or the product
of two 44-bit NFLlib primes; [SOUNDNESS.md](SOUNDNESS.md) section 0 says what a
single prime changes. `include/zq.hpp` replaces NFLlib, with one 64-bit word a
coefficient, and the plaintext ring is a `zq` polynomial as well: this branch no
longer depends on NFLlib. What it kept of it is the sampler tags (`include/nfl.hpp`)
and the AES-256-CTR generator (`src/fastrandombytes.cpp`).

Lemma 5 also requires the committed permutation elements to lie in a set whose
differences are units. `\Pi_SMALL` shows that each `sigma_i` is a ring
constant -- every coefficient above the constant one is zero -- and over a
prime `q` that is enough: two distinct constants differ by a unit, and a
constant is the same value in every NTT slot, so every slot reads off the same
permutation. A prover who mixes the slots of the committed `sigma_i` as well as
the messages is rejected, since the result is not a constant. With a composite
`q` a second sub-proof, `\Pi_BND`, had to bound the norm of the openings as
well; it is kept as `CONFIG=-DSHUFFLE_PIBND=1`.

One pass of the product argument is worth `MSGS / q`, about `2^-50` at
`MSGS = 1000`, so it is run three times with challenges bound across the passes. The
same two passes cover the compression of the `SIZE` components of each message
by a vector `rho`, which is hashed from the commitments and the output
components and drawn afresh in each pass. The linear proof's challenges are
sparse ternary differences, and nothing proves those invertible in a ring that
splits all the way, as an NTT needs; each is taken to be worth about `1 / q`,
which no known zero divisor contradicts, and the proof is repeated three times
against challenges bound to each other.

**The modulus is 61 bits rather than the paper's 78**. With 2^40 drowning
it had to be 88, because the slack bound feeding the distributed-decryption
budget drops a factor that the amortized proof's own correctness analysis
requires; with Gaussian flooding that slack is `2^56.31` and decryption is
correct below `q / 2 = 2^59.31`. `scripts/flooding_params.py` puts every RLWE
instance, including the key and randomness after the trustees' hints, at 227
bits or more core-SVP and the commitment's hiding at 204, so the ring degree
stays at 4096. `\Pi_SMALL` draws its challenges from the quartic extension of
`Z_q` (`AEX_DEG = 4`), since the quadratic one gives only `2^-106.5`. Binding turns out to need no assumption at all at these dimensions: no
two openings that short can differ. See [SOUNDNESS.md](SOUNDNESS.md) section 9.

**Read [SOUNDNESS.md](SOUNDNESS.md) before relying on any of this**, starting
with section 0; sections 1 to 12 were written for the composite modulus.

The only library dependency beyond GMP and MPFR is [FLINT](https://flintlib.org/doc/); unlike the other branches, this one does not use NFLlib.
FLINT is usually included in package managers and can be easily installed in most systems out there. FLINT 3.1 or later is required: the code uses the `flint_rand_init()` family introduced in that release, and the `fmpz_mod_poly_{get,set}_coeff_mpz()` functions it used to call were removed in FLINT 3.5.
GMP, MPFR and MPC are also required, all of them available as packages (`libgmp-dev`, `libmpfr-dev` and `libmpc-dev` on Debian-based systems). MPC only provides the `mpc.h` header included by `poly.h`; no MPC symbol is linked.
The voters' ballot proofs use [LaZer](https://github.com/lazer-crypto/lazer), the submodule `third_party/lazer` (branch `skip-zeros` of [this fork](https://github.com/dfaranha/lazer), with fixes and speed-ups); fetch it with `git submodule update --init third_party/lazer`. The first `make` of `voting` builds it, HEXL included.

The code is compiled as `gnu++17`, pinned in the `Makefile`: the GNU dialect is needed for the `Q` suffix on the `__float128` literals in `param.h`. The generator uses AES-NI, which `-march=native` enables on any x86-64 processor that has it.

### Building and running the code

For building the actual code, run `make` inside the source directory. This will build the binaries for `bdlop`, `bgv`, `pismall`, `pibnd` and `shuffle` to test and benchmark different modules of the code, and `voting`, which runs the mix-net end to end.

The binaries respectively implement the BDLOP commitment scheme, the distributed BGV cryptosystem, the two zero-knowledge proofs and the shuffle itself. Tests and benchmarks are included for each of them, such that they can be used independently. Each binary exits non-zero if any of its tests failed, so a run can be checked without reading the output.

`voting` puts them together, with `MSGS` voters, 4 mix servers and `PARTIES`
trustees, and runs every proof of the paper's protocol:

- the trustees share a BGV key, and each share `s_j` is committed to and
  published as `[[s_j]]`;
- each voter encrypts a vote for one of 8 candidates and proves the ballot well
  formed, which the board checks (below);
- each mix server in turn re-encrypts every ciphertext with a fresh encryption
  of zero `E_i`, publishes a commitment to each `E_i` and proves, with one
  amortized `\Pi_SMALL` over all of them, that each opens to an encryption of
  zero with randomness of coefficients at most 121, given as five
  balanced-ternary digits (`pismall_mix_*` in `include/pismall.h`). The
  verifier adds each input into the commitment to its `E_i` itself, which gives
  the commitments to the re-encryptions, and the server publishes the
  re-encryptions permuted with a proof of shuffle over those;
- each trustee publishes its partial decryption `t_ij = s_j u_i + p E_ij` of
  every ciphertext of the last list, with Gaussian flooding noise `E_ij` (a
  PRF of the ciphertext under the trustee's share, so a ciphertext decrypted
  twice gives the same share), a commitment to each `E_ij`, a linear proof per ciphertext that the openings of `[[s_j]]` and
  `[[E_ij]]` satisfy that equation, and one amortized `\Pi_BND` that every
  `E_ij` is bounded (`pibnd_dec_*` in `include/pibnd.h`): `\Pi_DDec` of the
  paper. The shares are combined and tallied once every proof has been checked.

It also checks that a ballot proof moved to another voter or kept for a changed
ciphertext is rejected, that a ballot for two candidates cannot be proven, that
a ballot for a candidate past the last is rejected, that a mix server that
changes an output, replaces a ballot with one of its own, or commits to
something other than an encryption of zero is rejected, and that a trustee whose
partial decryption is wrong, or whose noise is far out of bounds, is rejected.
Everything public goes through bytes, and every check reads only what was
published: the key-share commitments; each ballot's ciphertext; each mix
server's output list, its commitments to the E_i, its proof of re-encryption
and its proof of shuffle (`mix_publish` and `mix_check`, the shuffle's
transcript written by `shuffle_prove_bytes` and checked by
`shuffle_verify_bytes`, which derives rho, the compression and every
challenge itself and reads the output messages from the published list); and
each trustee's shares, noise commitments, linear proofs and `\Pi_BND`. The
next server takes the list as read and the shares are combined as read.
Uniform elements are written at the 61 bits of q, the responses Golomb-Rice
coded about their width (in up to 128 bits), the opened columns of
`\Pi_SMALL` at 61 bits a symbol rather than the 16 bytes each is held in; the
column indices are drawn again by the verifier rather than sent
(`include/serial.h`, `pismall_*_write` and `_read`, `pibnd_dec_write` and
`_read`). The program prints the measured size of each part: per ballot for
the voters, per ballot and mix server for the outputs, the commitments, the
proof of re-encryption and the proof of shuffle, and per ballot and trustee for
the shares and the proofs of decryption. Section 13 of
`SOUNDNESS.md` describes the proofs of re-encryption and of decryption and what
they rest on. `pismall.cpp` and `pibnd.cpp` are each built twice into `voting`,
once per relation, as the `Makefile` explains. The election size is the
build-time `MSGS`: `make CONFIG=-DMSGS=25 voting` runs the same election as the
`voting` of lattice-voting-ctrsa21, 25 voters and 8 candidates, in about four
and a half minutes, three of them the ballot proofs, and half a GiB; at `MSGS =
4` it takes about a minute. `-DNCAND=<n>` sets the number of candidates and
`-DMIXERS=<n>` the number of mix servers.

The ballot proof (`src/ballot_proof.c`) shows, with LaZer's linear proofs, that
(u, v) = (ar + 2e1, br + 2e2 + m) with r, e1, e2 short and m a vote
for one of NCAND candidates, or 0 for a blank one. A vote for candidate j is
X^(64j): the proof is stated over LaZer's own ring of degree 64,
R_64 = Z_q[Y]/(Y^64 + 1), with R_q = R_64[X]/(X^64 - Y), and X^(64j) = Y^j is
one element of it rather than 64. The two encryption equations become 128
equations over R_64, one per piece of u and of v; the proof shows m binary and
equal to a u' with ||u'|| <= 1, which leaves only Y^j or 0, and Y^(64 - NCAND) m
binary, which in the negacyclic ring holds for j < NCAND and fails for
j >= NCAND, so NCAND is at most 64 (63 with the tests, which also try
NCAND + 1). Stating it over R_q and letting LaZer lift it made m and the last
row's witness 64 binary elements of R_64 each; this way the witness is 195
elements, not 384. It is bound to the election and the voter, so it cannot be
copied to another voter's ballot. `lazer/ballot.py` describes it, and
`lazer/ballot.h` is generated from it, from `third_party/lazer/scripts`, with
`sage lin-codegen.sage ../../../lazer/ballot.py > ../../../lazer/ballot.h`, for
a 93-bit proof modulus. LaZer's default target, a root Hermite factor of
1.0044, is about 102 bits core-SVP under the lattice-estimator, so the file asks
for 1.0036: MLWE 136.4 and MSIS 137.2 bits (`LWE.estimate.rough`, `SIS.lattice`
with `RC.ADPS16`), knowledge error 2^-127. The randomness (r, e1, e2) is a
discrete Gaussian (`SIGMA_R` in `include/common.h`), so the proof shows
||(r, e1, e2)|| <= 680.2 where ternary randomness needed 94.1; it is about
63.5 KB.

### Memory requirements

A `params::poly_q` occupies 32 KiB, and the proofs are dimensioned by parameters in the thousands, so some of these binaries are very memory-hungry. The large matrices are allocated on the heap at start-up rather than placed on the stack or in static storage: they are far too big for a stack frame, and keeping them out of static storage means the binaries build with the default code model and that AddressSanitizer can bounds-check them.

Peak resident memory at the parameters currently in the sources (61-bit q, a
ring element 32 KiB), measured on 2026-11-23 at small sizes and extrapolated:
every buffer here is linear in its size parameter, and the `pibnd` formula
reproduces the measured `TAU = 32` and `64`, `NTI = 16` runs to within 1%.

| binary    | peak resident memory | grows by |
| --------- | -------------------- | -------- |
| `bdlop`   | ~12 MiB | fixed |
| `bgv`     | ~12 MiB | fixed |
| `shuffle` | ~2.7 GiB at `MSGS = 1000` | ~2.7 MiB per message, measured at 8, 16 and 32 (81, 111 and 154 MiB) |
| `pismall` | ~3.7 GiB at `TAU = 1024` | ~3.6 MiB per relation, measured at 16 and 32 (149 and 207 MiB); the tests keep every `H[TAU][3][V]` codeword, which the prover alone makes a block at a time |
| `pibnd`   | ~300 MiB at `TAU = 1000`, `NTI = 130` | 32 KiB x (2 TAU V + 2 V NTI + R NTI) above about 6 MiB, dominated by the witness and statement matrices; it was 8.5 GiB before the challenge matrix was streamed a row at a time, and the row itself is now NTI bytes rather than NTI ring elements |

At the 88-bit q, with 64 KiB elements and two coefficients' worth of each
codeword symbol, the same table read ~13.8 GiB for `shuffle` (measured before
its buffers were trimmed), ~10 GiB for `pismall` and ~700 MiB for `pibnd`.

The shuffle grew by about 40% in memory and 90% in prover time when the proof
of shuffle was fixed: the linear proof relates three commitments instead of two,
so it carries a third masked opening. Measured at `MSGS = 4`, the prover went
from 578 to 1102 Mcycles and the verifier from 16.7 to 23.2 Mcycles at that
point.

Most of the prover's cost there is rejection sampling, which multiplies the
expected number of restarts rather than adding to the work of one, and the
structure around it has changed twice since. All of a proof's openings are now
masked and tested as one batch rather than three, and its first messages are not
sent at all -- the verifier rebuilds them -- which is what paid for running each
linear proof `LIN_REPS` times against challenges bound to one another. A proof
now takes about 1.7 restarts, and the benchmarks at `MSGS = 4` read 348 Mcycles
for `linear proof`, 70 for `linear verifier` and 20.9 Gcycles for
`shuffle-proof`. See SOUNDNESS.md sections 7.1 and 8.1.

Note that `pismall` defaults to `TAU = 1024` rather than the paper's 1000: its interpolation nodes are the `TAU`-th roots of unity, so `TAU` must be a power of two. The extra 24 relations are padded with zero witnesses and cost nothing in soundness.

Because the large buffers are heap-allocated, raising the stack limit is not needed.

These sizes are set by `MSGS` in `src/shuffle.cpp` and `TAU` (and `NTI`) in `src/pismall.cpp` and `src/pibnd.cpp`. Each can be overridden at build time, which is the easiest way to smoke-test the proofs on a machine that cannot hold the full instance:

```
$ make CONFIG="-DTAU=8 -DNTI=8" pibnd
$ make CONFIG=-DTAU=8 pismall
$ make CONFIG=-DMSGS=16 shuffle
```

Leave `CONFIG` empty to build the sizes used for the paper's benchmarks.

### Continuous integration

`.github/workflows/ci.yml` builds every binary and runs its tests on each push and pull request, at reduced parameters so that a run fits in a runner: `TAU = 8` for the proofs, `MSGS = 4` and `MSGS = 5` for the shuffle and `voting`, the latter to cover the odd-`MSGS` branch in the prover. A second, non-blocking job repeats the smaller binaries and the shuffle under AddressSanitizer and UBSan.

The workflow builds FLINT from source and caches it, rather than installing it from `apt`: no current runner image ships a new enough version, since Ubuntu 22.04 packages FLINT 2.8.4 and 24.04 packages 3.0.1, both below the 3.1 this code requires.

__WARNING__: This is an academic proof of concept, and in particular has not
received code review. This implementation is NOT ready for any type of
production use, in particular because the linear proof's soundness rests on the
heuristic described above and in [SOUNDNESS.md](SOUNDNESS.md).
