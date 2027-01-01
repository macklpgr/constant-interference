# Simultaneous encoding for real interference channels

Lean verifies Lemma 2 of *Degrees of freedom for every constant real Gaussian interference channel* for **arbitrary real coefficients**, together with the finite entropy comparison used in Section 4. All theorem names below are in `Channel`.

## Checked statements

**`real_encoding`** takes a finite family of real linear forms on a finite set of coordinates and any ε > 0. There are integers C > 0 and n₀ such that for every n ≥ n₀ one finite-range Borel map f from [0, 2ⁿ] to ℝ works coordinatewise for every listed form L.

- In each fixed bin ⌊L(x)⌋ there are at most 2^(εn) distinct values of L(f(x)).
- Equality of encoded outputs implies |⌊L(x)⌋ − ⌊L(y)⌋| < C. The proof also gives at most C possible bins per encoded output.

**`power_comparison`** works on any finite probability space. Let T be the block length, p the number of input scalars per use and r the number of rows in each of two selected lists. Suppose the expected sum of (x/2ⁿ)² over all inputs and times is at most AT. Let Δ denote total minus interference entropy in bits, using joint observations of the two lists. Then

```text
Δ_grid ≤ Δ_packed + T [r (log₂ C + εn) + 2 (A + 4p + r)]
H(packed scalar row) ≤ T (n + log₂ U + εn)
```

The grid uses floors of the original observations. Packing takes nonnegative remainders modulo 2ⁿ, applies f, then combines times with common real weights. C, U and n₀ depend only on the family and ε. The weights may depend on the input array and work for every law and row selection. `real_comparison` gives the cube version without the term 2(A + 4p + r). `Law.Independent.pack_remainders` separately proves preservation of independence across users.

## Proof route

- [Progression](Progression.lean), [Pairing](Pairing.lean) and [Tables](Tables.lean) give an alternative to the transcendence-basis argument. Rational spans of monomials have polynomial growth. Choose three consecutive layers with small relative growth. On the middle layer construct a perfect pairing ℓ(xy) by extending a maximal nonsingular subspace. Inner basis elements give independent coordinate functionals on the outer layer. Extending these to a dual basis and clearing denominators yields both multiplier identities and rationally independent speeds.
- [SmallBox](SmallBox.lean) integrates a squared exponential sum using real cosines. With h interior coordinates and frequency cube side N, the collision event has probability at most 8/Nʰ for all sufficiently large absolute integer differences when the modulus is a sufficiently large multiple of N.
- [Encoding](Encoding.lean) chooses all parameters and applies the rounding, counting, repetition and projection proofs in [Channel](Channel.lean), adapted from the earlier algebraic and conditional development.
- [Quotients](Quotients.lean) and [Reduction](Reduction.lean) charge integer side information by a Kraft bound and prove the two-way carry estimate.

## Replay

Use Lean 4.37.1 and an existing compiled mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` with its dependencies. From this directory run

```sh
./replay.sh "$PROJECT/.lake/packages"
```

Set `PROJECT` to an absolute project directory. The script defaults to the matching Elan toolchain. Set `LEAN_BIN` to override the executable. It uses one thread, treats warnings as errors, and removes its temporary build directory. It does not fetch or verify dependency revisions. The main results print their axiom dependencies. Expect only `propext`, `Classical.choice` and `Quot.sound`.

The proof assumes no table, equidistribution estimate or Diophantine bound. It is noncomputable. Entropy statements use finite laws. Gaussian noise, Fano and coding arguments, the capacity-region limit, information dimension, exact attainment and the scalar half-degree criterion remain outside this verification.

[Replay transcript](audit.txt) · Developed and checked with OpenAI Codex under Mack Grenfell’s direction. No human mathematical verification or peer review is claimed.
