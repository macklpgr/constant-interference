# Channel encoding in Lean

Partial formalization of Lemma 2 and the finite entropy comparison leading to (6) in [the paper](../paper/main.pdf). Developed and written with OpenAI Codex under Mack Grenfell’s direction, 31 December 2026. No human mathematical review or peer review.

## Replay

Use Lean 4.37.1 with mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From this directory, with Elan installed, prepare mathlib and run the checker.

```sh
lake update
lake exe cache get
lake env lean -j2 -DwarningAsError=true Channel.lean
```

The test recorded in [audit.txt](audit.txt) used the existing-build method below. It reads compiled mathlib files directly. For another installation with the same Lean version and a matching built mathlib and dependencies, use absolute paths

```sh
LEAN_BIN=/path/to/lean ./replay.sh /path/to/project/.lake/packages
```

The final commands print the axioms of the main results. Expect only `propext`, `Classical.choice` and `Quot.sound`. The parameters and hypotheses in each theorem statement are essential to its meaning.

## Checked scope

All names below are in `Channel`. The row family and the scalar input index set are finite. A vector output selects a list of scalar rows. The grid uses the floor of each real linear form. Entropies use bits on an arbitrary finite sample space with nonnegative real weights summing to one.

| Result | What the statement gives |
| --- | --- |
| `algebraic_encoding` | For every family of real algebraic coefficients, one map on the real line has a measurable, finite-range restriction to each interval [0,N] for natural N. The same positive integers K and C bound exact values per bin and bins per exact value, for every row and scale. |
| `algebraic_comparison` | For any block on [0,2ⁿ], the finite entropy comparison and scalar bound hold with constants chosen before the precision, block length, sample space and law. |
| `Encoding.block`, `Encoding.converse` | For arbitrary real rows, transfer the two fibre bounds of any given encoder through time compression to joint and scalar entropies. |
| `compress_time`, `Law.Independent.pack_users` | One choice of weights preserves all selected output entropies. Applying the same scalar map and weights separately to independent user blocks preserves independence. |
| `Table.at_precision`, `Table.comparison` | Conditional general-real results. Explicit table and probability hypotheses yield the two bounds in Lemma 2 and the finite entropy comparison for all sufficiently large precisions. |

For a block of T uses and r selected rows, let Δ be total entropy minus interference entropy. The algebraic result gives

```text
Δ_grid ≤ Δ_packed + r T (log₂ C + log₂ K)
H(packed scalar row) ≤ T (n + log₂ U + log₂ K)
```

U bounds the number of grid values per scalar row after dividing by 2ⁿ. Both row lists use the same encoder and weights. Dependence between uses and between observed rows is unrestricted. The weights can depend on the finite array of inputs and are chosen before its probability law.

## Proof boundary

For algebraic coefficients, `algebraic_table` adjoins the finite coefficient family to the rationals. The proof uses the trace-dual basis, proves the transpose identity and clears denominators. There is no boundary. `Table.no_boundary` keeps the rounded integers unwrapped, using the Lean convention that an integer modulo zero is itself. This gives constant bounds in both directions.

For arbitrary real coefficients, `Table` specifies the two multiplier expansions, integer coordinates, uniqueness and uniform bounds. Given this data, Lean checks the rounding error, carry count, boundary count, collision condition, measurable exceptional sets, amplification over integer differences, scalar projection and choice of repetition count. The proof chooses dilations by successively reducing the expected number of surviving differences.

For a requested ε > 0 the remaining inputs to `Table.comparison` are a suitable table, a probability measure on [0,1], positive integers M and b, and a cutoff L. The one-trial cost must be at most 2^(εb/2). For each integer difference z with |z| > L the probability of `Table.bad M z` must be at most 2^(-(b+1)). The construction of suitable tables for transcendental coefficients, the torus equidistribution estimate and their joint parameter choice remain unproved here.

The source starts the entropy comparison with bounded input blocks. Gaussian noise, quotient removal, coding arguments, the capacity-region limit, information dimension, exact attainment and the half-degree criterion are outside its scope.
