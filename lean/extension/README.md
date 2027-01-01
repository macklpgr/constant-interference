# The Gaussian channel and its high-power limit

[OperationalLimit.lean](OperationalLimit.lean) proves Theorem 1. For any constant real channel matrix, `Channel.degrees_of_freedom` gives convergence of the normalized capacity region to the closure of the finite entropy boxes in Hausdorff distance. The theorem has no outstanding coding or entropy assumptions. `Channel.compact_normalized` gives eventual compactness and nonemptiness. `Channel.both_directions` gives both uniform approximations with explicit nearby points in the sup metric.

[Mixture.lean](Mixture.lean) fixes the channel model. All names below belong to `Channel`. Users form an arbitrary finite type. The numbers of transmit and receive coordinates can vary by user. `Gains` allows arbitrary real entries. `Source` assigns each user its own finite alphabet, probability law and real vector for each letter. The joint law is the product across users.

The denominator of each box is `Source.peak`, the maximum entropy of one scalar noiseless output. The numerator `Source.gain` subtracts the entropy of the interference vector from that of the total received vector. The closure `region` includes the origin, even if the channel vanishes. Entropy is in bits.

## Operational definitions

A `Block` has a positive length, independent uniform messages, a deterministic encoder for each transmitter and Borel decoding regions for each receiver. Its error is averaged over messages and the product density of independent unit-variance Gaussian noise. Energy is averaged over messages and summed across transmit coordinates and time.

Membership in `capacity a P` requires nonnegative rates and, for each positive tolerance and minimum block length, a single code meeting every user's power, error and rate constraints. This uses arbitrarily large block lengths. `normalized` divides each coordinate by half the binary logarithm of power.

## Converse

- `decoder_bound` compares the actual Gaussian decoding probabilities to a reference distribution centered at integer bins with variance two. This bounds the finite conditional entropy using a dimension term and twice the error times the message length.
- `Block.grid_rate` applies the bound to the whole code. The [first supplement](../supplement/README.md) supplies the encoding and power comparison simultaneously for all receiver rows.
- `finite_outer` chooses its constants before the power and code. One source works for every user. `operational_outer` takes reliable codes and then lets power grow. Every normalized rate vector lies within any prescribed positive tolerance of a finite box for all sufficiently large powers.

## Achievability

- [Typical.lean](Typical.lean) and [Spacing.lean](Spacing.lean) construct a common linear combination of independent digit copies. `Source.spaced` proves the energy and separation estimates outside a set of small probability. The coefficient search uses a finite grid.
- [Reception.lean](Reception.lean) and [Transmit.lean](Transmit.lean) use Borel decisions on closed balls, together with a uniform Gaussian tail bound. `Source.reliable_decisions` supplies a single choice of coefficients and decisions for all receivers. The decoded token represents the noiseless output word. By `Source.token_gain` its information about the user's input equals the number of digits times the one-letter entropy difference.
- [Fano.lean](Fano.lean) bounds the information loss due to decision error. [GaussianKernel.lean](GaussianKernel.lean) and [HardBlock.lean](HardBlock.lean) identify the finite-channel codebook error exactly with that of a Gaussian block code, preserving the power and rate bounds.
- [Finish.lean](Finish.lean) reduces the remaining coding step to two finite statements. [RegionLimit.lean](RegionLimit.lean) passes from a discrete sequence of powers to all sufficiently large powers. Compactness gives a common threshold for the entire limiting region.

[FiniteCoding.lean](FiniteCoding.lean) proves the random coding statement for independent finite users. It handles zero-rate users and produces a single deterministic codebook meeting all average error bounds. [OperationalLimit.lean](OperationalLimit.lean) uses this result and the finite error-entropy bound to supply both inputs to the reduction.

[RandomSeeds.lean](RandomSeeds.lean) also proves `Channel.seeded_limit` for random mixtures of local codes with common lengths and message sizes. The seed is independent of the messages and noise. Error and energy must be integrable. Selecting a deterministic code costs at most a factor of $2K+1$ in power for $K$ users, which disappears after normalization.

The export step checks the main theorem, both directed bounds, compactness and the seeded limit with Lean’s default kernel. Use a built Git checkout of the pinned mathlib revision. The supplied dependency builds are trusted.

The information-dimension, fixed-law attainment and field-membership results later in the paper are outside this proof.

## Reproducing these checks

Use Lean 4.37.1 and compiled mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` with its dependencies. From this directory run

```sh
python3 -B replay.py /absolute/path/to/.lake/packages
```

The checker builds the additional modules and their local dependencies from [the first supplement](../supplement/README.md) in a temporary directory. It treats warnings as errors. See the [recorded output](audit.txt) for the axiom checks.

OpenAI Codex developed this formalization under Mack Grenfell’s direction. No human mathematical verification or peer review is claimed.
