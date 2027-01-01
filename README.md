# Degrees of freedom for every constant real Gaussian interference channel

Mack Grenfell · 31 December 2026 · Preprint

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [Version 1.0.0](https://github.com/macklpgr/constant-interference/releases/tag/v1.0.0)

We characterize the degrees-of-freedom region of a constant real Gaussian interference channel with arbitrary numbers of transmit and receive antennas. The formula uses Shannon entropies of independent finitely supported inputs and holds for every fixed channel matrix. A simultaneous encoding lemma replaces rounded observations of linear forms by exact observations with a uniform bound on the entropy error. We also realize each point of the region using a single bounded product input law in information dimension. For scalar channels we give a componentwise field criterion for all users to attain half a degree of freedom.

## Scope and verification

The result concerns high-power asymptotics. The variational formula supplies no finite search bound. Run `python3 -B check/check.py` to test the five-user example and the transpose and index conventions in the simultaneous encoding lemma. These finite tests do not establish the limiting inequalities. For a close reading, start with Lemma 2 and the passage from block entropies to the single-letter formula in Section 4.

Rebuild from the repository root with `cd paper && tectonic main.tex`.

The [Lean formalization](lean/README.md) proves the encoding and finite entropy comparison for real algebraic coefficients. It gives conditional reductions for arbitrary real coefficients. The general channel theorem and its limiting arguments remain written proofs. This supplement follows the initial release.

## Provenance

OpenAI Codex developed the arguments and wrote this preprint under Mack Grenfell’s direction. Gemini Neon reviewed an earlier draft. The manuscript has received AI checks. No human mathematical verification or peer review is claimed. Corrections and references to prior work are welcome in [Issues](https://github.com/macklpgr/constant-interference/issues).

The [paper](paper/LICENSE) is licensed under CC BY 4.0. The [code](LICENSE) is available under MIT.
