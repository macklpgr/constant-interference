# Degrees of freedom for every constant real Gaussian interference channel

Mack Grenfell · 1 January 2027 · Preprint

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [v1.0.1](https://github.com/macklpgr/constant-interference/releases/tag/v1.0.1)

We characterize the degrees-of-freedom region of a constant real Gaussian interference channel with arbitrary numbers of transmit and receive antennas. The formula uses Shannon entropies of independent finitely supported inputs and holds for every fixed channel matrix. A single encoder works for a finite list of linear forms. Each exact output confines the original rounded value to an interval of bounded length, uniformly in the input precision. We also realize each point of the region using a single bounded product input law in information dimension. For scalar channels we give a componentwise field criterion for all users to attain half a degree of freedom.

## Changes since [v1.0.0](https://github.com/macklpgr/constant-interference/releases/tag/v1.0.0)

Made the uniform diameter bound in Lemma 2 explicit. Expanded the rounding, Fourier and information-dimension arguments and clarified the relationship to the earlier finite-input formula.

## Scope and verification

The result concerns high-power asymptotics. The variational formula supplies no finite search bound. Run `python3 -B check/check.py` to test the five-user example and the transpose and index conventions in the simultaneous encoding lemma. These finite tests do not establish the limiting inequalities. For each fixed dilation in Lemma 2, the necessary collision condition depends only on the integer difference of two bins. Section 4 uses the resulting bounds on whole blocks, allowing dependence across channel uses.

Rebuild from the repository root with `cd paper && tectonic main.tex`.

The [earlier Lean formalization](lean/README.md) proves the fibre counts and finite entropy comparison for real algebraic coefficients. Its encoding theorem states a count of compatible bins. The diameter bound is explicit in the proof of Lemma 2 here. For arbitrary real coefficients those files give conditional reductions. The extension below completes the operational proof.

## Additional Lean checks

Lean now proves Lemma 2 for arbitrary real coefficients. One finite-range Borel encoder serves every row, with the fibre count and uniform bound on the diameter of compatible bins. The finite-law entropy comparison includes removal of the integer quotients under an average power constraint. The first supplement stops before the Gaussian and coding arguments. [Statements and replay](lean/supplement/README.md) · [Axiom report](lean/supplement/audit.txt)

## Further Lean results

Lean proves Theorem 1 for arbitrary constant real matrices, with independent uniform messages, deterministic encoders, Borel decoding, average power and per-user average error. [`Channel.degrees_of_freedom`](lean/extension/OperationalLimit.lean) proves the Hausdorff limit. The code gives both uniform approximations and eventual compactness. Capacity uses arbitrarily large block lengths. The same limit holds for mixtures with independent random seeds and integrable errors and energies. The proof allows a constant power factor when selecting a deterministic code. The later information-dimension, attainment and field criteria remain written arguments.

[Proof guide and replay](lean/extension/README.md) · [Axiom report](lean/extension/audit.txt)

## Provenance

OpenAI Codex developed the arguments and wrote this preprint under Mack Grenfell’s direction. Gemini Neon reviewed an earlier draft. The manuscript has received AI checks. No human mathematical verification or peer review is claimed. Corrections and references to prior work are welcome in [Issues](https://github.com/macklpgr/constant-interference/issues).

The [paper](paper/LICENSE) is licensed under CC BY 4.0. The [code](LICENSE) is available under MIT.
