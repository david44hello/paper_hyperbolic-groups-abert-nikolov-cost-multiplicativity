# Malnormality in `F_100`, `δ`-hyperbolic Schottky `F_2` embedding, Cayley tree spectral gap, `CAT(0)` wall-metric Gaussian kernel PSD, and unique-witness `Σ^0_3` Cantor reduction

The [single compared theorem](RegistryChallenge.lean) proves the free basis and exact malnormality of `J = ⟨b_1, ..., b_99, w⟩` in `F_100` (§2.2, Lemma 2.2), the quasiconvex Schottky `F_2` linear quasi-isometric and free embedding in any left-invariant `δ`-hyperbolic metric group (§2.1, Lemma 2.1), the uniform `2√3` adjacency norm and `√3 / 2 < 1` spectral gap on the `4`-regular Cayley tree of `F_2` (§4.3), conditional negative definiteness of `CAT(0)` hyperplane distance together with positive semidefiniteness of the Gaussian covariance kernel `K_{q,n}` (§4.1), and the unique-witness continuous `Σ^0_3` reduction on Cantor space (§6.2, Lemma 6.3), formalizing the five core unconditional engines of [*Hyperbolic Groups Break Abért–Nikolov's (2012) Cost Multiplicativity at Every Index*](https://doi.org/10.5281/zenodo.25185506) in Lean `v4.35.0`.

The [statement](RegistryChallenge.lean) imports only Mathlib and uses zero custom definitions, zero custom interface structures, and zero custom axioms. The [proof](RegistrySolution.lean) imports Mathlib together with the unconditional modules `HyperbolicCost.MalnormalityAndFibering`, `HyperbolicCost.SchottkyAndSpectralGap`, `HyperbolicCost.WallKernelAndSpectra`, and `HyperbolicCost.Sigma03UniqueWitness` (backed by `HyperbolicCost.Core`, with zero conditional interfaces). The [guide](WHAT_TO_READ.md) explains the proofs and kernel-replay checks, and lists the [6 mapped declarations](CLAIM_MAP.tsv). External geometric-group-theory, ergodic-theory, and descriptive-set-theory constructions (Rips/Wise/Agol virtual specialness and hyperbolicity of `G^{(m)}`, `L^2`-Betti vanishing, Gaboriau cost identities, Abért–Weiss Bernoulli lower bounds, Polish weak and `τ_mix` action spaces, and Theorems A–D of Sections 1, 3, 5, and 6) remain outside the comparison.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module has one deliberate placeholder warning; the solution and component library compile with zero warnings and zero open proofs. The command checks axiom dependencies for 6 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator` here to compare the proof against the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
