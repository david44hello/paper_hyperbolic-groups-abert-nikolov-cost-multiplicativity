# Reading the malnormality, Schottky embedding, Cayley-tree spectral gap, wall-metric kernel, and `Σ^0_3` reduction theorem

[HyperbolicCostTarget.hyperbolic_cost_malnormality_schottky_spectral_wall_and_sigma03](RegistryChallenge.lean) is the sole comparison. The [proof](RegistrySolution.lean) formalizes the five core unconditional engines of [*Hyperbolic Groups Break Abért–Nikolov's (2012) Cost Multiplicativity at Every Index*](https://doi.org/10.5281/zenodo.25185506). See the [public v1.06 source](https://github.com/david44hello/paper_hyperbolic-groups-abert-nikolov-cost-multiplicativity/blob/48bba5d2b59816b4a8bbc6b960c3b02157ac3392/P_133A_v1.06.tex), Section 2.1 (Lemma 2.1, lines 316–365), Section 2.2 (Lemma 2.2, lines 377–427), Section 4.1 (lines 683–720), Section 4.3 (lines 819–836), and Section 6.2 (Lemma 6.3, lines 1054–1085).

## Setting and Mathlib primitives

The compared statement in [RegistryChallenge.lean](RegistryChallenge.lean) imports only Mathlib (`Mathlib.Algebra.BigOperators.Group.Finset.Basic`, `Mathlib.Algebra.Group.Subgroup.Defs`, `Mathlib.Analysis.SpecialFunctions.ExpDeriv`, `Mathlib.Analysis.SpecialFunctions.Sqrt`, `Mathlib.Data.Finset.SymmDiff`, `Mathlib.Data.Finsupp.Defs`, `Mathlib.Data.Set.Finite.Basic`, `Mathlib.GroupTheory.FreeGroup.Basic`, `Mathlib.Topology.Clopen`, `Mathlib.Topology.Constructions`) and uses zero custom definitions, zero custom interface structures, and zero custom axioms.

The [proof](RegistrySolution.lean) uses the same ten Mathlib public imports and privately imports only the unconditional modules `HyperbolicCost.MalnormalityAndFibering`, `HyperbolicCost.SchottkyAndSpectralGap`, `HyperbolicCost.WallKernelAndSpectra`, and `HyperbolicCost.Sigma03UniqueWitness` (backed by `HyperbolicCost.Core`).

## Structure of the theorem and proof

1. **Free basis and exact malnormality of `J` in `F_100` (`MalnormalityAndFibering`, §2.2, Lemma 2.2).**
   - Constructs the `199`-vertex Stallings folded graph for `J = ⟨b_1, ..., b_99, a b_1 a b_2 ... a b_99 a⟩ ≤ FreeGroup (Fin 100)`, proving both injectivity of `jOAIHom : FreeGroup (Fin 100) →* FreeGroup (Fin 100)` (free basis) and exact malnormality (`∀ g ∉ J, ∀ x ∈ J, g * x * g⁻¹ ∈ J → x = 1`).
2. **Quasiconvex Schottky `F_2` linear quasi-isometric and free embedding (`SchottkyAndSpectralGap`, §2.1, Lemma 2.1).**
   - Proves the `δ`-hyperbolic `4`-point Gromov-product step induction for arbitrary left-invariant metric groups `(G, d)`, establishing linear word-length lower and upper bounds for every freely reduced `F_2`-word and injectivity of `FreeGroup.lift` under `2 R_0 + 2 δ + 1 < min(d(1, u), d(1, v))`.
3. **Uniform `2√3` adjacency norm and `√3 / 2 < 1` spectral gap on the `4`-regular Cayley tree of `F_2` (`SchottkyAndSpectralGap`, §4.3).**
   - Establishes the Kesten quadratic-form bound `|⟨A_F ψ, ψ⟩| ≤ 2 √3 ‖ψ‖_2^2` for all finitely supported `ψ : FreeGroup (Fin 2) →₀ ℝ`, yielding the generator-average spectral gap `√3 / 2 < 1`.
4. **Hagen–Wise `CAT(0)` wall-metric CND and Gaussian covariance kernel `K_{q,n}` PSD (`WallKernelAndSpectra`, §4.1).**
   - Proves conditional negative definiteness of the combinatorial hyperplane distance `ℓ(g, h) = |v(g) △ v(h)|` and Schoenberg/Schur positive semidefiniteness of `K_{q,n}(g, h) = exp(-ℓ(g, h) / n) · 1_{χ(g) ≡ χ(h) (mod q)}` for all `q ≥ 2` and `n ≥ 1`.
5. **Unique-witness continuous `Σ^0_3` reduction on Cantor space (`Sigma03UniqueWitness`, §6.2, Lemma 6.3).**
   - Constructs a continuous map `f : (ℕ → Bool) → (ℕ → ℕ → Bool)` sending every `Σ^0_3` subset `S ⊆ (ℕ → Bool)` to `{z | {r | ∀ l, z r l = false}.Finite}`.

## Scope boundary

External geometric-group-theory, ergodic-theory, and descriptive-set-theory constructions (Rips/Wise/Agol virtual specialness and hyperbolicity of `G^{(m)}`, `L^2`-Betti vanishing, Gaboriau cost identities, Abért–Weiss Bernoulli lower bounds, Polish weak and `τ_mix` action spaces, and Theorems A–D of Sections 1, 3, 5, and 6) remain outside this comparison.

The [claim map](CLAIM_MAP.tsv) lists the sole compared theorem together with 5 unconditional component declarations in `HyperbolicCost`.

## Checking the result

See [How to verify](README.md) and [PrintAxioms](PrintAxioms.lean). The permitted axioms are propositional extensionality, classical choice, and quotient soundness. The independent statement module [RegistryChallenge.lean](RegistryChallenge.lean) has one deliberate placeholder warning (line 82 / line 143) and is excluded from proof replay; the solution and component library compile with zero warnings and zero open proofs. For the extended comparison use `lake comparator --paranoid`.

With ripgrep, GNU time, and the checkers installed, `bash scripts/kernel_replay.sh` performs native replay and checks the declaration export. The inventory covers the public, server, and private parts of the 7 proof modules (`HyperbolicCost`, its 5 submodules `Core`, `MalnormalityAndFibering`, `SchottkyAndSpectralGap`, `WallKernelAndSpectra`, `Sigma03UniqueWitness`, and `RegistrySolution`; 6 replayed modules and 1 confirmed declaration-free parent `HyperbolicCost`). All 511 requested safe names (510 distinct safe names; 443 private) were covered with 0 missing; 4 compiler-generated private unsafe auxiliaries (`stallingsWalk._unsafe_rec`, `schreierExpand._unsafe_rec`, `sweepNeg._unsafe_rec`, `sweepPos._unsafe_rec`, all in `MalnormalityAndFibering`) were skipped from export and covered by native replay.

The six export runs use `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import` (20,046 declarations), `con-leche` (20,049 declarations), `con-ron` (20,049 declarations), and bundled NanoDa (21,367 declarations). The script passes each of `con-leche` and `con-ron` the export file alone; both run in their default verified mode (reported as `--verified`).

For a seventh run, pass `HyperbolicCost_export.ndjson.nanoda.json` from the new run directory under `.lake/kernel_replay/` to standalone NanoDa 0.4.32. In the separate batch procedure with the default single batch, the corresponding file is `batches/all/export.ndjson.nanoda.json` relative to the run directory. The two NanoDa runs use different versions of the same checker. All seven export runs passed on export `cf035d97d26e48676b8e22f5de5cd7064be824312ea862de15f756f8578ee86b` (20,049 declaration records, 99,826,877 bytes). Both versions of NanoDa reported 21,367 declarations, zero type-checking errors, and one separate pretty-printer diagnostic (`"Unable to print axioms"`). The Lean probes list the axioms directly (`6` declarations all use `[propext, Classical.choice, Quot.sound]`).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
