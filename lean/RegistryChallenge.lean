-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Topology.Clopen
public import Mathlib.Topology.Constructions

/-! # Malnormality in F_100, delta-Hyperbolic Schottky F_2 Embedding, Cayley Tree Spectral Gap, CAT(0) Wall-Metric Gaussian Kernel PSD, and Unique-Witness Sigma^0_3 Cantor Reduction

Zero-custom-definition pure-Mathlib `v4.35.0` standalone target for the five
core unconditional engines of *Hyperbolic Groups Break Abért--Nikolov's (2012)
Cost Multiplicativity at Every Index* (Sections 2.1--2.2, 4.1, 4.3, and 6.2):

1. **Free basis and exact malnormality of `J = ⟨b_1, ..., b_99, w⟩` in `F_100`
   (Section 2.2, Lemma 2.2):**
   For `w = a b_1 a b_2 ... a b_99 a` in `FreeGroup (Fin 100)`, the canonical
   homomorphism `jOAIHom : FreeGroup (Fin 100) →* FreeGroup (Fin 100)` sending
   `0 ↦ w` and `i.succ ↦ b_i` is injective (`{b_1, ..., b_99, w}` is a free
   basis of `J = jOAIHom.range`), and `J` is malnormal in `FreeGroup (Fin 100)`:
   `∀ g ∉ J, ∀ x ∈ J, g * x * g⁻¹ ∈ J → x = 1`.

2. **Quasiconvex Schottky `F_2` quasi-isometric and free embedding in a
   `δ`-hyperbolic metric group (Section 2.1, Lemma 2.1):**
   In any group `G` with a left-invariant metric `d` satisfying the
   `δ`-hyperbolic `4`-point inequality, if pairwise distinct signed generators
   in `{u^{±1}, v^{±1}}` have Gromov product at most `R_0` and
   `min(d(1, u), d(1, v)) > 2 R_0 + 2 δ + 1`, then every freely reduced
   `F_2`-word `w` satisfies the linear quasi-isometric bounds
   `|w| · (min(d(1, u), d(1, v)) - 2 R_0 - 2 δ) ≤ d(1, eval w) ≤ |w| · max(d(1, u), d(1, v))`,
   and `⟨u, v⟩ ≅ F_2` freely (`FreeGroup.lift` is injective).

3. **Uniform `2 √3` adjacency norm and `√3 / 2 < 1` spectral gap on the
   `4`-regular Cayley tree of `F_2` (Section 4.3):**
   For every finitely supported `ψ : FreeGroup (Fin 2) →₀ ℝ`, the symmetric
   `4`-generator adjacency quadratic form satisfies
   `|⟨A_F ψ, ψ⟩| ≤ 2 √3 ‖ψ‖_2^2`, so the generator average `(1/4) A_F` has
   Rayleigh quotient at most `√3 / 2 < 1`.

4. **Hagen--Wise `CAT(0)` wall-metric conditional negative definiteness and
   Gaussian covariance kernel `K_{q,n}` positive semidefiniteness (Section 4.1):**
   For any finite-support wall family `v : G → Finset ι` and height map
   `χ : G → ℤ`, the combinatorial hyperplane distance `ℓ(g, h) = |v(g) △ v(h)|`
   is conditionally negative definite (`∑ λ_i = 0 → ∑ λ_i λ_j ℓ(g_i, g_j) ≤ 0`),
   and for every `q ≥ 2` and `n ≥ 1`, the Gaussian covariance kernel
   `K_{q,n}(g, h) = exp(-ℓ(g, h) / n) · 1_{χ(g) ≡ χ(h) (mod q)}` is positive
   semidefinite (`0 ≤ ∑ c_i c_j K_{q,n}(g_i, g_j)`).

5. **Unique-witness continuous `Σ^0_3` reduction on Cantor space (Section 6.2,
   Lemma 6.3):**
   Every `Σ^0_3` subset `S ⊆ (ℕ → Bool)` (`∃ i ∀ j ∃ k, P x i j k` with clopen
   slices `{x | P x i j k}`) admits a continuous map
   `f : (ℕ → Bool) → (ℕ → ℕ → Bool)` such that
   `x ∈ S ↔ {r : ℕ | ∀ l : ℕ, f x r l = false}.Finite`.

External geometric-group-theory, ergodic-theory, and descriptive-set-theory
constructions (Rips/Wise/Agol virtual specialness and hyperbolicity of
`G^{(m)}`, `L^2`-Betti vanishing, Gaboriau cost identities, Abért--Weiss
Bernoulli lower bounds, Polish weak and `τ_mix` action spaces, and Theorems A--D
of Sections 1, 3, 5, and 6) remain outside this comparison.
-/

@[expose] public section

namespace HyperbolicCostTarget

open scoped BigOperators

/-- Unified zero-custom-definition theorem: free basis and malnormality of
`J = ⟨b_1, ..., b_99, w⟩` in `F_100` (Lemma 2.2), `δ`-hyperbolic Schottky `F_2`
linear quasi-isometric and free embedding (Lemma 2.1), `2 √3` Cayley-tree
adjacency norm and `√3 / 2 < 1` spectral gap on `F_2` (Section 4.3), `CAT(0)`
wall-metric conditional negative definiteness and Gaussian kernel `K_{q,n}`
positive semidefiniteness (Section 4.1), and unique-witness continuous `Σ^0_3`
reduction on Cantor space (Lemma 6.3). -/
theorem hyperbolic_cost_malnormality_schottky_spectral_wall_and_sigma03 :
    -- Part 1: Free Basis & Exact Malnormality of J in F_100 (Section 2.2, Lemma 2.2)
    (let genA : FreeGroup (Fin 100) := FreeGroup.of 0
     let genB : Fin 99 → FreeGroup (Fin 100) := fun i => FreeGroup.of i.succ
     let wOAI : FreeGroup (Fin 100) :=
       ((List.finRange 99).foldl (fun acc i => acc * genA * genB i) 1) * genA
     let jOAIHom : FreeGroup (Fin 100) →* FreeGroup (Fin 100) :=
       FreeGroup.lift (Fin.cases wOAI genB)
     Function.Injective jOAIHom ∧
     (∀ g : FreeGroup (Fin 100), g ∉ jOAIHom.range →
       ∀ x ∈ jOAIHom.range, g * x * g⁻¹ ∈ jOAIHom.range → x = 1)) ∧
    -- Part 2: Quasiconvex Schottky F_2 QI & Free Embedding in a δ-Hyperbolic Group (Section 2.1, Lemma 2.1)
    (∀ {G : Type} [Group G] (d : G → G → ℝ) (δ R0 : ℝ) (u v : G),
      let gromovProd : G → G → G → ℝ := fun o p q => (d o p + d o q - d p q) / 2
      let evalF2Word : List (Fin 2 × Bool) → G := fun w =>
        w.foldl (fun acc l =>
          let g := Fin.cases u (fun _ => v) l.1
          acc * (if l.2 then g else g⁻¹)) 1
      0 ≤ δ → 0 ≤ R0 →
      (∀ x, d x x = 0) →
      (∀ x y, d x y = d y x) →
      (∀ x y, 0 ≤ d x y) →
      (∀ x y z, d x z ≤ d x y + d y z) →
      (∀ g x y, d (g * x) (g * y) = d x y) →
      (∀ o a b c, min (gromovProd o a b) (gromovProd o b c) - δ ≤ gromovProd o a c) →
      (∀ α β : Fin 2 × Bool, α ≠ β →
        gromovProd 1 (evalF2Word [α]) (evalF2Word [β]) ≤ R0) →
      2 * R0 + 2 * δ + 1 < min (d 1 u) (d 1 v) →
      (∀ w : List (Fin 2 × Bool),
        w.IsChain (fun a b => !(a.1 == b.1 && a.2 != b.2)) →
        (w.length : ℝ) * (min (d 1 u) (d 1 v) - 2 * R0 - 2 * δ) ≤ d 1 (evalF2Word w) ∧
        d 1 (evalF2Word w) ≤ (w.length : ℝ) * max (d 1 u) (d 1 v)) ∧
      Function.Injective (FreeGroup.lift (Fin.cases u (fun _ : Fin 1 => v)))) ∧
    -- Part 3: Uniform 2√3 Adjacency Norm & √3/2 < 1 Spectral Gap on the Cayley Tree of F_2 (Section 4.3)
    (let f2U : FreeGroup (Fin 2) := FreeGroup.of 0
     let f2V : FreeGroup (Fin 2) := FreeGroup.of 1
     let f2SymGens : List (FreeGroup (Fin 2)) := [f2U, f2U⁻¹, f2V, f2V⁻¹]
     let cayleyQuadForm : (FreeGroup (Fin 2) →₀ ℝ) → ℝ := fun ψ =>
       ψ.sum fun g c => c * (f2SymGens.map fun s => ψ (s * g)).sum
     let l2NormSq : (FreeGroup (Fin 2) →₀ ℝ) → ℝ := fun ψ =>
       ψ.sum fun _ c => c ^ 2
     (∀ ψ : FreeGroup (Fin 2) →₀ ℝ, |cayleyQuadForm ψ| ≤ 2 * Real.sqrt 3 * l2NormSq ψ) ∧
     (∀ ψ : FreeGroup (Fin 2) →₀ ℝ, |cayleyQuadForm ψ / 4| ≤ (Real.sqrt 3 / 2) * l2NormSq ψ) ∧
     Real.sqrt 3 / 2 < 1) ∧
    -- Part 4: CAT(0) Wall-Metric CND & Gaussian Covariance Kernel K_{q,n} PSD (Section 4.1)
    ((∀ {G ι : Type} [DecidableEq ι] (v : G → Finset ι) (m : ℕ) (g : Fin m → G) (lam : Fin m → ℝ),
        (∑ i, lam i) = 0 →
        ∑ i, ∑ j, lam i * lam j * ((symmDiff (v (g i)) (v (g j))).card : ℝ) ≤ 0) ∧
      (∀ {G ι : Type} [DecidableEq ι] (v : G → Finset ι) (chi : G → ℤ)
        (q n m : ℕ) (g : Fin m → G) (c : Fin m → ℝ),
        2 ≤ q → 1 ≤ n →
        0 ≤ ∑ i, ∑ j, c i * c j *
          (Real.exp (-(((symmDiff (v (g i)) (v (g j))).card : ℝ) / (n : ℝ))) *
            (if chi (g i) % (q : ℤ) = chi (g j) % (q : ℤ) then 1 else 0)))) ∧
    -- Part 5: Unique-Witness Continuous Σ^0_3 Reduction on Cantor Space (Section 6.2, Lemma 6.3)
    (∀ S : Set (ℕ → Bool),
      (∃ P : (ℕ → Bool) → ℕ → ℕ → ℕ → Prop,
        (∀ i j k, IsClopen {x | P x i j k}) ∧
        ∀ x, x ∈ S ↔ ∃ i, ∀ j, ∃ k, P x i j k) →
      ∃ f : (ℕ → Bool) → (ℕ → ℕ → Bool),
        Continuous f ∧ ∀ x : ℕ → Bool, x ∈ S ↔ {r : ℕ | ∀ l : ℕ, f x r l = false}.Finite) := by
  sorry

end HyperbolicCostTarget
