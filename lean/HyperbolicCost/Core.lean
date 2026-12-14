/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-!
# Core Mathematical Definitions for `HyperbolicCost`

Shared pure-Mathlib definitions used across all unconditional engines of
*Hyperbolic Groups Break Abért--Nikolov's (2012) Cost Multiplicativity at Every Index*:

- Free group `A = FreeGroup (Fin 100)`, word `w = a b_1 a b_2 ... a b_99 a`, and subgroup `J` (§2.2);
- Schreier index-`100` basis in `F_2` and bidirectional height-kernel elimination sweep (§2.1--§2.2);
- Gromov product, reduced `F_2` words, and `4`-regular Cayley tree adjacency form (§2.1, §4.3);
- Hagen--Wise `CAT(0)` hyperplane distance and Gaussian covariance kernel `K_{q,n}` (§4.1);
- `OAI26` Bernoulli constant `K`, finite/extended cost spectrum parametrizations (§3.1, §3.3, §4.4);
- Closed joint subgroup cost-excess wedge and explicit threshold inversion maps (§5.3);
- Exact `Sigma^0_3` Borel hierarchy on Cantor space and slot-depth coding (§4.5, §6.1--§6.2).
-/

@[expose] public section

namespace HyperbolicCost

open scoped ENNReal

/-- Generator `a` of the rank-`100` free group `A = FreeGroup (Fin 100)`. -/
def genA : FreeGroup (Fin 100) := FreeGroup.of 0

/-- Generators `b_1, ..., b_99` of `A = FreeGroup (Fin 100)` (indexed by `Fin 99`). -/
def genB (i : Fin 99) : FreeGroup (Fin 100) := FreeGroup.of i.succ

/-- The alternating word `w = a b_1 a b_2 ... a b_99 a` in `A = FreeGroup (Fin 100)` (§2.2). -/
def wOAI : FreeGroup (Fin 100) :=
  ((List.finRange 99).foldl (fun acc i => acc * genA * genB i) 1) * genA

/-- Generators `{w, b_1, ..., b_99}` of `J ≤ A` indexed by `Fin 100`. -/
def jOAIGen : Fin 100 → FreeGroup (Fin 100) :=
  Fin.cases wOAI genB

/-- Canonical homomorphism `F_100 → A` sending `0 ↦ w` and `i.succ ↦ b_i`. -/
def jOAIHom : FreeGroup (Fin 100) →* FreeGroup (Fin 100) :=
  FreeGroup.lift jOAIGen

/-- The subgroup `J = ⟨b_1, ..., b_99, w⟩ ≤ A` (§2.2). -/
def JOAI : Subgroup (FreeGroup (Fin 100)) := jOAIHom.range

/-- Standard generator `u` of `F_2 = FreeGroup (Fin 2)`. -/
def f2U : FreeGroup (Fin 2) := FreeGroup.of 0

/-- Standard generator `v` of `F_2 = FreeGroup (Fin 2)`. -/
def f2V : FreeGroup (Fin 2) := FreeGroup.of 1

/-- Schreier basis elements `w_B = u^100` and `b_{B, i} = u^{i-1} v u^{1-i}` in `F_2` (§2.1). -/
def schreierGen : Fin 100 → FreeGroup (Fin 2) :=
  Fin.cases (f2U ^ 100) (fun i : Fin 99 => f2U ^ (i : ℕ) * f2V * (f2U ^ (i : ℕ))⁻¹)

/-- Canonical homomorphism `F_100 → F_2` onto the Schreier subgroup `J_B ≤ F_2`. -/
def schreierHom : FreeGroup (Fin 100) →* FreeGroup (Fin 2) :=
  FreeGroup.lift schreierGen

/-- Epimorphism `π : F_2 → ZMod 100` sending `u ↦ 1`, `v ↦ 0` (§2.1). -/
def mod100Hom : FreeGroup (Fin 2) →* Multiplicative (ZMod 100) :=
  FreeGroup.lift (Fin.cases (Multiplicative.ofAdd (1 : ZMod 100)) (fun _ => 1))

/-- Height homomorphism `h : F_2 → ℤ` sending `u ↦ M`, `v ↦ 0` (§2.1). -/
def heightHom (M : ℕ) : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift (Fin.cases (Multiplicative.ofAdd (M : ℤ)) (fun _ => 1))

/-- Relation word `a_n β_{n,1} a_{n+M} ... β_{n,99} a_{n+99M}` of the height-kernel
presentation in Proposition 2.3 (§2.2). -/
def sweepWord {K : Type*} [Group K] (M : ℕ) (β : ℤ → Fin 99 → K) (a : ℤ → K) (n : ℤ) : K :=
  (List.finRange 99).foldl (fun acc j => acc * β n j * a (n + (((j : ℕ) + 1) * M : ℕ))) (a n)

/-- Block-diagonal embedding `M ↦ diag(M, det M)` from `GL_k(ℤ)` into `Mat_{k+1}(ℤ)` (§2.3). -/
def slEmbed {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
  Matrix.of fun i j =>
    Fin.lastCases
      (Fin.lastCases M.det (fun _ => 0) j)
      (fun i' => Fin.lastCases 0 (fun j' => M i' j') j)
      i

/-- Gromov product `(p | q)_o = (d(o, p) + d(o, q) - d(p, q)) / 2` (§2.1). -/
noncomputable def gromovProd {X : Type*} (d : X → X → ℝ) (o p q : X) : ℝ :=
  (d o p + d o q - d p q) / 2

/-- A list of signed letters in `Fin 2 × Bool` is freely reduced if no two adjacent entries
are opposite signs of the same generator (§2.1). -/
def IsReducedF2Word (w : List (Fin 2 × Bool)) : Prop :=
  w.IsChain (fun a b => !(a.1 == b.1 && a.2 != b.2))

/-- Evaluation of a signed `F_2`-word at group elements `u, v ∈ G` (§2.1). -/
def evalF2Word {G : Type*} [Group G] (u v : G) (w : List (Fin 2 × Bool)) : G :=
  w.foldl (fun acc l =>
    let g := Fin.cases u (fun _ => v) l.1
    acc * (if l.2 then g else g⁻¹)) 1

/-- The four symmetric generators `{u, u⁻¹, v, v⁻¹}` of `F_2` (§4.3). -/
def f2SymGens : List (FreeGroup (Fin 2)) := [f2U, f2U⁻¹, f2V, f2V⁻¹]

/-- Quadratic form `⟨A_F ψ, ψ⟩` of the `4`-regular Cayley tree adjacency operator on `F_2` (§4.3). -/
noncomputable def cayleyQuadForm (ψ : FreeGroup (Fin 2) →₀ ℝ) : ℝ :=
  ψ.sum fun g c => c * (f2SymGens.map fun s => ψ (s * g)).sum

/-- Squared `ℓ^2` norm `∑_g ψ(g)^2` on finitely supported functions on `F_2` (§4.3). -/
noncomputable def l2NormSq (ψ : FreeGroup (Fin 2) →₀ ℝ) : ℝ :=
  ψ.sum fun _ c => c ^ 2

/-- Combinatorial hyperplane distance `ℓ(g, h) = |v(g) △ v(h)|` induced by a finite-support
wall indicator family `v : G → Finset ι` (§4.1). -/
def wallDist {G ι : Type*} [DecidableEq ι] (v : G → Finset ι) (g h : G) : ℕ :=
  (symmDiff (v g) (v h)).card

/-- Hagen--Wise wall-metric Gaussian covariance kernel `K_{q,n}(g, h)` (§4.1). -/
noncomputable def wallKernel {G ι : Type*} [DecidableEq ι]
    (v : G → Finset ι) (chi : G → ℤ) (q n : ℕ) (g h : G) : ℝ :=
  Real.exp (-((wallDist v g h : ℝ) / (n : ℝ))) *
    (if chi g % (q : ℤ) = chi h % (q : ℤ) then 1 else 0)

/-- Explicit Bernoulli-cost constant `K = e^{96} · 96^{99} / 95^{95}` from Proposition 3.1 (§3.1). -/
noncomputable def oaiConstK : ℝ :=
  Real.exp 96 * (96 : ℝ) ^ 99 / (95 : ℝ) ^ 95

/-- Continuous cost path `1 + t · m(c - 1)` on `G^{(m)}` (Theorem 3.4(1)). -/
noncomputable def finiteSpectrumCost (c : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  1 + t * ((m : ℝ) * (c - 1))

/-- Continuous extended cost path `1 + (c - 1) t / (1 - t)` on `G_∞` (Theorem 3.4(3)). -/
noncomputable def infSpectrumCost (c t : ℝ) : ℝ :=
  1 + (c - 1) * t / (1 - t)

/-- Closed joint subgroup cost-excess wedge `{0 ≤ u ≤ L, (1 + ε) u ≤ v ≤ d u}` (§5.3, Thm B(2)). -/
def closedWedge (d : ℕ) (L eps : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ L ∧ (1 + eps) * p.1 ≤ p.2 ∧ p.2 ≤ (d : ℝ) * p.1}

/-- Explicit first-block threshold `p(u, v) = (d u - v) / ((d - ρ) M_1 a_n)` (§5.3). -/
noncomputable def wedgeP (d : ℕ) (rho : ℝ) (M1 : ℕ) (a_n u v : ℝ) : ℝ :=
  ((d : ℝ) * u - v) / (((d : ℝ) - rho) * (M1 : ℝ) * a_n)

/-- Explicit second-block threshold `p'(u, v) = (v - ρ u) / ((d - ρ) M_2 a)` (§5.3). -/
noncomputable def wedgeP' (d : ℕ) (rho : ℝ) (M2 : ℕ) (a u v : ℝ) : ℝ :=
  (v - rho * u) / (((d : ℝ) - rho) * (M2 : ℝ) * a)

/-- A subset of Cantor space `ℕ → Bool` is `Σ^0_3` if it has the form `∃ i ∀ j ∃ k, P x i j k`
with every slice `{x | P x i j k}` clopen (§6.2, Lemma 6.3). -/
def IsSigma03Cantor (S : Set (ℕ → Bool)) : Prop :=
  ∃ P : (ℕ → Bool) → ℕ → ℕ → ℕ → Prop,
    (∀ i j k, IsClopen {x | P x i j k}) ∧
    ∀ x, x ∈ S ↔ ∃ i, ∀ j, ∃ k, P x i j k

/-- A subset of a topological space `T` is `Σ^0_3` if it is a countable union of countable
intersections of open sets (`⋃ M, ⋂ m, U M m`) (§6.1, Prop 6.2). -/
def IsSigma03 {T : Type*} [TopologicalSpace T] (A : Set T) : Prop :=
  ∃ U : ℕ → ℕ → Set T, (∀ M m, IsOpen (U M m)) ∧ A = ⋃ M, ⋂ m, U M m

/-- A subset `A` of a topological space `T` is `Σ^0_3`-complete if `A` is `Σ^0_3` and every
`Σ^0_3` subset of Cantor space `ℕ → Bool` continuously reduces to `A` (§6). -/
def IsSigma03Complete {T : Type*} [TopologicalSpace T] (A : Set T) : Prop :=
  IsSigma03 A ∧ ∀ S : Set (ℕ → Bool), IsSigma03Cantor S →
    ∃ f : (ℕ → Bool) → T, Continuous f ∧ ∀ x, x ∈ S ↔ f x ∈ A

/-- The set of all-zero row indices of a binary array `z : ℕ → ℕ → Bool` (§4.5, §6.2). -/
def zeroRows (z : ℕ → ℕ → Bool) : Set ℕ :=
  {r : ℕ | ∀ l : ℕ, z r l = false}

/-- Predicate asserting that `j` is the least index with `row j = true` (corresponding to finite
slot depth `p = 1 + j` in Proposition 4.2(2)). -/
def hasSlotDepth (row : ℕ → Bool) (j : ℕ) : Prop :=
  (∀ l < j, row l = false) ∧ row j = true

end HyperbolicCost
