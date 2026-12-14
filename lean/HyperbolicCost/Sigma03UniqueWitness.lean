/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import HyperbolicCost.Core

/-!
# Exact `Σ^0_3` Unique-Witness Reduction, Upper Bound, and Slot-Depth Coding (`§4.5`, `§6.1--§6.2`)

Completely unconditional pure-Mathlib formalization of:
- Lemma 6.3 (`unique_witness_sigma03_reduction`): continuous unique-witness reduction of every
  `Σ^0_3` subset of Cantor space `ℕ → Bool` to arrays in `(ℕ → ℕ → Bool)` with finitely many
  all-zero rows;
- Propositions 4.2(2) and 6.2 (`sigma03_upper_bound_and_slot_cost_continuity`): topological `Σ^0_3`
  upper bound for suprema of upper-semicontinuous prefix costs (and continuous pullbacks),
  clopenness of single-slot depth fibers, and exact finite-cost characterization `c > 1`.
-/

@[expose] public section

namespace HyperbolicCost

open scoped ENNReal

private abbrev CandTuple (n : ℕ) : Type :=
  (j : Fin (n + 1) → ℕ) × ((i : Fin (n + 1)) → Fin (j i) → ℕ)

private def candDefault (n : ℕ) : CandTuple n :=
  ⟨fun _ => 0, fun _ x => x.elim0⟩

private instance instInfiniteSigmaCand : Infinite (Σ n : ℕ, CandTuple n) :=
  Infinite.of_injective (fun n => ⟨n, candDefault n⟩) fun _ _ h => by
    simpa using congrArg Sigma.fst h

private lemma exists_equiv_sigma_cand : Nonempty (ℕ ≃ Σ n : ℕ, CandTuple n) :=
  ⟨(nonempty_equiv_of_countable (α := ℕ) (β := Σ n : ℕ, CandTuple n)).some⟩

private def tupleBad (P : (ℕ → Bool) → ℕ → ℕ → ℕ → Prop)
    (c : Σ n : ℕ, CandTuple n) (l : ℕ) (x : ℕ → Bool) : Prop :=
  (∃ i : Fin (c.1 + 1), ∃ j' : Fin (c.2.1 i),
    ¬ P x i.1 j'.1 (c.2.2 i j') ∨ ∃ k' : Fin (c.2.2 i j'), P x i.1 j'.1 k'.1) ∨
  (∃ i : Fin (c.1 + 1), ∃ k' : Fin (l + 1), P x i.1 (c.2.1 i) k'.1)

private def tupleGood (P : (ℕ → Bool) → ℕ → ℕ → ℕ → Prop)
    (c : Σ n : ℕ, CandTuple n) (x : ℕ → Bool) : Prop :=
  (∀ i : Fin (c.1 + 1), ∀ j' : Fin (c.2.1 i),
    P x i.1 j'.1 (c.2.2 i j') ∧ ∀ k' < c.2.2 i j', ¬ P x i.1 j'.1 k') ∧
  (∀ i : Fin (c.1 + 1), ∀ k' : ℕ, ¬ P x i.1 (c.2.1 i) k')

private lemma isClopen_tupleBad {P : (ℕ → Bool) → ℕ → ℕ → ℕ → Prop}
    (hP : ∀ i j k, IsClopen {x | P x i j k}) (c : Σ n : ℕ, CandTuple n) (l : ℕ) :
    IsClopen {x : ℕ → Bool | tupleBad P c l x} := by
  have h1 : IsClopen (⋃ i : Fin (c.1 + 1), ⋃ j' : Fin (c.2.1 i),
      ({x | P x i.1 j'.1 (c.2.2 i j')}ᶜ ∪ ⋃ k' : Fin (c.2.2 i j'), {x | P x i.1 j'.1 k'.1})) := by
    refine isClopen_iUnion_of_finite fun i => isClopen_iUnion_of_finite fun j' => ?_
    exact (hP i.1 j'.1 (c.2.2 i j')).compl.union
      (isClopen_iUnion_of_finite fun k' => hP i.1 j'.1 k'.1)
  have h2 : IsClopen (⋃ i : Fin (c.1 + 1), ⋃ k' : Fin (l + 1), {x | P x i.1 (c.2.1 i) k'.1}) :=
    isClopen_iUnion_of_finite fun i => isClopen_iUnion_of_finite fun k' => hP i.1 (c.2.1 i) k'.1
  have hEq : {x : ℕ → Bool | tupleBad P c l x} =
      (⋃ i : Fin (c.1 + 1), ⋃ j' : Fin (c.2.1 i),
        ({x | P x i.1 j'.1 (c.2.2 i j')}ᶜ ∪ ⋃ k' : Fin (c.2.2 i j'), {x | P x i.1 j'.1 k'.1})) ∪
      (⋃ i : Fin (c.1 + 1), ⋃ k' : Fin (l + 1), {x | P x i.1 (c.2.1 i) k'.1}) := by
    ext x
    simp [tupleBad]
  rw [hEq]
  exact h1.union h2

private lemma forall_not_tupleBad_iff {P : (ℕ → Bool) → ℕ → ℕ → ℕ → Prop}
    (c : Σ n : ℕ, CandTuple n) (x : ℕ → Bool) :
    (∀ l : ℕ, ¬ tupleBad P c l x) ↔ tupleGood P c x := by
  constructor
  · intro h
    refine ⟨fun i j' => ?_, fun i k' => ?_⟩
    · have h0 := h 0
      simp only [tupleBad, not_or, not_exists] at h0
      have hij := h0.1 i j'
      exact ⟨not_not.mp hij.1, fun k' hk' => hij.2 ⟨k', hk'⟩⟩
    · have hk := h k'
      simp only [tupleBad, not_or, not_exists] at hk
      exact hk.2 i ⟨k', Nat.lt_succ_self k'⟩
  · rintro ⟨h1, h2⟩ l hbad
    rcases hbad with ⟨i, j', hbad1 | ⟨k', hk'⟩⟩ | ⟨i, k', hk'⟩
    · exact hbad1 (h1 i j').1
    · exact (h1 i j').2 k'.1 k'.2 hk'
    · exact h2 i k'.1 hk'

private lemma tupleGood_unique {P : (ℕ → Bool) → ℕ → ℕ → ℕ → Prop} {x : ℕ → Bool}
    {n : ℕ} {c1 c2 : CandTuple n}
    (h1 : tupleGood P ⟨n, c1⟩ x) (h2 : tupleGood P ⟨n, c2⟩ x) : c1 = c2 := by
  rcases c1 with ⟨j1, k1⟩
  rcases c2 with ⟨j2, k2⟩
  have hj : j1 = j2 := by
    funext i
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h1.2 i (k2 i ⟨j1 i, hlt⟩) (h2.1 i ⟨j1 i, hlt⟩).1
    · exact h2.2 i (k1 i ⟨j2 i, hgt⟩) (h1.1 i ⟨j2 i, hgt⟩).1
  subst hj
  have hk : k1 = k2 := by
    funext i j'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (h2.1 i j').2 (k1 i j') hlt (h1.1 i j').1
    · exact (h1.1 i j').2 (k2 i j') hgt (h2.1 i j').1
  subst hk
  rfl

/-- Section 6.2, Lemma 6.3 (Unique-Witness Continuous `Σ^0_3` Reduction on Cantor Space):
Every `Σ^0_3` subset `S ⊆ (ℕ → Bool)` continuously reduces to the set of arrays in
`(ℕ → ℕ → Bool)` having finitely many all-zero rows. -/
theorem unique_witness_sigma03_reduction :
    ∀ S : Set (ℕ → Bool), IsSigma03Cantor S →
      ∃ f : (ℕ → Bool) → (ℕ → ℕ → Bool),
        Continuous f ∧ ∀ x : ℕ → Bool, x ∈ S ↔ (zeroRows (f x)).Finite := by
  intro S hS
  classical
  rcases hS with ⟨P, hPclopen, hSiff⟩
  obtain ⟨e⟩ := exists_equiv_sigma_cand
  let f : (ℕ → Bool) → (ℕ → ℕ → Bool) := fun x r l => decide (tupleBad P (e r) l x)
  refine ⟨f, ?_, ?_⟩
  · refine continuous_pi fun r => continuous_pi fun l => ?_
    rw [continuous_discrete_rng]
    intro b
    have hclopen := isClopen_tupleBad hPclopen (e r) l
    cases b
    · have hEq : (fun x => f x r l) ⁻¹' {false} = ({x : ℕ → Bool | tupleBad P (e r) l x})ᶜ := by
        ext x; simp [f]
      simpa [hEq] using hclopen.compl.isOpen
    · have hEq : (fun x => f x r l) ⁻¹' {true} = {x : ℕ → Bool | tupleBad P (e r) l x} := by
        ext x; simp [f]
      simpa [hEq] using hclopen.isOpen
  · intro x
    have hrow : ∀ r : ℕ, r ∈ zeroRows (f x) ↔ tupleGood P (e r) x := by
      intro r
      rw [← forall_not_tupleBad_iff]
      simp [zeroRows, f]
    constructor
    · intro hxS
      rcases (hSiff x).mp hxS with ⟨i0, hi0⟩
      have hlt : ∀ r ∈ zeroRows (f x), (e r).1 < i0 := by
        intro r hr
        by_contra hge
        have hle : i0 ≤ (e r).1 := Nat.le_of_not_lt hge
        have hr' := (hrow r).mp hr
        rcases hi0 ((e r).2.1 ⟨i0, Nat.lt_succ_of_le hle⟩) with ⟨k', hk'⟩
        exact hr'.2 ⟨i0, Nat.lt_succ_of_le hle⟩ k' hk'
      have hinj : Set.InjOn (fun r => (e r).1) (zeroRows (f x)) := by
        intro r1 hr1 r2 hr2 hfst
        have h1 := (hrow r1).mp hr1
        have h2 := (hrow r2).mp hr2
        apply e.injective
        dsimp only at hfst
        rcases hEq1 : e r1 with ⟨n1, c1⟩
        rcases hEq2 : e r2 with ⟨n2, c2⟩
        rw [hEq1] at h1 hfst
        rw [hEq2] at h2 hfst
        dsimp only at hfst
        subst hfst
        have hc : c1 = c2 := tupleGood_unique h1 h2
        subst hc
        rfl
      have hmaps : Set.MapsTo (fun r => (e r).1) (zeroRows (f x)) (Finset.range i0 : Set ℕ) :=
        fun r hr => Finset.mem_coe.mpr (Finset.mem_range.mpr (hlt r hr))
      exact Set.Finite.of_finite_image ((Finset.finite_toSet (Finset.range i0)).subset hmaps.image_subset) hinj
    · intro hfin
      by_contra hxnotS
      have hall : ∀ i : ℕ, ∃ j : ℕ, ∀ k : ℕ, ¬ P x i j k := by
        intro i
        have h := mt (hSiff x).mpr hxnotS
        push Not at h
        exact h i
      let jMin : ℕ → ℕ := fun i => Nat.find (hall i)
      have hjMin_spec : ∀ i k, ¬ P x i (jMin i) k := fun i => Nat.find_spec (hall i)
      have hjMin_lt : ∀ i j', j' < jMin i → ∃ k, P x i j' k := by
        intro i j' hj'
        have hnot := Nat.find_min (hall i) hj'
        push Not at hnot
        exact hnot
      let candOf (n : ℕ) : CandTuple n :=
        ⟨fun i => jMin i.1, fun i j' => Nat.find (hjMin_lt i.1 j'.1 j'.2)⟩
      let g : ℕ → ℕ := fun n => e.symm ⟨n, candOf n⟩
      have hginj : Function.Injective g := by
        intro n1 n2 hg
        have h' := congrArg (fun r => (e r).1) hg
        simpa [g] using h'
      have hgrange : Set.range g ⊆ zeroRows (f x) := by
        rintro _ ⟨n, rfl⟩
        rw [hrow]
        have heq : e (g n) = ⟨n, candOf n⟩ := e.apply_symm_apply _
        rw [heq]
        refine ⟨fun i j' => ?_, fun i k' => hjMin_spec i.1 k'⟩
        exact ⟨Nat.find_spec (hjMin_lt i.1 j'.1 j'.2),
               fun k' hk' => Nat.find_min (hjMin_lt i.1 j'.1 j'.2) hk'⟩
      exact (Set.infinite_range_of_injective hginj) (hfin.subset hgrange)

/-- Sections 4.5 & 6.1, Propositions 4.2(2) & 6.2 (`Σ^0_3` Upper Bound & Slot-Depth Coding):
(1) If `C_m : T → ℝ≥0∞` are upper semicontinuous (`{α | C_m α < τ}` open) and `C = ⨆ m, C_m`,
    then `{α | C α < ⊤}` is `Σ^0_3`, and remains `Σ^0_3` after pullback along any continuous map;
(2) Single-slot depth predicates `{z | hasSlotDepth (z r) j}` are clopen in `(ℕ → ℕ → Bool)`;
(3) A row is identically `false` iff it has no least `true` index;
(4) For every `c > 1`, `1 + (c - 1) * #(zeroRows z) < ⊤ ↔ (zeroRows z).Finite`. -/
theorem sigma03_upper_bound_and_slot_cost_continuity :
    (∀ {T : Type} [TopologicalSpace T] (Cm : ℕ → T → ℝ≥0∞) (C : T → ℝ≥0∞),
      (∀ m τ, IsOpen {α : T | Cm m α < τ}) →
      (∀ α, C α = ⨆ m, Cm m α) →
      IsSigma03 {α : T | C α < ⊤} ∧
      ∀ {T' : Type} [TopologicalSpace T'] (ι : T' → T),
        Continuous ι → IsSigma03 {β : T' | C (ι β) < ⊤}) ∧
    (∀ r j : ℕ, IsClopen {z : ℕ → ℕ → Bool | hasSlotDepth (z r) j}) ∧
    (∀ row : ℕ → Bool, (∀ l, row l = false) ↔ ¬ ∃ j, hasSlotDepth row j) ∧
    (∀ c : ℝ, 1 < c → ∀ z : ℕ → ℕ → Bool,
      1 + ENNReal.ofReal (c - 1) * (zeroRows z).encard < ⊤ ↔ (zeroRows z).Finite) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T _ Cm C husc hsup
    have hSigma : IsSigma03 {α : T | C α < ⊤} := by
      refine ⟨fun M m => {α : T | Cm m α < (M : ℝ≥0∞)}, fun M m => husc m (M : ℝ≥0∞), ?_⟩
      ext α
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, hsup]
      constructor
      · intro hlt
        obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hlt.ne
        exact ⟨M, fun m => lt_of_le_of_lt (le_iSup (fun k => Cm k α) m) hM⟩
      · rintro ⟨M, hM⟩
        have hle : (⨆ m, Cm m α) ≤ (M : ℝ≥0∞) := iSup_le fun m => le_of_lt (hM m)
        exact lt_of_le_of_lt hle (ENNReal.natCast_lt_top M)
    refine ⟨hSigma, ?_⟩
    intro T' _ ι hcont
    rcases hSigma with ⟨U, hUopen, hUeq⟩
    refine ⟨fun M m => ι ⁻¹' (U M m), fun M m => (hUopen M m).preimage hcont, ?_⟩
    have hpre : {β : T' | C (ι β) < ⊤} = ι ⁻¹' {α : T | C α < ⊤} := rfl
    rw [hpre, hUeq, Set.preimage_iUnion]
    congr 1
    ext M
    rw [Set.preimage_iInter]
  · intro r j
    have hcoord : ∀ l (b : Bool), IsClopen {z : ℕ → ℕ → Bool | z r l = b} := by
      intro l b
      have hcont : Continuous (fun z : ℕ → ℕ → Bool => z r l) :=
        (continuous_apply l).comp (continuous_apply r)
      have hEq : {z : ℕ → ℕ → Bool | z r l = b} = (fun z : ℕ → ℕ → Bool => z r l) ⁻¹' {b} := rfl
      rw [hEq]
      exact (isClopen_discrete ({b} : Set Bool)).preimage hcont
    have hEq : {z : ℕ → ℕ → Bool | hasSlotDepth (z r) j} =
        (⋂ l : Fin j, {z : ℕ → ℕ → Bool | z r l.1 = false}) ∩
          {z : ℕ → ℕ → Bool | z r j = true} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, hasSlotDepth]
      exact ⟨fun ⟨h1, h2⟩ => ⟨fun l => h1 l.1 l.2, h2⟩, fun ⟨h1, h2⟩ => ⟨fun l hl => h1 ⟨l, hl⟩, h2⟩⟩
    rw [hEq]
    exact (isClopen_iInter_of_finite fun l : Fin j => hcoord l.1 false).inter (hcoord j true)
  · intro row
    classical
    constructor
    · intro hfalse ⟨j, _, hj⟩
      rw [hfalse j] at hj
      exact Bool.false_ne_true hj
    · intro hno l
      by_contra hne
      have htrue : ∃ k, row k = true := ⟨l, by cases h : row l <;> simp_all⟩
      exact hno ⟨Nat.find htrue, fun m hm => by
        have hnot := Nat.find_min htrue hm
        cases h : row m <;> simp_all, Nat.find_spec htrue⟩
  · intro c hc z
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (c - 1) :=
      ENNReal.ofReal_pos.mpr (sub_pos.mpr hc)
    have hne0 : ENNReal.ofReal (c - 1) ≠ 0 := hpos.ne'
    have hneTop : ENNReal.ofReal (c - 1) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [ENNReal.add_lt_top]
    simp only [ENNReal.one_lt_top, true_and, ENNReal.mul_lt_top_iff]
    have hcast_lt : (((zeroRows z).encard : ℝ≥0∞) < ⊤) ↔ (zeroRows z).Finite := by
      rw [← Set.encard_lt_top_iff]
      cases h : (zeroRows z).encard with
      | top => simp
      | coe n => simp
    constructor
    · intro h
      rcases h with ⟨_, hlt⟩ | h0 | h0
      · exact hcast_lt.mp hlt
      · exact (hne0 h0).elim
      · exact hcast_lt.mp (by rw [h0]; exact ENNReal.zero_lt_top)
    · intro hfin
      exact Or.inl ⟨lt_top_iff_ne_top.mpr hneTop, hcast_lt.mpr hfin⟩

end HyperbolicCost
