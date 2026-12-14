/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import HyperbolicCost.Core

/-!
# Malnormality of `J` in `A`, Schreier Index-`100` Free Basis, Bidirectional Sweep, and `SL` Embedding (`§2.1--§2.3`)

Completely unconditional pure-Mathlib formalization of:
- Lemma 2.2 (`malnormality_and_free_basis_of_J_OAI`): free independence of `{b_1, ..., b_99, w}`
  and exact malnormality of `J = ⟨b_1, ..., b_99, w⟩` in `A = FreeGroup (Fin 100)`, proved via the
  199-vertex Stallings folded graph `𝒢_J`;
- Lemma 2.1(b) and Propositions 2.3--2.4 (`height_kernel_sweep_and_schreier_embedding`): free
  independence and height/mod-100 properties of the Schreier basis `{u^{100}, u^{i-1} v u^{1-i}}`
  in `F_2`, unique bidirectional elimination sweep for `ker χ`, primitive height-`1` root rigidity,
  and the faithful `GL_k(ℤ) → SL_{k+1}(ℤ)` block-diagonal embedding `M ↦ diag(M, det M)`.
-/

@[expose] public section

namespace HyperbolicCost

/-! ### Part 1: Stallings Folded Graph `𝒢_J` and Lemma 2.2 (`malnormality_and_free_basis_of_J_OAI`) -/

private inductive StallingsV : Type
  | v0 : StallingsV
  | p : Fin 99 → StallingsV
  | q : Fin 99 → StallingsV
  deriving DecidableEq

private def stallingsStep (u : StallingsV) (g : Fin 100) (dir : Bool) : Option StallingsV :=
  if hg : g.1 = 0 then
    match u, dir with
    | .v0, true => some (.p 0)
    | .v0, false => some (.q (Fin.last 98))
    | .q i, true =>
      if hi : i.1 < 98 then some (.p ⟨i.1 + 1, by omega⟩) else some .v0
    | .p i, false =>
      if hi : 0 < i.1 then some (.q ⟨i.1 - 1, by omega⟩) else some .v0
    | _, _ => none
  else
    let idx : Fin 99 := ⟨g.1 - 1, by omega⟩
    match u, dir with
    | .v0, _ => some .v0
    | .p i, true => if i = idx then some (.q i) else none
    | .q i, false => if i = idx then some (.p i) else none
    | _, _ => none

private lemma stallingsStep_symm (u v : StallingsV) (g : Fin 100) (dir : Bool) :
    stallingsStep u g dir = some v ↔ stallingsStep v g (!dir) = some u := by
  by_cases hg : g.1 = 0
  · cases u with
    | v0 =>
      cases v with
      | v0 => cases dir <;> simp [stallingsStep, hg]
      | p j =>
        cases dir <;> simp only [stallingsStep, hg, ↓reduceDIte, Bool.not_false, Bool.not_true]
        · simp
        · split_ifs with hj <;> simp [Fin.ext_iff] <;> omega
      | q j =>
        cases dir <;> simp only [stallingsStep, hg, ↓reduceDIte, Bool.not_false, Bool.not_true]
        · split_ifs with hj <;> simp [Fin.ext_iff] <;> omega
        · simp
    | p i =>
      cases v with
      | v0 =>
        cases dir <;> simp only [stallingsStep, hg, ↓reduceDIte, Bool.not_false, Bool.not_true]
        · split_ifs with hi <;> simp [Fin.ext_iff] <;> omega
        · simp
      | p j =>
        cases dir <;> simp only [stallingsStep, hg, ↓reduceDIte, Bool.not_false, Bool.not_true]
        · split_ifs with hi <;> simp
        · split_ifs with hj <;> simp
      | q j =>
        cases dir <;> simp only [stallingsStep, hg, ↓reduceDIte, Bool.not_false, Bool.not_true]
        · split_ifs with hi hj <;> simp [Fin.ext_iff] <;> omega
        · simp
    | q i =>
      cases v with
      | v0 =>
        cases dir <;> simp only [stallingsStep, hg, ↓reduceDIte, Bool.not_false, Bool.not_true]
        · simp
        · split_ifs with hi <;> simp [Fin.ext_iff] <;> omega
      | p j =>
        cases dir <;> simp only [stallingsStep, hg, ↓reduceDIte, Bool.not_false, Bool.not_true]
        · simp
        · split_ifs with hi hj <;> simp [Fin.ext_iff] <;> omega
      | q j =>
        cases dir <;> simp only [stallingsStep, hg, ↓reduceDIte, Bool.not_false, Bool.not_true]
        · split_ifs with hj <;> simp
        · split_ifs with hi <;> simp
  · cases u <;> cases v <;> cases dir <;> simp [stallingsStep, hg] <;> aesop

private lemma stallingsStep_inj {u1 u2 v : StallingsV} {g : Fin 100} {dir : Bool}
    (h1 : stallingsStep u1 g dir = some v) (h2 : stallingsStep u2 g dir = some v) : u1 = u2 := by
  rw [stallingsStep_symm] at h1 h2
  rw [h1] at h2
  exact Option.some.inj h2

private def stallingsWalk : StallingsV → List (Fin 100 × Bool) → Option StallingsV
  | u, [] => some u
  | u, (g, d) :: rest => (stallingsStep u g d).bind (fun v => stallingsWalk v rest)

private lemma stallingsWalk_append (u : StallingsV) (L1 L2 : List (Fin 100 × Bool)) :
    stallingsWalk u (L1 ++ L2) = (stallingsWalk u L1).bind (fun v => stallingsWalk v L2) := by
  induction L1 generalizing u with
  | nil => simp [stallingsWalk]
  | cons hd tl ih =>
    rcases hd with ⟨g, d⟩
    simp only [List.cons_append, stallingsWalk]
    cases h : stallingsStep u g d with
    | none => rfl
    | some v => exact ih v

private lemma stallingsWalk_inj {u1 u2 v : StallingsV} {L : List (Fin 100 × Bool)}
    (h1 : stallingsWalk u1 L = some v) (h2 : stallingsWalk u2 L = some v) : u1 = u2 := by
  induction L generalizing u1 u2 with
  | nil =>
    simp only [stallingsWalk, Option.some.injEq] at h1 h2
    exact h1.trans h2.symm
  | cons hd tl ih =>
    rcases hd with ⟨g, d⟩
    simp only [stallingsWalk, Option.bind_eq_some_iff] at h1 h2
    rcases h1 with ⟨w1, hs1, ht1⟩
    rcases h2 with ⟨w2, hs2, ht2⟩
    have hw : w1 = w2 := ih ht1 ht2
    subst hw
    exact stallingsStep_inj hs1 hs2

private lemma stallingsWalk_invRev {u v : StallingsV} {L : List (Fin 100 × Bool)}
    (h : stallingsWalk u L = some v) :
    stallingsWalk v (FreeGroup.invRev L) = some u := by
  induction L generalizing u v with
  | nil =>
    simp only [stallingsWalk, Option.some.injEq] at h
    subst h; rfl
  | cons hd tl ih =>
    rcases hd with ⟨g, d⟩
    simp only [stallingsWalk, Option.bind_eq_some_iff] at h
    rcases h with ⟨w, hstep, hwalk⟩
    have hback := ih hwalk
    have hstep' : stallingsStep w g (!d) = some u := (stallingsStep_symm u w g d).mp hstep
    have hinv : FreeGroup.invRev ((g, d) :: tl) = FreeGroup.invRev tl ++ [(g, !d)] := by
      simp [FreeGroup.invRev]
    rw [hinv, stallingsWalk_append, hback]
    simpa [stallingsWalk] using hstep'

private lemma stallingsWalk_redStep {u v : StallingsV} {L1 L2 : List (Fin 100 × Bool)}
    (hred : FreeGroup.Red.Step L1 L2) (hwalk : stallingsWalk u L1 = some v) :
    stallingsWalk u L2 = some v := by
  cases hred with
  | not =>
    rename_i L_pre L_suf g b
    rw [stallingsWalk_append, Option.bind_eq_some_iff] at hwalk
    rcases hwalk with ⟨w, hw, hrest⟩
    simp only [stallingsWalk, Option.bind_eq_some_iff] at hrest
    rcases hrest with ⟨w1, hs1, w2, hs2, htail⟩
    have hw2 : w2 = w := by
      have hs1' := (stallingsStep_symm w w1 g b).mp hs1
      rw [hs1'] at hs2
      exact (Option.some.inj hs2).symm
    subst hw2
    rw [stallingsWalk_append, hw]
    exact htail

private lemma stallingsWalk_red {u v : StallingsV} {L1 L2 : List (Fin 100 × Bool)}
    (hred : FreeGroup.Red L1 L2) (hwalk : stallingsWalk u L1 = some v) :
    stallingsWalk u L2 = some v := by
  induction hred with
  | refl => exact hwalk
  | tail _ hstep ih => exact stallingsWalk_redStep hstep ih

private def wOAIList : List (Fin 100 × Bool) :=
  ((List.finRange 99).flatMap fun i => [(0, true), (i.succ, true)]) ++ [(0, true)]

private lemma mk_wOAIList : FreeGroup.mk wOAIList = wOAI := by
  suffices h : ∀ (l : List (Fin 99)) (acc : FreeGroup (Fin 100)),
      acc * FreeGroup.mk (l.flatMap fun i => [(0, true), (i.succ, true)]) =
        l.foldl (fun a i => a * genA * genB i) acc by
    have h0 := h (List.finRange 99) 1
    simp only [one_mul] at h0
    unfold wOAI wOAIList
    rw [← FreeGroup.mul_mk, h0]
    congr 1
  intro l
  induction l with
  | nil => intro acc; change acc * 1 = acc; exact mul_one acc
  | cons i tl ih =>
    intro acc
    simp only [List.flatMap_cons, List.foldl_cons]
    have hsplit : FreeGroup.mk ([(0, true), (i.succ, true)] ++
        tl.flatMap fun j => [(0, true), (j.succ, true)]) =
        (genA * genB i) * FreeGroup.mk (tl.flatMap fun j => [(0, true), (j.succ, true)]) := by
      rw [← FreeGroup.mul_mk]
      congr 1
    rw [hsplit, ← mul_assoc, ← mul_assoc]
    exact ih (acc * genA * genB i)

private def treePrefix (k : ℕ) : FreeGroup (Fin 100) :=
  ((List.finRange 99).take k).foldl (fun acc i => acc * genA * genB i) 1

private def treeWord : StallingsV → FreeGroup (Fin 100)
  | .v0 => 1
  | .p i => treePrefix i.1 * genA
  | .q i => treePrefix i.1 * genA * genB i

private lemma treeWord_q (i : Fin 99) : treeWord (.q i) = treePrefix i.1 * genA * genB i := rfl

private lemma treePrefix_succ (i : Fin 99) :
    treePrefix (i.1 + 1) = treePrefix i.1 * genA * genB i := by
  unfold treePrefix
  have htake : (List.finRange 99).take (i.1 + 1) = (List.finRange 99).take i.1 ++ [i] := by
    rw [List.take_succ_eq_append_getElem (by simp)]
    simp
  rw [htake, List.foldl_append]
  rfl

private lemma treePrefix_99 : treePrefix 99 * genA = wOAI := by
  unfold treePrefix wOAI
  rw [List.take_of_length_le (by simp)]

private lemma stallingsStep_mem_JOAI {u v : StallingsV} {g : Fin 100} {dir : Bool}
    (hstep : stallingsStep u g dir = some v) :
    treeWord u * (if dir then FreeGroup.of g else (FreeGroup.of g)⁻¹) * (treeWord v)⁻¹ ∈ JOAI := by
  have hgenB : ∀ i : Fin 99, genB i ∈ JOAI := fun i =>
    ⟨FreeGroup.of i.succ, by simp [jOAIHom, jOAIGen]⟩
  have hwOAI : wOAI ∈ JOAI := ⟨FreeGroup.of 0, by simp [jOAIHom, jOAIGen]⟩
  suffices htrue : ∀ u v g, stallingsStep u g true = some v →
      treeWord u * FreeGroup.of g * (treeWord v)⁻¹ ∈ JOAI by
    cases dir
    · have hback : stallingsStep v g true = some u := (stallingsStep_symm u v g false).mp hstep
      have hmem := htrue v u g hback
      have hinv := JOAI.inv_mem hmem
      have heq : (treeWord v * FreeGroup.of g * (treeWord u)⁻¹)⁻¹ =
          treeWord u * (FreeGroup.of g)⁻¹ * (treeWord v)⁻¹ := by group
      simpa [heq] using hinv
    · simpa using htrue u v g hstep
  intro u v g h
  by_cases hg : g.1 = 0
  · have hg0 : g = 0 := Fin.ext hg
    subst hg0
    cases u with
    | v0 =>
      simp only [stallingsStep, Fin.val_zero, ↓reduceDIte, Option.some.injEq] at h
      subst h
      have : treeWord .v0 * FreeGroup.of 0 * (treeWord (.p 0))⁻¹ = 1 := by
        simp [treeWord, treePrefix, genA]
      rw [this]; exact JOAI.one_mem
    | p i => simp [stallingsStep] at h
    | q i =>
      simp only [stallingsStep, Fin.val_zero, ↓reduceDIte] at h
      split_ifs at h with hi
      · cases h
        have hstep_pref := treePrefix_succ i
        have : treeWord (.q i) * FreeGroup.of 0 * (treeWord (.p ⟨i.1 + 1, by omega⟩))⁻¹ = 1 := by
          simp only [treeWord, hstep_pref, genA]; group
        rw [this]; exact JOAI.one_mem
      · cases h
        have hi98 : i = Fin.last 98 := Fin.ext (by simp only [Fin.val_last]; omega)
        subst hi98
        have h99 := (treePrefix_succ (Fin.last 98)).symm
        simp only [Fin.val_last] at h99
        have h2 : treeWord (.q (Fin.last 98)) * FreeGroup.of 0 * (treeWord .v0)⁻¹ = wOAI := by
          have h98 : (Fin.last 98).1 = 98 := rfl
          have h0 : FreeGroup.of (0 : Fin 100) = genA := rfl
          have hv : treeWord .v0 = 1 := rfl
          rw [treeWord_q (Fin.last 98), h98, h0, hv, inv_one, mul_one, h99,
            show (98 : ℕ) + 1 = 99 from rfl]
          exact treePrefix_99
        rw [h2]; exact hwOAI
  · let idx : Fin 99 := ⟨g.1 - 1, by omega⟩
    have hg_eq : g = idx.succ := by ext; simp [idx]; omega
    cases u with
    | v0 =>
      simp only [stallingsStep, hg, ↓reduceDIte, Option.some.injEq] at h
      subst h
      have : treeWord .v0 * FreeGroup.of g * (treeWord .v0)⁻¹ = genB idx := by
        simp [treeWord, hg_eq, genB]
      rw [this]; exact hgenB idx
    | p i =>
      simp only [stallingsStep, hg, ↓reduceDIte] at h
      split_ifs at h with hi
      · cases h
        have hi' : i = idx := hi
        rw [hi']
        have : treeWord (.p idx) * FreeGroup.of g * (treeWord (.q idx))⁻¹ = 1 := by
          simp only [treeWord, hg_eq, genB]; group
        rw [this]; exact JOAI.one_mem
    | q i => simp [stallingsStep, hg] at h

private lemma stallingsWalk_mem_JOAI {u v : StallingsV} {L : List (Fin 100 × Bool)}
    (hwalk : stallingsWalk u L = some v) :
    treeWord u * FreeGroup.mk L * (treeWord v)⁻¹ ∈ JOAI := by
  induction L generalizing u with
  | nil =>
    simp only [stallingsWalk, Option.some.injEq] at hwalk
    subst hwalk
    have : treeWord u * FreeGroup.mk [] * (treeWord u)⁻¹ = 1 := by
      change treeWord u * 1 * (treeWord u)⁻¹ = 1; group
    rw [this]; exact JOAI.one_mem
  | cons hd tl ih =>
    rcases hd with ⟨g, d⟩
    simp only [stallingsWalk, Option.bind_eq_some_iff] at hwalk
    rcases hwalk with ⟨w, hstep, hrest⟩
    have hmul := JOAI.mul_mem (stallingsStep_mem_JOAI hstep) (ih hrest)
    have hcons : FreeGroup.mk ((g, d) :: tl) =
        (if d then FreeGroup.of g else (FreeGroup.of g)⁻¹) * FreeGroup.mk tl := by
      cases d <;> rfl
    have heq : (treeWord u * (if d then FreeGroup.of g else (FreeGroup.of g)⁻¹) * (treeWord w)⁻¹) *
        (treeWord w * FreeGroup.mk tl * (treeWord v)⁻¹) =
        treeWord u * FreeGroup.mk ((g, d) :: tl) * (treeWord v)⁻¹ := by
      rw [hcons]; group
    rwa [heq] at hmul

private lemma stallingsWalk_v0_wOAIList : stallingsWalk .v0 wOAIList = some .v0 := by
  unfold wOAIList
  suffices h : ∀ (k : ℕ) (hk : k ≤ 99),
      stallingsWalk .v0 (((List.finRange 99).take k).flatMap fun i => [(0, true), (i.succ, true)]) =
        if h0 : k = 0 then some .v0 else some (.q ⟨k - 1, by omega⟩) by
    have h99 := h 99 le_rfl
    rw [List.take_of_length_le (by simp)] at h99
    simp only [OfNat.ofNat_ne_zero, ↓reduceDIte] at h99
    rw [stallingsWalk_append, h99]
    simp [stallingsWalk, stallingsStep]
  intro k hk
  induction k with
  | zero => simp [stallingsWalk]
  | succ k ih =>
    have htake : (List.finRange 99).take (k + 1) =
        (List.finRange 99).take k ++ [⟨k, by omega⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
    rw [htake, List.flatMap_append, stallingsWalk_append, ih (by omega)]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
    by_cases h0 : k = 0
    · subst h0
      simp [stallingsWalk, stallingsStep]
    · simp only [h0, ↓reduceDIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Option.bind_some, stallingsWalk]
      have hlt : k - 1 < 98 := by omega
      have hstep1 : stallingsStep (.q ⟨k - 1, by omega⟩) 0 true = some (.p ⟨k, by omega⟩) := by
        simp only [stallingsStep, Fin.val_zero, ↓reduceDIte, hlt, ↓reduceDIte]
        congr 2; ext; simp; omega
      have hstep2 : stallingsStep (.p ⟨k, by omega⟩) (Fin.succ ⟨k, by omega⟩) true =
          some (.q ⟨k, by omega⟩) := by simp [stallingsStep]
      rw [hstep1, Option.bind_some, hstep2]; rfl

private lemma mem_JOAI_iff_walk_v0 (x : FreeGroup (Fin 100)) :
    x ∈ JOAI ↔ stallingsWalk .v0 (FreeGroup.toWord x) = some .v0 := by
  constructor
  · rintro ⟨y, rfl⟩
    have hgen : ∀ g : Fin 100, stallingsWalk .v0 (FreeGroup.toWord (jOAIGen g)) = some .v0 := by
      intro g
      refine Fin.cases ?_ ?_ g
      · have hwalk_red := stallingsWalk_red (FreeGroup.reduce.red (L := wOAIList)) stallingsWalk_v0_wOAIList
        have h0 : jOAIGen 0 = wOAI := by unfold jOAIGen; exact Fin.cases_zero
        have heq : FreeGroup.toWord (jOAIGen 0) = FreeGroup.reduce wOAIList := by
          rw [h0]
          exact (congrArg FreeGroup.toWord mk_wOAIList).symm.trans FreeGroup.toWord_mk
        rw [heq]
        exact hwalk_red
      · intro i
        have heq : FreeGroup.toWord (jOAIGen i.succ) = [(i.succ, true)] := by
          simp [jOAIGen, genB, FreeGroup.toWord_of]
        rw [heq]; simp [stallingsWalk, stallingsStep]
    induction y using FreeGroup.induction_on with
    | one => simp [stallingsWalk]
    | of g => simpa [jOAIHom] using hgen g
    | inv_of g =>
      rw [map_inv, FreeGroup.toWord_inv]
      exact stallingsWalk_invRev (by simpa [jOAIHom] using hgen g)
    | mul a b ha hb =>
      rw [map_mul, FreeGroup.toWord_mul]
      exact stallingsWalk_red FreeGroup.reduce.red
        (by rw [stallingsWalk_append, ha, Option.bind_some, hb])
  · intro hwalk
    simpa [treeWord, FreeGroup.mk_toWord] using stallingsWalk_mem_JOAI hwalk

/-! #### Free Independence of `{b_1, ..., b_99, w}` -/

private def expandToken : Fin 100 × Bool → List (Fin 100 × Bool)
  | (g, d) =>
    if g.1 = 0 then (if d then wOAIList else FreeGroup.invRev wOAIList)
    else [(g, d)]

private def expandWord (W : List (Fin 100 × Bool)) : List (Fin 100 × Bool) :=
  W.flatMap expandToken

private lemma mk_expandWord (W : List (Fin 100 × Bool)) :
    FreeGroup.mk (expandWord W) = jOAIHom (FreeGroup.mk W) := by
  induction W with
  | nil => exact (map_one jOAIHom).symm
  | cons hd tl ih =>
    rcases hd with ⟨g, d⟩
    have hmk : FreeGroup.mk ((g, d) :: tl) =
        (if d then FreeGroup.of g else (FreeGroup.of g)⁻¹) * FreeGroup.mk tl := by
      cases d <;> rfl
    have hflat : expandWord ((g, d) :: tl) = expandToken (g, d) ++ expandWord tl := rfl
    rw [hflat, ← FreeGroup.mul_mk, ih, hmk, map_mul]
    congr 1
    by_cases hg : g.1 = 0
    · have hg0 : g = 0 := Fin.ext hg; subst hg0; clear hg
      cases d
      · simp only [expandToken, Fin.val_zero, ↓reduceIte, Bool.false_eq_true]
        rw [← FreeGroup.inv_mk, mk_wOAIList, map_inv, jOAIHom, FreeGroup.lift_apply_of]
        rfl
      · simp only [expandToken, Fin.val_zero, ↓reduceIte]
        rw [mk_wOAIList, jOAIHom, FreeGroup.lift_apply_of]
        rfl
    · let idx : Fin 99 := ⟨g.1 - 1, by omega⟩
      have hg_eq : g = idx.succ := by ext; simp [idx]; omega
      cases d
      · simp only [expandToken, hg, ↓reduceIte, Bool.false_eq_true]
        rw [map_inv, jOAIHom, FreeGroup.lift_apply_of, hg_eq]
        rfl
      · simp only [expandToken, hg, ↓reduceIte]
        rw [jOAIHom, FreeGroup.lift_apply_of, hg_eq]
        rfl

private def NoCancel {α : Type*} [DecidableEq α] (L : List (α × Bool)) : Prop :=
  L.IsChain (fun a b => !(a.1 == b.1 && a.2 != b.2))

private lemma not_invPair_iff {α : Type*} [DecidableEq α] (a b : α × Bool) :
    (!(a.1 == b.1 && a.2 != b.2)) ↔ ¬ (a.1 = b.1 ∧ a.2 = !b.2) := by
  rcases a with ⟨ga, da⟩; rcases b with ⟨gb, db⟩
  by_cases h : ga = gb
  · subst h; cases da <;> cases db <;> simp
  · simp [h]

private lemma reduce_eq_self_of_noCancel {α : Type*} [DecidableEq α]
    {L : List (α × Bool)} (h : NoCancel L) : FreeGroup.reduce L = L := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b tl' =>
      have hchain : (!(a.1 == b.1 && a.2 != b.2)) ∧ NoCancel (b :: tl') := by
        simpa [NoCancel] using List.isChain_cons_cons.mp h
      rw [FreeGroup.reduce.cons, ih hchain.2]
      dsimp only
      rcases a with ⟨ga, da⟩; rcases b with ⟨gb, db⟩
      have hne : ¬ (ga = gb ∧ da = !db) := (not_invPair_iff (ga, da) (gb, db)).mp hchain.1
      split_ifs with hc
      · exfalso; exact hne ⟨hc.1, by cases da <;> cases db <;> simp_all⟩
      · rfl

private lemma noCancel_toWord {α : Type*} [DecidableEq α] (y : FreeGroup α) :
    NoCancel (FreeGroup.toWord y) := by
  suffices h : ∀ L : List (α × Bool), FreeGroup.reduce L = L → NoCancel L from
    h _ (FreeGroup.reduce_toWord y)
  intro L
  induction L with
  | nil => intro _; simp [NoCancel]
  | cons a tl ih =>
    intro hred
    cases tl with
    | nil => simp [NoCancel]
    | cons b rest =>
      have htl : FreeGroup.reduce (b :: rest) = b :: rest := by
        have hstep := FreeGroup.reduce.cons (x := a) (L := b :: rest)
        rw [hred] at hstep
        cases hrb : FreeGroup.reduce (b :: rest) with
        | nil => simp [hrb] at hstep
        | cons c cs =>
          rw [hrb] at hstep
          dsimp only at hstep
          split_ifs at hstep with hc
          · have hlen := congrArg List.length hstep
            have hle := FreeGroup.Red.length_le (L₁ := b :: rest) (L₂ := c :: cs)
              (by rw [← hrb]; exact FreeGroup.reduce.red)
            simp at hlen hle; omega
          · exact (List.cons.inj hstep).2.symm
      rw [FreeGroup.reduce.cons, htl] at hred
      dsimp only at hred
      split_ifs at hred with hc
      · exfalso; have hlen := congrArg List.length hred; simp at hlen; omega
      · simp only [NoCancel, List.isChain_cons_cons]
        refine ⟨?_, ih htl⟩
        rw [not_invPair_iff]
        intro ⟨h1, h2⟩
        exact hc ⟨h1, by cases a.2 <;> cases b.2 <;> simp_all⟩

private lemma noCancel_invRev {α : Type*} [DecidableEq α]
    {L : List (α × Bool)} (h : NoCancel L) : NoCancel (FreeGroup.invRev L) := by
  induction L with
  | nil => simp [NoCancel, FreeGroup.invRev]
  | cons a tl ih =>
    cases tl with
    | nil => simp [NoCancel, FreeGroup.invRev]
    | cons b rest =>
      have hchain : (!(a.1 == b.1 && a.2 != b.2)) ∧ NoCancel (b :: rest) := by
        simpa [NoCancel] using List.isChain_cons_cons.mp h
      have hinv : FreeGroup.invRev (a :: b :: rest) =
          FreeGroup.invRev (b :: rest) ++ [(a.1, !a.2)] := by simp [FreeGroup.invRev]
      rw [hinv]
      have hne : FreeGroup.invRev (b :: rest) ≠ [] := by simp [FreeGroup.invRev]
      have hlast : (FreeGroup.invRev (b :: rest)).getLast hne = (b.1, !b.2) := by
        simp [FreeGroup.invRev]
      have hpair : !((b.1, !b.2).1 == (a.1, !a.2).1 && (b.1, !b.2).2 != (a.1, !a.2).2) := by
        rw [not_invPair_iff]
        have hc := (not_invPair_iff a b).mp hchain.1
        intro ⟨h1, h2⟩
        exact hc ⟨h1.symm, by cases a.2 <;> cases b.2 <;> simp_all⟩
      exact List.IsChain.append (ih hchain.2) (by simp) fun x hx y hy => by
        rw [List.getLast?_eq_some_getLast hne] at hx
        cases Option.some.inj hx; simp at hy; subst hy; rwa [hlast]

private lemma noCancel_wOAIList : NoCancel wOAIList := by
  unfold NoCancel wOAIList
  suffices h : ∀ (l : List (Fin 99)),
      ((l.flatMap fun (i : Fin 99) => [((0 : Fin 100), true), (i.succ, true)]) ++ [((0 : Fin 100), true)]).IsChain
        (fun (a b : Fin 100 × Bool) => !(a.1 == b.1 && a.2 != b.2)) from h (List.finRange 99)
  intro l
  induction l with
  | nil => simp
  | cons i tl ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    rw [List.isChain_cons_cons]
    refine ⟨by simp, ?_⟩
    cases htl : (tl.flatMap fun (j : Fin 99) => [((0 : Fin 100), true), (j.succ, true)]) ++ [((0 : Fin 100), true)] with
    | nil => simp at htl
    | cons hd rest =>
      rw [List.isChain_cons_cons]
      have hhd : hd = (0, true) := by
        cases tl with
        | nil => simp at htl; exact htl.1.symm
        | cons j tl' => simp at htl; exact htl.1.symm
      rw [hhd]
      refine ⟨by simp, ?_⟩
      rw [htl, hhd] at ih
      exact ih

private lemma expandToken_ne_nil (t : Fin 100 × Bool) : expandToken t ≠ [] := by
  rcases t with ⟨g, d⟩; dsimp only [expandToken]
  split_ifs <;> simp [wOAIList, FreeGroup.invRev]

private lemma expandToken_head (t : Fin 100 × Bool) :
    (expandToken t).head (expandToken_ne_nil t) = t := by
  rcases t with ⟨g, d⟩; dsimp only [expandToken]
  by_cases hg : g.1 = 0
  · have hg0 : g = 0 := Fin.ext hg; subst hg0
    cases d
    · simp only [Fin.val_zero, Bool.false_eq_true, ↓reduceIte]
      have : FreeGroup.invRev wOAIList = (0, false) :: FreeGroup.invRev
          ((List.finRange 99).flatMap fun i => [(0, true), (i.succ, true)]) := by
        simp [wOAIList, FreeGroup.invRev]
      simp [this]
    · simp only [Fin.val_zero, ↓reduceIte]
      have hfr : (List.finRange 99) = (0 : Fin 99) :: (List.finRange 99).tail := by decide
      have : wOAIList = (0, true) :: ((0 : Fin 99).succ, true) ::
          (((List.finRange 99).tail.flatMap fun i => [(0, true), (i.succ, true)]) ++ [(0, true)]) := by
        unfold wOAIList; conv_lhs => rw [hfr]
        simp [List.flatMap_cons]
      simp [this]
  · simp [hg]

private lemma expandToken_getLast (t : Fin 100 × Bool) :
    (expandToken t).getLast (expandToken_ne_nil t) = t := by
  rcases t with ⟨g, d⟩; dsimp only [expandToken]
  by_cases hg : g.1 = 0
  · have hg0 : g = 0 := Fin.ext hg; subst hg0
    cases d
    · simp only [Fin.val_zero, Bool.false_eq_true, ↓reduceIte]
      have hfr : (List.finRange 99) = (0 : Fin 99) :: (List.finRange 99).tail := by decide
      have hw : wOAIList = (0, true) :: ((0 : Fin 99).succ, true) ::
          (((List.finRange 99).tail.flatMap fun i => [(0, true), (i.succ, true)]) ++ [(0, true)]) := by
        unfold wOAIList; conv_lhs => rw [hfr]
        simp [List.flatMap_cons]
      simp [hw, FreeGroup.invRev]
    · simp [wOAIList]
  · simp [hg]

private lemma noCancel_expandWord {W : List (Fin 100 × Bool)} (hW : NoCancel W) :
    NoCancel (expandWord W) := by
  have htok : ∀ t, NoCancel (expandToken t) := fun ⟨g, d⟩ => by
    dsimp only [expandToken]; split_ifs
    · exact noCancel_wOAIList
    · exact noCancel_invRev noCancel_wOAIList
    · simp [NoCancel]
  induction W with
  | nil => simp [NoCancel, expandWord]
  | cons a tl ih =>
    cases tl with
    | nil => simpa [expandWord] using htok a
    | cons b rest =>
      have hchain : (!(a.1 == b.1 && a.2 != b.2)) ∧ NoCancel (b :: rest) := by
        simpa [NoCancel] using List.isChain_cons_cons.mp hW
      have hflat : expandWord (a :: b :: rest) = expandToken a ++ (expandToken b ++ expandWord rest) := rfl
      rw [hflat]
      have hne1 := expandToken_ne_nil a
      have hne2 : expandToken b ++ expandWord rest ≠ [] :=
        List.append_ne_nil_of_left_ne_nil (expandToken_ne_nil b) _
      refine List.IsChain.append (htok a) (ih hchain.2) fun x hx y hy => ?_
      rw [List.getLast?_eq_some_getLast hne1] at hx; cases Option.some.inj hx
      rw [List.head?_eq_some_head hne2] at hy; cases Option.some.inj hy
      rw [expandToken_getLast a, List.head_append_of_ne_nil (expandToken_ne_nil b),
        expandToken_head b]
      exact hchain.1

private lemma jOAIHom_injective : Function.Injective jOAIHom := by
  rw [injective_iff_map_eq_one]
  intro y hy
  have hexp : NoCancel (expandWord (FreeGroup.toWord y)) := noCancel_expandWord (noCancel_toWord y)
  have hmk : FreeGroup.mk (expandWord (FreeGroup.toWord y)) = 1 := by
    rw [mk_expandWord, FreeGroup.mk_toWord, hy]
  have hred : FreeGroup.reduce (expandWord (FreeGroup.toWord y)) = [] := by
    simpa [FreeGroup.toWord_mk] using congrArg FreeGroup.toWord hmk
  rw [reduce_eq_self_of_noCancel hexp] at hred
  cases htw : FreeGroup.toWord y with
  | nil => rw [← FreeGroup.mk_toWord (x := y), htw]; rfl
  | cons a tl =>
    rw [htw] at hred
    simp only [expandWord, List.flatMap_cons, List.append_eq_nil_iff] at hred
    exact (expandToken_ne_nil a hred.1).elim

/-! #### Malnormality of `JOAI` in `A = FreeGroup (Fin 100)` -/

private def IsCycRed (W : List (Fin 100 × Bool)) : Prop :=
  NoCancel W ∧ ∀ (hne : W ≠ []),
    !((W.getLast hne).1 == (W.head hne).1 && (W.getLast hne).2 != (W.head hne).2)

private lemma isCycRed_invRev {W : List (Fin 100 × Bool)} (hW : IsCycRed W) :
    IsCycRed (FreeGroup.invRev W) := by
  refine ⟨noCancel_invRev hW.1, fun hne => ?_⟩
  have hWne : W ≠ [] := by intro h; subst h; simp [FreeGroup.invRev] at hne
  have hhead : (FreeGroup.invRev W).head hne = ((W.getLast hWne).1, !(W.getLast hWne).2) := by
    cases W using List.reverseRecOn with
    | nil => exact (hWne rfl).elim
    | append_singleton init last =>
      simp [FreeGroup.invRev]
  have hlast : (FreeGroup.invRev W).getLast hne = ((W.head hWne).1, !(W.head hWne).2) := by
    cases W with
    | nil => exact (hWne rfl).elim
    | cons a tl =>
      simp [FreeGroup.invRev]
  rw [hhead, hlast, not_invPair_iff]
  have hc := (not_invPair_iff _ _).mp (hW.2 hWne)
  intro ⟨h1, h2⟩
  exact hc ⟨h1.symm, by cases (W.head hWne).2 <;> cases (W.getLast hWne).2 <;> simp_all⟩

private lemma exists_cycRed_decomp (L : List (Fin 100 × Bool)) (hL : NoCancel L) :
    ∃ P W : List (Fin 100 × Bool), L = P ++ W ++ FreeGroup.invRev P ∧ IsCycRed W := by
  suffices h : ∀ n (L : List (Fin 100 × Bool)), L.length ≤ n → NoCancel L →
      ∃ P W, L = P ++ W ++ FreeGroup.invRev P ∧ IsCycRed W from h L.length L le_rfl hL
  intro n
  induction n with
  | zero =>
    intro L hlen _
    have hnil : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil; exact ⟨[], [], rfl, by simp [IsCycRed, NoCancel]⟩
  | succ n ih =>
    intro L hlen hL
    cases L with
    | nil => exact ⟨[], [], rfl, by simp [IsCycRed, NoCancel]⟩
    | cons a rest =>
      cases rest using List.reverseRecOn with
      | nil => exact ⟨[], [a], by simp [FreeGroup.invRev], by simp [NoCancel], fun _ => by simp⟩
      | append_singleton mid b =>
        by_cases hcancel : a.1 = b.1 ∧ a.2 = !b.2
        · have hmid_nc : NoCancel mid := by
            have h1 : NoCancel (mid ++ [b]) := by
              cases h : mid ++ [b] with
              | nil => simp [NoCancel]
              | cons _ _ => rw [h] at hL; exact (List.isChain_cons_cons.mp hL).2
            exact h1.prefix (List.prefix_append mid [b])
          rcases ih mid (by simp at hlen; omega) hmid_nc with ⟨P, W, hdecomp, hW⟩
          refine ⟨a :: P, W, ?_, hW⟩
          have hb_eq : b = (a.1, !a.2) := by
            rcases a with ⟨ga, da⟩; rcases b with ⟨gb, db⟩
            rcases hcancel with ⟨h1, h2⟩
            exact Prod.ext h1.symm (by cases da <;> cases db <;> simp_all)
          have hinvP : FreeGroup.invRev (a :: P) = FreeGroup.invRev P ++ [(a.1, !a.2)] := by
            simp [FreeGroup.invRev]
          rw [hinvP, hb_eq, hdecomp]
          simp [List.append_assoc]
        · refine ⟨[], a :: (mid ++ [b]), by simp [FreeGroup.invRev], hL, fun hne => ?_⟩
          rw [not_invPair_iff]
          have hlast : (a :: (mid ++ [b])).getLast hne = b := by simp
          rw [hlast]
          intro ⟨h1, h2⟩
          exact hcancel ⟨h1.symm, by cases a.2 <;> cases b.2 <;> simp_all⟩

private lemma isCycRed_rotate_left {a : Fin 100 × Bool} {W' : List (Fin 100 × Bool)}
    (h : IsCycRed (a :: W')) : IsCycRed (W' ++ [a]) := by
  cases W' with
  | nil => simpa using h
  | cons b rest =>
    have hnc : NoCancel (b :: rest) := (List.isChain_cons_cons.mp h.1).2
    have hba := h.2 (by simp)
    have hnc' : NoCancel ((b :: rest) ++ [a]) :=
      List.IsChain.append hnc (by simp) fun x hx y hy => by
        rw [List.getLast?_eq_some_getLast (by simp)] at hx; cases Option.some.inj hx
        simp at hy; subst hy; exact hba
    refine ⟨hnc', fun hne => ?_⟩
    rw [List.getLast_append_singleton]
    exact (List.isChain_cons_cons.mp h.1).1

private lemma isCycRed_rotate_right {b : Fin 100 × Bool} {W' : List (Fin 100 × Bool)}
    (h : IsCycRed (W' ++ [b])) : IsCycRed (b :: W') := by
  cases W' with
  | nil => simpa using h
  | cons a rest =>
    have hnc_pre : NoCancel (a :: rest) := h.1.prefix (List.prefix_append (a :: rest) [b])
    have hba : !(b.1 == a.1 && b.2 != a.2) := by
      have := h.2 (by simp); simpa [List.getLast_append_singleton] using this
    refine ⟨List.isChain_cons_cons.mpr ⟨hba, hnc_pre⟩, fun hne => ?_⟩
    have hlast : (b :: a :: rest).getLast hne = (a :: rest).getLast (by simp) := by simp
    rw [hlast]
    have h2 : List.IsChain (fun a b => (!(a.1 == b.1 && a.2 != b.2)) = true) ((a :: rest) ++ [b]) := h.1
    rw [List.isChain_append] at h2
    exact h2.2.2 _ (List.getLast?_eq_some_getLast (by simp)) _ rfl

/-- In `𝒢_J`, the 3-letter word `[(1, true), (0, true), (2, true)]` (`b_1 a b_2`) has a unique
valid starting vertex `p 0` (§2.2, Lemma 2.2 Case 2). -/
private lemma stallingsWalk_b1ab2_unique {y z : StallingsV}
    (h : stallingsWalk y [(1, true), (0, true), (2, true)] = some z) : y = .p 0 := by
  cases y with
  | v0 => simp [stallingsWalk, stallingsStep] at h
  | p i =>
    simp only [stallingsWalk, stallingsStep, Option.bind_eq_some_iff] at h
    rcases h with ⟨w1, h1, w2, h2, h3⟩
    have hi0 : i = 0 := by
      by_contra hne
      simp [hne] at h1
    rw [hi0]
  | q i => simp [stallingsWalk, stallingsStep] at h

/-- If a cyclically reduced closed walk `W ≠ []` contains no `a^{±1}`, its basepoint must be `v0`. -/
private lemma stallingsWalk_noA_eq_v0 {x : StallingsV} {W : List (Fin 100 × Bool)}
    (hWne : W ≠ []) (hW : IsCycRed W)
    (hnoA : ∀ t ∈ W, t.1.1 ≠ 0) (hwalk : stallingsWalk x W = some x) : x = .v0 := by
  cases W with
  | nil => exact (hWne rfl).elim
  | cons t1 rest =>
    have ht1 : t1.1.1 ≠ 0 := hnoA t1 (by simp)
    cases rest with
    | nil =>
      simp only [stallingsWalk, Option.bind_eq_some_iff, Option.some.injEq] at hwalk
      rcases hwalk with ⟨v, hs, rfl⟩
      cases v with
      | v0 => rfl
      | p i =>
        cases ht1d : t1.2 <;> simp [stallingsStep, ht1, ht1d] at hs
      | q i =>
        cases ht1d : t1.2 <;> simp [stallingsStep, ht1, ht1d] at hs
    | cons t2 tail =>
      have ht2 : t2.1.1 ≠ 0 := hnoA t2 (by simp)
      have hnc : ¬ (t1.1 = t2.1 ∧ t1.2 = !t2.2) :=
        (not_invPair_iff t1 t2).mp (List.isChain_cons_cons.mp hW.1).1
      simp only [stallingsWalk, Option.bind_eq_some_iff] at hwalk
      rcases hwalk with ⟨w1, hs1, w2, hs2, _⟩
      cases x with
      | v0 => rfl
      | p i =>
        cases ht1d : t1.2 with
        | false => simp [stallingsStep, ht1, ht1d] at hs1
        | true =>
          simp only [stallingsStep, ht1, ↓reduceDIte, ht1d] at hs1
          split_ifs at hs1 with hi1
          · cases hs1
            cases ht2d : t2.2 with
            | true => simp [stallingsStep, ht2, ht2d] at hs2
            | false =>
              simp only [stallingsStep, ht2, ↓reduceDIte, ht2d] at hs2
              split_ifs at hs2 with hi2
              · exfalso
                apply hnc
                refine ⟨?_, by simp [ht1d, ht2d]⟩
                ext
                have h1val := congrArg Fin.val hi1
                have h2val := congrArg Fin.val hi2
                simp at h1val h2val; omega
      | q i =>
        cases ht1d : t1.2 with
        | true => simp [stallingsStep, ht1, ht1d] at hs1
        | false =>
          simp only [stallingsStep, ht1, ↓reduceDIte, ht1d] at hs1
          split_ifs at hs1 with hi1
          · cases hs1
            cases ht2d : t2.2 with
            | false => simp [stallingsStep, ht2, ht2d] at hs2
            | true =>
              simp only [stallingsStep, ht2, ↓reduceDIte, ht2d] at hs2
              split_ifs at hs2 with hi2
              · exfalso
                apply hnc
                refine ⟨?_, by simp [ht1d, ht2d]⟩
                ext
                have h1val := congrArg Fin.val hi1
                have h2val := congrArg Fin.val hi2
                simp at h1val h2val; omega

/-- Helper: cyclic repetition `W.replicate m` preserves `NoCancel` and closed walks. -/
private lemma stallingsWalk_replicate {x : StallingsV} {W : List (Fin 100 × Bool)}
    (hwalk : stallingsWalk x W = some x) : ∀ m : ℕ, stallingsWalk x (List.flatten (List.replicate m W)) = some x
  | 0 => rfl
  | m + 1 => by
    simp only [List.replicate_succ, List.flatten_cons, stallingsWalk_append, hwalk, Option.bind_some]
    exact stallingsWalk_replicate hwalk m

private lemma noCancel_replicate {W : List (Fin 100 × Bool)} (hW : IsCycRed W) :
    ∀ m : ℕ, NoCancel (List.flatten (List.replicate m W))
  | 0 => by simp [NoCancel]
  | 1 => by simpa using hW.1
  | m + 2 => by
    have ih := noCancel_replicate hW (m + 1)
    simp only [List.replicate_succ, List.flatten_cons] at ih ⊢
    by_cases hWne : W = []
    · subst hWne; simp [NoCancel]
    · have hne2 : W ++ List.flatten (List.replicate m W) ≠ [] :=
        List.append_ne_nil_of_left_ne_nil hWne _
      refine List.IsChain.append hW.1 ih fun x hx y hy => ?_
      rw [List.getLast?_eq_some_getLast hWne] at hx; cases Option.some.inj hx
      rw [List.head?_eq_some_head hne2] at hy; cases Option.some.inj hy
      rw [List.head_append_of_ne_nil hWne]
      exact hW.2 hWne

/-- Any non-backtracking walk starting from `v0` with `(0, true)` and length `≥ 4` must start with
`[(0, true), (1, true), (0, true), (2, true)]`. -/
private lemma stallingsWalk_v0_a_forced {L : List (Fin 100 × Bool)} {z : StallingsV}
    (hnc : NoCancel ((0, true) :: L)) (hlen : 3 ≤ L.length)
    (hwalk : stallingsWalk .v0 ((0, true) :: L) = some z) :
    ∃ L', L = (1, true) :: (0, true) :: (2, true) :: L' := by
  rcases L with _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, L'⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · have hnc1 := (not_invPair_iff _ _).mp (List.isChain_cons_cons.mp hnc).1
    have hnc' := (List.isChain_cons_cons.mp hnc).2
    have hnc2 := (not_invPair_iff _ _).mp (List.isChain_cons_cons.mp hnc').1
    have hnc'' := (List.isChain_cons_cons.mp hnc').2
    have hnc3 := (not_invPair_iff _ _).mp (List.isChain_cons_cons.mp hnc'').1
    simp only [stallingsWalk, stallingsStep, Fin.val_zero, ↓reduceDIte, Option.bind_some,
      Option.bind_eq_some_iff] at hwalk
    rcases hwalk with ⟨w1, hs1, w2, hs2, w3, hs3, _⟩
    -- Step 1 from `p 0`: cannot be `(0, false)` by `hnc1`, so must be `(1, true)` to `q 0`
    have ht1 : t1 = (1, true) ∧ w1 = .q 0 := by
      rcases t1 with ⟨g1, d1⟩
      by_cases hg1 : g1.1 = 0
      · have hg10 : g1 = 0 := Fin.ext hg1; subst hg10
        cases d1
        · exfalso; exact hnc1 ⟨rfl, rfl⟩
        · simp at hs1
      · cases d1
        · simp [hg1] at hs1
        · simp only [hg1, ↓reduceDIte] at hs1
          split_ifs at hs1 with hi
          · cases hs1
            have hg11 : g1 = 1 := by ext; have := congrArg Fin.val hi; simp only [Fin.val_zero] at this; simp; omega
            exact ⟨by rw [hg11], rfl⟩
    rcases ht1 with ⟨rfl, rfl⟩
    -- Step 2 from `q 0`: cannot be `(1, false)` by `hnc2`, so must be `(0, true)` to `p 1`
    have ht2 : t2 = (0, true) ∧ w2 = .p 1 := by
      rcases t2 with ⟨g2, d2⟩
      by_cases hg2 : g2.1 = 0
      · have hg20 : g2 = 0 := Fin.ext hg2; subst hg20
        cases d2
        · simp at hs2
        · simp only [Fin.val_zero, ↓reduceDIte] at hs2
          split_ifs at hs2 with hi
          · cases hs2; exact ⟨rfl, rfl⟩
          · omega
      · cases d2
        · simp only [hg2, ↓reduceDIte] at hs2
          split_ifs at hs2 with hi
          · exfalso; apply hnc2
            refine ⟨?_, rfl⟩
            ext; have := congrArg Fin.val hi; simp only [Fin.val_zero] at this; simp; omega
        · simp [hg2] at hs2
    rcases ht2 with ⟨rfl, rfl⟩
    -- Step 3 from `p 1`: cannot be `(0, false)` by `hnc3`, so must be `(2, true)` to `q 1`
    have ht3 : t3 = (2, true) := by
      rcases t3 with ⟨g3, d3⟩
      by_cases hg3 : g3.1 = 0
      · have hg30 : g3 = 0 := Fin.ext hg3; subst hg30
        cases d3
        · exfalso; exact hnc3 ⟨rfl, rfl⟩
        · simp at hs3
      · cases d3
        · simp [hg3] at hs3
        · simp only [hg3, ↓reduceDIte] at hs3
          split_ifs at hs3 with hi
          · refine Prod.ext (Fin.ext ?_) rfl
            have := congrArg Fin.val hi; simp only [Fin.val_one] at this; simp; omega
    subst ht3
    exact ⟨L', rfl⟩

/-- Stepping forward along a non-backtracking walk starting from `q k` with `(0, true)` forces
reaching `v0` (in `2*(98 - k) + 1` steps), and from any `v0` reaching `(0, true)` again.
Equivalently, stepping backward from `q k` along a cyclically reduced closed walk whose next letter
is `(0, true)` reaches `v0` before `(0, true)` in `2*k + 2` steps! -/
private lemma stallingsWalk_reach_v0_before_a :
    ∀ (k : ℕ) (hk : k < 99) (W : List (Fin 100 × Bool)),
      IsCycRed ((0, true) :: W) →
      stallingsWalk (.q ⟨k, hk⟩) ((0, true) :: W) = some (.q ⟨k, hk⟩) →
      ∃ (pre suf : List (Fin 100 × Bool)),
        ((0, true) :: W) = pre ++ suf ∧
        stallingsWalk (.q ⟨k, hk⟩) pre = some .v0 ∧
        ∃ W', suf ++ pre = (0, true) :: W' := by
  -- Use induction on `k` via one-step backward rotation!
  intro k
  induction k with
  | zero =>
    intro hk W hW hwalk
    -- Last letter of `(0, true) :: W` must end at `q 0` without cancelling `(0, true)`,
    -- so it must be `(1, true)` from `p 0`, and the letter before that must be `(0, true)` from `v0`!
    -- Even cleaner: prove by induction on `k` for ANY periodic sequence of rotations!
    -- Wait: we can rotate RIGHT once and show the last letter is `(1, true)` from `p 0`,
    -- and rotate RIGHT again to show the letter before it is `(0, true)` from `v0`!
    cases W using List.reverseRecOn with
    | nil =>
      simp [stallingsWalk, stallingsStep] at hwalk
    | append_singleton W1 b1 =>
      have hW_rot1 : IsCycRed (b1 :: (0, true) :: W1) := by
        simpa [List.cons_append] using isCycRed_rotate_right hW
      have hwalk_split := hwalk
      rw [show (0, true) :: (W1 ++ [b1]) = ((0, true) :: W1) ++ [b1] from rfl,
        stallingsWalk_append, Option.bind_eq_some_iff] at hwalk_split
      rcases hwalk_split with ⟨u1, hu1, hb1⟩
      simp only [stallingsWalk, Option.bind_eq_some_iff, Option.some.injEq] at hb1
      rcases hb1 with ⟨v1, hsb1, rfl⟩
      have hnc1 := (not_invPair_iff _ _).mp (List.isChain_cons_cons.mp hW_rot1.1).1
      -- `stallingsStep u1 b1.1 b1.2 = some (q 0)` and `b1 ≠ (0, false)` forces `b1 = (1, true), u1 = p 0`
      have hb1_eq : b1 = (1, true) ∧ u1 = .p 0 := by
        rcases b1 with ⟨g1, d1⟩
        have hback := (stallingsStep_symm u1 (.q 0) g1 d1).mp hsb1
        by_cases hg1 : g1.1 = 0
        · have hg10 : g1 = 0 := Fin.ext hg1; subst hg10
          cases d1
          · exfalso; exact hnc1 ⟨rfl, rfl⟩
          · simp [stallingsStep] at hback
        · cases d1
          · simp [stallingsStep, hg1] at hback
          · simp only [stallingsStep, hg1, ↓reduceDIte, Bool.not_true] at hback
            split_ifs at hback with hi
            · cases hback
              have hg11 : g1 = 1 := by ext; have := congrArg Fin.val hi; simp only [Fin.val_zero] at this; simp; omega
              exact ⟨by rw [hg11], rfl⟩
      rcases hb1_eq with ⟨rfl, rfl⟩
      -- Now `u1 = p 0` is reached at the end of `(0, true) :: W1`!
      cases W1 using List.reverseRecOn with
      | nil =>
        -- `(0, true)` from `q 0` goes to `p 1 ≠ p 0`, contradiction!
        simp [stallingsWalk, stallingsStep] at hu1
      | append_singleton W2 b2 =>
        have hW_rot2 : IsCycRed (b2 :: (1, true) :: (0, true) :: W2) := by
          have h1 : (1, true) :: (0, true) :: (W2 ++ [b2]) = ((1, true) :: (0, true) :: W2) ++ [b2] := rfl
          rw [h1] at hW_rot1
          exact isCycRed_rotate_right hW_rot1
        rw [show (0, true) :: (W2 ++ [b2]) = ((0, true) :: W2) ++ [b2] from rfl,
          stallingsWalk_append, Option.bind_eq_some_iff] at hu1
        rcases hu1 with ⟨u2, hu2, hb2⟩
        simp only [stallingsWalk, Option.bind_eq_some_iff, Option.some.injEq] at hb2
        rcases hb2 with ⟨v2, hsb2, rfl⟩
        have hnc2 := (not_invPair_iff _ _).mp (List.isChain_cons_cons.mp hW_rot2.1).1
        -- `stallingsStep u2 b2.1 b2.2 = some (p 0)` and `b2 ≠ (1, false)` forces `b2 = (0, true), u2 = v0`
        have hb2_eq : b2 = (0, true) ∧ u2 = .v0 := by
          rcases b2 with ⟨g2, d2⟩
          have hback := (stallingsStep_symm u2 (.p 0) g2 d2).mp hsb2
          by_cases hg2 : g2.1 = 0
          · have hg20 : g2 = 0 := Fin.ext hg2; subst hg20
            cases d2
            · simp [stallingsStep] at hback
            · simp only [stallingsStep, Fin.val_zero, ↓reduceDIte, Bool.not_true,
                lt_self_iff_false, Option.some.injEq] at hback
              exact ⟨rfl, hback.symm⟩
          · cases d2
            · simp only [stallingsStep, hg2, ↓reduceDIte, Bool.not_false] at hback
              split_ifs at hback with hi
              · exfalso; apply hnc2; refine ⟨?_, rfl⟩
                ext; have := congrArg Fin.val hi; simp only [Fin.val_zero] at this; simp; omega
            · simp [stallingsStep, hg2] at hback
        rcases hb2_eq with ⟨rfl, rfl⟩
        refine ⟨(0, true) :: W2, [(0, true), (1, true)], by simp, hu2, [(1, true)] ++ (0, true) :: W2, rfl⟩
  | succ k ih =>
    intro hk W hW hwalk
    cases W using List.reverseRecOn with
    | nil =>
      simp only [stallingsWalk, stallingsStep, Fin.val_zero, ↓reduceDIte, Option.bind_eq_some_iff,
        Option.some.injEq] at hwalk
      rcases hwalk with ⟨v, hv, rfl⟩
      split_ifs at hv with hlt <;> cases hv
    | append_singleton W1 b1 =>
      have hW_rot1 : IsCycRed (b1 :: (0, true) :: W1) := by
        simpa [List.cons_append] using isCycRed_rotate_right hW
      have hwalk_split := hwalk
      rw [show (0, true) :: (W1 ++ [b1]) = ((0, true) :: W1) ++ [b1] from rfl,
        stallingsWalk_append, Option.bind_eq_some_iff] at hwalk_split
      rcases hwalk_split with ⟨u1, hu1, hb1⟩
      simp only [stallingsWalk, Option.bind_eq_some_iff, Option.some.injEq] at hb1
      rcases hb1 with ⟨v1, hsb1, rfl⟩
      have hnc1 := (not_invPair_iff _ _).mp (List.isChain_cons_cons.mp hW_rot1.1).1
      have hb1_eq : b1 = (Fin.succ ⟨k + 1, hk⟩, true) ∧ u1 = .p ⟨k + 1, hk⟩ := by
        rcases b1 with ⟨g1, d1⟩
        have hback := (stallingsStep_symm u1 (.q ⟨k + 1, hk⟩) g1 d1).mp hsb1
        by_cases hg1 : g1.1 = 0
        · have hg10 : g1 = 0 := Fin.ext hg1; subst hg10
          cases d1
          · exfalso; exact hnc1 ⟨rfl, rfl⟩
          · simp [stallingsStep] at hback
        · cases d1
          · simp [stallingsStep, hg1] at hback
          · simp only [stallingsStep, hg1, ↓reduceDIte, Bool.not_true] at hback
            split_ifs at hback with hi
            · cases hback
              have hg1_eq : g1 = Fin.succ ⟨k + 1, hk⟩ := by
                ext; have hval := congrArg Fin.val hi; simp only [Fin.val_succ] at hval ⊢; omega
              exact ⟨by rw [hg1_eq], rfl⟩
      rcases hb1_eq with ⟨rfl, rfl⟩
      cases W1 using List.reverseRecOn with
      | nil =>
        simp only [stallingsWalk, stallingsStep, Fin.val_zero, ↓reduceDIte, Option.bind_eq_some_iff,
          Option.some.injEq] at hu1
        rcases hu1 with ⟨v, hv, rfl⟩
        split_ifs at hv with hlt
        · cases hv
        · cases hv
      | append_singleton W2 b2 =>
        have h1 : (Fin.succ ⟨k + 1, hk⟩, true) :: (0, true) :: (W2 ++ [b2]) =
            ((Fin.succ ⟨k + 1, hk⟩, true) :: (0, true) :: W2) ++ [b2] := rfl
        rw [h1] at hW_rot1
        have hW_rot2 : IsCycRed (b2 :: (Fin.succ ⟨k + 1, hk⟩, true) :: (0, true) :: W2) :=
          isCycRed_rotate_right hW_rot1
        rw [show (0, true) :: (W2 ++ [b2]) = ((0, true) :: W2) ++ [b2] from rfl,
          stallingsWalk_append, Option.bind_eq_some_iff] at hu1
        rcases hu1 with ⟨u2, hu2, hb2⟩
        simp only [stallingsWalk, Option.bind_eq_some_iff, Option.some.injEq] at hb2
        rcases hb2 with ⟨v2, hsb2, rfl⟩
        have hnc2 := (not_invPair_iff _ _).mp (List.isChain_cons_cons.mp hW_rot2.1).1
        have hb2_eq : b2 = (0, true) ∧ u2 = .q ⟨k, by omega⟩ := by
          rcases b2 with ⟨g2, d2⟩
          have hback := (stallingsStep_symm u2 (.p ⟨k + 1, hk⟩) g2 d2).mp hsb2
          by_cases hg2 : g2.1 = 0
          · have hg20 : g2 = 0 := Fin.ext hg2; subst hg20
            cases d2
            · simp [stallingsStep] at hback
            · simp only [stallingsStep, Fin.val_zero, ↓reduceDIte, Bool.not_true] at hback
              split_ifs at hback with hpos
              · cases hback; exact ⟨rfl, rfl⟩
              · omega
          · cases d2
            · simp only [stallingsStep, hg2, ↓reduceDIte, Bool.not_false] at hback
              split_ifs at hback with hi
              · exfalso; apply hnc2; refine ⟨?_, rfl⟩
                ext; have hval := congrArg Fin.val hi; simp only [Fin.val_succ] at hval ⊢; omega
            · simp [stallingsStep, hg2] at hback
        rcases hb2_eq with ⟨rfl, rfl⟩
        have hwalk_k : stallingsWalk (.q ⟨k, by omega⟩)
            ((0, true) :: (Fin.succ ⟨k + 1, hk⟩, true) :: (0, true) :: W2) = some (.q ⟨k, by omega⟩) := by
          have hstep1 : stallingsStep (.q ⟨k, by omega⟩) 0 true = some (.p ⟨k + 1, hk⟩) := by
            simp only [stallingsStep, Fin.val_zero, ↓reduceDIte]
            split_ifs with hlt
            · rfl
            · omega
          have hstep2 : stallingsStep (.p ⟨k + 1, hk⟩) (Fin.succ ⟨k + 1, hk⟩) true = some (.q ⟨k + 1, hk⟩) := by
            simp [stallingsStep]
          simp only [stallingsWalk, hstep1, hstep2, Option.bind_some]
          exact hu2
        rcases ih (by omega) ((Fin.succ ⟨k + 1, hk⟩, true) :: (0, true) :: W2) hW_rot2 hwalk_k with
          ⟨pre', suf', hsplit', hpre', W', hrot'⟩
        have hW_eq : (0, true) :: (W2 ++ [(0, true)] ++ [(Fin.succ ⟨k + 1, hk⟩, true)]) =
            ((0, true) :: W2) ++ [(0, true), (Fin.succ ⟨k + 1, hk⟩, true)] := by simp
        cases pre' with
        | nil =>
          simp [stallingsWalk] at hpre'
        | cons p0 pre1 =>
          cases pre1 with
          | nil =>
            -- `p0 = (0, true)`, so `stallingsStep (q k) 0 true = some (p (k+1)) ≠ v0`, impossible!
            have hp0 : p0 = (0, true) := (List.cons.inj hsplit').1.symm
            subst hp0
            simp only [stallingsWalk, stallingsStep, Fin.val_zero, ↓reduceDIte,
              Option.bind_eq_some_iff, Option.some.injEq] at hpre'
            rcases hpre' with ⟨v, hv, rfl⟩
            split_ifs at hv with hlt
            · cases hv
            · omega
          | cons p1 pre2 =>
            have hp0 : p0 = (0, true) := (List.cons.inj hsplit').1.symm
            have hrest1 := (List.cons.inj hsplit').2
            have hp1 : p1 = (Fin.succ ⟨k + 1, hk⟩, true) := (List.cons.inj hrest1).1.symm
            have hrest2 : (0, true) :: W2 = pre2 ++ suf' := (List.cons.inj hrest1).2
            subst hp0; subst hp1
            have hstep1 : stallingsStep (.q ⟨k, by omega⟩) 0 true = some (.p ⟨k + 1, hk⟩) := by
              simp only [stallingsStep, Fin.val_zero, ↓reduceDIte]
              split_ifs with hlt
              · rfl
              · omega
            have hstep2 : stallingsStep (.p ⟨k + 1, hk⟩) (Fin.succ ⟨k + 1, hk⟩) true = some (.q ⟨k + 1, hk⟩) := by
              simp [stallingsStep]
            simp only [stallingsWalk, hstep1, hstep2, Option.bind_some] at hpre'
            refine ⟨pre2, suf' ++ [(0, true), (Fin.succ ⟨k + 1, hk⟩, true)], ?_, hpre', W', ?_⟩
            · rw [hW_eq, hrest2, List.append_assoc]
            · simpa [List.append_assoc] using hrot'

/-- Core Uniqueness Lemma (§2.2, Lemma 2.2): two cyclically reduced closed immersed paths in `𝒢_J`
spelling the same nonempty cyclically reduced word `W` start at the exact same vertex. -/
private lemma stallingsWalk_cycRed_unique {x1 x2 : StallingsV} {W : List (Fin 100 × Bool)}
    (hWne : W ≠ []) (hW : IsCycRed W)
    (h1 : stallingsWalk x1 W = some x1) (h2 : stallingsWalk x2 W = some x2) : x1 = x2 := by
  -- Helper: assuming `W` starts with `(0, true)`
  suffices hpos : ∀ (y1 y2 : StallingsV) (W' : List (Fin 100 × Bool)),
      IsCycRed ((0, true) :: W') →
      stallingsWalk y1 ((0, true) :: W') = some y1 →
      stallingsWalk y2 ((0, true) :: W') = some y2 → y1 = y2 by
    by_cases hA : ∃ t ∈ W, t.1.1 = 0
    · rcases hA with ⟨⟨g, d⟩, hmem, hg0⟩
      have hg : g = 0 := Fin.ext hg0; subst hg
      -- Reduce `d = false` to `d = true` via `invRev`
      suffices htrue : ∀ (y1 y2 : StallingsV) (U : List (Fin 100 × Bool)),
          IsCycRed U → (0, true) ∈ U →
          stallingsWalk y1 U = some y1 → stallingsWalk y2 U = some y2 → y1 = y2 by
        cases d
        · refine htrue x1 x2 (FreeGroup.invRev W) (isCycRed_invRev hW) ?_
            (stallingsWalk_invRev h1) (stallingsWalk_invRev h2)
          simp only [FreeGroup.invRev, List.mem_map, List.mem_reverse]
          exact ⟨(0, false), hmem, rfl⟩
        · exact htrue x1 x2 W hW hmem h1 h2
      intro y1 y2 U hU hmemU hy1 hy2
      rcases List.append_of_mem hmemU with ⟨U1, U2, rfl⟩
      -- Rotate `U1 ++ (0, true) :: U2` to `(0, true) :: U2 ++ U1`
      have hrot_cyc : ∀ (A B : List (Fin 100 × Bool)), IsCycRed (A ++ B) → IsCycRed (B ++ A) := by
        intro A
        induction A with
        | nil => intro B h; simpa using h
        | cons a tl ih =>
          intro B h
          have h' : IsCycRed (tl ++ (B ++ [a])) := by
            simpa [List.append_assoc] using isCycRed_rotate_left h
          simpa [List.append_assoc] using ih (B ++ [a]) h'
      have hUrot : IsCycRed ((0, true) :: (U2 ++ U1)) := by
        simpa [List.cons_append, List.append_assoc] using hrot_cyc U1 ((0, true) :: U2) hU
      rw [stallingsWalk_append, Option.bind_eq_some_iff] at hy1 hy2
      rcases hy1 with ⟨z1, hz1a, hz1b⟩
      rcases hy2 with ⟨z2, hz2a, hz2b⟩
      have hz1 : stallingsWalk z1 ((0, true) :: (U2 ++ U1)) = some z1 := by
        rw [show (0, true) :: (U2 ++ U1) = ((0, true) :: U2) ++ U1 from rfl,
          stallingsWalk_append, hz1b, Option.bind_some, hz1a]
      have hz2 : stallingsWalk z2 ((0, true) :: (U2 ++ U1)) = some z2 := by
        rw [show (0, true) :: (U2 ++ U1) = ((0, true) :: U2) ++ U1 from rfl,
          stallingsWalk_append, hz2b, Option.bind_some, hz2a]
      have hzeq : z1 = z2 := hpos z1 z2 (U2 ++ U1) hUrot hz1 hz2
      subst hzeq
      exact stallingsWalk_inj hz1a hz2a
    · push Not at hA
      have hx1 := stallingsWalk_noA_eq_v0 hWne hW hA h1
      have hx2 := stallingsWalk_noA_eq_v0 hWne hW hA h2
      exact hx1.trans hx2.symm
  -- Prove `hpos`: `y1` and `y2` both trace closed `IsCycRed` walk `(0, true) :: W'`
  intro y1 y2 W' hW' hy1 hy2
  -- First reduce to the case `y1 = .v0` using `stallingsWalk_reach_v0_before_a`
  suffices hv0 : ∀ (z2 : StallingsV) (U : List (Fin 100 × Bool)),
      IsCycRed ((0, true) :: U) →
      stallingsWalk .v0 ((0, true) :: U) = some .v0 →
      stallingsWalk z2 ((0, true) :: U) = some z2 → .v0 = z2 by
    cases y1 with
    | v0 => exact hv0 y2 W' hW' hy1 hy2
    | p i =>
      simp [stallingsWalk, stallingsStep] at hy1
    | q i =>
      rcases stallingsWalk_reach_v0_before_a i.1 i.2 W' hW' hy1 with ⟨pre, suf, hsplit, hpre1, U', hrot⟩
      have hrot_cyc : ∀ (A B : List (Fin 100 × Bool)), IsCycRed (A ++ B) → IsCycRed (B ++ A) := by
        intro A
        induction A with
        | nil => intro B h; simpa using h
        | cons a tl ih =>
          intro B h
          have h' : IsCycRed (tl ++ (B ++ [a])) := by
            simpa [List.append_assoc] using isCycRed_rotate_left h
          simpa [List.append_assoc] using ih (B ++ [a]) h'
      have hU'cyc : IsCycRed ((0, true) :: U') := by
        rw [← hrot]; exact hrot_cyc pre suf (by rwa [← hsplit])
      rw [hsplit, stallingsWalk_append, Option.bind_eq_some_iff] at hy1 hy2
      rcases hy1 with ⟨w1, hw1a, hw1b⟩
      rcases hy2 with ⟨w2, hw2a, hw2b⟩
      rw [hpre1] at hw1a; cases Option.some.inj hw1a
      have hwalk1' : stallingsWalk .v0 ((0, true) :: U') = some .v0 := by
        rw [← hrot, stallingsWalk_append, hw1b, Option.bind_some, hpre1]
      have hwalk2' : stallingsWalk w2 ((0, true) :: U') = some w2 := by
        rw [← hrot, stallingsWalk_append, hw2b, Option.bind_some, hw2a]
      have hw2_v0 : .v0 = w2 := hv0 w2 U' hU'cyc hwalk1' hwalk2'
      subst hw2_v0
      exact stallingsWalk_inj hpre1 hw2a
  -- Now `y1 = .v0`: repeat `((0, true) :: U)` 4 times so its tail has length ≥ 3!
  intro z2 U hU hz1 hz2
  let W4 := List.flatten (List.replicate 4 ((0, true) :: U))
  have hW4_eq : W4 = (0, true) :: (U ++ List.flatten (List.replicate 3 ((0, true) :: U))) := rfl
  have hnc4 : NoCancel W4 := noCancel_replicate hU 4
  have hw4_1 : stallingsWalk .v0 W4 = some .v0 := stallingsWalk_replicate hz1 4
  have hw4_2 : stallingsWalk z2 W4 = some z2 := stallingsWalk_replicate hz2 4
  have hlen3 : 3 ≤ (U ++ List.flatten (List.replicate 3 ((0, true) :: U))).length := by
    simp; omega
  rw [hW4_eq] at hnc4 hw4_1 hw4_2
  rcases stallingsWalk_v0_a_forced hnc4 hlen3 hw4_1 with ⟨L', hL'⟩
  rw [hL'] at hw4_2
  simp only [stallingsWalk, Option.bind_eq_some_iff] at hw4_2
  rcases hw4_2 with ⟨z2_1, hs_a, z2_2, hs_b1, z2_3, hs_a2, z2_4, hs_b2, _⟩
  have h3step : stallingsWalk z2_1 [(1, true), (0, true), (2, true)] = some z2_4 := by
    simp [stallingsWalk, hs_b1, hs_a2, hs_b2]
  have hz2_1 : z2_1 = .p 0 := stallingsWalk_b1ab2_unique h3step
  subst hz2_1
  have hv0_step : stallingsStep .v0 0 true = some (.p 0) := by simp [stallingsStep]
  exact stallingsStep_inj hv0_step hs_a

/-- Conjugate reduction lemma for `L ++ W ++ invRev L ∈ JOAI` when `W ≠ []` is cyclically reduced. -/
private lemma stallingsWalk_conj_reduce :
    ∀ (n : ℕ) (L W : List (Fin 100 × Bool)) (x1 : StallingsV),
      L.length ≤ n → NoCancel L → W ≠ [] → IsCycRed W →
      stallingsWalk x1 W = some x1 →
      FreeGroup.mk (L ++ W ++ FreeGroup.invRev L) ∈ JOAI →
      ∃ (R Wrot : List (Fin 100 × Bool)) (x1' x2 : StallingsV),
        Wrot ≠ [] ∧ IsCycRed Wrot ∧
        stallingsWalk x1' Wrot = some x1' ∧
        stallingsWalk .v0 R = some x2 ∧
        stallingsWalk x2 Wrot = some x2 ∧
        treeWord x1 * (FreeGroup.mk L)⁻¹ * FreeGroup.mk R * (treeWord x1')⁻¹ ∈ JOAI := by
  intro n
  induction n with
  | zero =>
    intro L W x1 hlen _ hWne hW hwalk1 hmem
    have hL : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hL
    have hred : FreeGroup.toWord (FreeGroup.mk W) = W := by
      rw [FreeGroup.toWord_mk, reduce_eq_self_of_noCancel hW.1]
    have hwalk0 : stallingsWalk .v0 W = some .v0 := by
      have hmemW : FreeGroup.mk W ∈ JOAI := by simpa [FreeGroup.invRev] using hmem
      rwa [mem_JOAI_iff_walk_v0, hred] at hmemW
    refine ⟨[], W, x1, .v0, hWne, hW, hwalk1, rfl, hwalk0, ?_⟩
    have : treeWord x1 * (FreeGroup.mk [])⁻¹ * FreeGroup.mk [] * (treeWord x1)⁻¹ = 1 := by
      change treeWord x1 * 1⁻¹ * 1 * (treeWord x1)⁻¹ = 1; group
    rw [this]; exact JOAI.one_mem
  | succ n ih =>
    intro L W x1 hlen hLnc hWne hW hwalk1 hmem
    cases L using List.reverseRecOn with
    | nil => exact ih [] W x1 (Nat.zero_le n) hLnc hWne hW hwalk1 hmem
    | append_singleton L' ℓ =>
      have hL'_len : L'.length ≤ n := by simp at hlen; omega
      have hL'_nc : NoCancel L' := hLnc.prefix (List.prefix_append L' [ℓ])
      by_cases hcL : ℓ.1 = (W.head hWne).1 ∧ ℓ.2 = !(W.head hWne).2
      · cases W with
        | nil => exact (hWne rfl).elim
        | cons a W' =>
          have ha_eq : a = (ℓ.1, !ℓ.2) := by
            rcases ℓ with ⟨g, d⟩; rcases a with ⟨ga, da⟩
            rcases hcL with ⟨h1, h2⟩
            exact Prod.ext h1.symm (by cases d <;> cases da <;> simp_all)
          subst a
          simp only [stallingsWalk, Option.bind_eq_some_iff] at hwalk1
          rcases hwalk1 with ⟨x1_next, hs1, hwalk_rest⟩
          have hwalk_rot : stallingsWalk x1_next (W' ++ [(ℓ.1, !ℓ.2)]) = some x1_next := by
            rw [stallingsWalk_append, hwalk_rest, Option.bind_some]; simp [stallingsWalk, hs1]
          have hmem_rot : FreeGroup.mk (L' ++ (W' ++ [(ℓ.1, !ℓ.2)]) ++ FreeGroup.invRev L') ∈ JOAI := by
            have heq : FreeGroup.mk ((L' ++ [ℓ]) ++ ((ℓ.1, !ℓ.2) :: W') ++ FreeGroup.invRev (L' ++ [ℓ])) =
                FreeGroup.mk (L' ++ (W' ++ [(ℓ.1, !ℓ.2)]) ++ FreeGroup.invRev L') := by
              have hinv_cancel : FreeGroup.mk [ℓ] * FreeGroup.mk [(ℓ.1, !ℓ.2)] = 1 := by
                rcases ℓ with ⟨g, d⟩; cases d
                · exact inv_mul_cancel (FreeGroup.of g)
                · exact mul_inv_cancel (FreeGroup.of g)
              have hcons : FreeGroup.mk ((ℓ.1, !ℓ.2) :: W') = FreeGroup.mk [(ℓ.1, !ℓ.2)] * FreeGroup.mk W' := by
                change FreeGroup.mk ([(ℓ.1, !ℓ.2)] ++ W') = _; rw [← FreeGroup.mul_mk]
              have hinvL : FreeGroup.invRev (L' ++ [ℓ]) = (ℓ.1, !ℓ.2) :: FreeGroup.invRev L' := by
                simp [FreeGroup.invRev]
              have hcons2 : FreeGroup.mk ((ℓ.1, !ℓ.2) :: FreeGroup.invRev L') =
                  FreeGroup.mk [(ℓ.1, !ℓ.2)] * FreeGroup.mk (FreeGroup.invRev L') := by
                change FreeGroup.mk ([(ℓ.1, !ℓ.2)] ++ FreeGroup.invRev L') = _; rw [← FreeGroup.mul_mk]
              rw [hinvL]
              simp only [← FreeGroup.mul_mk, hcons, hcons2]
              calc FreeGroup.mk L' * FreeGroup.mk [ℓ] * (FreeGroup.mk [(ℓ.1, !ℓ.2)] * FreeGroup.mk W') *
                    (FreeGroup.mk [(ℓ.1, !ℓ.2)] * FreeGroup.mk (FreeGroup.invRev L'))
                _ = FreeGroup.mk L' * (FreeGroup.mk [ℓ] * FreeGroup.mk [(ℓ.1, !ℓ.2)]) *
                    FreeGroup.mk W' * FreeGroup.mk [(ℓ.1, !ℓ.2)] * FreeGroup.mk (FreeGroup.invRev L') := by group
                _ = FreeGroup.mk L' * (FreeGroup.mk W' * FreeGroup.mk [(ℓ.1, !ℓ.2)]) *
                    FreeGroup.mk (FreeGroup.invRev L') := by rw [hinv_cancel]; group
            rwa [← heq]
          rcases ih L' (W' ++ [(ℓ.1, !ℓ.2)]) x1_next hL'_len hL'_nc (by simp)
              (isCycRed_rotate_left hW) hwalk_rot hmem_rot with
            ⟨R, Wrot, x1', x2, hne', hW', hw1', hwR, hw2, htree⟩
          refine ⟨R, Wrot, x1', x2, hne', hW', hw1', hwR, hw2, ?_⟩
          have hstepJ := stallingsStep_mem_JOAI hs1
          have hmul := JOAI.mul_mem hstepJ htree
          have hmk_inv : (FreeGroup.mk (L' ++ [ℓ]))⁻¹ =
              (if !ℓ.2 then FreeGroup.of ℓ.1 else (FreeGroup.of ℓ.1)⁻¹) * (FreeGroup.mk L')⁻¹ := by
            rw [← FreeGroup.mul_mk, mul_inv_rev]
            congr 1; rcases ℓ with ⟨g, d⟩; cases d
            · exact inv_inv (FreeGroup.of g)
            · rfl
          have heq : (treeWord x1 * (if !ℓ.2 then FreeGroup.of ℓ.1 else (FreeGroup.of ℓ.1)⁻¹) * (treeWord x1_next)⁻¹) *
              (treeWord x1_next * (FreeGroup.mk L')⁻¹ * FreeGroup.mk R * (treeWord x1')⁻¹) =
              treeWord x1 * (FreeGroup.mk (L' ++ [ℓ]))⁻¹ * FreeGroup.mk R * (treeWord x1')⁻¹ := by
            rw [hmk_inv]; group
          rwa [heq] at hmul
      · by_cases hcR : (W.getLast hWne).1 = ℓ.1 ∧ (W.getLast hWne).2 = ℓ.2
        · cases W using List.reverseRecOn with
          | nil => exact (hWne rfl).elim
          | append_singleton W' b =>
            have hb_eq : b = ℓ := by
              rcases ℓ with ⟨g, d⟩; rcases b with ⟨gb, db⟩
              simp only [List.getLast_append_singleton] at hcR
              rcases hcR with ⟨rfl, rfl⟩; rfl
            subst b
            rw [stallingsWalk_append, Option.bind_eq_some_iff] at hwalk1
            rcases hwalk1 with ⟨x1_prev, hwalk_pre, hs1⟩
            simp only [stallingsWalk, Option.bind_eq_some_iff, Option.some.injEq] at hs1
            rcases hs1 with ⟨v, hstep_ℓ, rfl⟩
            have hwalk_rot : stallingsWalk x1_prev (ℓ :: W') = some x1_prev := by
              simp [stallingsWalk, hstep_ℓ, hwalk_pre]
            have hmem_rot : FreeGroup.mk (L' ++ (ℓ :: W') ++ FreeGroup.invRev L') ∈ JOAI := by
              have heq : FreeGroup.mk ((L' ++ [ℓ]) ++ (W' ++ [ℓ]) ++ FreeGroup.invRev (L' ++ [ℓ])) =
                  FreeGroup.mk (L' ++ (ℓ :: W') ++ FreeGroup.invRev L') := by
                have hinv_cancel : FreeGroup.mk [ℓ] * FreeGroup.mk [(ℓ.1, !ℓ.2)] = 1 := by
                  rcases ℓ with ⟨g, d⟩; cases d
                  · exact inv_mul_cancel (FreeGroup.of g)
                  · exact mul_inv_cancel (FreeGroup.of g)
                have hcons : FreeGroup.mk (ℓ :: W') = FreeGroup.mk [ℓ] * FreeGroup.mk W' := by
                  change FreeGroup.mk ([ℓ] ++ W') = _; rw [← FreeGroup.mul_mk]
                have hinvL : FreeGroup.invRev (L' ++ [ℓ]) = (ℓ.1, !ℓ.2) :: FreeGroup.invRev L' := by
                  simp [FreeGroup.invRev]
                have hcons2 : FreeGroup.mk ((ℓ.1, !ℓ.2) :: FreeGroup.invRev L') =
                    FreeGroup.mk [(ℓ.1, !ℓ.2)] * FreeGroup.mk (FreeGroup.invRev L') := by
                  change FreeGroup.mk ([(ℓ.1, !ℓ.2)] ++ FreeGroup.invRev L') = _; rw [← FreeGroup.mul_mk]
                rw [hinvL]
                simp only [← FreeGroup.mul_mk, hcons, hcons2]
                calc FreeGroup.mk L' * FreeGroup.mk [ℓ] * (FreeGroup.mk W' * FreeGroup.mk [ℓ]) *
                      (FreeGroup.mk [(ℓ.1, !ℓ.2)] * FreeGroup.mk (FreeGroup.invRev L'))
                  _ = FreeGroup.mk L' * FreeGroup.mk [ℓ] * FreeGroup.mk W' *
                      (FreeGroup.mk [ℓ] * FreeGroup.mk [(ℓ.1, !ℓ.2)]) * FreeGroup.mk (FreeGroup.invRev L') := by group
                  _ = FreeGroup.mk L' * (FreeGroup.mk [ℓ] * FreeGroup.mk W') *
                      FreeGroup.mk (FreeGroup.invRev L') := by rw [hinv_cancel]; group
              rwa [← heq]
            rcases ih L' (ℓ :: W') x1_prev hL'_len hL'_nc (by simp)
                (isCycRed_rotate_right hW) hwalk_rot hmem_rot with
              ⟨R, Wrot, x1', x2, hne', hW', hw1', hwR, hw2, htree⟩
            refine ⟨R, Wrot, x1', x2, hne', hW', hw1', hwR, hw2, ?_⟩
            have hstep_back := (stallingsStep_symm x1_prev v ℓ.1 ℓ.2).mp hstep_ℓ
            have hstepJ := stallingsStep_mem_JOAI hstep_back
            have hmul := JOAI.mul_mem hstepJ htree
            have hmk_inv : (FreeGroup.mk (L' ++ [ℓ]))⁻¹ =
                (if !ℓ.2 then FreeGroup.of ℓ.1 else (FreeGroup.of ℓ.1)⁻¹) * (FreeGroup.mk L')⁻¹ := by
              rw [← FreeGroup.mul_mk, mul_inv_rev]
              congr 1; rcases ℓ with ⟨g, d⟩; cases d
              · exact inv_inv (FreeGroup.of g)
              · rfl
            have heq : (treeWord v * (if !ℓ.2 then FreeGroup.of ℓ.1 else (FreeGroup.of ℓ.1)⁻¹) * (treeWord x1_prev)⁻¹) *
                (treeWord x1_prev * (FreeGroup.mk L')⁻¹ * FreeGroup.mk R * (treeWord x1')⁻¹) =
                treeWord v * (FreeGroup.mk (L' ++ [ℓ]))⁻¹ * FreeGroup.mk R * (treeWord x1')⁻¹ := by
              rw [hmk_inv]; group
            rwa [heq] at hmul
        · -- Neither boundary cancels: `(L' ++ [ℓ]) ++ W ++ invRev (L' ++ [ℓ])` is ALREADY reduced!
          have hnc_LW : NoCancel ((L' ++ [ℓ]) ++ W) :=
            List.IsChain.append hLnc hW.1 fun x hx y hy => by
              rw [List.getLast?_eq_some_getLast (by simp), List.getLast_append_singleton] at hx
              cases Option.some.inj hx
              rw [List.head?_eq_some_head hWne] at hy
              cases Option.some.inj hy
              exact (not_invPair_iff _ _).mpr hcL
          have hne_inv : FreeGroup.invRev (L' ++ [ℓ]) ≠ [] := by simp [FreeGroup.invRev]
          have hnc_all : NoCancel (((L' ++ [ℓ]) ++ W) ++ FreeGroup.invRev (L' ++ [ℓ])) :=
            List.IsChain.append hnc_LW (noCancel_invRev hLnc) fun x hx y hy => by
              have hne_LW : (L' ++ [ℓ]) ++ W ≠ [] := List.append_ne_nil_of_right_ne_nil _ hWne
              rw [List.getLast?_eq_some_getLast hne_LW, List.getLast_append_of_ne_nil _ hWne] at hx
              cases Option.some.inj hx
              rw [List.head?_eq_some_head hne_inv] at hy
              cases Option.some.inj hy
              have hhd : (FreeGroup.invRev (L' ++ [ℓ])).head hne_inv = (ℓ.1, !ℓ.2) := by
                simp [FreeGroup.invRev]
              rw [hhd, not_invPair_iff]
              intro ⟨h1, h2⟩
              exact hcR ⟨h1, by cases (W.getLast hWne).2 <;> cases ℓ.2 <;> simp_all⟩
          have hred : FreeGroup.toWord (FreeGroup.mk ((L' ++ [ℓ]) ++ W ++ FreeGroup.invRev (L' ++ [ℓ]))) =
              (L' ++ [ℓ]) ++ W ++ FreeGroup.invRev (L' ++ [ℓ]) := by
            rw [FreeGroup.toWord_mk, reduce_eq_self_of_noCancel hnc_all]
          have hwalk_all : stallingsWalk .v0 ((L' ++ [ℓ]) ++ W ++ FreeGroup.invRev (L' ++ [ℓ])) = some .v0 := by
            rwa [mem_JOAI_iff_walk_v0, hred] at hmem
          rw [stallingsWalk_append, Option.bind_eq_some_iff] at hwalk_all
          rcases hwalk_all with ⟨w_end, hwalk_LW, hwalk_inv⟩
          rw [stallingsWalk_append, Option.bind_eq_some_iff] at hwalk_LW
          rcases hwalk_LW with ⟨x2, hwalk_L, hwalk_W⟩
          have hwalk_L_back : stallingsWalk .v0 (L' ++ [ℓ]) = some w_end := by
            have := stallingsWalk_invRev hwalk_inv
            simpa [FreeGroup.invRev_invRev] using this
          have hwend : w_end = x2 := by
            rw [hwalk_L] at hwalk_L_back; exact (Option.some.inj hwalk_L_back).symm
          subst w_end
          refine ⟨L' ++ [ℓ], W, x1, x2, hWne, hW, hwalk1, hwalk_L, hwalk_W, ?_⟩
          have : treeWord x1 * (FreeGroup.mk (L' ++ [ℓ]))⁻¹ * FreeGroup.mk (L' ++ [ℓ]) * (treeWord x1)⁻¹ = 1 := by group
          rw [this]; exact JOAI.one_mem

/-- Section 2.2, Lemma 2.2 (Free Basis and Malnormality of `J` in `A = F(a, b_1, ..., b_99)`):
(1) `{b_1, ..., b_99, w}` freely generates `J` (i.e. `jOAIHom : F_100 →* A` is injective);
(2) `J` is malnormal in `A`: for every `g ∉ J` and `x ∈ J`, `g * x * g⁻¹ ∈ J → x = 1`. -/
theorem malnormality_and_free_basis_of_J_OAI :
    Function.Injective jOAIHom ∧
    (∀ g : FreeGroup (Fin 100), g ∉ JOAI →
      ∀ x ∈ JOAI, g * x * g⁻¹ ∈ JOAI → x = 1) := by
  refine ⟨jOAIHom_injective, ?_⟩
  intro g hgnot x hxJ hgxJ
  by_contra hxne
  rcases exists_cycRed_decomp (FreeGroup.toWord x) (noCancel_toWord x) with ⟨P, W, hdecomp, hW⟩
  have hWne : W ≠ [] := by
    intro hWnil; subst hWnil
    apply hxne
    rw [← FreeGroup.mk_toWord (x := x), hdecomp, List.append_nil, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    exact mul_inv_cancel _
  have hwalk_x : stallingsWalk .v0 (P ++ W ++ FreeGroup.invRev P) = some .v0 := by
    rw [← hdecomp]; exact (mem_JOAI_iff_walk_v0 x).mp hxJ
  rw [stallingsWalk_append, Option.bind_eq_some_iff] at hwalk_x
  rcases hwalk_x with ⟨x1_end, hwalk_PW, hwalk_Pinv⟩
  rw [stallingsWalk_append, Option.bind_eq_some_iff] at hwalk_PW
  rcases hwalk_PW with ⟨x1, hwalk_P, hwalk_W⟩
  have hwalk_P2 : stallingsWalk .v0 P = some x1_end := by
    simpa [FreeGroup.invRev_invRev] using stallingsWalk_invRev hwalk_Pinv
  have hx1eq : x1_end = x1 := by rw [hwalk_P] at hwalk_P2; exact (Option.some.inj hwalk_P2).symm
  subst x1_end
  let L := FreeGroup.toWord (g * FreeGroup.mk P)
  have hgx_eq : FreeGroup.mk (L ++ W ++ FreeGroup.invRev L) = g * x * g⁻¹ := by
    have hx_eq : x = FreeGroup.mk P * FreeGroup.mk W * (FreeGroup.mk P)⁻¹ := by
      rw [← FreeGroup.mk_toWord (x := x), hdecomp, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
        ← FreeGroup.inv_mk]
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, FreeGroup.mk_toWord, hx_eq]
    group
  have hmemL : FreeGroup.mk (L ++ W ++ FreeGroup.invRev L) ∈ JOAI := by rwa [hgx_eq]
  rcases stallingsWalk_conj_reduce L.length L W x1 le_rfl (noCancel_toWord _) hWne hW hwalk_W hmemL with
    ⟨R, Wrot, x1', x2, hWrot_ne, hWrot, hw1', hwR, hw2, htree⟩
  have hx12 : x1' = x2 := stallingsWalk_cycRed_unique hWrot_ne hWrot hw1' hw2
  subst hx12
  have hP_J : FreeGroup.mk P * (treeWord x1)⁻¹ ∈ JOAI := by
    simpa [treeWord] using stallingsWalk_mem_JOAI hwalk_P
  have hR_J : FreeGroup.mk R * (treeWord x1')⁻¹ ∈ JOAI := by
    simpa [treeWord] using stallingsWalk_mem_JOAI hwR
  have hstep1 : treeWord x1 * (g * FreeGroup.mk P)⁻¹ * FreeGroup.mk R * (treeWord x1')⁻¹ ∈ JOAI := by
    simpa [L, FreeGroup.mk_toWord] using htree
  have hstep2 := JOAI.mul_mem hstep1 (JOAI.inv_mem hR_J)
  have hstep3 := JOAI.mul_mem hP_J hstep2
  have hginv : g⁻¹ ∈ JOAI := by
    have heq : FreeGroup.mk P * (treeWord x1)⁻¹ *
        (treeWord x1 * (g * FreeGroup.mk P)⁻¹ * FreeGroup.mk R * (treeWord x1')⁻¹ *
          (FreeGroup.mk R * (treeWord x1')⁻¹)⁻¹) = g⁻¹ := by group
    rwa [heq] at hstep3
  exact hgnot (by simpa using JOAI.inv_mem hginv)

/-! ### Part 2: Schreier Basis, Bidirectional Sweep, Height-1 Rigidity & `SL` Embedding (`§2.1--§2.3`) -/

/-- Semidirect product `FreeGroup ℤ ⋊ ℤ` where `n : ℤ` shifts `FreeGroup ℤ` indices by `+n`. -/
private structure ShiftFree : Type where
  word : FreeGroup ℤ
  shift : ℤ

private def shiftAut (n : ℤ) : FreeGroup ℤ →* FreeGroup ℤ :=
  FreeGroup.lift fun k => FreeGroup.of (k + n)

private lemma shiftAut_zero : shiftAut 0 = MonoidHom.id (FreeGroup ℤ) := by
  ext k; simp [shiftAut]

private lemma shiftAut_add (m n : ℤ) (x : FreeGroup ℤ) :
    shiftAut (m + n) x = shiftAut m (shiftAut n x) := by
  induction x using FreeGroup.induction_on with
  | one => simp
  | of k => simp only [shiftAut, FreeGroup.lift_apply_of]; congr 1; ring
  | inv_of k => simp only [map_inv, shiftAut, FreeGroup.lift_apply_of]; congr 2; ring
  | mul a b ha hb => simp only [map_mul, ha, hb]

private instance instGroupShiftFree : Group ShiftFree where
  mul a b := ⟨a.word * shiftAut a.shift b.word, a.shift + b.shift⟩
  one := ⟨1, 0⟩
  inv a := ⟨shiftAut (-a.shift) a.word⁻¹, -a.shift⟩
  mul_assoc := fun ⟨w1, s1⟩ ⟨w2, s2⟩ ⟨w3, s3⟩ => by
    change ShiftFree.mk ((w1 * shiftAut s1 w2) * shiftAut (s1 + s2) w3) ((s1 + s2) + s3) =
      ShiftFree.mk (w1 * shiftAut s1 (w2 * shiftAut s2 w3)) (s1 + (s2 + s3))
    rw [map_mul, ← shiftAut_add, mul_assoc, add_assoc]
  one_mul := fun ⟨w, s⟩ => by
    change ShiftFree.mk (1 * shiftAut 0 w) (0 + s) = ⟨w, s⟩
    rw [shiftAut_zero, MonoidHom.id_apply, one_mul, zero_add]
  mul_one := fun ⟨w, s⟩ => by
    change ShiftFree.mk (w * shiftAut s 1) (s + 0) = ⟨w, s⟩
    rw [map_one, mul_one, add_zero]
  inv_mul_cancel := fun ⟨w, s⟩ => by
    change ShiftFree.mk (shiftAut (-s) w⁻¹ * shiftAut (-s) w) (-s + s) = ⟨1, 0⟩
    rw [← map_mul, inv_mul_cancel, map_one, neg_add_cancel]

private def f2ToShift : FreeGroup (Fin 2) →* ShiftFree :=
  FreeGroup.lift (Fin.cases ⟨1, 1⟩ (fun _ : Fin 1 => ⟨FreeGroup.of 0, 0⟩))

private lemma f2ToShift_u_pow (n : ℕ) : f2ToShift (f2U ^ n) = ⟨1, (n : ℤ)⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, map_mul, ih]
    change ShiftFree.mk (1 * shiftAut (n : ℤ) 1) ((n : ℤ) + 1) = ⟨1, ((n + 1 : ℕ) : ℤ)⟩
    simp [Nat.cast_add]

private lemma f2ToShift_schreierGen_zero : f2ToShift (schreierGen 0) = ⟨1, 100⟩ := by
  simpa [schreierGen] using f2ToShift_u_pow 100

private lemma f2ToShift_schreierGen_succ (i : Fin 99) :
    f2ToShift (schreierGen i.succ) = ⟨FreeGroup.of (i : ℤ), 0⟩ := by
  simp only [schreierGen, Fin.cases_succ, map_mul, map_inv, f2ToShift_u_pow]
  have hv : f2ToShift f2V = ⟨FreeGroup.of 0, 0⟩ := rfl
  rw [hv]
  change ShiftFree.mk ((1 * shiftAut (i : ℤ) (FreeGroup.of 0)) *
    shiftAut ((i : ℤ) + 0) (shiftAut (-(i : ℤ)) (1⁻¹))) (((i : ℤ) + 0) + -(i : ℤ)) = _
  simp [shiftAut]

/-- Expand a word `W` in `Fin 100 × Bool` into the shifted `FreeGroup ℤ` word list at initial
`u`-shift `100 * m`, returning `(list in ℤ × Bool, final shift m')`. -/
private def schreierExpand : ℤ → List (Fin 100 × Bool) → List (ℤ × Bool) × ℤ
  | m, [] => ([], m)
  | m, (g, d) :: tl =>
    if _hg : g.1 = 0 then
      schreierExpand (if d then m + 1 else m - 1) tl
    else
      let res := schreierExpand m tl
      ((100 * m + ((g.1 - 1 : ℕ) : ℤ), d) :: res.1, res.2)

private lemma f2ToShift_schreierHom_mk (m : ℤ) (W : List (Fin 100 × Bool)) :
    (⟨1, 100 * m⟩ : ShiftFree) * f2ToShift (schreierHom (FreeGroup.mk W)) =
      ⟨FreeGroup.mk (schreierExpand m W).1, 100 * (schreierExpand m W).2⟩ := by
  induction W generalizing m with
  | nil =>
    change (⟨1, 100 * m⟩ : ShiftFree) * 1 = ⟨1, 100 * m⟩
    exact mul_one _
  | cons hd tl ih =>
    rcases hd with ⟨g, d⟩
    have hmk : FreeGroup.mk ((g, d) :: tl) =
        (if d then FreeGroup.of g else (FreeGroup.of g)⁻¹) * FreeGroup.mk tl := by
      cases d <;> rfl
    rw [hmk, map_mul, map_mul, ← mul_assoc]
    by_cases hg : g.1 = 0
    · have hg0 : g = 0 := Fin.ext hg; subst hg0; clear hg
      simp only [schreierExpand, Fin.val_zero, ↓reduceDIte]
      cases d
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 : (⟨1, 100 * m⟩ : ShiftFree) * f2ToShift (schreierHom (FreeGroup.of 0)⁻¹) =
            ⟨1, 100 * (m - 1)⟩ := by
          rw [map_inv, map_inv]
          have h0 : schreierHom (FreeGroup.of 0) = schreierGen 0 := FreeGroup.lift_apply_of
          rw [h0, f2ToShift_schreierGen_zero]
          change ShiftFree.mk (1 * shiftAut (100 * m) (shiftAut (-100) 1⁻¹)) (100 * m + -100) = _
          simp only [inv_one, map_one, mul_one, ShiftFree.mk.injEq]
          exact ⟨trivial, by ring⟩
        rw [h1]; exact ih (m - 1)
      · simp only [↓reduceIte]
        have h1 : (⟨1, 100 * m⟩ : ShiftFree) * f2ToShift (schreierHom (FreeGroup.of 0)) =
            ⟨1, 100 * (m + 1)⟩ := by
          have h0 : schreierHom (FreeGroup.of 0) = schreierGen 0 := FreeGroup.lift_apply_of
          rw [h0, f2ToShift_schreierGen_zero]
          change ShiftFree.mk (1 * shiftAut (100 * m) 1) (100 * m + 100) = _
          simp only [map_one, mul_one, ShiftFree.mk.injEq]
          exact ⟨trivial, by ring⟩
        rw [h1]; exact ih (m + 1)
    · let idx : Fin 99 := ⟨g.1 - 1, by omega⟩
      have hg_eq : g = idx.succ := by ext; simp [idx]; omega
      simp only [schreierExpand, hg, ↓reduceDIte]
      have h1 : (⟨1, 100 * m⟩ : ShiftFree) *
          f2ToShift (schreierHom (if d then FreeGroup.of g else (FreeGroup.of g)⁻¹)) =
          ⟨FreeGroup.mk [(100 * m + (idx.1 : ℤ), d)], 0⟩ * ⟨1, 100 * m⟩ := by
        rw [hg_eq]
        have hs : schreierHom (FreeGroup.of idx.succ) = schreierGen idx.succ := FreeGroup.lift_apply_of
        cases d
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [map_inv, map_inv, hs, f2ToShift_schreierGen_succ]
          change ShiftFree.mk (1 * shiftAut (100 * m) (shiftAut (-0) (FreeGroup.of (idx.1 : ℤ))⁻¹))
            (100 * m + -0) =
            ShiftFree.mk ((FreeGroup.of (100 * m + (idx.1 : ℤ)))⁻¹ * shiftAut 0 1) (0 + 100 * m)
          simp only [neg_zero, map_inv, shiftAut,
            FreeGroup.lift_apply_of, one_mul, map_one, mul_one, add_zero, zero_add, add_comm]
        · simp only [↓reduceIte]
          rw [hs, f2ToShift_schreierGen_succ]
          change ShiftFree.mk (1 * shiftAut (100 * m) (FreeGroup.of (idx.1 : ℤ))) (100 * m + 0) =
            ShiftFree.mk (FreeGroup.of (100 * m + (idx.1 : ℤ)) * shiftAut 0 1) (0 + 100 * m)
          simp only [shiftAut, FreeGroup.lift_apply_of, one_mul, map_one, mul_one, add_zero,
            zero_add, add_comm]
      rw [h1, mul_assoc, ih m]
      change ShiftFree.mk (FreeGroup.mk [(100 * m + (idx.1 : ℤ), d)] *
        shiftAut 0 (FreeGroup.mk (schreierExpand m tl).1)) (0 + 100 * (schreierExpand m tl).2) = _
      simp only [shiftAut_zero, MonoidHom.id_apply, zero_add, FreeGroup.mul_mk, List.singleton_append]
      rfl

private lemma schreierExpand_head_shift {m : ℤ} {W : List (Fin 100 × Bool)}
    (hnc : NoCancel W) :
    (∀ d0 : Bool, (∀ t, W.head? = some t → !(0 == t.1 && d0 != t.2)) →
      ∀ hd tl', (schreierExpand m W).1 = hd :: tl' →
        (if d0 then m ≤ (hd.1 / 100) else (hd.1 / 100) ≤ m) ∧
        (W.head? = some (0, d0) → (if d0 then m < (hd.1 / 100) else (hd.1 / 100) < m))) ∧
    NoCancel (schreierExpand m W).1 := by
  induction W generalizing m with
  | nil =>
    refine ⟨fun _ _ _ _ h => by simp [schreierExpand] at h, by simp [schreierExpand, NoCancel]⟩
  | cons a tl ih =>
    rcases a with ⟨g, d⟩
    have htl_nc : NoCancel tl := by
      cases tl with
      | nil => simp [NoCancel]
      | cons b rest => exact (List.isChain_cons_cons.mp hnc).2
    by_cases hg : g.1 = 0
    · have hg0 : g = 0 := Fin.ext hg; subst hg0; clear hg
      have hih := ih (m := if d then m + 1 else m - 1) htl_nc
      have hcompat : ∀ t, tl.head? = some t → !((0 : Fin 100) == t.1 && d != t.2) := by
        intro t ht
        cases tl with
        | nil => simp at ht
        | cons b rest =>
          simp at ht; subst ht
          exact (List.isChain_cons_cons.mp hnc).1
      refine ⟨?_, ?_⟩
      · intro d0 hd0 hd tl' hexp
        simp only [schreierExpand, Fin.val_zero, ↓reduceDIte] at hexp
        have hd_eq : d0 = d := by
          have h := (not_invPair_iff (0, d0) (0, d)).mp (hd0 (0, d) rfl)
          cases d0 <;> cases d <;> simp_all
        subst hd_eq
        have hstep := hih.1 d0 hcompat hd tl' hexp
        cases d0 with
        | true =>
          simp only [↓reduceIte] at hstep ⊢
          exact ⟨by omega, fun _ => by omega⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hstep ⊢
          exact ⟨by omega, fun _ => by omega⟩
      · simpa [schreierExpand] using hih.2
    · have hih := ih (m := m) htl_nc
      have hdiv : (100 * m + ((g.1 - 1 : ℕ) : ℤ)) / 100 = m := by omega
      refine ⟨?_, ?_⟩
      · intro d0 _ hd tl' hexp
        simp only [schreierExpand, hg, ↓reduceDIte, List.cons.injEq] at hexp
        rcases hexp with ⟨rfl, _⟩
        rw [hdiv]
        refine ⟨by cases d0 <;> simp, fun hhead => ?_⟩
        simp at hhead; exfalso; exact hg (congrArg Fin.val hhead.1)
      · simp only [schreierExpand, hg, ↓reduceDIte]
        cases hexp : (schreierExpand m tl).1 with
        | nil => simp [NoCancel]
        | cons hd tl' =>
          have hnc_tl : NoCancel (hd :: tl') := by rw [← hexp]; exact hih.2
          refine List.isChain_cons_cons.mpr ⟨?_, hnc_tl⟩
          rw [not_invPair_iff]
          intro ⟨heq_idx, heq_d⟩
          cases tl with
          | nil => simp [schreierExpand] at hexp
          | cons b rest =>
            rcases b with ⟨gb, db⟩
            by_cases hgb : gb.1 = 0
            · have hgb0 : gb = 0 := Fin.ext hgb; subst hgb0
              have hcompat : ∀ t, ((0, db) :: rest).head? = some t →
                  !((0 : Fin 100) == t.1 && db != t.2) := by
                intro t ht; simp at ht; subst ht; cases db <;> simp
              have hstrict := (hih.1 db hcompat hd tl' hexp).2 rfl
              rw [← heq_idx, hdiv] at hstrict
              cases db <;> simp at hstrict
            · simp only [schreierExpand, hgb, ↓reduceDIte, List.cons.injEq] at hexp
              rcases hexp with ⟨rfl, _⟩
              have hgg : g = gb := by ext; omega
              have hnc_pair := (not_invPair_iff (g, d) (gb, db)).mp (List.isChain_cons_cons.mp hnc).1
              exact hnc_pair ⟨hgg, heq_d⟩

private lemma schreierHom_injective : Function.Injective schreierHom := by
  rw [injective_iff_map_eq_one]
  intro y hy
  have hW_nc := noCancel_toWord y
  have hshift := f2ToShift_schreierHom_mk 0 (FreeGroup.toWord y)
  rw [FreeGroup.mk_toWord, hy, map_one, mul_one] at hshift
  simp only [mul_zero, ShiftFree.mk.injEq] at hshift
  rcases hshift with ⟨hword1, hshift0⟩
  have hnc_exp : NoCancel (schreierExpand 0 (FreeGroup.toWord y)).1 :=
    (schreierExpand_head_shift hW_nc).2
  have hexp_nil : (schreierExpand 0 (FreeGroup.toWord y)).1 = [] := by
    have hred := congrArg FreeGroup.toWord hword1.symm
    rw [FreeGroup.toWord_mk, reduce_eq_self_of_noCancel hnc_exp] at hred
    simpa using hred
  -- If `schreierExpand 0 W = ([], 0)` and `NoCancel W`, then `W = []`!
  suffices hnil : ∀ (m : ℤ) (W : List (Fin 100 × Bool)), NoCancel W →
      (schreierExpand m W).1 = [] → (schreierExpand m W).2 = m → W = [] by
    have htw := hnil 0 (FreeGroup.toWord y) hW_nc hexp_nil (by omega)
    rw [← FreeGroup.mk_toWord (x := y), htw]; rfl
  intro m W hnc h1 h2
  -- Every letter in `W` must have `g = 0`; since `NoCancel W`, all directions must agree,
  -- so final shift `= m ± W.length`, forcing `W.length = 0`!
  have hall0 : ∀ (m0 : ℤ) (L : List (Fin 100 × Bool)), (schreierExpand m0 L).1 = [] → ∀ t ∈ L, t.1.1 = 0 := by
    intro m0 L
    induction L generalizing m0 with
    | nil => intro _ _ ht; cases ht
    | cons a tl ih =>
      intro h1L t ht
      rcases a with ⟨ga, da⟩
      by_cases hga : ga.1 = 0
      · simp only [schreierExpand, hga, ↓reduceDIte] at h1L
        rcases List.mem_cons.mp ht with rfl | htl
        · exact hga
        · exact ih (if da then m0 + 1 else m0 - 1) h1L t htl
      · simp [schreierExpand, hga] at h1L
  cases W with
  | nil => rfl
  | cons a tl =>
    rcases a with ⟨ga, da⟩
    have hga : ga = 0 := Fin.ext (hall0 m ((ga, da) :: tl) h1 (ga, da) (by simp))
    subst hga
    have hsame : ∀ t ∈ tl, t = (0, da) := by
      suffices hs : ∀ (L : List (Fin 100 × Bool)) (d0 : Bool),
          NoCancel ((0, d0) :: L) → (∀ t ∈ L, t.1.1 = 0) → ∀ t ∈ L, t = (0, d0) by
        exact hs tl da hnc (fun t ht => hall0 m ((0, da) :: tl) h1 t (List.mem_cons_of_mem _ ht))
      intro L
      induction L with
      | nil => intro _ _ _ _ ht; cases ht
      | cons b rest ih =>
        intro d0 hncL hallL t ht
        have hb0 : b.1 = 0 := Fin.ext (hallL b (by simp))
        have hbd : b.2 = d0 := by
          have hc := (not_invPair_iff (0, d0) b).mp (List.isChain_cons_cons.mp hncL).1
          rw [hb0] at hc
          cases d0 <;> cases h : b.2
          · rfl
          · exfalso; exact hc ⟨rfl, by simp [h]⟩
          · exfalso; exact hc ⟨rfl, by simp [h]⟩
          · rfl
        have hbeq : b = (0, d0) := Prod.ext hb0 hbd
        rcases List.mem_cons.mp ht with rfl | hrest
        · exact hbeq
        · rw [hbeq] at hncL
          exact ih d0 (List.isChain_cons_cons.mp hncL).2
            (fun u hu => hallL u (List.mem_cons_of_mem _ hu)) t hrest
    have hshift_eq : ∀ (L : List (Fin 100 × Bool)) (m0 : ℤ),
        (∀ t ∈ L, t = (0, da)) →
        (schreierExpand m0 L).2 = if da then m0 + L.length else m0 - L.length := by
      intro L
      induction L with
      | nil => intro m0 _; cases da <;> simp [schreierExpand]
      | cons b rest ih =>
        intro m0 hb
        have hbeq := hb b (by simp)
        subst hbeq
        have hstep : (schreierExpand m0 ((0, da) :: rest)).2 =
            (schreierExpand (if da then m0 + 1 else m0 - 1) rest).2 := rfl
        rw [hstep, ih _ (fun u hu => hb u (List.mem_cons_of_mem _ hu))]
        cases da <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons, Nat.cast_add,
          Nat.cast_one] <;> ring
    have hval := hshift_eq ((0, da) :: tl) m (fun t ht => by
      rcases List.mem_cons.mp ht with rfl | htl
      · rfl
      · exact hsame t htl)
    rw [h2] at hval
    cases da <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons, Nat.cast_add,
      Nat.cast_one] at hval <;> omega

/-! #### Bidirectional Elimination Sweep (Proposition 2.3) & `SL` Embedding (Proposition 2.4) -/

private def sweepPrefix {K : Type*} [Group K] (M : ℕ) (β : ℤ → Fin 99 → K)
    (a : ℤ → K) (n : ℤ) : K :=
  ((List.finRange 99).take 98).foldl
    (fun acc j => acc * β n j * a (n + (((j : ℕ) + 1) * M : ℕ))) (a n) * β n (Fin.last 98)

private def sweepSuffix {K : Type*} [Group K] (M : ℕ) (β : ℤ → Fin 99 → K)
    (a : ℤ → K) (n : ℤ) : K :=
  (List.finRange 99).foldl
    (fun acc j => acc * β n j * a (n + (((j : ℕ) + 1) * M : ℕ))) 1

private lemma sweepWord_eq_prefix_mul {K : Type*} [Group K] (M : ℕ) (β : ℤ → Fin 99 → K)
    (a : ℤ → K) (n : ℤ) :
    sweepWord M β a n = sweepPrefix M β a n * a (n + (99 * M : ℕ)) := by
  have hrange : List.finRange 99 = (List.finRange 99).take 98 ++ [Fin.last 98] := by
    have h := List.take_succ_eq_append_getElem (l := List.finRange 99) (i := 98) (by simp)
    rw [List.take_of_length_le (by simp)] at h
    simpa [Fin.last] using h
  unfold sweepWord sweepPrefix
  rw [hrange, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

private lemma sweepWord_eq_mul_suffix {K : Type*} [Group K] (M : ℕ) (β : ℤ → Fin 99 → K)
    (a : ℤ → K) (n : ℤ) :
    sweepWord M β a n = a n * sweepSuffix M β a n := by
  suffices h : ∀ (l : List (Fin 99)) (x y : K),
      l.foldl (fun acc j => acc * β n j * a (n + (((j : ℕ) + 1) * M : ℕ))) (x * y) =
      x * l.foldl (fun acc j => acc * β n j * a (n + (((j : ℕ) + 1) * M : ℕ))) y by
    unfold sweepWord sweepSuffix
    generalize List.finRange 99 = fr
    have h0 := h fr (a n) 1
    rwa [mul_one] at h0
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons j tl ih =>
    intro x y
    simp only [List.foldl_cons]
    have hmul : x * y * β n j * a (n + (((j : ℕ) + 1) * M : ℕ)) =
        x * (y * β n j * a (n + (((j : ℕ) + 1) * M : ℕ))) := by group
    rw [hmul]
    exact ih x (y * β n j * a (n + (((j : ℕ) + 1) * M : ℕ)))

private lemma sweepPrefix_congr {K : Type*} [Group K] {M : ℕ} (hM : 1 ≤ M)
    (β : ℤ → Fin 99 → K) {a a' : ℤ → K} {n : ℤ}
    (ha : ∀ k : ℤ, n ≤ k → k < n + (99 * M : ℕ) → a k = a' k) :
    sweepPrefix M β a n = sweepPrefix M β a' n := by
  have hfold : ∀ (l : List (Fin 99)) (acc : K),
      (∀ j ∈ l, j.1 < 98) →
      l.foldl (fun acc j => acc * β n j * a (n + (((j : ℕ) + 1) * M : ℕ))) acc =
      l.foldl (fun acc j => acc * β n j * a' (n + (((j : ℕ) + 1) * M : ℕ))) acc := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons j tl ih =>
      intro acc hlt
      simp only [List.foldl_cons]
      have hj : j.1 < 98 := hlt j (by simp)
      have hmul_lt : ((j : ℕ) + 1) * M < 99 * M :=
        Nat.mul_lt_mul_of_pos_right (by omega) hM
      rw [ha (n + (((j : ℕ) + 1) * M : ℕ)) (by omega) (by omega)]
      exact ih _ fun u hu => hlt u (List.mem_cons_of_mem _ hu)
  have htake : ∀ j ∈ (List.finRange 99).take 98, j.1 < 98 := by
    intro j hj
    rw [List.mem_iff_getElem] at hj
    rcases hj with ⟨idx, hidx, rfl⟩
    simp at hidx ⊢; omega
  have h0 : a n = a' n := ha n le_rfl (by have hpos : 0 < 99 * M := by omega
                                          omega)
  unfold sweepPrefix
  exact congrArg (· * β n (Fin.last 98)) (by rw [h0]; exact hfold _ _ htake)

private lemma sweepSuffix_congr {K : Type*} [Group K] {M : ℕ} (hM : 1 ≤ M)
    (β : ℤ → Fin 99 → K) {a a' : ℤ → K} {n : ℤ}
    (ha : ∀ k : ℤ, n < k → k ≤ n + (99 * M : ℕ) → a k = a' k) :
    sweepSuffix M β a n = sweepSuffix M β a' n := by
  unfold sweepSuffix
  suffices hfold : ∀ (l : List (Fin 99)) (acc : K),
      l.foldl (fun acc j => acc * β n j * a (n + (((j : ℕ) + 1) * M : ℕ))) acc =
      l.foldl (fun acc j => acc * β n j * a' (n + (((j : ℕ) + 1) * M : ℕ))) acc from
    hfold _ 1
  intro l
  induction l with
  | nil => intro _; rfl
  | cons j tl ih =>
    intro acc
    simp only [List.foldl_cons]
    have hpos : 0 < ((j : ℕ) + 1) * M := Nat.mul_pos (Nat.succ_pos _) hM
    have hle : ((j : ℕ) + 1) * M ≤ 99 * M := Nat.mul_le_mul_right M (by omega)
    rw [ha (n + (((j : ℕ) + 1) * M : ℕ)) (by omega) (by omega)]
    exact ih _

private def sweepPos {K : Type*} [Group K] (M : ℕ)
    (β : ℤ → Fin 99 → K) (ω : ℤ → K) (a0 : Fin (99 * M) → K) : ℕ → K
  | k =>
    if hk : k < 99 * M then a0 ⟨k, hk⟩
    else
      let n : ℤ := ((k - 99 * M : ℕ) : ℤ)
      let tmp : ℤ → K := fun z =>
        if _hz : 0 ≤ z ∧ z.toNat < k then sweepPos M β ω a0 z.toNat else 1
      (sweepPrefix M β tmp n)⁻¹ * ω n
termination_by k => k

private def sweepNeg {K : Type*} [Group K] (M : ℕ)
    (β : ℤ → Fin 99 → K) (ω : ℤ → K) (aPos : ℕ → K) : ℕ → K
  | m =>
    let n : ℤ := -((m + 1 : ℕ) : ℤ)
    let tmp : ℤ → K := fun z =>
      if 0 ≤ z then aPos z.toNat
      else if hlt : ((-z).toNat - 1) < m then sweepNeg M β ω aPos ((-z).toNat - 1) else 1
    ω n * (sweepSuffix M β tmp n)⁻¹
termination_by m => m

private lemma bidirectional_sweep_unique {M : ℕ} (hM : 1 ≤ M) {K : Type} [Group K]
    (β : ℤ → Fin 99 → K) (ω : ℤ → K) (a0 : Fin (99 * M) → K) :
    ∃! a : ℤ → K, (∀ i : Fin (99 * M), a (i : ℕ) = a0 i) ∧
      (∀ n : ℤ, sweepWord M β a n = ω n) := by
  let aPos : ℕ → K := sweepPos M β ω a0
  have haPos_eq : ∀ k : ℕ, aPos k =
      if hk : k < 99 * M then a0 ⟨k, hk⟩
      else (sweepPrefix M β (fun z => if 0 ≤ z then aPos z.toNat else 1) ((k - 99 * M : ℕ) : ℤ))⁻¹ *
        ω ((k - 99 * M : ℕ) : ℤ) := by
    intro k
    dsimp only [aPos]
    rw [sweepPos.eq_def]
    dsimp only
    split_ifs with hk
    · rfl
    · rw [sweepPrefix_congr hM β (a' := fun z => if 0 ≤ z then aPos z.toNat else 1)]
      intro z hz1 hz2
      have hz0 : 0 ≤ z := by omega
      have hzk : z.toNat < k := by omega
      simp [aPos, hz0, hzk]
  let aNeg : ℕ → K := sweepNeg M β ω aPos
  let a : ℤ → K := fun z => if 0 ≤ z then aPos z.toNat else aNeg ((-z).toNat - 1)
  have ha_nonneg : ∀ k : ℕ, a (k : ℤ) = aPos k := fun k => by simp [a]
  have ha_neg : ∀ m : ℕ, a (-((m + 1 : ℕ) : ℤ)) = aNeg m := fun m => by
    have hneg : ¬ (0 ≤ -((m + 1 : ℕ) : ℤ)) := by omega
    dsimp only [a]
    simp only [hneg, ↓reduceIte]
    have hidx : (- -((m + 1 : ℕ) : ℤ)).toNat - 1 = m := by omega
    rw [hidx]
  have haNeg_eq : ∀ m : ℕ, aNeg m =
      ω (-((m + 1 : ℕ) : ℤ)) * (sweepSuffix M β a (-((m + 1 : ℕ) : ℤ)))⁻¹ := by
    intro m
    dsimp only [aNeg]
    rw [sweepNeg.eq_def]
    dsimp only
    rw [sweepSuffix_congr hM β (a' := a)]
    intro z hz1 _
    by_cases hz0 : 0 ≤ z
    · simp [a, hz0]
    · have hlt : (-z).toNat - 1 < m := by omega
      simp [a, aNeg, hz0, hlt]
  refine ⟨a, ⟨?_, ?_⟩, ?_⟩
  · intro i
    rw [ha_nonneg, haPos_eq]
    simp [i.2]
  · intro n
    by_cases hn : 0 ≤ n
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      rw [sweepWord_eq_prefix_mul]
      have hidx : (k : ℤ) + (99 * M : ℕ) = ((k + 99 * M : ℕ) : ℤ) := by omega
      rw [hidx, ha_nonneg, haPos_eq]
      have hnotlt : ¬ (k + 99 * M < 99 * M) := by omega
      simp only [hnotlt, ↓reduceDIte, Nat.add_sub_cancel]
      have hpre : sweepPrefix M β a (k : ℤ) =
          sweepPrefix M β (fun z => if 0 ≤ z then aPos z.toNat else 1) (k : ℤ) :=
        sweepPrefix_congr hM β fun z hz1 _ => by simp [a, show 0 ≤ z by omega]
      rw [hpre, mul_inv_cancel_left]
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = -((m + 1 : ℕ) : ℤ) :=
        ⟨(-n).toNat - 1, by omega⟩
      subst hm
      rw [sweepWord_eq_mul_suffix, ha_neg, haNeg_eq, inv_mul_cancel_right]
  · rintro a' ⟨ha'0, ha'rel⟩
    have hpos_eq : ∀ k : ℕ, a' (k : ℤ) = a (k : ℤ) := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        by_cases hk : k < 99 * M
        · rw [ha'0 ⟨k, hk⟩, ha_nonneg, haPos_eq]; simp [hk]
        · let n : ℕ := k - 99 * M
          have hk_eq : (k : ℤ) = (n : ℤ) + (99 * M : ℕ) := by omega
          have h1 := ha'rel (n : ℤ)
          have h2 : sweepWord M β a (n : ℤ) = ω (n : ℤ) := by
            rw [sweepWord_eq_prefix_mul, ← hk_eq, ha_nonneg, haPos_eq]
            simp only [hk, ↓reduceDIte]
            have hpre : sweepPrefix M β a (n : ℤ) =
                sweepPrefix M β (fun z => if 0 ≤ z then aPos z.toNat else 1) (n : ℤ) :=
              sweepPrefix_congr hM β fun z hz1 _ => by simp [a, show 0 ≤ z by omega]
            rw [hpre, mul_inv_cancel_left]
          rw [sweepWord_eq_prefix_mul, ← hk_eq] at h1 h2
          have hpre_eq : sweepPrefix M β a' (n : ℤ) = sweepPrefix M β a (n : ℤ) := by
            apply sweepPrefix_congr hM
            intro z hz1 hz2
            obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ z)
            exact ih j (by omega)
          rw [hpre_eq] at h1
          exact mul_left_cancel (h1.trans h2.symm)
    have hneg_eq : ∀ m : ℕ, a' (-((m + 1 : ℕ) : ℤ)) = a (-((m + 1 : ℕ) : ℤ)) := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        let n : ℤ := -((m + 1 : ℕ) : ℤ)
        have h1 := ha'rel n
        have h2 : sweepWord M β a n = ω n := by
          rw [sweepWord_eq_mul_suffix, ha_neg, haNeg_eq, inv_mul_cancel_right]
        rw [sweepWord_eq_mul_suffix] at h1 h2
        have hsuf_eq : sweepSuffix M β a' n = sweepSuffix M β a n := by
          apply sweepSuffix_congr hM
          intro z hz1 _
          by_cases hz0 : 0 ≤ z
          · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hz0; exact hpos_eq j
          · obtain ⟨m', hm'⟩ : ∃ m' : ℕ, z = -((m' + 1 : ℕ) : ℤ) :=
              ⟨(-z).toNat - 1, by omega⟩
            subst hm'
            exact ih m' (by omega)
        rw [hsuf_eq] at h1
        exact mul_right_cancel (h1.trans h2.symm)
    funext z
    by_cases hz : 0 ≤ z
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz; exact hpos_eq k
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, z = -((m + 1 : ℕ) : ℤ) := ⟨(-z).toNat - 1, by omega⟩
      exact hneg_eq m

private lemma slEmbed_det {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ) :
    (slEmbed M).det = M.det ^ 2 := by
  rw [Matrix.det_succ_row (slEmbed M) (Fin.last k), Fin.sum_univ_castSucc]
  have hzero : ∑ i : Fin k, (-1 : ℤ) ^ ((Fin.last k : ℕ) + (i.castSucc : ℕ)) *
      slEmbed M (Fin.last k) i.castSucc *
      ((slEmbed M).submatrix (Fin.last k).succAbove i.castSucc.succAbove).det = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [slEmbed]
  rw [hzero, zero_add]
  have hsign : (-1 : ℤ) ^ ((Fin.last k : ℕ) + (Fin.last k : ℕ)) = 1 := by
    rw [← two_mul, pow_mul]; norm_num
  have hentry : slEmbed M (Fin.last k) (Fin.last k) = M.det := by simp [slEmbed]
  have hsub : (slEmbed M).submatrix (Fin.last k).succAbove (Fin.last k).succAbove = M := by
    ext i j
    simp [slEmbed, Fin.succAbove_last]
  rw [hsign, one_mul, hentry, hsub, sq]

/-- Sections 2.1--2.3, Lemma 2.1(b) & Propositions 2.3--2.4 (Schreier Basis, Bidirectional
Height-Kernel Elimination Sweep, Primitive Root Rigidity, and `GL_k(ℤ) → SL_{k+1}(ℤ)`):
(1) The `100` Schreier elements `{u^100, u^{i-1} v u^{1-i}}` freely generate `J_B ≤ F_2`;
(2) Every Schreier generator lies in `ker(π : F_2 → ZMod 100)`, with heights `h(w_B) = 100 M`
    and `h(b_{B, i}) = 0`;
(3) Bidirectional unidirectional sweep (`Prop 2.3`): for every `M ≥ 1`, group `K`, coefficients
    `β, ω`, and `99 M` seed values `a0`, there is a unique doubly-infinite sequence `a : ℤ → K`
    extending `a0` and satisfying every relation `R_n` (`sweepWord M β a n = ω n`);
(4) Primitive height-`1` elements have no proper roots (`χ z = 1 ∧ z = w^q → q = ±1`);
(5) `M ↦ diag(M, det M)` is a multiplicative injective map with `det(slEmbed M) = (det M)^2`,
    mapping `GL_k(ℤ)` (`det = ±1`) into `SL_{k+1}(ℤ)`. -/
theorem height_kernel_sweep_and_schreier_embedding :
    Function.Injective schreierHom ∧
    (∀ k : Fin 100, mod100Hom (schreierGen k) = 1) ∧
    (∀ M : ℕ, heightHom M (schreierGen 0) = Multiplicative.ofAdd ((100 * M : ℕ) : ℤ) ∧
      ∀ i : Fin 99, heightHom M (schreierGen i.succ) = 1) ∧
    (∀ (M : ℕ), 1 ≤ M → ∀ {K : Type} [Group K]
      (β : ℤ → Fin 99 → K) (ω : ℤ → K) (a0 : Fin (99 * M) → K),
      ∃! a : ℤ → K, (∀ i : Fin (99 * M), a (i : ℕ) = a0 i) ∧
        (∀ n : ℤ, sweepWord M β a n = ω n)) ∧
    (∀ {H : Type} [Group H] (χ : H →* Multiplicative ℤ) (z w : H) (q : ℤ),
      χ z = Multiplicative.ofAdd 1 → z = w ^ q → q = 1 ∨ q = -1) ∧
    (∀ (k : ℕ),
      Function.Injective (@slEmbed k) ∧
      slEmbed (1 : Matrix (Fin k) (Fin k) ℤ) = 1 ∧
      (∀ M N : Matrix (Fin k) (Fin k) ℤ, slEmbed (M * N) = slEmbed M * slEmbed N) ∧
      (∀ M : Matrix (Fin k) (Fin k) ℤ, (slEmbed M).det = M.det ^ 2) ∧
      (∀ M : Matrix (Fin k) (Fin k) ℤ, M.det = 1 ∨ M.det = -1 → (slEmbed M).det = 1)) := by
  refine ⟨schreierHom_injective, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    refine Fin.cases ?_ ?_ k
    · simp only [schreierGen, Fin.cases_zero, map_pow, mod100Hom, f2U, FreeGroup.lift_apply_of]
      have h100 : (100 : ℕ) • (1 : ZMod 100) = 0 := by
        rw [nsmul_eq_mul, mul_one]; exact ZMod.natCast_self 100
      change Multiplicative.ofAdd ((100 : ℕ) • (1 : ZMod 100)) = Multiplicative.ofAdd 0
      rw [h100]
    · intro i
      simp only [schreierGen, Fin.cases_succ, map_mul, map_inv]
      have h1 : mod100Hom f2V = 1 := FreeGroup.lift_apply_of
      rw [h1, mul_one, mul_inv_cancel]
  · intro M
    refine ⟨?_, fun i => ?_⟩
    · simp only [schreierGen, Fin.cases_zero, map_pow, heightHom, f2U, FreeGroup.lift_apply_of]
      exact congrArg Multiplicative.ofAdd
        (by simp only [nsmul_eq_mul, toAdd_ofAdd, Nat.cast_mul, Nat.cast_ofNat])
    · simp only [schreierGen, Fin.cases_succ, map_mul, map_inv]
      have h1 : heightHom M f2V = 1 := FreeGroup.lift_apply_of
      rw [h1, mul_one, mul_inv_cancel]
  · intro M hM K _ β ω a0
    exact bidirectional_sweep_unique hM β ω a0
  · intro H _ χ z w q hz hzq
    rw [hzq, map_zpow] at hz
    have hmul : q * Multiplicative.toAdd (χ w) = 1 := by
      have h := congrArg Multiplicative.toAdd hz
      simpa [toAdd_zpow, zsmul_eq_mul] using h
    exact Int.eq_one_or_neg_one_of_mul_eq_one hmul
  · intro k
    refine ⟨?_, ?_, ?_, slEmbed_det, ?_⟩
    · intro M N hMN
      ext i j
      have hij := congrFun (congrFun hMN i.castSucc) j.castSucc
      simpa [slEmbed] using hij
    · ext i j
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp [slEmbed]
      · simp [slEmbed, (Fin.castSucc_lt_last j').ne']
      · simp [slEmbed, (Fin.castSucc_lt_last i').ne]
      · simp [slEmbed, Matrix.one_apply]
    · intro M N
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp [slEmbed, Matrix.det_mul]
      · simp [slEmbed]
      · simp [slEmbed]
      · simp [slEmbed, Matrix.mul_apply]
    · intro M hdet
      rw [slEmbed_det]
      rcases hdet with h | h <;> rw [h] <;> norm_num

end HyperbolicCost

