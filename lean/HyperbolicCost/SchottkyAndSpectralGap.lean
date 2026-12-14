/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import HyperbolicCost.Core

/-!
# Schottky Hyperbolic Quasi-Isometric Embedding and `F_2` Cayley Tree Spectral Gap

Unconditional pure-Mathlib proofs of:
- `HyperbolicCost.schottky_hyperbolic_qi_embedding` (§2.1, Lemma 2.1(a));
- `HyperbolicCost.f2_cayley_tree_spectral_gap` (§4.3, `4`-regular Cayley tree spectral gap).
-/

@[expose] public section

namespace HyperbolicCost

section Schottky

private def evalLetter {G : Type*} [Group G] (u v : G) (l : Fin 2 × Bool) : G :=
  let g := Fin.cases u (fun _ : Fin 1 => v) l.1
  if l.2 then g else g⁻¹

private lemma evalF2Word_nil {G : Type*} [Group G] (u v : G) :
    evalF2Word u v [] = 1 := rfl

private lemma evalF2Word_singleton {G : Type*} [Group G] (u v : G) (l : Fin 2 × Bool) :
    evalF2Word u v [l] = evalLetter u v l := by
  simp [evalF2Word, evalLetter]

private lemma evalF2Word_append_singleton {G : Type*} [Group G] (u v : G)
    (w : List (Fin 2 × Bool)) (l : Fin 2 × Bool) :
    evalF2Word u v (w ++ [l]) = evalF2Word u v w * evalLetter u v l := by
  simp [evalF2Word, evalLetter, List.foldl_append]

private lemma evalLetter_flip {G : Type*} [Group G] (u v : G) (l : Fin 2 × Bool) :
    evalLetter u v (l.1, !l.2) = (evalLetter u v l)⁻¹ := by
  rcases l with ⟨i, b⟩
  cases b <;> simp [evalLetter]

private lemma dist_one_evalLetter {G : Type*} [Group G] (d : G → G → ℝ) (u v : G)
    (hsym : ∀ x y, d x y = d y x)
    (hlinv : ∀ g x y, d (g * x) (g * y) = d x y)
    (l : Fin 2 × Bool) :
    min (d 1 u) (d 1 v) ≤ d 1 (evalLetter u v l) ∧
    d 1 (evalLetter u v l) ≤ max (d 1 u) (d 1 v) := by
  have hinv : ∀ x : G, d 1 x⁻¹ = d 1 x := fun x => by
    calc
      d 1 x⁻¹ = d (x * 1) (x * x⁻¹) := (hlinv x 1 x⁻¹).symm
      _ = d x 1 := by simp
      _ = d 1 x := hsym x 1
  rcases l with ⟨i, b⟩
  have hi : Fin.cases u (fun _ : Fin 1 => v) i = u ∨ Fin.cases u (fun _ : Fin 1 => v) i = v := by
    fin_cases i
    · left; rfl
    · right; rfl
  rcases hi with h | h <;> cases b <;> simp [evalLetter, h, hinv]

private lemma gromovProd_left_inv {G : Type*} [Group G] (d : G → G → ℝ)
    (hlinv : ∀ g x y, d (g * x) (g * y) = d x y) (g o a b : G) :
    gromovProd d (g * o) (g * a) (g * b) = gromovProd d o a b := by
  simp [gromovProd, hlinv]

private lemma isReduced_append_left {w : List (Fin 2 × Bool)} {l : Fin 2 × Bool}
    (h : IsReducedF2Word (w ++ [l])) : IsReducedF2Word w := by
  induction w with
  | nil => simp [IsReducedF2Word]
  | cons a t ih =>
    cases t with
    | nil => simp [IsReducedF2Word]
    | cons b t' =>
      simp only [IsReducedF2Word, List.cons_append, List.isChain_cons_cons] at h ⊢
      exact ⟨h.1, ih h.2⟩

private lemma isReduced_append_pair_ne {w : List (Fin 2 × Bool)} {l1 l2 : Fin 2 × Bool}
    (h : IsReducedF2Word (w ++ [l1, l2])) : (l1.1, !l1.2) ≠ l2 := by
  induction w with
  | nil =>
    simp only [IsReducedF2Word, List.nil_append, List.isChain_cons_cons] at h
    intro heq
    have h1 := h.1
    rw [← heq] at h1
    cases l1.2 <;> simp at h1
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [IsReducedF2Word, List.cons_append, List.nil_append, List.isChain_cons_cons] at h
      exact ih (by simpa [IsReducedF2Word] using h.2)
    | cons b t' =>
      simp only [IsReducedF2Word, List.cons_append, List.isChain_cons_cons] at h
      exact ih h.2

private lemma schottky_step_lower {G : Type*} [Group G] (d : G → G → ℝ) (δ R0 : ℝ) (u v : G)
    (hδ : 0 ≤ δ) (hR0 : 0 ≤ R0)
    (hzero : ∀ x, d x x = 0)
    (hsym : ∀ x y, d x y = d y x)
    (hlinv : ∀ g x y, d (g * x) (g * y) = d x y)
    (hfour : ∀ o a b c, min (gromovProd d o a b) (gromovProd d o b c) - δ ≤ gromovProd d o a c)
    (hsep : ∀ α β : Fin 2 × Bool, α ≠ β →
      gromovProd d 1 (evalF2Word u v [α]) (evalF2Word u v [β]) ≤ R0)
    (hL : 2 * R0 + 2 * δ + 1 < min (d 1 u) (d 1 v)) :
    ∀ (w : List (Fin 2 × Bool)) (l : Fin 2 × Bool),
      IsReducedF2Word (w ++ [l]) →
      d 1 (evalLetter u v l) - 2 * (R0 + δ) ≤
        d 1 (evalF2Word u v (w ++ [l])) - d 1 (evalF2Word u v w) := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro l _
    rw [List.nil_append, evalF2Word_nil, evalF2Word_singleton, hzero 1]
    linarith
  | append_singleton w' l1 ih =>
    intro l2 hred
    have hred1 : IsReducedF2Word (w' ++ [l1]) := isReduced_append_left hred
    have hih := ih l1 hred1
    have hredpair : IsReducedF2Word (w' ++ [l1, l2]) := by
      simpa [List.append_assoc] using hred
    have hne : (l1.1, !l1.2) ≠ l2 := isReduced_append_pair_ne hredpair
    set pm : G := evalF2Word u v w'
    set z1 : G := evalLetter u v l1
    set z2 : G := evalLetter u v l2
    set p : G := evalF2Word u v (w' ++ [l1])
    set pn : G := evalF2Word u v ((w' ++ [l1]) ++ [l2])
    have hp : p = pm * z1 := evalF2Word_append_singleton u v w' l1
    have hpn : pn = p * z2 := evalF2Word_append_singleton u v (w' ++ [l1]) l2
    have hdz1_min : min (d 1 u) (d 1 v) ≤ d 1 z1 :=
      (dist_one_evalLetter d u v hsym hlinv l1).1
    have hdp_pm : d p pm = d 1 z1 := by
      calc
        d p pm = d (pm * z1) (pm * 1) := by rw [hp, mul_one]
        _ = d z1 1 := hlinv pm z1 1
        _ = d 1 z1 := hsym z1 1
    have hdp_pn : d p pn = d 1 z2 := by
      calc
        d p pn = d (p * 1) (p * z2) := by rw [hpn, mul_one]
        _ = d 1 z2 := hlinv p 1 z2
    have hgp_pm_1 : R0 + δ < gromovProd d p pm 1 := by
      have h1 : gromovProd d p pm 1 = (d 1 z1 + (d 1 p - d 1 pm)) / 2 := by
        simp only [gromovProd, hdp_pm, hsym p 1, hsym pm 1]
        ring
      rw [h1]
      linarith
    have hgp_pm_pn : gromovProd d p pm pn ≤ R0 := by
      have hpm_eq : pm = p * z1⁻¹ := by rw [hp, mul_inv_cancel_right]
      have hgp_eq : gromovProd d p pm pn = gromovProd d 1 z1⁻¹ z2 := by
        calc
          gromovProd d p pm pn = gromovProd d (p * 1) (p * z1⁻¹) (p * z2) := by
            rw [mul_one, ← hpm_eq, ← hpn]
          _ = gromovProd d 1 z1⁻¹ z2 := gromovProd_left_inv d hlinv p 1 z1⁻¹ z2
      rw [hgp_eq]
      have hsep' := hsep (l1.1, !l1.2) l2 hne
      simpa [evalF2Word_singleton, evalLetter_flip, z1, z2] using hsep'
    have hfour' := hfour p pm 1 pn
    have hgp_1_pn : gromovProd d p 1 pn ≤ R0 + δ := by
      have hmin_le : min (gromovProd d p pm 1) (gromovProd d p 1 pn) ≤ R0 + δ := by linarith
      rcases le_or_gt (gromovProd d p pm 1) (gromovProd d p 1 pn) with hle | hgt
      · rw [min_eq_left hle] at hmin_le
        linarith
      · rw [min_eq_right hgt.le] at hmin_le
        exact hmin_le
    have hdiff : d 1 pn - d 1 p = d 1 z2 - 2 * gromovProd d p 1 pn := by
      simp only [gromovProd, hdp_pn, hsym p 1, hsym 1 pn]
      ring
    linarith

private lemma evalF2Word_eq_lift {G : Type*} [Group G] (u v : G) (w : List (Fin 2 × Bool)) :
    evalF2Word u v w = FreeGroup.lift (Fin.cases u (fun _ : Fin 1 => v)) (FreeGroup.mk w) := by
  induction w using List.reverseRecOn with
  | nil =>
    simp [evalF2Word]
  | append_singleton w' l ih =>
    rw [evalF2Word_append_singleton, ih]
    have hmk : FreeGroup.mk (w' ++ [l]) = FreeGroup.mk w' * FreeGroup.mk [l] := rfl
    rw [hmk, map_mul]
    congr 1
    have hl : FreeGroup.mk [l] = if l.2 then FreeGroup.of l.1 else (FreeGroup.of l.1)⁻¹ := by
      rcases l with ⟨i, b⟩
      cases b
      · change FreeGroup.mk [(i, false)] = (FreeGroup.mk [(i, true)])⁻¹
        exact (FreeGroup.inv_mk (L := [(i, true)])).symm
      · rfl
    rw [hl]
    rcases l with ⟨i, b⟩
    have hi : i = 0 ∨ i = Fin.succ 0 := by
      fin_cases i
      · left; rfl
      · right; rfl
    rcases hi with rfl | rfl <;> cases b <;> simp [evalLetter]

private lemma isReducedF2Word_of_freeGroup {w : List (Fin 2 × Bool)}
    (h : FreeGroup.IsReduced w) : IsReducedF2Word w := by
  induction w with
  | nil => simp [IsReducedF2Word]
  | cons a t ih =>
    cases t with
    | nil => simp [IsReducedF2Word]
    | cons b t' =>
      simp only [FreeGroup.IsReduced, List.isChain_cons_cons] at h
      simp only [IsReducedF2Word, List.isChain_cons_cons]
      refine ⟨?_, ih h.2⟩
      rcases a with ⟨i1, b1⟩
      rcases b with ⟨i2, b2⟩
      have h1 := h.1
      cases b1 <;> cases b2 <;> simp_all

end Schottky

/-- Section 2.1, Lemma 2.1(a) (Quasiconvex Schottky `F_2` Embedding in a `δ`-Hyperbolic Group). -/
theorem schottky_hyperbolic_qi_embedding :
    ∀ {G : Type} [Group G] (d : G → G → ℝ) (δ R0 : ℝ) (u v : G),
      0 ≤ δ → 0 ≤ R0 →
      (∀ x, d x x = 0) →
      (∀ x y, d x y = d y x) →
      (∀ x y, 0 ≤ d x y) →
      (∀ x y z, d x z ≤ d x y + d y z) →
      (∀ g x y, d (g * x) (g * y) = d x y) →
      (∀ o a b c, min (gromovProd d o a b) (gromovProd d o b c) - δ ≤ gromovProd d o a c) →
      (∀ α β : Fin 2 × Bool, α ≠ β →
        gromovProd d 1 (evalF2Word u v [α]) (evalF2Word u v [β]) ≤ R0) →
      2 * R0 + 2 * δ + 1 < min (d 1 u) (d 1 v) →
      (∀ w : List (Fin 2 × Bool), IsReducedF2Word w →
        (w.length : ℝ) * (min (d 1 u) (d 1 v) - 2 * R0 - 2 * δ) ≤ d 1 (evalF2Word u v w) ∧
        d 1 (evalF2Word u v w) ≤ (w.length : ℝ) * max (d 1 u) (d 1 v)) ∧
      Function.Injective (FreeGroup.lift (Fin.cases u (fun _ : Fin 1 => v))) := by
  intro G _ d δ R0 u v hδ hR0 hzero hsym hnonneg htri hlinv hfour hsep hL
  have hqi : ∀ w : List (Fin 2 × Bool), IsReducedF2Word w →
      (w.length : ℝ) * (min (d 1 u) (d 1 v) - 2 * R0 - 2 * δ) ≤ d 1 (evalF2Word u v w) ∧
      d 1 (evalF2Word u v w) ≤ (w.length : ℝ) * max (d 1 u) (d 1 v) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro _
      simp [evalF2Word_nil, hzero 1]
    | append_singleton w' l ih =>
      intro hred
      have hred' := isReduced_append_left hred
      rcases ih hred' with ⟨hlo, hhi⟩
      have hstep := schottky_step_lower d δ R0 u v hδ hR0 hzero hsym hlinv hfour hsep hL w' l hred
      rcases dist_one_evalLetter d u v hsym hlinv l with ⟨hl_min, hl_max⟩
      have hlen : ((w' ++ [l]).length : ℝ) = (w'.length : ℝ) + 1 := by
        simp [Nat.cast_add]
      constructor
      · rw [hlen]
        linarith
      · rw [hlen, evalF2Word_append_singleton]
        have htri' : d 1 (evalF2Word u v w' * evalLetter u v l) ≤
            d 1 (evalF2Word u v w') + d (evalF2Word u v w') (evalF2Word u v w' * evalLetter u v l) :=
          htri 1 (evalF2Word u v w') (evalF2Word u v w' * evalLetter u v l)
        have hstep_hi : d (evalF2Word u v w') (evalF2Word u v w' * evalLetter u v l) =
            d 1 (evalLetter u v l) := by
          calc
            d (evalF2Word u v w') (evalF2Word u v w' * evalLetter u v l) =
                d (evalF2Word u v w' * 1) (evalF2Word u v w' * evalLetter u v l) := by rw [mul_one]
            _ = d 1 (evalLetter u v l) := hlinv (evalF2Word u v w') 1 (evalLetter u v l)
        linarith
  refine ⟨hqi, ?_⟩
  set φ := FreeGroup.lift (Fin.cases u (fun _ : Fin 1 => v))
  intro x y hxy
  have h1 : φ (x * y⁻¹) = 1 := by
    rw [map_mul, map_inv, hxy, mul_inv_cancel]
  set w := FreeGroup.toWord (x * y⁻¹)
  have hred : IsReducedF2Word w := isReducedF2Word_of_freeGroup (FreeGroup.isReduced_toWord)
  have heval : evalF2Word u v w = 1 := by
    rw [evalF2Word_eq_lift, FreeGroup.mk_toWord]
    exact h1
  have hlo := (hqi w hred).1
  rw [heval, hzero 1] at hlo
  have hpos : 0 < min (d 1 u) (d 1 v) - 2 * R0 - 2 * δ := by linarith
  have hwlen : w.length = 0 := by
    by_contra hne
    have hlen_pos : (0 : ℝ) < (w.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    have : 0 < (w.length : ℝ) * (min (d 1 u) (d 1 v) - 2 * R0 - 2 * δ) :=
      mul_pos hlen_pos hpos
    linarith
  have hwnil : w = [] := List.eq_nil_of_length_eq_zero hwlen
  have hxy1 : x * y⁻¹ = 1 := by
    calc
      x * y⁻¹ = FreeGroup.mk w := (FreeGroup.mk_toWord).symm
      _ = FreeGroup.mk [] := by rw [hwnil]
      _ = 1 := rfl
  exact mul_inv_eq_one.mp hxy1

section SpectralGap

private def symGen (l : Fin 2 × Bool) : FreeGroup (Fin 2) :=
  if l.2 then FreeGroup.of l.1 else (FreeGroup.of l.1)⁻¹

private def flipLetter (l : Fin 2 × Bool) : Fin 2 × Bool := (l.1, !l.2)

private lemma symGen_flip (l : Fin 2 × Bool) : symGen (flipLetter l) = (symGen l)⁻¹ := by
  rcases l with ⟨i, b⟩
  cases b <;> simp [symGen, flipLetter]

private lemma flipLetter_invol (l : Fin 2 × Bool) : flipLetter (flipLetter l) = l := by
  rcases l with ⟨i, b⟩
  simp [flipLetter]

private lemma symGen_eq_mk (l : Fin 2 × Bool) : symGen l = FreeGroup.mk [l] := by
  rcases l with ⟨i, b⟩
  cases b
  · change (FreeGroup.mk [(i, true)])⁻¹ = FreeGroup.mk [(i, false)]
    exact FreeGroup.inv_mk (L := [(i, true)])
  · rfl

private def wordLen (g : FreeGroup (Fin 2)) : ℕ := (FreeGroup.toWord g).length

private lemma toWord_symGen_mul (l : Fin 2 × Bool) (g : FreeGroup (Fin 2)) :
    FreeGroup.toWord (symGen l * g) =
      match FreeGroup.toWord g with
      | [] => [l]
      | l0 :: rest => if l = flipLetter l0 then rest else l :: l0 :: rest := by
  have hmul : symGen l * g = FreeGroup.mk (l :: FreeGroup.toWord g) := by
    calc
      symGen l * g = FreeGroup.mk [l] * FreeGroup.mk (FreeGroup.toWord g) := by
        rw [symGen_eq_mk, FreeGroup.mk_toWord]
      _ = FreeGroup.mk ([l] ++ FreeGroup.toWord g) := rfl
      _ = FreeGroup.mk (l :: FreeGroup.toWord g) := rfl
  rw [hmul, FreeGroup.toWord_mk]
  cases hw : FreeGroup.toWord g with
  | nil =>
    simp [FreeGroup.reduce]
  | cons l0 rest =>
    have hred_l0 : FreeGroup.reduce (l0 :: rest) = l0 :: rest := by
      rw [← hw, ← FreeGroup.toWord_mk, FreeGroup.mk_toWord]
    have hstep : FreeGroup.reduce (l :: l0 :: rest) =
        if l.1 = l0.1 ∧ l.2 = !l0.2 then rest else l :: l0 :: rest := by
      rw [FreeGroup.reduce.cons, hred_l0]
    rw [hstep]
    have hiff : (l.1 = l0.1 ∧ l.2 = !l0.2) ↔ l = flipLetter l0 := by
      rcases l with ⟨i1, b1⟩
      rcases l0 with ⟨i2, b2⟩
      simp [flipLetter, Prod.ext_iff]
    simp [hiff]

private lemma wordLen_symGen_mul_ne (l : Fin 2 × Bool) (g : FreeGroup (Fin 2)) :
    wordLen (symGen l * g) ≠ wordLen g := by
  unfold wordLen
  rw [toWord_symGen_mul]
  cases hw : FreeGroup.toWord g with
  | nil => simp
  | cons l0 rest =>
    dsimp only
    split_ifs <;> simp

private noncomputable def treeWeight (g : FreeGroup (Fin 2)) (l : Fin 2 × Bool) : ℝ :=
  if wordLen (symGen l * g) < wordLen g then Real.sqrt 3 else 1 / Real.sqrt 3

private lemma treeWeight_pos (g : FreeGroup (Fin 2)) (l : Fin 2 × Bool) :
    0 < treeWeight g l := by
  unfold treeWeight
  split_ifs <;> positivity

private lemma treeWeight_pair_prod (g : FreeGroup (Fin 2)) (l : Fin 2 × Bool) :
    treeWeight g l * treeWeight (symGen l * g) (flipLetter l) = 1 := by
  have hback : symGen (flipLetter l) * (symGen l * g) = g := by
    rw [symGen_flip, inv_mul_cancel_left]
  have hne := wordLen_symGen_mul_ne l g
  have hsq : Real.sqrt 3 ≠ 0 := by positivity
  unfold treeWeight
  rw [hback]
  by_cases hlt : wordLen (symGen l * g) < wordLen g
  · have hnot : ¬ wordLen g < wordLen (symGen l * g) := by omega
    simp only [hlt, hnot, ↓reduceIte]
    field_simp
  · have hgt : wordLen g < wordLen (symGen l * g) := by omega
    simp only [hlt, hgt, ↓reduceIte]
    field_simp

private lemma sum_treeWeight_le (g : FreeGroup (Fin 2)) :
    ∑ l : Fin 2 × Bool, treeWeight g l ≤ 2 * Real.sqrt 3 := by
  have hsqrt_pos : 0 < Real.sqrt 3 := by positivity
  have hsqrt_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  cases hw : FreeGroup.toWord g with
  | nil =>
    have hval : ∀ l : Fin 2 × Bool, treeWeight g l = 1 / Real.sqrt 3 := fun l => by
      unfold treeWeight wordLen
      rw [toWord_symGen_mul, hw]
      simp
    simp only [hval, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    rw [show (2 * 2 : ℕ) = 4 by rfl]
    push_cast
    rw [mul_one_div, div_le_iff₀ hsqrt_pos]
    nlinarith [hsqrt_sq]
  | cons l0 rest =>
    have hlt_iff : ∀ l : Fin 2 × Bool,
        wordLen (symGen l * g) < wordLen g ↔ l = flipLetter l0 := fun l => by
      unfold wordLen
      rw [toWord_symGen_mul, hw]
      dsimp only
      split_ifs with h
      · simp [h]
      · simp [h]
    have hsum : ∑ l : Fin 2 × Bool, treeWeight g l =
        Real.sqrt 3 + 3 * (1 / Real.sqrt 3) := by
      have h1 : ∑ l : Fin 2 × Bool, treeWeight g l =
          treeWeight g (flipLetter l0) +
          ∑ l ∈ Finset.univ.erase (flipLetter l0), treeWeight g l := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (flipLetter l0))]
      rw [h1]
      have hterm0 : treeWeight g (flipLetter l0) = Real.sqrt 3 := by
        unfold treeWeight
        have hlt0 : wordLen (symGen (flipLetter l0) * g) < wordLen g :=
          (hlt_iff (flipLetter l0)).mpr rfl
        simp only [hlt0, ↓reduceIte]
      have hrest : ∀ l ∈ Finset.univ.erase (flipLetter l0), treeWeight g l = 1 / Real.sqrt 3 := by
        intro l hl
        unfold treeWeight
        have hnot0 : ¬ wordLen (symGen l * g) < wordLen g := by
          rw [hlt_iff]
          exact (Finset.mem_erase.mp hl).1
        simp only [hnot0, ↓reduceIte]
      rw [hterm0, Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
      have hcard : (Finset.univ : Finset (Fin 2 × Bool)).card = 4 := by decide
      rw [hcard]
      norm_num
    rw [hsum]
    have h3 : 3 * (1 / Real.sqrt 3) = Real.sqrt 3 := by
      rw [mul_one_div, div_eq_iff hsqrt_pos.ne']
      linarith
    linarith

private lemma f2SymGens_sum_eq (f : FreeGroup (Fin 2) → ℝ) :
    (f2SymGens.map f).sum = ∑ l : Fin 2 × Bool, f (symGen l) := by
  simp only [f2SymGens, f2U, f2V, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fintype.sum_bool, symGen, ↓reduceIte, Bool.false_eq_true]
  ring

private lemma abs_mul_le_weighted_sq (a b w1 w2 : ℝ) (hw1 : 0 < w1) (hprod : w1 * w2 = 1) :
    |a * b| ≤ (w1 * a ^ 2 + w2 * b ^ 2) / 2 := by
  have hw2 : w2 = 1 / w1 := by
    field_simp [hw1.ne']
    linarith
  have hsq : 0 ≤ (Real.sqrt w1 * |a| - (1 / Real.sqrt w1) * |b|) ^ 2 := sq_nonneg _
  have hrt_pos : 0 < Real.sqrt w1 := Real.sqrt_pos.mpr hw1
  have hrt_sq : Real.sqrt w1 ^ 2 = w1 := Real.sq_sqrt hw1.le
  have hexp : (Real.sqrt w1 * |a| - (1 / Real.sqrt w1) * |b|) ^ 2 =
      w1 * a ^ 2 - 2 * |a * b| + w2 * b ^ 2 := by
    rw [sub_sq, mul_pow, mul_pow, hrt_sq, div_pow, one_pow, hrt_sq, ← hw2,
      sq_abs, sq_abs, abs_mul]
    have hcross : 2 * (Real.sqrt w1 * |a|) * (1 / Real.sqrt w1 * |b|) = 2 * (|a| * |b|) := by
      field_simp [hrt_pos.ne']
    linarith
  linarith

end SpectralGap

/-- Section 4.3 (Uniform Spectral Gap on the `4`-Regular Cayley Tree of `F_2`). -/
theorem f2_cayley_tree_spectral_gap :
    (∀ ψ : FreeGroup (Fin 2) →₀ ℝ, |cayleyQuadForm ψ| ≤ 2 * Real.sqrt 3 * l2NormSq ψ) ∧
    (∀ ψ : FreeGroup (Fin 2) →₀ ℝ, |cayleyQuadForm ψ / 4| ≤ (Real.sqrt 3 / 2) * l2NormSq ψ) ∧
    Real.sqrt 3 / 2 < 1 := by
  have hmain : ∀ ψ : FreeGroup (Fin 2) →₀ ℝ,
      |cayleyQuadForm ψ| ≤ 2 * Real.sqrt 3 * l2NormSq ψ := by
    intro ψ
    set E : Finset (FreeGroup (Fin 2) × (Fin 2 × Bool)) :=
      (ψ.support ×ˢ (Finset.univ : Finset (Fin 2 × Bool))).filter
        (fun p => symGen p.2 * p.1 ∈ ψ.support)
    have hquad : cayleyQuadForm ψ = ∑ p ∈ E, ψ p.1 * ψ (symGen p.2 * p.1) := by
      unfold cayleyQuadForm
      rw [Finsupp.sum]
      simp_rw [f2SymGens_sum_eq, Finset.mul_sum]
      rw [← Finset.sum_product']
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hnot
      have hmem : symGen p.2 * p.1 ∉ ψ.support := by
        intro h
        exact hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
      have hzero : ψ (symGen p.2 * p.1) = 0 := Finsupp.notMem_support_iff.mp hmem
      simp [hzero]
    rw [hquad]
    have habs : |∑ p ∈ E, ψ p.1 * ψ (symGen p.2 * p.1)| ≤
        ∑ p ∈ E, (treeWeight p.1 p.2 * (ψ p.1) ^ 2 +
          treeWeight (symGen p.2 * p.1) (flipLetter p.2) * (ψ (symGen p.2 * p.1)) ^ 2) / 2 := by
      calc
        |∑ p ∈ E, ψ p.1 * ψ (symGen p.2 * p.1)|
            ≤ ∑ p ∈ E, |ψ p.1 * ψ (symGen p.2 * p.1)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ E, (treeWeight p.1 p.2 * (ψ p.1) ^ 2 +
              treeWeight (symGen p.2 * p.1) (flipLetter p.2) * (ψ (symGen p.2 * p.1)) ^ 2) / 2 := by
          apply Finset.sum_le_sum
          intro p _
          exact abs_mul_le_weighted_sq (ψ p.1) (ψ (symGen p.2 * p.1))
            (treeWeight p.1 p.2) (treeWeight (symGen p.2 * p.1) (flipLetter p.2))
            (treeWeight_pos p.1 p.2) (treeWeight_pair_prod p.1 p.2)
    have hswap :
        ∑ p ∈ E, treeWeight (symGen p.2 * p.1) (flipLetter p.2) * (ψ (symGen p.2 * p.1)) ^ 2 =
        ∑ p ∈ E, treeWeight p.1 p.2 * (ψ p.1) ^ 2 := by
      refine Finset.sum_bij (fun p _ => (symGen p.2 * p.1, flipLetter p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hprod, hmem2⟩
        have hmem1 : p.1 ∈ ψ.support := (Finset.mem_product.mp hprod).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem2, Finset.mem_univ _⟩, ?_⟩
        simpa [symGen_flip, inv_mul_cancel_left] using hmem1
      · intro p1 _ p2 _ heq
        have h2 : flipLetter p1.2 = flipLetter p2.2 := congrArg Prod.snd heq
        have hl : p1.2 = p2.2 := by
          have := congrArg flipLetter h2
          simpa [flipLetter_invol] using this
        have h1 : symGen p1.2 * p1.1 = symGen p2.2 * p2.1 := congrArg Prod.fst heq
        rw [hl] at h1
        exact Prod.ext (mul_left_cancel h1) hl
      · intro q hq
        refine ⟨(symGen q.2 * q.1, flipLetter q.2), ?_, ?_⟩
        · rcases Finset.mem_filter.mp hq with ⟨hprod, hmem2⟩
          have hmem1 : q.1 ∈ ψ.support := (Finset.mem_product.mp hprod).1
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem2, Finset.mem_univ _⟩, ?_⟩
          simpa [symGen_flip, inv_mul_cancel_left] using hmem1
        · refine Prod.ext ?_ ?_
          · simp [symGen_flip, inv_mul_cancel_left]
          · exact flipLetter_invol q.2
      · intro p _
        rfl
    have hhalf :
        ∑ p ∈ E, (treeWeight p.1 p.2 * (ψ p.1) ^ 2 +
          treeWeight (symGen p.2 * p.1) (flipLetter p.2) * (ψ (symGen p.2 * p.1)) ^ 2) / 2 =
        ∑ p ∈ E, treeWeight p.1 p.2 * (ψ p.1) ^ 2 := by
      simp_rw [add_div]
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, hswap]
      ring
    have hE_le : ∑ p ∈ E, treeWeight p.1 p.2 * (ψ p.1) ^ 2 ≤
        ∑ g ∈ ψ.support, (∑ l : Fin 2 × Bool, treeWeight g l) * (ψ g) ^ 2 := by
      calc
        ∑ p ∈ E, treeWeight p.1 p.2 * (ψ p.1) ^ 2
            ≤ ∑ p ∈ ψ.support ×ˢ (Finset.univ : Finset (Fin 2 × Bool)),
                treeWeight p.1 p.2 * (ψ p.1) ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro p _ _
          exact mul_nonneg (treeWeight_pos p.1 p.2).le (sq_nonneg _)
        _ = ∑ g ∈ ψ.support, ∑ l : Fin 2 × Bool, treeWeight g l * (ψ g) ^ 2 :=
          Finset.sum_product' ψ.support Finset.univ (fun g l => treeWeight g l * (ψ g) ^ 2)
        _ = ∑ g ∈ ψ.support, (∑ l : Fin 2 × Bool, treeWeight g l) * (ψ g) ^ 2 := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.sum_mul]
    have hfinal : ∑ g ∈ ψ.support, (∑ l : Fin 2 × Bool, treeWeight g l) * (ψ g) ^ 2 ≤
        2 * Real.sqrt 3 * l2NormSq ψ := by
      unfold l2NormSq
      rw [Finsupp.sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro g _
      exact mul_le_mul_of_nonneg_right (sum_treeWeight_le g) (sq_nonneg _)
    linarith
  refine ⟨hmain, ?_, ?_⟩
  · intro ψ
    rw [abs_div, show |(4 : ℝ)| = 4 by norm_num]
    have h := hmain ψ
    linarith
  · have hsq : Real.sqrt 3 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith

end HyperbolicCost
