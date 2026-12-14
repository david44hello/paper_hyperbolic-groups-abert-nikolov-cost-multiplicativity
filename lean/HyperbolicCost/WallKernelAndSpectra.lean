/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import HyperbolicCost.Core

/-!
# Hagen--Wise Wall-Metric Gaussian Kernel and Cost Spectra Parametrizations

Unconditional pure-Mathlib proofs of:
- `HyperbolicCost.wall_metric_gaussian_kernel_psd_and_decay` (§4.1);
- `HyperbolicCost.cost_spectra_binary_expansion_and_bernoulli_constant` (§3.1, §3.3, §4.4).
-/

@[expose] public section

namespace HyperbolicCost

section WallKernel

private lemma wallDist_eq_sum_sq {G ι : Type*} [DecidableEq ι]
    (v : G → Finset ι) (S : Finset ι) (g h : G)
    (hg : v g ⊆ S) (hh : v h ⊆ S) :
    (wallDist v g h : ℝ) =
      ∑ x ∈ S, ((if x ∈ v g then (1 : ℝ) else 0) - (if x ∈ v h then (1 : ℝ) else 0)) ^ 2 := by
  have hsub : symmDiff (v g) (v h) ⊆ S := by
    intro x hx
    rw [Finset.mem_symmDiff] at hx
    rcases hx with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact hg h1
    · exact hh h2
  have hterm : ∀ x ∈ S,
      ((if x ∈ v g then (1 : ℝ) else 0) - (if x ∈ v h then (1 : ℝ) else 0)) ^ 2 =
      if x ∈ symmDiff (v g) (v h) then (1 : ℝ) else 0 := by
    intro x _
    by_cases h1 : x ∈ v g <;> by_cases h2 : x ∈ v h <;>
      simp [Finset.mem_symmDiff, h1, h2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr hsub]
  rfl

private noncomputable def wallFactor (p : ℝ) {ι : Type*} [DecidableEq ι]
    (v_i : Finset ι) (x : ι) (k : Fin 3) : ℝ :=
  match k with
  | ⟨0, _⟩ => Real.sqrt p
  | ⟨1, _⟩ => if x ∈ v_i then Real.sqrt (1 - p) else 0
  | ⟨2, _⟩ => if x ∈ v_i then 0 else Real.sqrt (1 - p)

private lemma wallFactor_dot {ι : Type*} [DecidableEq ι] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A B : Finset ι) (x : ι) :
    ∑ k : Fin 3, wallFactor p A x k * wallFactor p B x k =
      if x ∈ symmDiff A B then p else 1 := by
  rw [Fin.sum_univ_three]
  simp only [wallFactor, Finset.mem_symmDiff]
  have hsq1 : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0
  have hsq2 : Real.sqrt (1 - p) * Real.sqrt (1 - p) = 1 - p :=
    Real.mul_self_sqrt (by linarith)
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB, hsq1, hsq2]

private lemma exp_neg_wallDist_eq_prod {G ι : Type*} [DecidableEq ι]
    (v : G → Finset ι) (S : Finset ι) (n : ℕ) (g h : G)
    (hg : v g ⊆ S) (hh : v h ⊆ S) :
    Real.exp (-((wallDist v g h : ℝ) / (n : ℝ))) =
      ∏ x ∈ S, (if x ∈ symmDiff (v g) (v h) then Real.exp (-(1 / (n : ℝ))) else 1) := by
  have hsub : symmDiff (v g) (v h) ⊆ S := by
    intro x hx
    rw [Finset.mem_symmDiff] at hx
    rcases hx with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact hg h1
    · exact hh h2
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hfilt : (S.filter (fun x => x ∈ symmDiff (v g) (v h))).card = wallDist v g h := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    rfl
  rw [hfilt, ← Real.exp_nat_mul]
  congr 1
  ring

end WallKernel

/-- Section 4.1 (Hagen--Wise Wall-Metric Gaussian Kernel `K_{q,n}`). -/
theorem wall_metric_gaussian_kernel_psd_and_decay :
    (∀ {G ι : Type} [DecidableEq ι] (v : G → Finset ι) (m : ℕ) (g : Fin m → G) (lam : Fin m → ℝ),
      (∑ i, lam i) = 0 →
      ∑ i, ∑ j, lam i * lam j * (wallDist v (g i) (g j) : ℝ) ≤ 0) ∧
    (∀ {G ι : Type} [DecidableEq ι] (v : G → Finset ι) (chi : G → ℤ)
      (q n m : ℕ) (g : Fin m → G) (c : Fin m → ℝ),
      2 ≤ q → 1 ≤ n →
      0 ≤ ∑ i, ∑ j, c i * c j * wallKernel v chi q n (g i) (g j)) ∧
    (∀ n : ℕ, 1 ≤ n →
      Filter.Tendsto (fun ℓ : ℕ => Real.exp (-((ℓ : ℝ) / (n : ℝ)))) Filter.atTop (nhds 0)) ∧
    (∀ ℓ : ℕ,
      Filter.Tendsto (fun n : ℕ => 2 * (1 - Real.exp (-((ℓ : ℝ) / ((n + 1 : ℕ) : ℝ)))))
        Filter.atTop (nhds 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Conditional negative definiteness of `wallDist`
    intro G ι _ v m g lam hsum
    set S : Finset ι := Finset.univ.biUnion (fun i : Fin m => v (g i))
    have hsub : ∀ i : Fin m, v (g i) ⊆ S := fun i =>
      Finset.subset_biUnion_of_mem (fun k => v (g k)) (Finset.mem_univ i)
    set ind : Fin m → ι → ℝ := fun i x => if x ∈ v (g i) then 1 else 0
    have hrewrite :
        ∑ i : Fin m, ∑ j : Fin m, lam i * lam j * (wallDist v (g i) (g j) : ℝ) =
        ∑ x ∈ S, (-2 * (∑ i : Fin m, lam i * ind i x) ^ 2) := by
      have h1 : ∀ i j : Fin m,
          lam i * lam j * (wallDist v (g i) (g j) : ℝ) =
          ∑ x ∈ S, lam i * lam j * (ind i x - ind j x) ^ 2 := fun i j => by
        rw [wallDist_eq_sum_sq v S (g i) (g j) (hsub i) (hsub j), Finset.mul_sum]
      simp_rw [h1]
      trans ∑ i : Fin m, ∑ x ∈ S, ∑ j : Fin m, lam i * lam j * (ind i x - ind j x) ^ 2
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hexp : ∀ i j : Fin m,
            lam i * lam j * (ind i x - ind j x) ^ 2 =
            lam i * ind i x ^ 2 * lam j - 2 * (lam i * ind i x) * (lam j * ind j x) +
              lam i * (lam j * ind j x ^ 2) := fun i j => by ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hA : ∑ i : Fin m, ∑ j : Fin m, lam i * ind i x ^ 2 * lam j = 0 := by
          simp_rw [← Finset.mul_sum, hsum, mul_zero, Finset.sum_const_zero]
        have hC : ∑ i : Fin m, ∑ j : Fin m, lam i * (lam j * ind j x ^ 2) = 0 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum, zero_mul]
        have hB : ∑ i : Fin m, ∑ j : Fin m, 2 * (lam i * ind i x) * (lam j * ind j x) =
            2 * (∑ i : Fin m, lam i * ind i x) ^ 2 := by
          have hmul : ∀ i j : Fin m,
              2 * (lam i * ind i x) * (lam j * ind j x) =
              2 * ((lam i * ind i x) * (lam j * ind j x)) := fun i j => by ring
          simp_rw [hmul, ← Finset.mul_sum, ← Finset.sum_mul, sq]
        linarith
    rw [hrewrite]
    apply Finset.sum_nonpos
    intro x _
    nlinarith [sq_nonneg (∑ i : Fin m, lam i * ind i x)]
  · -- Part 2: Positive semidefiniteness of `wallKernel`
    intro G ι _ v chi q n m g c _ hn
    set S : Finset ι := Finset.univ.biUnion (fun i : Fin m => v (g i))
    have hsub : ∀ i : Fin m, v (g i) ⊆ S := fun i =>
      Finset.subset_biUnion_of_mem (fun k => v (g k)) (Finset.mem_univ i)
    set p : ℝ := Real.exp (-(1 / (n : ℝ)))
    have hp0 : 0 ≤ p := (Real.exp_pos _).le
    have hp1 : p ≤ 1 := by
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hle : -(1 / (n : ℝ)) ≤ 0 := by
        have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
        linarith
      exact Real.exp_le_one_iff.mpr hle
    set R : Finset ℤ := Finset.univ.image (fun i : Fin m => chi (g i) % (q : ℤ))
    have hker : ∀ i j : Fin m,
        wallKernel v chi q n (g i) (g j) =
        (∑ r ∈ R, (if chi (g i) % (q : ℤ) = r then (1 : ℝ) else 0) *
          (if chi (g j) % (q : ℤ) = r then (1 : ℝ) else 0)) *
        ∑ f : {x // x ∈ S} → Fin 3,
          (∏ x : {x // x ∈ S}, wallFactor p (v (g i)) x.1 (f x)) *
          (∏ x : {x // x ∈ S}, wallFactor p (v (g j)) x.1 (f x)) := by
      intro i j
      unfold wallKernel
      rw [mul_comm]
      congr 1
      · have hmem : chi (g i) % (q : ℤ) ∈ R := Finset.mem_image_of_mem _ (Finset.mem_univ i)
        rw [Finset.sum_eq_single (chi (g i) % (q : ℤ))]
        · by_cases h : chi (g i) % (q : ℤ) = chi (g j) % (q : ℤ) <;> simp [h, eq_comm]
        · intro r _ hne
          simp [Ne.symm hne]
        · intro hnot
          exact absurd hmem hnot
      · rw [exp_neg_wallDist_eq_prod v S n (g i) (g j) (hsub i) (hsub j)]
        have hprod_sub :
            ∏ x ∈ S, (if x ∈ symmDiff (v (g i)) (v (g j)) then p else 1) =
            ∏ x : {x // x ∈ S}, ∑ k : Fin 3,
              wallFactor p (v (g i)) x.1 k * wallFactor p (v (g j)) x.1 k := by
          rw [← Finset.prod_attach S]
          refine Finset.prod_congr rfl fun x _ => ?_
          exact (wallFactor_dot p hp0 hp1 (v (g i)) (v (g j)) x.1).symm
        rw [hprod_sub, Fintype.prod_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.prod_mul_distrib]
    have htotal :
        ∑ i : Fin m, ∑ j : Fin m, c i * c j * wallKernel v chi q n (g i) (g j) =
        ∑ r ∈ R, ∑ f : {x // x ∈ S} → Fin 3,
          (∑ i : Fin m, c i * (if chi (g i) % (q : ℤ) = r then (1 : ℝ) else 0) *
            ∏ x : {x // x ∈ S}, wallFactor p (v (g i)) x.1 (f x)) ^ 2 := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      symm
      calc
        ∑ r ∈ R, ∑ f : {x // x ∈ S} → Fin 3, ∑ i : Fin m, ∑ j : Fin m,
            c i * (if chi (g i) % (q : ℤ) = r then (1 : ℝ) else 0) *
              (∏ x : {x // x ∈ S}, wallFactor p (v (g i)) x.1 (f x)) *
            (c j * (if chi (g j) % (q : ℤ) = r then (1 : ℝ) else 0) *
              (∏ x : {x // x ∈ S}, wallFactor p (v (g j)) x.1 (f x)))
            = ∑ i : Fin m, ∑ j : Fin m, ∑ r ∈ R, ∑ f : {x // x ∈ S} → Fin 3,
                c i * c j *
                (((if chi (g i) % (q : ℤ) = r then (1 : ℝ) else 0) *
                  (if chi (g j) % (q : ℤ) = r then (1 : ℝ) else 0)) *
                 ((∏ x : {x // x ∈ S}, wallFactor p (v (g i)) x.1 (f x)) *
                  (∏ x : {x // x ∈ S}, wallFactor p (v (g j)) x.1 (f x)))) := by
          rw [Finset.sum_comm]
          trans ∑ f : {x // x ∈ S} → Fin 3, ∑ i : Fin m, ∑ j : Fin m, ∑ r ∈ R,
              c i * (if chi (g i) % (q : ℤ) = r then (1 : ℝ) else 0) *
                (∏ x : {x // x ∈ S}, wallFactor p (v (g i)) x.1 (f x)) *
              (c j * (if chi (g j) % (q : ℤ) = r then (1 : ℝ) else 0) *
                (∏ x : {x // x ∈ S}, wallFactor p (v (g j)) x.1 (f x)))
          · refine Finset.sum_congr rfl fun f _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            refine Finset.sum_congr rfl fun f _ => ?_
            ring
        _ = ∑ i : Fin m, ∑ j : Fin m, c i * c j * wallKernel v chi q n (g i) (g j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hker i j, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
    rw [htotal]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · -- Part 3: Mixing decay `exp(-ℓ / n) → 0` as `ℓ → ∞`
    intro n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : Filter.Tendsto (fun ℓ : ℕ => (ℓ : ℝ) / (n : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_div_const hnpos tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun ℓ : ℕ => -((ℓ : ℝ) / (n : ℝ))) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp h1
    exact Real.tendsto_exp_atBot.comp h2
  · -- Part 4: Almost-equivariant height label limit `2 (1 - exp(-ℓ / (n + 1))) → 0` as `n → ∞`
    intro ℓ
    have hdiv : Filter.Tendsto (fun n : ℕ => (ℓ : ℝ) / ((n + 1 : ℕ) : ℝ))
        Filter.atTop (nhds 0) := by
      have hden : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
      exact tendsto_const_nhds.div_atTop hden
    have hneg : Filter.Tendsto (fun n : ℕ => -((ℓ : ℝ) / ((n + 1 : ℕ) : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using hdiv.neg
    have hexp : Filter.Tendsto (fun n : ℕ => Real.exp (-((ℓ : ℝ) / ((n + 1 : ℕ) : ℝ))))
        Filter.atTop (nhds 1) := by
      have h := (Real.continuous_exp.tendsto 0).comp hneg
      rw [Real.exp_zero] at h
      exact h
    have hsub : Filter.Tendsto (fun n : ℕ => 1 - Real.exp (-((ℓ : ℝ) / ((n + 1 : ℕ) : ℝ))))
        Filter.atTop (nhds 0) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
      rw [sub_self] at h
      exact h
    have hmul := (tendsto_const_nhds (x := (2 : ℝ))).mul hsub
    rw [mul_zero] at hmul
    exact hmul

section BinaryExpansion

private noncomputable def greedyState (r : ℝ) : ℕ → ℝ × Bool
  | 0 => (r, false)
  | k + 1 =>
    let rem := (greedyState r k).1
    let step := (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))
    if step ≤ rem then (rem - step, true) else (rem, false)

private lemma greedyState_inv (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∀ k : ℕ,
      0 ≤ (greedyState r k).1 ∧
      (greedyState r k).1 < (2 : ℝ) ^ (-(k : ℤ)) ∧
      r = (∑ j ∈ Finset.range (k + 1),
            if (greedyState r j).2 then (2 : ℝ) ^ (-(j : ℤ)) else 0) +
          (greedyState r k).1 := by
  intro k
  induction k with
  | zero =>
    simp [greedyState, hr0, hr1]
  | succ k ih =>
    rcases ih with ⟨hrem0, hrem1, hsum⟩
    have hhalf : (2 : ℝ) ^ (-(k : ℤ)) =
        (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
      have h1 : (-((k + 1 : ℕ) : ℤ)) = -(k : ℤ) - 1 := by omega
      rw [h1, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      ring
    rw [Finset.sum_range_succ]
    by_cases hle : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) ≤ (greedyState r k).1
    · have hst : greedyState r (k + 1) =
          ((greedyState r k).1 - (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)), true) := by
        simp only [greedyState, hle, ↓reduceIte]
      rw [hst]
      simp only [↓reduceIte]
      exact ⟨by linarith, by linarith, by linarith⟩
    · have hlt : (greedyState r k).1 < (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := not_le.mp hle
      have hst : greedyState r (k + 1) = ((greedyState r k).1, false) := by
        simp only [greedyState, hle, ↓reduceIte]
      rw [hst]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ⟨hrem0, hlt, hsum⟩

private lemma binary_expansion_unit (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ s : ℕ → Bool, s 0 = false ∧
      (∑' j : ℕ, if s j then (2 : ℝ) ^ (-(j : ℤ)) else 0) = r := by
  let s : ℕ → Bool := fun j => (greedyState r j).2
  refine ⟨s, rfl, ?_⟩
  let f : ℕ → ℝ := fun j => if s j then (2 : ℝ) ^ (-(j : ℤ)) else 0
  have hnonneg : ∀ j : ℕ, 0 ≤ f j := fun j => by
    dsimp [f]
    split_ifs <;> positivity
  have hpart : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), f j = r - (greedyState r k).1 := fun k => by
    have := (greedyState_inv r hr0 hr1 k).2.2
    linarith
  have hrem_tendsto : Filter.Tendsto (fun k : ℕ => (greedyState r k).1) Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun k : ℕ => ((1 / 2 : ℝ) ^ k)) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine squeeze_zero (fun k => (greedyState_inv r hr0 hr1 k).1) (fun k => ?_) hpow
    have hlt := (greedyState_inv r hr0 hr1 k).2.1
    have heq : (2 : ℝ) ^ (-(k : ℤ)) = (1 / 2 : ℝ) ^ k := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    linarith
  have hsum_tendsto : Filter.Tendsto (fun k : ℕ => ∑ j ∈ Finset.range k, f j)
      Filter.atTop (nhds r) := by
    have hshift : Filter.Tendsto (fun k : ℕ => ∑ j ∈ Finset.range (k + 1), f j)
        Filter.atTop (nhds r) := by
      simp_rw [hpart]
      simpa using tendsto_const_nhds.sub hrem_tendsto
    exact (Filter.tendsto_add_atTop_iff_nat 1).mp hshift
  exact (hasSum_iff_tendsto_nat_of_nonneg hnonneg r).mpr hsum_tendsto |>.tsum_eq

end BinaryExpansion

/-- Sections 3.1, 3.3 & 4.4, Proposition 3.1, Theorem 3.4 & Eq. (4.3). -/
theorem cost_spectra_binary_expansion_and_bernoulli_constant :
    (0 < oaiConstK ∧ ∃ α : ℝ, 0 < α ∧ α < 1 / 200 ∧ oaiConstK * α ^ 3 < 1 / 2 ∧ 0 < α / 100) ∧
    (∀ (c : ℝ) (m : ℕ), 1 < c → 1 ≤ m →
      finiteSpectrumCost c m '' Set.Icc (0 : ℝ) 1 = Set.Icc (1 : ℝ) (1 + (m : ℝ) * (c - 1))) ∧
    (∀ (c L : ℝ), 1 < c → 1 < L → ∃ m : ℕ, 1 ≤ m ∧ L < 1 + (m : ℝ) * (c - 1)) ∧
    (∀ c : ℝ, 1 < c → Set.BijOn (infSpectrumCost c) (Set.Ico (0 : ℝ) 1) (Set.Ici (1 : ℝ))) ∧
    (∀ (c w : ℝ), 1 < c → 1 ≤ w →
      ∃ (q : ℕ) (s : ℕ → Bool), s 0 = false ∧
        1 + (c - 1) * ((q : ℝ) + ∑' j : ℕ, if s j then (2 : ℝ) ^ (-(j : ℤ)) else 0) = w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Explicit OAI26 constant `K > 0` and `α`
    have hK : 0 < oaiConstK := by
      unfold oaiConstK
      positivity
    refine ⟨hK, min (1 / 400) (1 / (2 * (oaiConstK + 1))), ?_, ?_, ?_, ?_⟩
    · exact lt_min (by norm_num) (by positivity)
    · exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    · set α := min (1 / 400 : ℝ) (1 / (2 * (oaiConstK + 1)))
      have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
      have hα_le1 : α ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
      have hα_leK : α ≤ 1 / (2 * (oaiConstK + 1)) := min_le_right _ _
      have hcube : α ^ 3 ≤ α := by nlinarith [sq_nonneg α]
      have hmul : oaiConstK * α ^ 3 ≤ oaiConstK * (1 / (2 * (oaiConstK + 1))) :=
        mul_le_mul_of_nonneg_left (le_trans hcube hα_leK) hK.le
      have hlt : oaiConstK * (1 / (2 * (oaiConstK + 1))) < 1 / 2 := by
        rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    · have : 0 < min (1 / 400 : ℝ) (1 / (2 * (oaiConstK + 1))) :=
        lt_min (by norm_num) (by positivity)
      linarith
  · -- Part 2: Finite spectrum `[1, c_m]`
    intro c m hc hm
    have hmc : 0 < (m : ℝ) * (c - 1) := mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith)
    ext w
    simp only [Set.mem_image, Set.mem_Icc, finiteSpectrumCost]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hw1, hw2⟩
      refine ⟨(w - 1) / ((m : ℝ) * (c - 1)), ⟨?_, ?_⟩, ?_⟩
      · exact div_nonneg (by linarith) hmc.le
      · rw [div_le_one hmc]
        linarith
      · field_simp [hmc.ne']
        ring
  · -- Part 3: Choosing `m ≥ 1` with `1 + m (c - 1) > L`
    intro c L hc _
    have hc1 : 0 < c - 1 := by linarith
    obtain ⟨m0, hm0⟩ := exists_nat_gt ((L - 1) / (c - 1))
    refine ⟨max m0 1, le_max_right _ _, ?_⟩
    have hgt : (L - 1) / (c - 1) < ((max m0 1 : ℕ) : ℝ) :=
      lt_of_lt_of_le hm0 (Nat.cast_le.mpr (le_max_left _ _))
    have := (div_lt_iff₀ hc1).mp hgt
    linarith
  · -- Part 4: Bijection `infSpectrumCost c : [0, 1) → [1, ∞)`
    intro c hc
    have hc1 : 0 < c - 1 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      simp only [Set.mem_Ico] at ht
      simp only [Set.mem_Ici, infSpectrumCost]
      have hden : 0 < 1 - t := by linarith
      have hnn : 0 ≤ (c - 1) * t / (1 - t) := div_nonneg (by nlinarith) hden.le
      linarith
    · intro t1 ht1 t2 ht2 heq
      simp only [Set.mem_Ico] at ht1 ht2
      simp only [infSpectrumCost] at heq
      have h1 : (c - 1) * t1 / (1 - t1) = (c - 1) * t2 / (1 - t2) := by linarith
      have hd1 : (1 - t1) ≠ 0 := by linarith
      have hd2 : (1 - t2) ≠ 0 := by linarith
      field_simp [hd1, hd2, hc1.ne'] at h1
      linarith
    · intro w hw
      simp only [Set.mem_Ici] at hw
      set t := (w - 1) / (w - 1 + (c - 1))
      have hden : 0 < w - 1 + (c - 1) := by linarith
      refine ⟨t, ⟨div_nonneg (by linarith) hden.le, ?_⟩, ?_⟩
      · rw [div_lt_one hden]
        linarith
      · simp only [infSpectrumCost, t]
        have h1mt : 1 - (w - 1) / (w - 1 + (c - 1)) = (c - 1) / (w - 1 + (c - 1)) := by
          field_simp [hden.ne']
          ring
        rw [h1mt]
        field_simp [hden.ne', hc1.ne']
        ring
  · -- Part 5: Binary expansion surjectivity on `[1, ∞)`
    intro c w hc hw
    have hc1 : 0 < c - 1 := by linarith
    set x := (w - 1) / (c - 1)
    have hx0 : 0 ≤ x := div_nonneg (by linarith) hc1.le
    set q := ⌊x⌋₊
    set r := x - (q : ℝ)
    have hr0 : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le hx0)
    have hr1 : r < 1 := by
      have := Nat.lt_floor_add_one x
      linarith
    obtain ⟨s, hs0, htsum⟩ := binary_expansion_unit r hr0 hr1
    refine ⟨q, s, hs0, ?_⟩
    rw [htsum]
    have hqr : (q : ℝ) + r = x := by ring
    rw [hqr]
    dsimp [x]
    field_simp [hc1.ne']
    ring

end HyperbolicCost
