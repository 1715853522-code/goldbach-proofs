import Mathlib
import Main

noncomputable section

open Finset Filter MeasureTheory
open scoped ComplexConjugate Interval

namespace SmoothedMajorArcRefute

open Set in
lemma arcs_measurable (Y : ℝ) (D : ℝ) : MeasurableSet {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Y ∧ a < q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ Y / ((q : ℝ) * D)} := by
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  have h : MeasurableSet {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ Y / ((q : ℝ) * D)} :=
    (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  by_cases hc : 1 ≤ q ∧ (q : ℝ) ≤ Y ∧ a < q ∧ Nat.Coprime a q
  · obtain ⟨h1, h2, h3, h4⟩ := hc
    have h4d : Nat.Coprime a q = True := eq_true h4
    simpa only [h1, h2, h3, h4d, true_and] using h
  · have : {t : ℝ | 1 ≤ q ∧ (q : ℝ) ≤ Y ∧ a < q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ Y / ((q : ℝ) * D)} = ∅ := by
      ext t
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, h3, h4, -⟩
      exact hc ⟨h1, h2, h3, h4⟩
    rw [this]; exact MeasurableSet.empty

private def osc (m : ℕ) (u : ℝ) : ℂ :=
  Complex.exp (((-(m : ℝ) * u : ℝ) : ℂ) * Complex.I)

private def kernel (K : ℕ) (u : ℝ) : ℂ :=
  ∑ k ∈ Ico K (2 * K), (osc (6 * k) u - osc (6 * k + 2) u / 2 - osc (6 * k + 4) u / 2)

private lemma cos_one_lower : (53 / 100 : ℝ) ≤ Real.cos 1 := by
  have hsin := Real.sin_bound (x := 1 / 2) (by norm_num)
  norm_num at hsin
  have hu : |Real.sin (1/2)| ≤ 12/25 := by
    rcases abs_le.mp hsin with ⟨hlo, hhi⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hsq
  have h := Real.cos_two_mul (1/2)
  norm_num at h
  have he := Real.sin_sq_add_cos_sq (1/2)
  nlinarith

private lemma kernel_bound (K : ℕ) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ‖kernel K u‖ ≤ 30 := by
  let z : ℂ := Complex.exp (((-2 * u : ℝ) : ℂ) * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have he (n : ℕ) : osc (2*n) u = z^n := by
    unfold osc z
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hphase (k : ℕ) :
      osc (6*k) u - osc (6*k+2) u / 2 - osc (6*k+4) u / 2 =
        (1-z/2-z^2/2)*z^(3*k) := by
    rw [show 6*k = 2*(3*k) by omega, show 2*(3*k)+2 = 2*(3*k+1) by omega,
      show 2*(3*k)+4 = 2*(3*k+2) by omega, he, he, he, pow_add, pow_add]
    ring
  have htel :
      (∑ k ∈ Ico K (2*K), (z^(3*k) - z^(3*(k+1)))) = z^(3*K) - z^(3*(2*K)) := by
    rw [sum_Ico_eq_sub _ (by omega : K ≤ 2*K), sum_range_sub', sum_range_sub']
    ring
  have hfactor :
      (1+z+z^2)*kernel K u = (1+z/2)*(z^(3*K)-z^(3*(2*K))) := by
    rw [kernel, mul_sum, ← htel, mul_sum]
    apply sum_congr rfl
    intro k _
    rw [hphase, show 3*(k+1) = 3*k+3 by omega, pow_add]
    ring
  have hcoef : ‖1+z/2‖ ≤ 3/2 := by
    calc
      _ ≤ ‖(1:ℂ)‖ + ‖z/2‖ := norm_add_le _ _
      _ = _ := by norm_num [norm_div, hz]
  have hdist : ‖z^(3*K)-z^(3*(2*K))‖ ≤ 2 := by
    calc
      _ ≤ ‖z^(3*K)‖ + ‖z^(3*(2*K))‖ := norm_sub_le _ _
      _ = _ := by simp [norm_pow, hz, one_add_one_eq_two]
  have hcos : (53 / 100 : ℝ) ≤ Real.cos u :=
    cos_one_lower.trans (Real.antitoneOn_cos ⟨hu.1, hu.2.trans (by linarith [Real.pi_gt_three])⟩
      ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ hu.2)
  have hcos2 : (1 / 10 : ℝ) ≤ 1 + 2 * Real.cos (2*u) := by
    rw [Real.cos_two_mul]
    nlinarith [sq_nonneg (Real.cos u - 53/100)]
  have htrace : z * ((1 + 2 * Real.cos (2*u) : ℝ) : ℂ) = 1+z+z^2 := by
    let y := Complex.exp ((↑(2*u : ℝ) : ℂ) * Complex.I)
    have hyz : y * z = 1 := by
      dsimp [y, z]
      rw [← Complex.exp_add]
      rw [show ((↑(2*u : ℝ) : ℂ) * Complex.I) + (↑(-2*u : ℝ) : ℂ) * Complex.I = 0 by
        push_cast
        ring]
      exact Complex.exp_zero
    have hcosEq : (↑(Real.cos (2*u)) : ℂ) = (y + z) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]
      dsimp [y, z]
      congr 2
      push_cast
      ring
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one,
      Complex.ofReal_ofNat, hcosEq]
    calc
      _ = z + y*z + z^2 := by ring
      _ = _ := by rw [hyz, add_comm z 1]
  have hlow : (1 / 10 : ℝ) ≤ ‖1+z+z^2‖ := by
    rw [← htrace, norm_mul, hz, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    exact hcos2
  have hb : ‖1+z+z^2‖ * ‖kernel K u‖ ≤ 3 := by
    rw [← norm_mul, hfactor, norm_mul]
    calc
      _ ≤ (3/2) * 2 := mul_le_mul hcoef hdist (norm_nonneg _) (by norm_num)
      _ = _ := by norm_num
  nlinarith [mul_le_mul_of_nonneg_right hlow (norm_nonneg (kernel K u))]

/- Finite Fourier orthogonality and Parseval from Conjectures.Goldbach.AnalyticLargeSieve (Apache-2.0). -/
private def Ex (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

private lemma Ex_add (x y : ℝ) : Ex (x + y) = Ex x * Ex y := by
  unfold Ex
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma Ex_int (m : ℤ) : Ex (m : ℝ) = 1 := by
  unfold Ex
  have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
      2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I := by
    push_cast
    ring
  have h2 : (2 : ℂ) * (Real.pi : ℂ) * (m : ℂ) * Complex.I =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    ring
  rw [h, h2, Complex.exp_int_mul_two_pi_mul_I]

private lemma Ex_conj (x : ℝ) : (starRingEnd ℂ) (Ex x) = Ex (-x) := by
  unfold Ex
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma norm_Ex (x : ℝ) : ‖Ex x‖ = 1 := by
  unfold Ex
  exact Complex.norm_exp_ofReal_mul_I _

private lemma continuous_Ex : Continuous Ex := by
  unfold Ex
  fun_prop

private lemma orth (m : ℤ) (a : ℝ) :
    ∫ t in a..(a + 1), Ex ((m : ℝ) * t) = if m = 0 then 1 else 0 := by
  have hrewrite : (∫ t in a..(a + 1), Ex ((m : ℝ) * t)) =
      ∫ t in a..(a + 1), Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) * (t : ℂ)) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    unfold Ex
    congr 1
    push_cast
    ring
  rw [hrewrite]
  by_cases hm : m = 0
  · subst hm
    simp
  · have hmr : (m : ℝ) ≠ 0 := by
      intro hzero
      exact hm (by exact_mod_cast hzero)
    have h1 : (2 * Real.pi * (m : ℝ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmr
    have hc : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      have h2 : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) ≠ 0 := by
        simpa [Complex.ofReal_eq_zero] using h1
      exact mul_ne_zero h2 Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have hval : Complex.exp (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
      have h := Ex_int m
      unfold Ex at h
      exact h
    have hexp : Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) * ((a + 1 : ℝ) : ℂ)) =
        Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) * (a : ℂ)) := by
      have hcast : ((a + 1 : ℝ) : ℂ) = (a : ℂ) + 1 := by
        push_cast
        ring
      rw [hcast, mul_add, Complex.exp_add, mul_one, hval, mul_one]
    rw [hexp, sub_self, zero_div]
    simp [hm]

private lemma finite_parseval (s : Finset ℕ) (z : ℕ → ℂ) (a : ℝ) :
    ∫ t in a..(a + 1), ‖∑ k ∈ s, z k * Ex ((k : ℝ) * t)‖ ^ 2 = ∑ k ∈ s, ‖z k‖ ^ 2 := by
  classical
  set S : ℝ → ℂ := fun t => ∑ k ∈ s, z k * Ex ((k : ℝ) * t) with hSdef
  set W : ℝ → ℂ := fun t => ∑ k ∈ s, ∑ j ∈ s,
    ((starRingEnd ℂ) (z k) * z j) * Ex (((j : ℝ) - (k : ℝ)) * t) with hWdef
  have hpoint : ∀ t : ℝ, (Complex.normSq (S t) : ℂ) = W t := by
    intro t
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [hSdef, hWdef]
    rw [map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j hj
    simp only [map_mul, Ex_conj]
    have hmul : Ex (-((k : ℝ) * t)) * Ex ((j : ℝ) * t) = Ex (((j : ℝ) - (k : ℝ)) * t) := by
      rw [← Ex_add]
      congr 1
      ring
    calc
      ((starRingEnd ℂ) (z k) * Ex (-((k : ℝ) * t))) * (z j * Ex ((j : ℝ) * t)) =
          ((starRingEnd ℂ) (z k) * z j) * (Ex (-((k : ℝ) * t)) * Ex ((j : ℝ) * t)) := by ring
      _ = ((starRingEnd ℂ) (z k) * z j) * Ex (((j : ℝ) - (k : ℝ)) * t) := by rw [hmul]
  have hint_single : ∀ (c : ℂ) (b : ℝ),
      IntervalIntegrable (fun t : ℝ => c * Ex (b * t)) volume a (a + 1) := by
    intro c b
    exact (continuous_const.mul (continuous_Ex.comp (by fun_prop))).intervalIntegrable _ _
  have hint_W : IntervalIntegrable W volume a (a + 1) := by
    simp only [hWdef]
    exact (continuous_finsetSum _ (fun k _ => continuous_finsetSum _
      (fun j _ => continuous_const.mul (continuous_Ex.comp (by fun_prop))))).intervalIntegrable _ _
  have hmain : (∫ t in a..(a + 1), W t) = ((∑ k ∈ s, ‖z k‖ ^ 2 : ℝ) : ℂ) := by
    simp only [hWdef]
    have houter (k : ℕ) (hk : k ∈ s) : IntervalIntegrable (fun t : ℝ => ∑ j ∈ s,
        ((starRingEnd ℂ) (z k) * z j) * Ex (((j : ℝ) - (k : ℝ)) * t)) volume a (a + 1) := by
      exact (continuous_finsetSum _ (fun j _ => continuous_const.mul
        (continuous_Ex.comp (by fun_prop)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_finsetSum houter]
    have hstep : ∀ k ∈ s, (∫ t in a..(a + 1), ∑ j ∈ s,
        ((starRingEnd ℂ) (z k) * z j) * Ex (((j : ℝ) - (k : ℝ)) * t)) = ∑ j ∈ s,
        ((starRingEnd ℂ) (z k) * z j) * (if ((j : ℤ) - (k : ℤ)) = 0 then 1 else 0) := by
      intro k hk
      have hii : ∀ j ∈ s, IntervalIntegrable
          (fun t : ℝ => ((starRingEnd ℂ) (z k) * z j) * Ex (((j : ℝ) - (k : ℝ)) * t))
          volume a (a + 1) := fun j hj => hint_single _ _
      rw [intervalIntegral.integral_finsetSum hii]
      apply Finset.sum_congr rfl
      intro j hj
      rw [intervalIntegral.integral_const_mul]
      have hm : ((j : ℝ) - (k : ℝ)) = (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) := by
        push_cast
        ring
      have ho : (∫ t in a..(a + 1), Ex (((j : ℝ) - (k : ℝ)) * t))
          = (if ((j : ℤ) - (k : ℤ)) = 0 then (1 : ℂ) else 0) := by
        rw [hm]
        exact orth _ a
      rw [ho]
    calc
      (∑ k ∈ s, ∫ t in a..(a + 1), ∑ j ∈ s,
          ((starRingEnd ℂ) (z k) * z j) * Ex (((j : ℝ) - (k : ℝ)) * t)) =
          ∑ k ∈ s, ∑ j ∈ s, ((starRingEnd ℂ) (z k) * z j) *
            (if ((j : ℤ) - (k : ℤ)) = 0 then 1 else 0) := Finset.sum_congr rfl hstep
      _ = ∑ k ∈ s, (starRingEnd ℂ) (z k) * z k := by
        apply Finset.sum_congr rfl
        intro k hk
        have hdiag : ∀ j ∈ s, ((starRingEnd ℂ) (z k) * z j) *
            (if ((j : ℤ) - (k : ℤ)) = 0 then (1 : ℂ) else 0) =
            (if j = k then (starRingEnd ℂ) (z k) * z j else 0) := by
          intro j hj
          by_cases hjk : j = k
          · subst hjk
            simp
          · have hne : ((j : ℤ) - (k : ℤ)) ≠ 0 := by
              intro hz
              exact hjk (by omega)
            simp [hne, hjk]
        rw [Finset.sum_congr rfl hdiag,
          Finset.sum_eq_single k (fun b hb hbk => by simp [hbk]) (fun hk' => absurd hk hk')]
        simp
      _ = ((∑ k ∈ s, ‖z k‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        apply Finset.sum_congr rfl
        intro k hk
        have hz : (starRingEnd ℂ) (z k) * z k = ((‖z k‖ ^ 2 : ℝ) : ℂ) := by
          have h := Complex.normSq_eq_conj_mul_self (z := z k)
          rw [Complex.normSq_eq_norm_sq] at h
          exact h.symm
        rw [hz]
        push_cast
        ring
  have hre : (∫ t in a..(a + 1), (W t).re) = (∫ t in a..(a + 1), W t).re := by
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc,
      intervalIntegral.intervalIntegral_eq_integral_uIoc]
    simp only [show a ≤ a + 1 by linarith, ite_true, one_smul]
    exact integral_re hint_W.def'
  calc
    (∫ t in a..(a + 1), ‖S t‖ ^ 2) = ∫ t in a..(a + 1), (W t).re := by
      apply intervalIntegral.integral_congr
      intro t ht
      have hp := congrArg Complex.re (hpoint t)
      simpa only [Complex.ofReal_re, Complex.normSq_eq_norm_sq] using hp
    _ = (∫ t in a..(a + 1), W t).re := hre
    _ = ∑ k ∈ s, ‖z k‖ ^ 2 := by rw [hmain]; exact Complex.ofReal_re _

private def sw (w : ℝ → ℝ) (X : ℕ) (u : ℝ) : ℂ :=
  ∑ p ∈ (Icc 1 X).filter Nat.Prime,
    (↑(Real.log (p : ℝ)) : ℂ) * (↑(w ((p : ℝ)/(X : ℝ))) : ℂ) * Complex.exp (((2 * Real.pi * (p : ℝ) * u : ℝ) : ℂ) * Complex.I)

private lemma parseval (w : ℝ → ℝ) (hw : ∀ u, 0 ≤ w u ∧ w u ≤ 1) (X : ℕ) :
    (∫ u in (0 : ℝ)..1, ‖sw w X u‖ ^ 2) ≤ (X : ℝ) * Real.log (X : ℝ) ^ 2 := by
  let P := (Icc 1 X).filter Nat.Prime
  let a (p : ℕ) : ℂ := ↑(Real.log (p : ℝ)) * ↑(w ((p : ℝ)/(X : ℝ)))
  have hParseval : (∫ u in (0 : ℝ)..1, ‖sw w X u‖ ^ 2) = ∑ p ∈ P, ‖a p‖ ^ 2 := by
    simpa [sw, P, a, Ex, mul_assoc] using finite_parseval P a 0
  rw [hParseval]
  calc
    _ ≤ ∑ _p ∈ P, Real.log (X : ℝ) ^ 2 := by
      apply sum_le_sum
      intro p hp
      have hp₁ := (mem_Icc.mp (mem_filter.mp hp).1).1
      have hpX := (mem_Icc.mp (mem_filter.mp hp).1).2
      have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg _
      have hle := Real.log_le_log (show (0 : ℝ) < p by exact_mod_cast (show 0 < p by omega))
        (show (p : ℝ) ≤ X by exact_mod_cast hpX)
      rcases hw ((p : ℝ)/(X : ℝ)) with ⟨h0, h1⟩
      have hnorm : ‖a p‖ ≤ Real.log (X : ℝ) := by
        dsimp [a]
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hlog, abs_of_nonneg h0]
        exact (mul_le_of_le_one_right hlog h1).trans hle
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast (card_le_card (filter_subset Nat.Prime (Icc 1 X))).trans
        (by simp [Nat.card_Icc])


private def iw (w : ℝ → ℝ) (X m : ℕ) : ℝ :=
  ∑ r ∈ Icc 1 X, w ((r : ℝ)/(X : ℝ)) * w ((((m-r : ℕ) : ℝ))/(X : ℝ))

private lemma nat_sub_contraction (m n r : ℕ) :
    |((m-r : ℕ) : ℝ) - ((n-r : ℕ) : ℝ)| ≤ |(m : ℝ) - n| := by
  wlog h : m ≤ n generalizing m n
  · simpa only [abs_sub_comm ((n-r : ℕ) : ℝ) ((m-r : ℕ) : ℝ),
      abs_sub_comm (n : ℝ) (m : ℝ)] using this n m (by omega)
  have hmnr : (m : ℝ) ≤ n := by exact_mod_cast h
  have hsub : ((m-r : ℕ) : ℝ) ≤ ((n-r : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le_sub_right h r
  rw [abs_of_nonpos (sub_nonpos.mpr hsub), abs_of_nonpos (sub_nonpos.mpr hmnr)]
  have hb : (n-r) + m ≤ (m-r) + n := by omega
  have hcast : ((n-r : ℕ) : ℝ) + m ≤ ((m-r : ℕ) : ℝ) + n := by exact_mod_cast hb
  linarith

private lemma iw_lipschitz (w : ℝ → ℝ) (hd : ContDiff ℝ 1 w)
    (hw : ∀ u, 0 ≤ w u ∧ w u ≤ 1)
    (hs : ∀ u, w u ≠ 0 → 0 < u ∧ u < 1) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (X : ℕ), 0 < X → ∀ m n : ℕ,
      |iw w X m - iw w X n| ≤ L * |(m : ℝ) - n| := by
  have hsupp : HasCompactSupport w := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (fun u hu => ⟨(hs u hu).1.le, (hs u hu).2.le⟩)
  obtain ⟨M, hM⟩ := hsupp.deriv.bddAbove_image hd.continuous_deriv_one.norm.continuousOn
  let L := max M 0
  have hL : 0 ≤ L := le_max_right _ _
  have hderiv (u : ℝ) : ‖deriv w u‖ ≤ L := by
    by_cases hu : u ∈ tsupport (deriv w)
    · exact (hM (Set.mem_image_of_mem _ hu)).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hu, norm_zero]
      exact hL
  have hLip (u v : ℝ) : |w u - w v| ≤ L * |u - v| := by
    simpa only [Real.norm_eq_abs] using
      (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun x _ => hd.differentiable (by norm_num) x)
        (fun x _ => hderiv x) (Set.mem_univ v) (Set.mem_univ u)
  refine ⟨L, hL, fun X hX m n => ?_⟩
  have hXr : 0 < (X : ℝ) := by exact_mod_cast hX
  unfold iw
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ r ∈ Icc 1 X, |w ((r : ℝ)/(X : ℝ)) * w (((m-r : ℕ) : ℝ)/(X : ℝ)) -
          w ((r : ℝ)/(X : ℝ)) * w (((n-r : ℕ) : ℝ)/(X : ℝ))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Icc 1 X, L * (|(m : ℝ) - n| / (X : ℝ)) := by
      apply sum_le_sum
      intro r _
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw _).1]
      calc
        _ ≤ |w (((m-r : ℕ) : ℝ)/(X : ℝ)) - w (((n-r : ℕ) : ℝ)/(X : ℝ))| :=
          mul_le_of_le_one_left (abs_nonneg _) (hw _).2
        _ ≤ L * |((m-r : ℕ) : ℝ)/(X : ℝ) - ((n-r : ℕ) : ℝ)/(X : ℝ)| := hLip _ _
        _ ≤ _ := by
          rw [← sub_div, abs_div, abs_of_pos hXr]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (nat_sub_contraction _ _ _) hXr.le) hL
    _ = _ := by
      rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      field_simp



private lemma iw_nonneg (w : ℝ → ℝ) (hw : ∀ u, 0 ≤ w u ∧ w u ≤ 1) (X m : ℕ) :
    0 ≤ iw w X m :=
  sum_nonneg fun _ _ => mul_nonneg (hw _).1 (hw _).1

private lemma iw_le (w : ℝ → ℝ) (hw : ∀ u, 0 ≤ w u ∧ w u ≤ 1) (X m : ℕ) :
    iw w X m ≤ (X : ℝ) := by
  calc
    _ ≤ ∑ _r ∈ Icc 1 X, (1 : ℝ) := by
      exact sum_le_sum fun _ _ =>
        (mul_le_of_le_one_right (hw _).1 (hw _).2).trans (hw _).2
    _ = _ := by simp [Nat.card_Icc]

private lemma iw_lower (w : ℝ → ℝ) (hw : ∀ u, 0 ≤ w u ∧ w u ≤ 1)
    (hw1 : ∀ u : ℝ, 1/8 ≤ u → u ≤ 7/8 → w u = 1)
    (X m : ℕ) (hX : 12 ≤ X) (hm₀ : X ≤ 2*m) (hm₁ : m ≤ X) :
    (m : ℝ) - (X : ℝ)/4 - 2 ≤ iw w X m := by
  let b := (X+7)/8
  have hb1 : 1 ≤ b := by dsimp [b]; omega
  have hb₀ : X ≤ 8*b := by dsimp [b]; omega
  have hb₁ : 8*b ≤ X+7 := by dsimp [b]; omega
  have hbm : b ≤ m := by omega
  have hbmm : b ≤ m-b := by omega
  let T := Icc b (m-b)
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hratio (r : ℕ) (hr₀ : b ≤ r) (hr₁ : r ≤ m-b) :
      w ((r : ℝ)/(X : ℝ)) = 1 := by
    apply hw1
    · rw [le_div_iff₀ hx]
      have hb : (X : ℝ) ≤ 8*(r : ℝ) := by exact_mod_cast (show X ≤ 8*r by omega)
      linarith
    · rw [div_le_iff₀ hx]
      have hb : 8*(r : ℝ) ≤ 7*(X : ℝ) := by exact_mod_cast (show 8*r ≤ 7*X by omega)
      linarith
  have hcount : (m : ℝ) - (X : ℝ)/4 - 2 ≤ (T.card : ℝ) := by
    dsimp [T]
    rw [Nat.card_Icc, Nat.cast_sub (by omega : b ≤ m-b+1), Nat.cast_add,
      Nat.cast_sub hbm, Nat.cast_one]
    have hb : 8*(b : ℝ) ≤ (X : ℝ)+7 := by exact_mod_cast hb₁
    linarith
  apply hcount.trans
  have hsum :
      (∑ r ∈ T, w ((r : ℝ)/(X : ℝ)) * w (((m-r : ℕ) : ℝ)/(X : ℝ))) = (T.card : ℝ) := by
    calc
      _ = ∑ _r ∈ T, (1 : ℝ) := by
        apply sum_congr rfl
        intro r hr
        rcases mem_Icc.mp hr with ⟨hlo,hhi⟩
        rw [hratio r hlo hhi, hratio (m-r) (by omega) (by omega), one_mul]
      _ = _ := by simp
  rw [← hsum]
  exact sum_le_sum_of_subset_of_nonneg (fun r hr => by
    rcases mem_Icc.mp hr with ⟨hlo,hhi⟩
    exact mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun r _ _ => mul_nonneg (hw _).1 (hw _).1)



private def twinConstant : ℝ :=
  ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1

private def singular (m : ℕ) : ℝ :=
  2*twinConstant * ∏ p ∈ m.primeFactors.filter (fun p => 2 < p),
    ((p : ℝ)-1)/((p : ℝ)-2)

private def admissible (d : ℕ) : Prop := Squarefree d ∧ d.Coprime 6

private noncomputable def coeff (d : ℕ) : ℝ := by
  classical
  exact if admissible d then ∏ p ∈ d.primeFactors, (1 : ℝ)/((p : ℝ)-2) else 0

private def threeFactor (m : ℕ) : ℝ := if 3 ∣ m then 2 else 1

private lemma prime_ge_five_of_coprime {d p : ℕ} (hc : d.Coprime 6)
    (hp : p ∈ d.primeFactors) : 5 ≤ p := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hp_d : p ∣ d := Nat.dvd_of_mem_primeFactors hp
  have hp6 : ¬p ∣ 6 := by
    intro h
    have hg := Nat.dvd_gcd hp_d h
    change d.gcd 6 = 1 at hc
    rw [hc] at hg
    exact hpr.ne_one (Nat.dvd_one.mp hg)
  have hp2 := hpr.two_le
  by_contra! h
  interval_cases p <;> first | exact hp6 (by decide) | exact (by decide : ¬Nat.Prime 4) hpr

private lemma coeff_nonneg (d : ℕ) : 0 ≤ coeff d := by
  classical
  unfold coeff
  split
  next hd =>
    apply prod_nonneg
    intro p hp
    have hp' : (5 : ℝ) ≤ p := by exact_mod_cast prime_ge_five_of_coprime hd.2 hp
    exact div_nonneg (by norm_num) (by linarith)
  next => exact le_rfl

private lemma coeff_one : coeff 1 = 1 := by
  classical
  simp [coeff, admissible]

private lemma coeff_sqrt_le (d : ℕ) (hd : 0 < d) : coeff d ≤ 1/Real.sqrt (d : ℝ) := by
  classical
  unfold coeff
  split
  next ha =>
    rw [le_div_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast hd))]
    have hsqrt := Real.sqrt_prod d.primeFactors (x := fun p : ℕ => (p : ℝ))
      (fun p _ => Nat.cast_nonneg p)
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree ha.1] at hsqrt
    rw [hsqrt, ← prod_mul_distrib]
    calc
      _ ≤ ∏ _p ∈ d.primeFactors, (1 : ℝ) := by
        apply prod_le_prod₀
        · intro p hp
          have hp' : (5 : ℝ) ≤ p := by exact_mod_cast prime_ge_five_of_coprime ha.2 hp
          exact mul_nonneg (div_nonneg (by norm_num) (by linarith)) (Real.sqrt_nonneg _)
        · intro p hp
          have hp' : (5 : ℝ) ≤ p := by exact_mod_cast prime_ge_five_of_coprime ha.2 hp
          have hden : 0 < (p : ℝ)-2 := by linarith
          rw [one_div_mul_eq_div, div_le_one hden]
          apply (Real.sqrt_le_left hden.le).2
          nlinarith [mul_nonneg (show 0 ≤ (p : ℝ) by positivity) (sub_nonneg.mpr hp')]
      _ = 1 := by simp
  next => positivity

private lemma singular_expand (X m : ℕ) (hm : 0 < m) (hmX : m ≤ X) :
    singular m = 2*twinConstant * (threeFactor m * ∑ d ∈ Icc 1 X, if d ∣ m then coeff d else 0) := by
  classical
  let P := m.primeFactors.filter (fun p => 2 < p)
  let S := m.primeFactors.filter (fun p => 5 ≤ p)
  let g (p : ℕ) : ℝ := ((p : ℝ)-1)/((p : ℝ)-2)
  let f (p : ℕ) : ℝ := 1/((p : ℝ)-2)
  have hErase : P.erase 3 = S := by
    ext p
    simp only [P, S, mem_erase, mem_filter]
    constructor
    · rintro ⟨hne, hp, hgt⟩
      refine ⟨hp, ?_⟩
      by_contra! hn
      have : p = 4 := by omega
      subst p
      exact (by decide : ¬Nat.Prime 4) (Nat.prime_of_mem_primeFactors hp)
    · rintro ⟨hp, hp'⟩
      exact ⟨by omega, hp, by omega⟩
  have hThree : 3 ∈ P ↔ 3 ∣ m := by
    norm_num [P, Nat.mem_primeFactors, hm.ne']
  have hSep : (∏ p ∈ P, g p) = threeFactor m * ∏ p ∈ S, g p := by
    unfold threeFactor
    by_cases h : 3 ∣ m
    · rw [ite_eq_left h, ← hErase]
      have he := (Finset.mul_prod_erase P g (hThree.mpr h)).symm
      norm_num [g] at he ⊢
      exact he
    · rw [ite_eq_right h, ← hErase, erase_eq_of_notMem (mt hThree.mp h), one_mul]
  have hP : (∏ p ∈ S, g p) = ∑ T ∈ S.powerset, ∏ p ∈ T, f p := by
    rw [← Finset.prod_add_one]
    apply prod_congr rfl
    intro p hp
    have hp' : (5 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2
    dsimp [f, g]
    field_simp [show (p : ℝ)-2 ≠ 0 by linarith]
    ring
  let D := (Icc 1 X).filter (fun d => d ∣ m ∧ admissible d)
  have hpFacts (T : Finset ℕ) (hT : T ∈ S.powerset) (p : ℕ) (hp : p ∈ T) :
      p.Prime ∧ 5 ≤ p := by
    have hs := mem_filter.mp ((mem_powerset.mp hT) hp)
    exact ⟨Nat.prime_of_mem_primeFactors hs.1, hs.2⟩
  have hfac (T : Finset ℕ) (hT : T ∈ S.powerset) :
      (∏ p ∈ T, p).primeFactors = T :=
    Nat.primeFactors_prod (fun p hp => (hpFacts T hT p hp).1)
  have hsum : (∑ T ∈ S.powerset, ∏ p ∈ T, f p) =
      ∑ d ∈ D, ∏ p ∈ d.primeFactors, f p := by
    refine Finset.sum_bij (fun T _ => ∏ p ∈ T, p) ?_ ?_ ?_ ?_
    · intro T hT
      let d := ∏ p ∈ T, p
      have hd : d ∣ m :=
        (Finset.prod_dvd_prod_of_subset _ _ _
          (fun p hp => (mem_filter.mp ((mem_powerset.mp hT) hp)).1)).trans
          (Nat.prod_primeFactors_dvd m)
      have hd0 : 0 < d := prod_pos fun p hp => (hpFacts T hT p hp).1.pos
      have hsq : Squarefree d := by
        have h := Nat.squarefree_prod_primeFactors d
        rw [show d.primeFactors = T from hfac T hT] at h
        exact h
      have hc : d.Coprime 6 := Nat.coprime_prod_left_iff.mpr fun p hp => by
        have ⟨hpr, h5⟩ := hpFacts T hT p hp
        apply hpr.coprime_iff_not_dvd.mpr
        intro hdvd
        have h6 := Nat.le_of_dvd (show 0 < 6 by decide) hdvd
        interval_cases p <;> first | exact (by decide : ¬ 5 ∣ 6) hdvd | exact (by decide : ¬ Nat.Prime 6) hpr
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hd0, (Nat.le_of_dvd hm hd).trans hmX⟩,
        hd, hsq, hc⟩
    · intro A hA B hB hEq
      have h := congrArg Nat.primeFactors hEq
      simpa only [hfac A hA, hfac B hB] using h
    · intro d hd
      rcases (mem_filter.mp hd).2 with ⟨hdvd, hsq, hc⟩
      refine ⟨d.primeFactors, mem_powerset.mpr ?_, Nat.prod_primeFactors_of_squarefree hsq⟩
      intro p hp
      exact mem_filter.mpr ⟨Nat.primeFactors_mono hdvd hm.ne' hp,
        prime_ge_five_of_coprime hc hp⟩
    · intro T hT
      rw [hfac T hT]
  have hD : (∑ d ∈ D, ∏ p ∈ d.primeFactors, f p) =
      ∑ d ∈ Icc 1 X, if d ∣ m then coeff d else 0 := by
    unfold D
    rw [sum_filter]
    apply sum_congr rfl
    intro d _
    by_cases h : d ∣ m <;> by_cases ha : admissible d <;> simp [h, ha, coeff, f]
  change 2*twinConstant * (∏ p ∈ P, g p) = _
  rw [hSep, hP, hsum, hD]



private def weighted (K : ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Ico K (2*K), (F (6*k) - F (6*k+2)/2 - F (6*k+4)/2)

private def residueSum (K d j : ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Ico K (2*K), if d ∣ 6*k+j then F (6*k+j) else 0

private lemma residue_blocks (K d j : ℕ) (hd : 0 < d) (hc : d.Coprime 6) (F : ℕ → ℝ) :
    ∃ r : ℕ, r < d ∧
      residueSum K d j F =
        (∑ b ∈ range (K/d), F (6*(K+b*d+r)+j)) +
        (if K/d*d+r < K then F (6*(K+K/d*d+r)+j) else 0) := by
  let f (r : Fin d) : Fin d := ⟨HMod.hMod (6*(K+r.val)+j) d, Nat.mod_lt _ hd⟩
  have inj : Function.Injective f := by
    intro a b h
    have h1 : 6*(K+a.val)+j ≡ 6*(K+b.val)+j [MOD d] := congrArg Fin.val h
    have h2 := Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_right_cancel' j h1)
    have h3 := Nat.ModEq.add_left_cancel' K h2
    apply Fin.ext
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using h3
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective inj ⟨0,hd⟩
  let r := a.val
  have hr : r < d := a.isLt
  have hmod0 : HMod.hMod (6*(K+r)+j) d = 0 := congrArg Fin.val ha
  have htest (k : ℕ) (hk : K ≤ k) : d ∣ 6*k+j ↔ HMod.hMod (k-K) d = r := by
    have hk' : K+(k-K) = k := by omega
    have hdiv : d ∣ 6*k+j ↔ 6*k+j ≡ 6*(K+r)+j [MOD d] := by
      rw [Nat.ModEq, hmod0, Nat.dvd_iff_mod_eq_zero]
    rw [hdiv]
    constructor
    · intro h
      have h2 := Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_right_cancel' j h)
      rw [← hk'] at h2
      have h3 := Nat.ModEq.add_left_cancel' K h2
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hr] using h3
    · intro h
      have h1 : k-K ≡ r [MOD d] := by rwa [Nat.ModEq, Nat.mod_eq_of_lt hr]
      have h2 : k ≡ K+r [MOD d] := by simpa only [hk'] using h1.add_left K
      exact (h2.mul_left 6).add_right j
  refine ⟨r, hr, ?_⟩
  let Kset := (Ico K (2*K)).filter (fun k => HMod.hMod (k-K) d = r)
  have hfilter : residueSum K d j F = ∑ k ∈ Kset, F (6*k+j) := by
    unfold residueSum Kset
    rw [sum_filter]
    apply sum_congr rfl
    intro k hk
    by_cases h : d ∣ 6*k+j
    · simp [h, (htest k (mem_Ico.mp hk).1).1 h]
    · have hh : ¬HMod.hMod (k-K) d = r := fun hh => h ((htest k (mem_Ico.mp hk).1).2 hh)
      simp [h, hh]
  have hrec (k : ℕ) (hk : k ∈ Kset) : K+((k-K)/d)*d+r = k := by
    have h := Nat.div_add_mod (k-K) d
    rw [mul_comm d, (mem_filter.mp hk).2] at h
    have := (mem_Ico.mp (mem_filter.mp hk).1).1
    omega
  have hsum : (∑ k ∈ Kset, F (6*k+j)) =
      ∑ b ∈ range (K/d+1), if b*d+r < K then F (6*(K+b*d+r)+j) else 0 := by
    rw [← sum_filter]
    refine sum_bij (fun k _ => (k-K)/d) ?_ ?_ ?_ ?_
    · intro k hk
      have hi := mem_Ico.mp (mem_filter.mp hk).1
      have hle := Nat.div_le_div_right (c := d) (show k-K ≤ K by omega)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by have := hrec k hk; omega⟩
    · intro a ha b hb h
      have h1 := hrec a ha
      have h2 := hrec b hb
      rw [h] at h1
      omega
    · intro b hb
      have hhi := (mem_filter.mp hb).2
      have hv : K+b*d+r-K = r + b*d := by omega
      refine ⟨K+b*d+r, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · rw [hv, Nat.mul_comm b d, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      · rw [hv, Nat.mul_comm b d, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hr, zero_add]
    · intro k hk
      rw [hrec k hk]
  rw [hfilter, hsum, sum_range_succ]
  congr 1
  apply sum_congr rfl
  intro b hb
  have hbd := Nat.mul_le_mul_right d (show b+1 ≤ K/d by
    have := mem_range.mp hb
    omega)
  rw [add_mul, one_mul] at hbd
  simp [show b*d+r < K by have := Nat.div_mul_le_self K d; omega]

private lemma residue_difference (K d j : ℕ) (hd : 0 < d) (hc : d.Coprime 6)
    (hj : j ≤ 4) (F : ℕ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hF : ∀ m, 0 ≤ F m ∧ F m ≤ (12*K : ℝ))
    (hLip : ∀ m n : ℕ, |F m - F n| ≤ L*|(m : ℝ)-n|) :
    |residueSum K d 0 F - residueSum K d j F| ≤ (10*L+12)*(K : ℝ) := by
  obtain ⟨r, hr, h₀⟩ := residue_blocks K d 0 hd hc F
  obtain ⟨s, hs, h₁⟩ := residue_blocks K d j hd hc F
  rw [h₀,h₁]
  let Q := range (K/d)
  let A (b : ℕ) := F (6*(K+b*d+r)+0)
  let B (b : ℕ) := F (6*(K+b*d+s)+j)
  let T := if K/d*d+r < K then A (K/d) else 0
  let U := if K/d*d+s < K then B (K/d) else 0
  change |((∑ b ∈ Q, A b)+T)-((∑ b ∈ Q, B b)+U)| ≤ _
  rw [show (∑ b ∈ Q, A b)+T-((∑ b ∈ Q, B b)+U) =
      ((∑ b ∈ Q, A b)-(∑ b ∈ Q, B b))+(T-U) by ring]
  have hpoint (b : ℕ) : |A b - B b| ≤ 10*L*(d : ℝ) := by
    have hr' : (r : ℝ) ≤ d := by exact_mod_cast hr.le
    have hs' : (s : ℝ) ≤ d := by exact_mod_cast hs.le
    have hj' : (j : ℝ) ≤ 4 := by exact_mod_cast hj
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    unfold A B
    apply (hLip _ _).trans
    rw [show 10*L*(d : ℝ) = L*(10*(d : ℝ)) by ring]
    apply mul_le_mul_of_nonneg_left _ hL
    push_cast
    apply abs_le.mpr
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) s,
      Nat.cast_nonneg (α := ℝ) j]
  have hsum : |(∑ b ∈ Q, A b)-(∑ b ∈ Q, B b)| ≤ 10*L*(K : ℝ) := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ b ∈ Q, |A b-B b| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b ∈ Q, 10*L*(d : ℝ) := sum_le_sum (fun b _ => hpoint b)
      _ = 10*L*(((K/d)*d : ℕ) : ℝ) := by simp [Q, mul_assoc, mul_left_comm, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.div_mul_le_self K d)
        (by positivity)
  have hT : 0 ≤ T ∧ T ≤ 12*(K : ℝ) := by
    unfold T A
    split
    · exact hF _
    · exact ⟨le_rfl, by positivity⟩
  have hU : 0 ≤ U ∧ U ≤ 12*(K : ℝ) := by
    unfold U B
    split
    · exact hF _
    · exact ⟨le_rfl, by positivity⟩
  have htail : |T-U| ≤ 12*(K : ℝ) := abs_le.mpr ⟨by linarith [hT.1,hU.2], by linarith [hU.1,hT.2]⟩
  exact (abs_add_le _ _).trans (by linarith)

private lemma sum_coeff_le (X : ℕ) :
    (∑ d ∈ Icc 1 X, coeff d) ≤ 2*Real.sqrt (X : ℝ) := by
  calc
    _ ≤ ∑ d ∈ Icc 1 X, 1/Real.sqrt (d : ℝ) :=
      sum_le_sum fun d hd => coeff_sqrt_le d (mem_Icc.mp hd).1
    _ = ∑ n ∈ range X, 1/Real.sqrt ((n+1 : ℕ) : ℝ) := by
      rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
      simp [add_comm]
    _ ≤ ∑ n ∈ range X, 2*(Real.sqrt ((n+1 : ℕ) : ℝ)-Real.sqrt (n : ℝ)) := by
      apply sum_le_sum
      intro n _
      have hb : 0 < (((n+1 : ℕ) : ℝ)) := by positivity
      rw [div_le_iff₀ (Real.sqrt_pos.2 hb)]
      push_cast
      have h1 := Real.sq_sqrt (show 0 ≤ (n : ℝ)+1 by positivity)
      have h2 := Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)
      nlinarith [sq_nonneg (Real.sqrt ((n : ℝ)+1)-Real.sqrt (n : ℝ))]
    _ = _ := by
      rw [← mul_sum, Finset.sum_range_sub (fun i : ℕ => Real.sqrt (i : ℝ))]
      simp

private lemma weighted_series (K : ℕ) (F : ℕ → ℝ) :
    weighted K (fun m => singular m * F m) =
      2*twinConstant * (∑ d ∈ Icc 1 (12*K), coeff d *
        (2*residueSum K d 0 F - residueSum K d 2 F/2 - residueSum K d 4 F/2)) := by
  let D := Icc 1 (12*K)
  let G (d m : ℕ) : ℝ := if d ∣ m then threeFactor m * F m else 0
  have expand (k : ℕ) (hk : k ∈ Ico K (2*K)) (j : ℕ) (hj : j ≤ 4) :
      singular (6*k+j)*F (6*k+j) =
        2*twinConstant * ∑ d ∈ D, coeff d * G d (6*k+j) := by
    have hk' := mem_Ico.mp hk
    have hrew :
        (∑ d ∈ D, if d ∣ 6*k+j then coeff d else 0) *
          (threeFactor (6*k+j) * F (6*k+j)) =
          ∑ d ∈ D, coeff d * G d (6*k+j) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro d _
      by_cases hd : d ∣ 6*k+j <;> simp [G, hd]
    rw [singular_expand (12*K) (6*k+j) (by omega) (by omega), ← hrew]
    ring
  have step :
      weighted K (fun m => singular m*F m) =
        weighted K (fun m => 2*twinConstant * ∑ d ∈ D, coeff d*G d m) := by
    unfold weighted
    apply sum_congr rfl
    intro k hk
    dsimp only
    have ez := expand k hk 0 (by omega)
    simp only [add_zero] at ez
    rw [ez, expand k hk 2 (by omega), expand k hk 4 (by omega)]
  have hres (d : ℕ) : weighted K (G d) =
      2*residueSum K d 0 F - residueSum K d 2 F/2 - residueSum K d 4 F/2 := by
    unfold weighted residueSum
    simp only [mul_sum, sum_sub_distrib, div_eq_mul_inv]
    rw [← sum_mul, ← sum_mul]
    congr 1
    · congr 1
      · apply sum_congr rfl
        intro k _
        simp only [G, threeFactor, add_zero]
        have h : 3 ∣ 6*k := by omega
        split <;> simp_all
      · congr 1
        apply sum_congr rfl
        intro k _
        have h : ¬3 ∣ 6*k+2 := by omega
        simp [G, threeFactor, h]
    · congr 1
      apply sum_congr rfl
      intro k _
      have h : ¬3 ∣ 6*k+4 := by omega
      simp [G, threeFactor, h]
  rw [step]
  simp_rw [← hres]
  unfold weighted
  simp only [mul_sum, mul_sub]
  erw [sum_comm (s := D) (t := Ico K (2*K))]
  congr 1
  funext k
  simp only [div_eq_mul_inv, sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  ring

private lemma weighted_lower (w : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hw : ∀ u, 0 ≤ w u ∧ w u ≤ 1)
    (hw1 : ∀ u : ℝ, 1/8 ≤ u → u ≤ 7/8 → w u = 1)
    (hLip : ∀ (X : ℕ), 0 < X → ∀ m n : ℕ, |iw w X m - iw w X n| ≤ L*|(m : ℝ)-n|)
    (hTwin : 0 ≤ twinConstant) (K : ℕ) (hK : 0 < K)
    (hSize : 3*L+2 ≤ (K : ℝ)) (hTail : 48*(10*L+12)^2 ≤ (K : ℝ)) :
    2*twinConstant*(K : ℝ)^2 ≤ weighted K (fun m => singular m * iw w (12*K) m) := by
  classical
  let X := 12*K
  let F := iw w X
  let B := 10*L+12
  let D := Icc 1 X
  let R (d : ℕ) : ℝ := 2*residueSum K d 0 F - residueSum K d 2 F/2 - residueSum K d 4 F/2
  have hp : 0 < (K : ℝ) := by exact_mod_cast hK
  have hx : 0 < X := by dsimp [X]; omega
  have hB : 0 < B := by dsimp [B]; positivity
  have hF (m : ℕ) : 0 ≤ F m ∧ F m ≤ (12*K : ℝ) := by
    exact ⟨iw_nonneg w hw X m, by simpa [F, X, Nat.cast_mul] using iw_le w hw X m⟩
  have hR (d : ℕ) (hd : d ∈ D) (ha : admissible d) : -(B*(K : ℝ)) ≤ R d := by
    have hd0 := (mem_Icc.mp hd).1
    have h₂ := (abs_le.mp (residue_difference K d 2 hd0 ha.2 (by decide) F L hL hF (hLip X hx))).1
    have h₄ := (abs_le.mp (residue_difference K d 4 hd0 ha.2 (by decide) F L hL hF (hLip X hx))).1
    have h₀ : 0 ≤ residueSum K d 0 F := sum_nonneg fun k _ => by split; exact (hF _).1; exact le_rfl
    change _ ≤ 2*residueSum K d 0 F - residueSum K d 2 F/2 - residueSum K d 4 F/2
    dsimp [B]
    linarith
  have head : 2*(K : ℝ)^2 ≤ R 1 := by
    have hpoint (k : ℕ) (hk : k ∈ Ico K (2*K)) :
        2*(K : ℝ) ≤ 2*F (6*k) - F (6*k+2)/2 - F (6*k+4)/2 := by
      have hi := mem_Ico.mp hk
      have hi' : (K : ℝ) ≤ k := by exact_mod_cast hi.1
      have h0 := iw_lower w hw hw1 X (6*k) (by dsimp [X]; omega)
        (by dsimp [X]; omega) (by dsimp [X]; omega)
      have h₂ := (abs_le.mp (hLip X hx (6*k) (6*k+2))).1
      have h₄ := (abs_le.mp (hLip X hx (6*k) (6*k+4))).1
      norm_num [Nat.cast_add, Nat.cast_mul, X] at h0 h₂ h₄
      change _ ≤ 2*iw w X (6*k) - iw w X (6*k+2)/2 - iw w X (6*k+4)/2
      linarith
    have he : R 1 = ∑ k ∈ Ico K (2*K), (2*F (6*k) - F (6*k+2)/2 - F (6*k+4)/2) := by
      unfold R residueSum
      simp only [one_dvd, ite_true, add_zero, mul_sum, sum_sub_distrib, div_eq_mul_inv, sum_mul]
    rw [he]
    calc
      _ = ∑ _k ∈ Ico K (2*K), 2*(K : ℝ) := by
        simp [Nat.card_Ico, show 2*K-K=K by omega]
        ring
      _ ≤ _ := sum_le_sum hpoint
  let T := D.erase 1
  have h1 : 1 ∈ D := mem_Icc.mpr ⟨le_rfl, by omega⟩
  have htail : -(B*(K : ℝ)) * (∑ d ∈ T, coeff d) ≤ ∑ d ∈ T, coeff d * R d := by
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    by_cases ha : admissible d
    · rw [mul_comm (-(B*(K : ℝ)))]
      exact mul_le_mul_of_nonneg_left (hR d (mem_of_mem_erase hd) ha) (coeff_nonneg d)
    · simp [coeff, ha]
  have hs : (∑ d ∈ T, coeff d) ≤ 2*Real.sqrt (X : ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun d _ _ => coeff_nonneg d)).trans
      (sum_coeff_le X)
  have hSqrt : Real.sqrt (X : ℝ) ≤ (K : ℝ)/(2*B) := by
    rw [Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ (by positivity)]
    push_cast [X]
    have hh := mul_le_mul_of_nonneg_right hTail hp.le
    change 48*B^2*(K : ℝ) ≤ (K : ℝ)*(K : ℝ) at hh
    nlinarith
  have herr : (B*(K : ℝ)) * (2*Real.sqrt (X : ℝ)) ≤ (K : ℝ)^2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*B)).mp hSqrt
    have h' := mul_le_mul_of_nonneg_right h hp.le
    linarith only [show (B*(K : ℝ))*(2*Real.sqrt (X : ℝ)) ≤ _ by convert h' using 1; ring]
  have hterms : (K : ℝ)^2 ≤ ∑ d ∈ D, coeff d * R d := by
    rw [← Finset.add_sum_erase D (fun d => coeff d*R d) h1, coeff_one, one_mul]
    have hb := mul_le_mul_of_nonpos_left hs (neg_nonpos.mpr (mul_nonneg hB.le hp.le))
    linarith
  rw [weighted_series K F]
  exact mul_le_mul_of_nonneg_left hterms (by positivity)


/- Positivity of the twin-prime product from Conjectures.TwinPrimes.PositiveProduct (Apache-2.0). -/
private lemma twinConstant_pos : 0 < twinConstant := by
  unfold twinConstant
  let a : ℕ → ℝ := fun p => if p.Prime ∧ 2 < p then 1/((p:ℝ)-1)^2 else 0
  have hf_eq : (fun p : ℕ => if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1)
      = fun p : ℕ => 1 - a p := by
    funext p
    by_cases h : p.Prime ∧ 2 < p <;> simp [a, h]
  rw [hf_eq]
  have hpos : ∀ p : ℕ, 0 < 1 - a p := by
    intro p
    simp only [a]
    by_cases h : p.Prime ∧ 2 < p
    · rw [ite_eq_left h]
      have hp3 : (3:ℝ) ≤ (p:ℝ) := by
        have hp : 3 ≤ p := by have := h.2; omega
        exact_mod_cast hp
      have hbig : (1:ℝ) < ((p:ℝ)-1)^2 := by nlinarith
      have hlt : 1/((p:ℝ)-1)^2 < 1 := by
        rw [div_lt_one (by nlinarith)]
        exact hbig
      linarith
    · rw [ite_eq_right h]
      norm_num
  have ha_nonneg : ∀ p : ℕ, 0 ≤ a p := by
    intro p
    simp only [a]
    by_cases h : p.Prime ∧ 2 < p
    · rw [ite_eq_left h]; positivity
    · simp [h]
  have ha_le : ∀ p : ℕ, a p ≤ 4/((p:ℝ)^2) := by
    intro p
    simp only [a]
    by_cases h : p.Prime ∧ 2 < p
    · rw [ite_eq_left h]
      have hp3 : (3:ℝ) ≤ (p:ℝ) := by
        have hp : 3 ≤ p := by have := h.2; omega
        exact_mod_cast hp
      have hden1 : (0:ℝ) < ((p:ℝ)-1)^2 := by nlinarith
      have hden2 : (0:ℝ) < ((p:ℝ)^2) := by positivity
      rw [div_le_div_iff₀ hden1 hden2]
      nlinarith
    · rw [ite_eq_right h]
      positivity
  have hg : Summable (fun p : ℕ => 4/((p:ℝ)^2)) := by
    have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num : (1:ℕ) < 2)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h.mul_left 4
  have hsum_a : Summable a := Summable.of_nonneg_of_le ha_nonneg ha_le hg
  have hlog : Summable (fun p : ℕ => Real.log (1 - a p)) := by
    have hneg : Summable (fun p : ℕ => -a p) := hsum_a.neg
    have := Real.summable_log_one_add_of_summable hneg
    simpa [sub_eq_add_neg] using this
  have h := Real.rexp_tsum_eq_tprod (f := fun p : ℕ => 1 - a p) hpos hlog
  rw [← h]
  exact Real.exp_pos _


private def majorArcs (X : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (X : ℝ) ^ (1/4 : ℝ) ∧
    a < q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (X : ℝ) ^ (1/4 : ℝ) / ((q : ℝ) * (X : ℝ))}

private def arcIntegral (A : Set ℝ) (w : ℝ → ℝ) (X m : ℕ) : ℂ :=
  ∫ u in (0:ℝ)..1, A.indicator (fun t => (sw w X t)^2 * osc m t) u

private lemma integral_weighted_bound (K : ℕ) (w : ℝ → ℝ) (A : Set ℝ)
    (hw : ∀ u, 0 ≤ w u ∧ w u ≤ 1) (hA : MeasurableSet A) :
    |weighted K (fun m => (arcIntegral A w (12*K) m).re)| ≤
      30*((12*K : ℕ) : ℝ) * Real.log (((12*K : ℕ) : ℝ))^2 := by
  let X := 12*K
  let F (m : ℕ) : ℝ → ℂ := A.indicator (fun t => (sw w X t)^2 * osc m t)
  let J : ℝ → ℂ := A.indicator (fun t => (sw w X t)^2 * kernel K t)
  have hSw : Continuous (sw w X) := by unfold sw; fun_prop
  have hOsc (m : ℕ) : Continuous (osc m) := by unfold osc; fun_prop
  have hKernel : Continuous (kernel K) := by unfold kernel osc; fun_prop
  have hInt (f : ℝ → ℂ) (hf : Continuous f) :
      IntervalIntegrable (A.indicator f) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact ((hf.integrableOn_Icc (a := 0) (b := 1)).mono_set Set.Ioc_subset_Icc_self).indicator hA
  have hf (m : ℕ) : IntervalIntegrable (F m) volume 0 1 :=
    hInt _ ((hSw.pow 2).mul (hOsc m))
  have hj : IntervalIntegrable J volume 0 1 := hInt _ ((hSw.pow 2).mul hKernel)
  have hpoint :
      (fun u => ∑ k ∈ Ico K (2*K), (F (6*k) u - F (6*k+2) u/2 - F (6*k+4) u/2)) = J := by
    funext u
    by_cases hu : u ∈ A
    · simp only [F, J, Set.indicator_of_mem hu, kernel, mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    · simp [F, J, Set.indicator_of_notMem hu]
  have hterm (k : ℕ) :
      IntervalIntegrable (fun u => F (6*k) u - F (6*k+2) u/2 - F (6*k+4) u/2)
        volume 0 1 :=
    ((hf _).sub ((hf _).div_const 2)).sub ((hf _).div_const 2)
  have hsum :
      (∫ u in (0:ℝ)..1, J u) =
        ∑ k ∈ Ico K (2*K),
          (arcIntegral A w X (6*k) - arcIntegral A w X (6*k+2)/2 -
            arcIntegral A w X (6*k+4)/2) := by
    rw [← hpoint, intervalIntegral.integral_finsetSum (fun k _ => hterm k)]
    apply sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_sub ((hf _).sub ((hf _).div_const 2)) ((hf _).div_const 2),
      intervalIntegral.integral_sub (hf _) ((hf _).div_const 2),
      intervalIntegral.integral_div, intervalIntegral.integral_div]
    rfl
  have hre :
      weighted K (fun m => (arcIntegral A w X m).re) = (∫ u in (0:ℝ)..1, J u).re := by
    rw [hsum, Complex.re_sum]
    unfold weighted
    apply sum_congr rfl
    intro k _
    have hdiv (z : ℂ) : (z/2).re = z.re/2 := by
      simpa only [Complex.ofReal_ofNat] using Complex.div_ofReal_re z (2 : ℝ)
    simp only [Complex.sub_re, hdiv]
  change |weighted K (fun m => (arcIntegral A w X m).re)| ≤ _
  rw [hre]
  have hmon (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
      ‖J u‖ ≤ 30*‖sw w X u‖^2 := by
    by_cases hm : u ∈ A
    · simp only [J, Set.indicator_of_mem hm, norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_left (kernel_bound K u hu) (sq_nonneg _)).trans_eq (mul_comm _ _)
    · simp [J, Set.indicator_of_notMem hm]
  have hnorm : IntervalIntegrable (fun u => 30*‖sw w X u‖^2) volume 0 1 :=
    (continuous_const.mul (hSw.norm.pow 2)).intervalIntegrable _ _
  calc
    _ ≤ ‖∫ u in (0:ℝ)..1, J u‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ u in (0:ℝ)..1, ‖J u‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ u in (0:ℝ)..1, 30*‖sw w X u‖^2 :=
      intervalIntegral.integral_mono_on zero_le_one hj.norm hnorm hmon
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (parseval w hw X) (by norm_num : (0:ℝ) ≤ 30)).trans_eq (by ring)

private lemma weighted_error (K : ℕ) (F G : ℕ → ℝ) (E : ℝ)
    (h : ∀ k ∈ Ico K (2*K), ∀ j : ℕ, (j = 0 ∨ j = 2 ∨ j = 4) → |F (6*k+j)-G (6*k+j)| ≤ E) :
    weighted K G ≤ weighted K F + 2*(K : ℝ)*E := by
  have he : weighted K F - weighted K G = weighted K (fun m => F m - G m) := by
    unfold weighted
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  have hb : |weighted K (fun m => F m - G m)| ≤ 2*(K : ℝ)*E := by
    unfold weighted
    dsimp only
    calc
      _ ≤ ∑ k ∈ Ico K (2*K), |F (6*k)-G (6*k)-(F (6*k+2)-G (6*k+2))/2-
          (F (6*k+4)-G (6*k+4))/2| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Ico K (2*K), 2*E := by
        apply sum_le_sum
        intro k hk
        have h₀ := h k hk 0 (Or.inl rfl)
        rw [add_zero] at h₀
        have h₂ := h k hk 2 (Or.inr (Or.inl rfl))
        have h₄ := h k hk 4 (Or.inr (Or.inr rfl))
        apply (abs_sub _ _).trans
        apply (add_le_add_left (abs_sub _ _) _).trans
        simp only [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        linarith
      _ = _ := by
        simp [Nat.card_Ico, show 2*K-K=K by omega]
        ring
  have hlo := (abs_le.mp hb).1
  rw [← he] at hlo
  linarith

private lemma main (w : ℝ → ℝ) (hd : ContDiff ℝ 1 w)
    (hw : ∀ u, 0 ≤ w u ∧ w u ≤ 1) (hs : ∀ u, w u ≠ 0 → 0 < u ∧ u < 1)
    (hw1 : ∀ u : ℝ, 1/8 ≤ u → u ≤ 7/8 → w u = 1)
    (c : ℝ) (hc : 0 < c) (C : ℝ) (hC : 0 < C) (X₀ : ℕ)
    (h : ∀ X : ℕ, X₀ ≤ X → ∀ m : ℕ, Even m → (X : ℝ)/2 ≤ (m : ℝ) → (m : ℝ) ≤ X →
      |(arcIntegral (majorArcs X) w X m).re - singular m * iw w X m| ≤ C * (X : ℝ)^(1-c)) :
    False := by
  obtain ⟨L,hL,hLip⟩ := iw_lipschitz w hd hw hs
  have hTwin := twinConstant_pos
  obtain ⟨B₁,hB₁⟩ := Filter.eventually_atTop.mp
    ((Real.isLittleO_pow_log_id_atTop (n := 2)).bound (show 0 < twinConstant/6000 by positivity))
  have hpow : ∀ᶠ x : ℝ in Filter.atTop, x^(-c) < twinConstant/(200*C) :=
    (tendsto_rpow_neg_atTop hc).eventually (gt_mem_nhds (by positivity))
  obtain ⟨B₂,hB₂⟩ := Filter.eventually_atTop.mp hpow
  let B := max (max B₁ B₂) (max (3*L+2) (48*(10*L+12)^2))
  let K := max (max X₀ 1) ⌈B⌉₊
  let X := 12*K
  let x := (X : ℝ)
  have hK : 0 < K := lt_of_lt_of_le Nat.zero_lt_one
    ((le_max_right X₀ 1).trans (le_max_left _ _))
  have hpos : 0 < (K : ℝ) := by exact_mod_cast hK
  have hxEq : x = 12*(K : ℝ) := by dsimp [x,X]; push_cast; rfl
  have hx : 0 < x := by rw [hxEq]; positivity
  have hBK : B ≤ (K : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast le_max_right (max X₀ 1) ⌈B⌉₊)
  have hxK : (K : ℝ) ≤ x := by rw [hxEq]; linarith
  have hBx := hBK.trans hxK
  have hX₀ : X₀ ≤ X := by
    have := (le_max_left X₀ 1).trans (le_max_left (max X₀ 1) ⌈B⌉₊)
    dsimp [X]
    omega
  have hlog := hB₁ x ((le_max_left B₁ B₂).trans ((le_max_left _ _).trans hBx))
  change ‖Real.log x ^ 2‖ ≤ (twinConstant/6000)*‖x‖ at hlog
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hx.le] at hlog
  have hpowBound := hB₂ x ((le_max_right B₁ B₂).trans ((le_max_left _ _).trans hBx))
  have hpowLe : x^(1-c) ≤ (twinConstant/(200*C))*x := by
    rw [show 1-c = 1+(-c) by ring, Real.rpow_add hx, Real.rpow_one, mul_comm x]
    exact mul_le_mul_of_nonneg_right hpowBound.le hx.le
  let A := majorArcs X
  have hA : MeasurableSet A := arcs_measurable (x^(1/4 : ℝ)) x
  let F (m : ℕ) := (arcIntegral A w X m).re
  let G (m : ℕ) := singular m * iw w X m
  have hErr : ∀ k ∈ Ico K (2*K), ∀ j : ℕ, (j = 0 ∨ j = 2 ∨ j = 4) → |F (6*k+j)-G (6*k+j)| ≤ C*x^(1-c) := by
    intro k hk j hj
    have hi := mem_Ico.mp hk
    have hEven : Even (6*k+j) := by
      rcases hj with rfl | rfl | rfl <;> rw [even_iff_two_dvd] <;> omega
    have hj' : j ≤ 4 := by rcases hj with rfl | rfl | rfl <;> decide
    have hlow : X ≤ 2*(6*k+j) := by dsimp [X]; omega
    have hhigh : 6*k+j ≤ X := by dsimp [X]; omega
    have hlowr : x ≤ 2*((6*k+j : ℕ) : ℝ) := by
      change (X : ℝ) ≤ _
      exact_mod_cast hlow
    exact h X hX₀ _ hEven (by linarith) (by exact_mod_cast hhigh)
  have hSize : 3*L+2 ≤ (K : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hBK)
  have hTail : 48*(10*L+12)^2 ≤ (K : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hBK)
  have hLower : 2*twinConstant*(K : ℝ)^2 ≤ weighted K G :=
    weighted_lower w L hL hw hw1 hLip hTwin.le K hK hSize hTail
  have hF : |weighted K F| ≤ 30*x*Real.log x^2 := integral_weighted_bound K w A hw hA
  have hFsmall : 30*x*Real.log x^2 ≤ twinConstant*x^2/200 := by
    exact (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 30*x)).trans_eq (by ring)
  have hEsmall : 2*(K : ℝ)*(C*x^(1-c)) ≤ twinConstant*x^2/1200 := by
    calc
      _ ≤ 2*(K : ℝ)*(C*((twinConstant/(200*C))*x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpowLe hC.le) (by positivity)
      _ = _ := by
        rw [hxEq]
        field_simp [hC.ne']
        ring
  have hUpper := weighted_error K F G (C*x^(1-c)) hErr
  have hLhs := (le_abs_self (weighted K F)).trans (hF.trans hFsmall)
  have hTotal : 2*twinConstant*(K : ℝ)^2 ≤ twinConstant*x^2/200 + twinConstant*x^2/1200 := by
    linarith only [hLower,hUpper,hLhs,hEsmall]
  rw [hxEq] at hTotal
  have hPositive : 0 < twinConstant*(K : ℝ)^2 := by positivity
  nlinarith only [hTotal,hPositive]


end SmoothedMajorArcRefute

theorem Conjectures.Cuts.Refuted071fbedcce8f2517f37e046 : ¬ (by
  classical
  exact ∀ Θ : ℝ, 1 / 2 ≤ Θ → Θ < 1 →
    (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (z : ℂ), 0 < z.re → z.re < 1 → DirichletCharacter.LFunction χ z = 0 → z.re ≤ Θ) →
    ∃ w : ℝ → ℝ,
      (∀ j : ℕ, ContDiff ℝ j w) ∧
      (∀ u : ℝ, 0 ≤ w u ∧ w u ≤ 1) ∧
      (∀ u : ℝ, w u ≠ 0 → 0 < u ∧ u < 1) ∧
      (∀ u : ℝ, 1 / 8 ≤ u → u ≤ 7 / 8 → w u = 1) ∧
      (∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ ∀ j : ℕ, ∀ v : ℝ, |iteratedDeriv j (fun t : ℝ => w (Real.exp t)) v| ≤ C₀ * C₁ ^ j * ((Nat.factorial j : ℝ) ^ 2)) ∧
      ∀ κ : ℝ, 0 < κ → κ < 9 / 20 → ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ m : ℕ, Even m → (X : ℝ) / 2 ≤ (m : ℝ) → (m : ℝ) ≤ (X : ℝ) →
        let arcs : Set ℝ := {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (X : ℝ) ^ κ ∧ a < q ∧ Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (X : ℝ) ^ κ / ((q : ℝ) * (X : ℝ))}
        let Sw := fun u : ℝ => ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, ((Real.log (p : ℝ) : ℂ) * (w ((p : ℝ) / (X : ℝ)) : ℂ) * Complex.exp (((2 * Real.pi * (p : ℝ) * u : ℝ) : ℂ) * Complex.I))
        let Iw := ∑ r ∈ Finset.Icc 1 X, w ((r : ℝ) / (X : ℝ)) * w (((m - r : ℕ) : ℝ) / (X : ℝ))
        let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
        let SSm := 2 * C₂ * ∏ p ∈ m.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
        |(intervalIntegral (fun t : ℝ => arcs.indicator (fun u : ℝ => (Sw u) ^ 2 * Complex.exp (((-(m : ℝ) * u : ℝ) : ℂ) * Complex.I)) t) 0 1 MeasureTheory.volume).re - SSm * Iw| ≤ C * (X : ℝ) ^ (1 - c)) := by
  intro h
  obtain ⟨w, hd, hw, hs, hw1, -, hκ⟩ := h (1 / 2) le_rfl (by norm_num)
    (fun Q _ χ z h0 h1 hz => (LFunction_eq_zero_re Q χ z h0 h1 hz).le)
  obtain ⟨c, hc, C, hC, X₀, hX⟩ := hκ (1 / 4) (by norm_num) (by norm_num)
  exact SmoothedMajorArcRefute.main w (hd 1) hw hs hw1 c hc C hC X₀ hX
