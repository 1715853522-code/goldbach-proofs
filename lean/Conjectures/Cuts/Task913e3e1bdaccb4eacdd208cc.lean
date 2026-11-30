import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184

namespace Goldbach913

open Finset MeasureTheory Real Set
open scoped Interval
open ArithmeticFunction (vonMangoldt)

noncomputable def psiPrimitive (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, Chebyshev.psi t - t

theorem psiIntegral (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => Chebyshev.psi t - t) volume a b :=
  Chebyshev.psi_mono.intervalIntegrable.sub (continuous_id.intervalIntegrable a b)

private theorem integral_psi_nat (n : ℕ) :
    (∫ t in (0 : ℝ)..(n : ℝ), Chebyshev.psi t) =
      ∑ k ∈ Finset.Ioo 0 n, vonMangoldt k * ((n : ℝ) - k) := by
  classical
  let f (k : ℕ) := (Set.Ici (k : ℝ)).indicator (fun _ => vonMangoldt k)
  have hn : (0 : ℝ) ≤ n := by positivity
  have hs (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) ↑n) :
      Chebyshev.psi t = ∑ k ∈ Finset.Icc 1 n, f k t := by
    rw [Set.uIcc_of_le hn] at ht
    have hIcc : Finset.Icc (1 : ℕ) ⌊t⌋₊ = Finset.Ioc 0 ⌊t⌋₊ := by
      simpa using Finset.Icc_succ_left_eq_Ioc (0 : ℕ) ⌊t⌋₊
    rw [Chebyshev.psi, ← hIcc]
    have hfloor : ⌊t⌋₊ ≤ n := by
      exact_mod_cast (Nat.floor_le (show (0 : ℝ) ≤ t from ht.1)).trans ht.2
    have heq : Finset.Icc 1 ⌊t⌋₊ = (Finset.Icc 1 n).filter (fun (k : ℕ) => (k : ℝ) ≤ t) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_filter, ← Nat.le_floor_iff ht.1]
      omega
    rw [heq, Finset.sum_filter]
    simp only [f, Set.indicator_apply, Set.mem_Ici]
  have hint (k : ℕ) : IntervalIntegrable (f k) volume 0 (n : ℝ) := by
    have hconst : IntervalIntegrable (fun _ : ℝ => vonMangoldt k) volume 0 (n : ℝ) :=
      intervalIntegrable_const
    refine hconst.mono_fun (measurable_const.indicator measurableSet_Ici).aestronglyMeasurable ?_
    filter_upwards with t
    by_cases ht : (k : ℝ) ≤ t <;> simp [f, ht]
  rw [intervalIntegral.integral_congr hs, intervalIntegral.integral_finsetSum (fun k _ => hint k)]
  have ht (k : ℕ) (hk : k ∈ Finset.Icc 1 n) :
      (∫ t in (0 : ℝ)..↑n, f k t) = vonMangoldt k * ((n : ℝ) - k) := by
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk₂
    have heq : Set.Ici (k : ℝ) ∩ Set.Ioc (0 : ℝ) (n : ℝ) = Set.Icc (k : ℝ) n := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
      constructor
      · rintro ⟨hl, -, hu⟩
        exact ⟨hl, hu⟩
      · rintro ⟨hl, hu⟩
        exact ⟨hl, hk0.trans_le hl, hu⟩
    rw [intervalIntegral.integral_of_le hn]
    unfold f
    rw [MeasureTheory.integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, heq]
    rw [MeasureTheory.integral_const, measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hkn), smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl ht]
  by_cases hn0 : n = 0
  · subst n
    simp
  · have hsets : Finset.Icc 1 n = insert n (Finset.Ioo 0 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]
      omega
    rw [hsets, Finset.sum_insert (by simp)]
    simp

open Complex SchoenfeldRH SchoenfeldRH.Explicit

private theorem nontrivial_sum_bound (hRH : RiemannHypothesis) {x : ℝ} (hx : 1 ≤ x)
    (hs : Summable (fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
      (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x 1 ρ)) :
    ‖∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) *
      pairE x 1 ρ‖ ≤ (Real.sqrt x + 1) / 20 := by
  have hx0 : 0 < x := by linarith
  have hp (ρ : {ρ : ℂ // riemannXi ρ = 0}) :
      ‖(analyticOrderNatAt riemannXi ρ : ℂ) * pairE x 1 ρ‖ ≤
        (Real.sqrt x + 1) * ((analyticOrderNatAt riemannXi ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
    have hρ := riemannXi_zero_re_of_RH hRH ρ.2
    have hρpos : 0 < ‖(ρ : ℂ)‖ := norm_pos_iff.mpr (riemannXi_zero_ne_zero ρ.2)
    have hnum : ‖(x : ℂ) ^ (ρ : ℂ) - (x : ℂ) ^ (-(1 : ℂ))‖ ≤ Real.sqrt x + 1 := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, hρ, Real.sqrt_eq_rpow]
      · rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
        exact Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
    have hden : ‖(ρ : ℂ)‖ ≤ ‖(ρ : ℂ) + 1‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm,
        Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero, hρ]
      linarith
    unfold pairE
    simp only [Complex.ofReal_one, norm_mul, Complex.norm_natCast, one_mul, norm_div]
    calc
      _ ≤ (analyticOrderNatAt riemannXi ρ : ℝ) *
          ((Real.sqrt x + 1) / (‖(ρ : ℂ)‖ * ‖(ρ : ℂ)‖)) := by
        gcongr
      _ = _ := by rw [pow_two]; ring
  calc
    _ ≤ ∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
          ‖(analyticOrderNatAt riemannXi ρ : ℂ) * pairE x 1 ρ‖ :=
      norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (Real.sqrt x + 1) *
        ((analyticOrderNatAt riemannXi ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) :=
      Summable.tsum_le_tsum hp hs.norm ((summable_zero_inv_norm_sq hRH).mul_left _)
    _ ≤ _ := by
      rw [tsum_mul_left]
      exact (mul_le_mul_of_nonneg_left (tsum_zero_inv_norm_sq_le hRH) (by positivity)).trans_eq (by ring)

private theorem trivial_sum_bound {x : ℝ} (hx : 1 ≤ x)
    (hs : Summable (fun k : ℕ => pairE x 1 (trivZero k))) :
    ‖∑' k : ℕ, pairE x 1 (trivZero k)‖ ≤ 6 := by
  have hx0 : 0 < x := by linarith
  have hp (k : ℕ) : ‖pairE x 1 (trivZero k)‖ ≤ 2 * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    have hnum : ‖(x : ℂ) ^ trivZero k - (x : ℂ) ^ (-(1 : ℂ))‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
        trivZero_re]
      have h₁ := Real.rpow_le_one_of_one_le_of_nonpos hx
        (show -(2 * ((k : ℝ) + 1)) ≤ 0 by linarith only [Nat.cast_nonneg (α := ℝ) k])
      have h₂ := Real.rpow_le_one_of_one_le_of_nonpos hx
        (show (-(1 : ℂ)).re ≤ 0 by norm_num)
      linarith
    have hden' : ‖trivZero k + 1‖ = 2 * (k : ℝ) + 1 := by
      have heq : trivZero k + 1 = ((-(2 * (k : ℝ) + 1) : ℝ) : ℂ) := by
        simp only [trivZero, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul,
          Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one]
        ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    have hden : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ ‖trivZero k‖ * ‖trivZero k + 1‖ := by
      rw [norm_trivZero, hden']
      push_cast
      nlinarith only [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]
    unfold pairE
    simp only [Complex.ofReal_one, one_mul, norm_div, norm_mul]
    rw [← div_eq_mul_one_div]
    exact div_le_div₀ (by norm_num) hnum (by positivity) hden
  let b := fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2
  have hb : Summable b := hasSum_zeta_two.summable
  have hs' : Summable (fun k : ℕ => b (k + 1)) := (summable_nat_add_iff 1).2 hb
  have he : (∑' k : ℕ, b (k + 1)) = Real.pi ^ 2 / 6 := by
    have h := hb.sum_add_tsum_nat_add 1
    rw [show ∑' k, b k = Real.pi ^ 2 / 6 from hasSum_zeta_two.tsum_eq] at h
    simpa [b] using h
  calc
    _ ≤ ∑' k : ℕ, ‖pairE x 1 (trivZero k)‖ := norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' k : ℕ, 2 * b (k + 1) := Summable.tsum_le_tsum hp hs.norm (hs'.mul_left _)
    _ ≤ _ := by
      rw [tsum_mul_left, he]
      nlinarith only [Real.pi_pos, Real.pi_lt_four, sq_nonneg (Real.pi - 4),
        mul_nonneg Real.pi_pos.le (sub_nonneg.mpr Real.pi_lt_four.le)]

private theorem psiPrimitive_nat (hRH : RiemannHypothesis) (n : ℕ) (hn : 1000 ≤ n) :
    |psiPrimitive n| ≤ ((n : ℝ) * Real.sqrt n) / 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hne (k : ℕ) : trivZero k + (1 : ℝ) ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    rw [Complex.add_re, trivZero_re, Complex.ofReal_re, Complex.zero_re] at h'
    linarith only [h', Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨hZs, hTs, hE⟩ := explicit_formula_mu n (by omega) 1 (Or.inl (by norm_num)) hne
  have hZ := nontrivial_sum_bound hRH hn1 hZs
  have hT := trivial_sum_bound hn1 hTs
  let s : ℝ := ∑ k ∈ Finset.Ioo 0 n, vonMangoldt k * (1 - (k : ℝ) / n)
  have hs : |s - (n : ℝ) / 2| ≤ (Real.sqrt n + 1) / 20 + 9 := by
    have hmain : pairE (n : ℝ) 1 1 = ((n : ℂ) - (n : ℂ)⁻¹) / 2 := by
      simp [pairE, Complex.cpow_neg, Complex.cpow_one]
      norm_num
    simp only [Real.rpow_one, Real.rpow_neg_one, hmain] at hE
    have he := congrArg Complex.re hE
    have hmain_re : (((n : ℂ) - (n : ℂ)⁻¹) / 2).re =
        ((n : ℝ) - (n : ℝ)⁻¹) / 2 := by
      simp only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_sub,
        ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_re]
    simp only [Complex.sub_re, Complex.ofReal_re, ← Complex.ofReal_mul, hmain_re] at he
    change s = _ at he
    have hi : 0 ≤ (n : ℝ)⁻¹ ∧ (n : ℝ)⁻¹ ≤ 1 := ⟨by positivity, inv_le_one_of_one_le₀ hn1⟩
    have hl : 0 ≤ Real.log (2 * Real.pi) ∧ Real.log (2 * Real.pi) ≤ 2 :=
      ⟨log_two_pi_nonneg, log_two_pi_le_two⟩
    have hc : 0 ≤ Real.log (2 * Real.pi) * (1 - (n : ℝ)⁻¹) ∧
        Real.log (2 * Real.pi) * (1 - (n : ℝ)⁻¹) ≤ 2 := by
      constructor
      · exact mul_nonneg hl.1 (by linarith [hi.2])
      · exact (mul_le_of_le_one_right hl.1 (by linarith [hi.1])).trans hl.2
    have hzR := abs_le.mp ((Complex.abs_re_le_norm _).trans hZ)
    have htR := abs_le.mp ((Complex.abs_re_le_norm _).trans hT)
    rw [abs_le]
    constructor <;> linarith only [he, hc.1, hc.2, hi.1, hi.2, hzR.1, hzR.2, htR.1, htR.2]
  have he : psiPrimitive n = (n : ℝ) * (s - (n : ℝ) / 2) := by
    unfold psiPrimitive s
    have hid : IntervalIntegrable (fun t : ℝ => t) volume 0 (n : ℝ) :=
      continuous_id.intervalIntegrable 0 (n : ℝ)
    rw [intervalIntegral.integral_sub Chebyshev.psi_mono.intervalIntegrable hid, integral_psi_nat,
      integral_id, mul_sub, Finset.mul_sum]
    norm_num
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    field_simp
    ring
  have hsq : (30 : ℝ) ≤ Real.sqrt n := (Real.le_sqrt (by norm_num) hn0.le).2
    (by exact_mod_cast (by omega : 900 ≤ n))
  rw [he, abs_mul, abs_of_pos hn0]
  calc
    _ ≤ (n : ℝ) * ((Real.sqrt n + 1) / 20 + 9) :=
      mul_le_mul_of_nonneg_left hs hn0.le
    _ ≤ (n : ℝ) * (Real.sqrt n / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hn0.le
    _ = _ := by ring

theorem psiPrimitive_bound (hRH : RiemannHypothesis) {t : ℝ} (ht : (10 : ℝ) ^ (15 : ℕ) ≤ t) :
    |psiPrimitive t| ≤ t * Real.sqrt t := by
  let n := ⌊t⌋₊
  have ht0 : 0 ≤ t := (by norm_num : (0 : ℝ) ≤ 10 ^ (15 : ℕ)).trans ht
  have hnt : (n : ℝ) ≤ t := Nat.floor_le ht0
  have hnear : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
  have hn : 1000 ≤ n := (Nat.le_floor_iff ht0).2 ((by norm_num : (1000 : ℝ) ≤ 10 ^ (15 : ℕ)).trans ht)
  have hb : psiPrimitive t = psiPrimitive n + ∫ u in (n : ℝ)..t, Chebyshev.psi u - u := by
    symm
    exact intervalIntegral.integral_add_adjacent_intervals (psiIntegral 0 n) (psiIntegral n t)
  have herr : |∫ u in (n : ℝ)..t, Chebyshev.psi u - u| ≤ 6 * t := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 6 * t) fun u hu => ?_).trans ?_
    · rw [Set.uIoc_of_le hnt] at hu
      have hu0 : 0 ≤ u := (Nat.cast_nonneg n).trans hu.1.le
      have hpsi := Chebyshev.psi_le_const_mul_self hu0
      have hl : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
        norm_num only [Nat.cast_ofNat]
        linarith only [Real.log_two_lt_d9]
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · linarith only [Chebyshev.psi_nonneg u, hu.2, ht0]
      · nlinarith only [hpsi, mul_le_mul_of_nonneg_right hl hu0, hu0, hu.2]
    · rw [abs_of_nonneg (sub_nonneg.mpr hnt)]
      nlinarith only [mul_le_mul_of_nonneg_left (show t - (n : ℝ) ≤ 1 by linarith) (by positivity : 0 ≤ 6 * t)]
  have hs : (12 : ℝ) ≤ Real.sqrt t := (Real.le_sqrt (by norm_num) ht0).2
    ((by norm_num : (12 : ℝ) ^ 2 ≤ 10 ^ (15 : ℕ)).trans ht)
  have hmain : ((n : ℝ) * Real.sqrt n) / 2 ≤ t * Real.sqrt t / 2 := by
    gcongr
  rw [hb]
  calc
    _ ≤ |psiPrimitive n| + |∫ u in (n : ℝ)..t, Chebyshev.psi u - u| := abs_add_le _ _
    _ ≤ t * Real.sqrt t / 2 + 6 * t := add_le_add ((psiPrimitive_nat hRH n hn).trans hmain) herr
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hs ht0]

end Goldbach913

namespace Goldbach913

open Real Set

private noncomputable def logBudget (L : ℝ) : ℝ :=
  (L ^ 2 / 24 + 32) * Real.exp (-L / 2) + L * Real.exp (-L)

private theorem logBudget_antitone : AntitoneOn logBudget (Ici (1 : ℝ)) := by
  have hd (L : ℝ) : HasDerivAt logBudget
      (Real.exp (-L / 2) * (L / 12 - L ^ 2 / 48 - 16) +
        Real.exp (-L) * (1 - L)) L := by
    have h₁ := ((hasDerivAt_pow 2 L).div_const (24 : ℝ)).add_const 32
    have h₂ := (((hasDerivAt_id L).neg).div_const (2 : ℝ)).exp
    have h₃ := ((hasDerivAt_id L).neg).exp
    change HasDerivAt (fun x : ℝ => Real.exp (-x / 2))
      (Real.exp (-L / 2) * (-1 / 2)) L at h₂
    change HasDerivAt (fun x : ℝ => Real.exp (-x))
      (Real.exp (-L) * -1) L at h₃
    convert (h₁.mul h₂).add ((hasDerivAt_id L).mul h₃) using 1
    · rfl
    · simp only [id_eq]
      ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici 1)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
  intro x hx
  rw [interior_Ici, mem_Ioi] at hx
  rw [(hd x).deriv]
  apply add_nonpos
  · exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by
      nlinarith only [sq_nonneg (x - 2)])
  · exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)

private theorem budget_value {x : ℝ} (hx : 0 < x) :
    logBudget (Real.log x) =
      ((Real.log x) ^ 2 / 24 + 32) / Real.sqrt x + Real.log x / x := by
  have hs : Real.exp (Real.log x / 2) = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
    congr 1
    ring
  unfold logBudget
  rw [show -Real.log x / 2 = -(Real.log x / 2) by ring,
    Real.exp_neg, Real.exp_neg, hs, Real.exp_log hx]
  ring

theorem budget {x : ℝ} (hx : (10 : ℝ) ^ (15 : ℕ) ≤ x) :
    ((Real.log x) ^ 2 / 24 + 32) / Real.sqrt x + Real.log x / x ≤ 2964e-9 := by
  let b : ℝ := 10 ^ (15 : ℕ)
  have hb : 0 < b := by norm_num [b]
  have hx0 := hb.trans_le hx
  have hbn : (1 : ℝ) ≤ Real.log b := (Real.le_log_iff_exp_le hb).2
    (Real.exp_one_lt_d9.le.trans (by norm_num [b]))
  have hlog : Real.log b ≤ Real.log x := Real.log_le_log hb hx
  rw [← budget_value hx0]
  refine (logBudget_antitone hbn (hbn.trans hlog) hlog).trans ?_
  rw [budget_value hb]
  have hLb : Real.log b ≤ 35 := by
    have ht : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [show b = (10 : ℝ) ^ (15 : ℕ) from rfl, Real.log_pow, ht]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hsb : (30000000 : ℝ) ≤ Real.sqrt b := by
    rw [Real.le_sqrt (by norm_num) hb.le]
    norm_num [b]
  calc
    _ ≤ (35 ^ 2 / 24 + 32) / (30000000 : ℝ) + 35 / b := by
      gcongr
    _ ≤ _ := by norm_num [b]

end Goldbach913

namespace Goldbach913

open Filter MeasureTheory Real Set
open scoped Interval
open GoldbachMertensSum (g)

private noncomputable def kernelDerivativeMagnitude (t : ℝ) : ℝ :=
  (2 * (Real.log t) ^ 2 + 3 * Real.log t + 2) / (t ^ 3 * (Real.log t) ^ 3)

theorem log_ge_one {a : ℝ} (ha : (10 : ℝ) ^ (15 : ℕ) ≤ a) :
    1 ≤ Real.log a := by
  have hpos : 0 < a := (by norm_num : (0 : ℝ) < 10 ^ (15 : ℕ)).trans_le ha
  exact (Real.le_log_iff_exp_le hpos).2
    (Real.exp_one_lt_d9.le.trans ((show (2.7182818286 : ℝ) ≤ 10 ^ (15 : ℕ) by norm_num).trans ha))

theorem g_nonneg {x : ℝ} (hx : 1 < x) : 0 ≤ g x := by
  have hl := Real.log_pos hx
  unfold g
  positivity

private theorem kernel_derivative {t : ℝ} (ht : 1 < t) :
    HasDerivAt g (-kernelDerivativeMagnitude t) t := by
  have h0 : 0 < t := by linarith
  have hlog : 0 < Real.log t := Real.log_pos ht
  have hl := Real.hasDerivAt_log h0.ne'
  have hb : HasDerivAt (fun x : ℝ => x ^ 2 * (Real.log x) ^ 2)
      (2 * t * (Real.log t) ^ 2 + t ^ 2 * (2 * Real.log t * t⁻¹)) t := by
    convert (((hasDerivAt_id t).pow 2).mul (hl.pow 2)) using 1
    · rfl
    · simp
  have h := (hl.add_const 1).div hb (by positivity)
  convert h using 1
  · rfl
  · unfold kernelDerivativeMagnitude
    field_simp [h0.ne', hlog.ne']
    ring

private theorem kernel_AC {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval g a b := by
  apply ContDiffOn.absolutelyContinuousOnInterval
  intro t ht
  rw [Set.uIcc_of_le hab] at ht
  have h1 : 1 < t := ha.trans_le ht.1
  have ht0 : 0 < t := by linarith
  have hL := Real.log_pos h1
  have hl : ContDiffAt ℝ 1 Real.log t := Real.contDiffAt_log.mpr ht0.ne'
  have hd : ContDiffAt ℝ 1 (fun t : ℝ => t ^ 2 * (Real.log t) ^ 2) t :=
    (contDiffAt_id.pow 2).mul (hl.pow 2)
  exact ((hl.add contDiffAt_const).div hd (by positivity)).contDiffWithinAt

private theorem psi_add_integral (a : ℝ) :
    psiPrimitive = fun t => psiPrimitive a + ∫ u in a..t, Chebyshev.psi u - u := by
  funext t
  exact (intervalIntegral.integral_add_adjacent_intervals (psiIntegral 0 a) (psiIntegral a t)).symm

private theorem psi_AC (a b : ℝ) : AbsolutelyContinuousOnInterval psiPrimitive a b := by
  rw [psi_add_integral a]
  exact (contDiff_const.contDiffOn.absolutelyContinuousOnInterval :
    AbsolutelyContinuousOnInterval (fun _ => psiPrimitive a) a b).add
    ((psiIntegral a b).absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp))

private theorem signed_integration_by_parts {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∫ t in a..b, (Chebyshev.psi t - t) * g t) =
      psiPrimitive b * g b - psiPrimitive a * g a +
        ∫ t in a..b, psiPrimitive t * kernelDerivativeMagnitude t := by
  have hre := psi_add_integral a
  have hF := psi_AC a b
  have hG := kernel_AC ha hab
  have hFd : ∀ᵐ t, t ∈ Set.uIcc a b → deriv psiPrimitive t = Chebyshev.psi t - t := by
    filter_upwards [(psiIntegral a b).ae_hasDerivAt_integral] with t ht hmem
    rw [hre]
    change deriv ((fun _ : ℝ => psiPrimitive a) + (fun x => ∫ u in a..x, Chebyshev.psi u - u)) t = _
    simpa only [zero_add] using
      ((hasDerivAt_const t (psiPrimitive a)).add (ht hmem a (by simp))).deriv
  have hleft : (∫ t in a..b, deriv psiPrimitive t * g t) =
      ∫ t in a..b, (Chebyshev.psi t - t) * g t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hFd] with t ht hmem
    rw [ht (Set.uIoc_subset_uIcc hmem)]
  have hright : (∫ t in a..b, psiPrimitive t * deriv g t) =
      -(∫ t in a..b, psiPrimitive t * kernelDerivativeMagnitude t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    change psiPrimitive t * deriv g t = -(psiPrimitive t * kernelDerivativeMagnitude t)
    rw [(kernel_derivative (ha.trans_le ht.1)).deriv, mul_neg]
  have hparts := hF.integral_deriv_mul_eq_sub hG
  rw [intervalIntegral.integral_add (hF.intervalIntegrable_deriv.mul_continuousOn hG.continuousOn)
    (hG.intervalIntegrable_deriv.continuousOn_mul hF.continuousOn), hleft, hright] at hparts
  linarith only [hparts]

theorem signed_integral_bound (Fbound : ∀ t ≥ (10 : ℝ) ^ (15 : ℕ),
    |psiPrimitive t| ≤ t * Real.sqrt t) {a b : ℝ} (ha : (10 : ℝ) ^ (15 : ℕ) ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, (Chebyshev.psi t - t) * g t) ≤ 18 / (Real.sqrt a * Real.log a) := by
  have ha1 : 1 < a := (by norm_num : (1 : ℝ) < 10 ^ (15 : ℕ)).trans_le ha
  have ha0 : 0 < a := by linarith
  have hLa : 0 < Real.log a := Real.log_pos ha1
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hp (t : ℝ) (ht : a ≤ t) : 0 < t ∧ 1 ≤ Real.log t ∧ Real.log a ≤ Real.log t :=
    ⟨ha0.trans_le ht, log_ge_one (ha.trans ht), Real.log_le_log ha0 ht⟩
  have hg (t : ℝ) (ht : a ≤ t) : g t ≤ 2 / (t ^ 2 * Real.log a) := by
    obtain ⟨ht0, hL, hLaLt⟩ := hp t ht
    have hL0 : 0 < Real.log t := hLa.trans_le hLaLt
    unfold g
    calc
      _ ≤ (2 * Real.log t) / (t ^ 2 * (Real.log t) ^ 2) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 2 / (t ^ 2 * Real.log t) := by field_simp
      _ ≤ _ := by gcongr
  have hK (t : ℝ) (ht : a ≤ t) :
      0 ≤ kernelDerivativeMagnitude t ∧ kernelDerivativeMagnitude t ≤ 7 / (t ^ 3 * Real.log a) := by
    obtain ⟨ht0, hL, hLaLt⟩ := hp t ht
    have hL0 : 0 < Real.log t := hLa.trans_le hLaLt
    unfold kernelDerivativeMagnitude
    constructor
    · positivity
    calc
      _ ≤ (7 * (Real.log t) ^ 2) / (t ^ 3 * (Real.log t) ^ 3) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith only [hL, sq_nonneg (Real.log t - 1)]
      _ = 7 / (t ^ 3 * Real.log t) := by field_simp
      _ ≤ _ := by gcongr
  have hend (t : ℝ) (ht : a ≤ t) :
      |psiPrimitive t * g t| ≤ 2 / (Real.sqrt a * Real.log a) := by
    have ht0 := ha0.trans_le ht
    have hst := Real.sqrt_pos.mpr ht0
    have hg0 := g_nonneg (ha1.trans_le ht)
    rw [abs_mul, abs_of_nonneg hg0]
    calc
      _ ≤ (t * Real.sqrt t) * (2 / (t ^ 2 * Real.log a)) :=
        mul_le_mul (Fbound t (ha.trans ht)) (hg t ht) hg0 (by positivity)
      _ = 2 / (Real.sqrt t * Real.log a) := by
        field_simp
        nlinarith only [Real.sq_sqrt ht0.le]
      _ ≤ _ := by gcongr
  have hzero : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    exact fun h => ha0.not_ge h.1
  let p (t : ℝ) := (7 / Real.log a) * t ^ (-(3 / 2) : ℝ)
  have hpi : IntervalIntegrable p volume a b :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inr hzero)).const_mul _
  have hF := (psi_AC a b).continuousOn
  have hKc : ContinuousOn kernelDerivativeMagnitude (Set.uIcc a b) := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    obtain ⟨ht0, hL, hL'⟩ := hp t ht.1
    have hLt := hLa.trans_le hL'
    have hc := Real.continuousAt_log ht0.ne'
    have hd : ContinuousAt (fun x : ℝ => x ^ 3 * (Real.log x) ^ 3) t :=
      (continuousAt_id.pow 3).mul (hc.pow 3)
    exact (((((hc.pow 2).const_mul 2).add (hc.const_mul 3)).add_const 2).div
      hd (by positivity)).continuousWithinAt
  have hmono : (∫ t in a..b, psiPrimitive t * kernelDerivativeMagnitude t) ≤
      ∫ t in a..b, p t := by
    apply intervalIntegral.integral_mono_on hab ((hF.mul hKc).intervalIntegrable) hpi
    intro t ht
    have ht0 := ha0.trans_le ht.1
    have hst := Real.sqrt_pos.mpr ht0
    obtain ⟨hk0, hk⟩ := hK t ht.1
    calc
      _ ≤ (t * Real.sqrt t) * (7 / (t ^ 3 * Real.log a)) :=
        mul_le_mul ((le_abs_self _).trans (Fbound t (ha.trans ht.1))) hk hk0 (by positivity)
      _ = p t := by
        unfold p
        rw [Real.rpow_neg ht0.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add ht0, Real.rpow_one, ← Real.sqrt_eq_rpow]
        field_simp
        nlinarith only [Real.sq_sqrt ht0.le]
  have htail : (∫ t in a..b, p t) ≤ 14 / (Real.sqrt a * Real.log a) := by
    unfold p
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨(by norm_num : -(3 / 2 : ℝ) ≠ -1), hzero⟩),
      show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg (ha0.trans_le hab).le, Real.rpow_neg ha0.le, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow]
    have hbi : 0 ≤ (Real.sqrt b)⁻¹ := by positivity
    calc
      _ ≤ (7 / Real.log a) * ((Real.sqrt a)⁻¹ * 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [hbi]) (by positivity)
      _ = _ := by ring
  rw [signed_integration_by_parts ha1 hab]
  have hbEnd := (abs_le.mp (hend b hab)).2
  have haEnd := (abs_le.mp (hend a le_rfl)).1
  have htail' := hmono.trans htail
  simp only [div_eq_mul_inv] at hbEnd haEnd htail' ⊢
  linarith only [hbEnd, haEnd, htail']

end Goldbach913

namespace Goldbach913

open Filter Finset MeasureTheory Real Set Topology Asymptotics
open scoped Interval
open GoldbachMertensSum (w g)
open MertensLowerTransfer (primeSum strictSum mertensConstant)

private theorem log_four_le_two : Real.log 4 ≤ 2 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [Real.log_two_lt_d9]

private theorem theta_lower (hRH : RiemannHypothesis) {a : ℝ}
    (ha : (10 : ℝ) ^ (15 : ℕ) ≤ a) :
    -(Real.sqrt a * ((Real.log a) ^ 2 / 24 + 14)) ≤ Chebyshev.theta a - a := by
  have ha2 : 2 ≤ a := (by norm_num : (2 : ℝ) ≤ 10 ^ (15 : ℕ)).trans ha
  have h0 : 0 < a := by linarith
  have hsize : (30000 : ℝ) ≤ a := (by norm_num : (30000 : ℝ) ≤ 10 ^ (15 : ℕ)).trans ha
  have hpsi := (SchoenfeldRH.schoenfeld_large_of_RH hRH a hsize).le
  have hψ : |Chebyshev.psi a - a| ≤ Real.sqrt a * ((Real.log a) ^ 2 / 24) := by
    refine hpsi.trans ?_
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith [Real.pi_gt_three])
  have hp := Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound ha2
  have hlog : Real.log a ≤ 6 * a ^ (1 / 6 : ℝ) := by
    have he := Real.add_one_le_exp (Real.log a / 6)
    rw [Real.rpow_def_of_pos h0, mul_one_div]
    linarith only [he]
  have hpp : Chebyshev.psi a - Chebyshev.theta a ≤ 14 * Real.sqrt a := by
    calc
      _ ≤ Real.log 4 * Real.sqrt a + 2 * a ^ (1 / 3 : ℝ) * Real.log a := hp.2
      _ ≤ 2 * Real.sqrt a + (2 * a ^ (1 / 3 : ℝ)) * (6 * a ^ (1 / 6 : ℝ)) := by
        have h₁ := mul_le_mul_of_nonneg_right log_four_le_two (Real.sqrt_nonneg a)
        have h₂ := mul_le_mul_of_nonneg_left hlog
          (show 0 ≤ (2 : ℝ) * a ^ (1 / 3 : ℝ) by positivity)
        linarith only [h₁, h₂]
      _ = _ := by
        have hab : a ^ (1 / 3 : ℝ) * a ^ (1 / 6 : ℝ) = Real.sqrt a := by
          rw [← Real.rpow_add h0, Real.sqrt_eq_rpow]
          norm_num
        calc
          _ = 2 * Real.sqrt a + 12 * (a ^ (1 / 3 : ℝ) * a ^ (1 / 6 : ℝ)) := by ring
          _ = _ := by rw [hab]; ring
  linarith only [(abs_le.mp hψ).1, hpp, mul_add (Real.sqrt a) ((Real.log a) ^ 2 / 24) 14]

private theorem theta_eq : GoldbachMertensSum.theta = Chebyshev.theta := by
  funext t
  exact Conjectures.Goldbach.ExplicitPsiSubTheta_aux.theta_sum_eq_chebyshev t

private theorem difference_primeSum {a b : ℝ} (hab : a ≤ b) :
    (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p) = primeSum b - primeSum a := by
  unfold primeSum
  have heq : (Finset.Ioc 0 ⌊b⌋₊).filter Nat.Prime =
      (Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime ∪ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    rw [← Finset.filter_union, Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono hab)]
  have hd := (Finset.Ioc_disjoint_Ioc_of_le (le_refl ⌊a⌋₊)).mono
    (Finset.filter_subset Nat.Prime (Finset.Ioc 0 ⌊a⌋₊))
    (Finset.filter_subset Nat.Prime (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊))
  rw [heq, Finset.sum_union hd]
  ring

private theorem abel_error {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    Mertens.E₂p b - Mertens.E₂p a =
      (Chebyshev.theta b - b) * w b - (Chebyshev.theta a - a) * w a +
        ∫ t in a..b, (Chebyshev.theta t - t) * g t := by
  have hs := GoldbachMertensSum.abel_reciprocal_sum ha hab
  rw [theta_eq, difference_primeSum hab] at hs
  have hB := GoldbachMertensSmooth.baseline ha hab
  change b * w b - a * w a + (∫ t in a..b, t * g t) =
    Real.log (Real.log b) - Real.log (Real.log a) at hB
  have hθ := GoldbachMertensSum.theta_mul_g_integrable ha hab
  rw [theta_eq] at hθ
  have ht := GoldbachMertensSmooth.baseline_integrable ha hab
  change IntervalIntegrable (fun t => t * g t) volume a b at ht
  have hI := intervalIntegral.integral_sub hθ ht
  change primeSum b - Real.log (Real.log b) - Mertens.M -
    (primeSum a - Real.log (Real.log a) - Mertens.M) = _
  simp only [sub_mul, hI]
  linarith only [hs, hB]

private theorem theta_boundary_upper {b : ℝ} (hb : 1 < b) :
    (Chebyshev.theta b - b) * w b ≤ 6 / Real.log b := by
  have b0 : 0 < b := by linarith
  have l0 := Real.log_pos hb
  have hψ := Chebyshev.psi_le_const_mul_self b0.le
  have hθ : Chebyshev.theta b - b ≤ 6 * b := by
    nlinarith only [Chebyshev.theta_le_psi b, hψ, b0.le,
      mul_le_mul_of_nonneg_right log_four_le_two b0.le]
  calc
    _ ≤ (6 * b) * w b := mul_le_mul_of_nonneg_right hθ (by unfold w; positivity)
    _ = _ := by unfold w; field_simp

private theorem theta_boundary_lower (hRH : RiemannHypothesis) {a : ℝ}
    (ha : (10 : ℝ) ^ (15 : ℕ) ≤ a) :
    -(((Real.log a) ^ 2 / 24 + 14) / (Real.sqrt a * Real.log a)) ≤
      (Chebyshev.theta a - a) * w a := by
  have ha1 : 1 < a := (by norm_num : (1 : ℝ) < 10 ^ (15 : ℕ)).trans_le ha
  have ha0 : 0 < a := by linarith
  have hl := Real.log_pos ha1
  have hsq := Real.sqrt_pos.mpr ha0
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (theta_lower hRH ha) (by unfold w; positivity))
  apply le_of_eq
  unfold w
  field_simp
  nlinarith only [Real.sq_sqrt ha0.le]

private theorem mertens_error_lower (hRH : RiemannHypothesis)
    (hSigned : ∀ {a b : ℝ}, (10 : ℝ) ^ (15 : ℕ) ≤ a → a ≤ b →
      (∫ t in a..b, (Chebyshev.psi t - t) * g t) ≤ 18 / (Real.sqrt a * Real.log a))
    {a : ℝ} (ha : (10 : ℝ) ^ (15 : ℕ) ≤ a) :
    -(((Real.log a) ^ 2 / 24 + 32) / (Real.sqrt a * Real.log a)) ≤ Mertens.E₂p a := by
  have ha2 : 2 ≤ a := (by norm_num : (2 : ℝ) ≤ 10 ^ (15 : ℕ)).trans ha
  have htend : Tendsto (fun b : ℝ => Mertens.E₂p b - 6 / Real.log b) atTop (𝓝 0) := by
    have h₁ : Tendsto Mertens.E₂p atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'
    have h₂ : Tendsto (fun b : ℝ => 6 / Real.log b) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    simpa using h₁.sub h₂
  have hlim : 0 ≤ Mertens.E₂p a +
      ((Real.log a) ^ 2 / 24 + 32) / (Real.sqrt a * Real.log a) := by
    apply le_of_tendsto htend
    filter_upwards [eventually_ge_atTop a] with b hab
    have hI (f : ℝ → ℝ) (hf : Monotone f) :
        IntervalIntegrable (fun t => (f t - t) * g t) volume a b := by
      have hGc := GoldbachMertensSum.g_continuousOn (b := b) ha2
      rw [← Set.uIcc_of_le hab] at hGc
      exact ((hf.intervalIntegrable (a := a) (b := b)).sub
        (continuous_id.intervalIntegrable a b)).mul_continuousOn hGc
    have hmono : (∫ t in a..b, (Chebyshev.theta t - t) * g t) ≤
        ∫ t in a..b, (Chebyshev.psi t - t) * g t := by
      apply intervalIntegral.integral_mono_on hab
        (hI Chebyshev.theta Chebyshev.theta_mono) (hI Chebyshev.psi Chebyshev.psi_mono)
      intro t ht
      have ht1 : 1 < t := by linarith only [ha2, ht.1]
      have hg0 : 0 ≤ g t := by
        have hl := Real.log_pos ht1
        unfold g
        positivity
      exact mul_le_mul_of_nonneg_right (sub_le_sub_right (Chebyshev.theta_le_psi t) t) hg0
    have hInt := hmono.trans (hSigned ha hab)
    have hA := abel_error ha2 hab
    have hB := theta_boundary_upper (by linarith : 1 < b)
    have hC := theta_boundary_lower hRH ha
    have he : ((Real.log a) ^ 2 / 24 + 14) / (Real.sqrt a * Real.log a) +
        18 / (Real.sqrt a * Real.log a) =
          ((Real.log a) ^ 2 / 24 + 32) / (Real.sqrt a * Real.log a) := by ring
    linarith only [hA, hB, hC, hInt, he]
  linarith only [hlim]

theorem lower_at_nat (hRH : RiemannHypothesis)
    (hSigned : ∀ {a b : ℝ}, (10 : ℝ) ^ (15 : ℕ) ≤ a → a ≤ b →
      (∫ t in a..b, (Chebyshev.psi t - t) * g t) ≤ 18 / (Real.sqrt a * Real.log a))
    (hBudget : ∀ {a : ℝ}, (10 : ℝ) ^ (15 : ℕ) ≤ a →
      ((Real.log a) ^ 2 / 24 + 32) / Real.sqrt a + Real.log a / a ≤ 2964e-9)
    (n : ℕ) (hn : (10 : ℕ) ^ (15 : ℕ) < n) :
    Real.log (Real.log (n : ℝ)) + mertensConstant - 2964e-9 / Real.log (n : ℝ) ≤
      ∑ p ∈ Finset.range n with p.Prime, (1 : ℝ) / p := by
  let a : ℝ := n
  have ha : (10 : ℝ) ^ (15 : ℕ) ≤ a := by
    change (10 : ℝ) ^ (15 : ℕ) ≤ (n : ℝ)
    exact_mod_cast hn.le
  have ha1 : 1 < a := (by norm_num : (1 : ℝ) < 10 ^ (15 : ℕ)).trans_le ha
  have ha0 : 0 < a := by linarith
  have hl := Real.log_pos ha1
  have hE := mertens_error_lower hRH hSigned ha
  change _ ≤ primeSum a - Real.log (Real.log a) - Mertens.M at hE
  rw [← MertensLowerTransfer.constant_eq] at hE
  have hgap := (MertensLowerTransfer.strict_endpoints a ha0).2
  have hB := div_le_div_of_nonneg_right (hBudget ha) hl.le
  have he : (((Real.log a) ^ 2 / 24 + 32) / Real.sqrt a + Real.log a / a) / Real.log a =
      ((Real.log a) ^ 2 / 24 + 32) / (Real.sqrt a * Real.log a) + 1 / a := by
    rw [add_div, div_div, div_right_comm (Real.log a) a (Real.log a), div_self hl.ne']
  rw [he] at hB
  have hgoal : Real.log (Real.log a) + mertensConstant - 2964e-9 / Real.log a ≤ strictSum a := by
    linarith only [hE, hgap, hB]
  simpa [strictSum, a] using hgoal

end Goldbach913

namespace Goldbach913

open Complex Real

-- The functional equation argument follows Conjectures.Goldbach.RhSchoenfeldPsi.
private theorem schoenfeldRH_of_halfPlane
    (h : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) : RiemannHypothesis := by
  intro s hzero htriv hs1
  by_contra hre
  rcases lt_or_gt_of_ne hre with hlt | hgt
  swap
  · exact h s hgt hs1 hzero
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hzero
    norm_num at hzero
  have hw : 1 / 2 < (1 - s).re := by
    rw [sub_re, one_re]
    linarith
  have hw1 : 1 - s ≠ 1 := fun h0 => hs0 (by linear_combination -h0)
  have hwn : ∀ n : ℕ, 1 - s ≠ -n := by
    intro n h0
    have := congrArg re h0
    rw [neg_re, natCast_re] at this
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hfe := riemannZeta_one_sub hwn hw1
  rw [sub_sub_cancel, hzero] at hfe
  have hζ : riemannZeta (1 - s) ≠ 0 := h _ hw hw1
  have hΓ : Gamma (1 - s) ≠ 0 := Gamma_ne_zero hwn
  have hpow : (2 * (π : ℂ)) ^ (-(1 - s)) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h0 => mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) h0.1
  have hcos : cos (π * (1 - s) / 2) = 0 := by
    by_contra hc
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow) hΓ) hc) hζ hfe.symm
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 hcos
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hsk : s = -2 * (k : ℂ) := by
    have h3 : (π : ℂ) * (s + 2 * k) = 0 := by linear_combination -2 * hk
    have h4 := (mul_eq_zero.1 h3).resolve_left hπ
    linear_combination h4
  have hk1 : 1 ≤ k := by
    by_contra hk1
    have hk0 : k ≤ 0 := by omega
    rcases eq_or_lt_of_le hk0 with hk0 | hk0
    · exact hs0 (by simp [hsk, hk0])
    · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      have : s.re = -2 * (k : ℝ) := by simp [hsk]
      linarith
  refine htriv ⟨(k - 1).toNat, ?_⟩
  have hcast : (((k - 1).toNat : ℤ) : ℂ) = ((k - 1 : ℤ) : ℂ) := by
    rw [Int.toNat_of_nonneg (by omega)]
  rw [Int.cast_natCast] at hcast
  rw [hcast, hsk]
  push_cast
  ring

private theorem ordinary_RH : RiemannHypothesis := by
  apply schoenfeldRH_of_halfPlane
  intro s hs h1
  simpa only [DirichletCharacter.LFunction_modOne_eq] using
    (LFunction_ne_zero_of_half_lt_re 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr h1))

end Goldbach913

theorem Conjectures.Cuts.Task913e3e1bdaccb4eacdd208cc : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℕ), (10 : ℕ) ^ (15 : ℕ) < x2 → Real.log (Real.log ↑x2) + x1 - 2964e-9 / Real.log ↑x2 ≤ ∑ x4 ∈ Finset.range x2 with Nat.Prime x4, (1 : ℝ) / ↑x4) := by
  dsimp only
  intro n hn
  exact Goldbach913.lower_at_nat Goldbach913.ordinary_RH
    (fun ha hab => Goldbach913.signed_integral_bound
      (fun t ht => Goldbach913.psiPrimitive_bound Goldbach913.ordinary_RH ht) ha hab)
    Goldbach913.budget n hn
