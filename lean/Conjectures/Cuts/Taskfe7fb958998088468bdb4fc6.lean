import Main
import Conjectures.Goldbach.GmUnsmoothPsiAp

noncomputable section

namespace Taskfe7fb958Aux

open Real Complex Finset ArithmeticFunction
open Conjectures.Goldbach.GmUnsmoothPsiApAux

private lemma poly_log_div_sqrt_anti {A B C x₀ x : ℝ}
    (hx₀ : (10 : ℝ) ^ 12 ≤ x₀) (hx : x₀ ≤ x)
    (hA : 0.03 ≤ A) (hB_lo : -0.3 ≤ B) (hB_hi : B ≤ 0.2) (hC_lo : 0 ≤ C) (hC_hi : C ≤ 20) :
    (A * (Real.log x) ^ 3 + B * (Real.log x) ^ 2 + C * Real.log x) / Real.sqrt x ≤
    (A * (Real.log x₀) ^ 3 + B * (Real.log x₀) ^ 2 + C * Real.log x₀) / Real.sqrt x₀ := by
  have hx₀_pos : 0 < x₀ := by linarith
  let f : ℝ → ℝ := fun t =>
    (A * (Real.log t) ^ 3 + B * (Real.log t) ^ 2 + C * Real.log t) / Real.sqrt t
  have hlog_ge : ∀ t ∈ Set.Ici x₀, (27 : ℝ) ≤ Real.log t := by
    intro t ht
    have ht_ge : (10 : ℝ) ^ 12 ≤ t := le_trans hx₀ ht
    have h10 : (2.3 : ℝ) ≤ Real.log 10 := by
      have h := (logLo_le_log_le_logHi (n := 10) (by norm_num)).1
      have hd : (2300000 : ℕ) ≤ logLo 10 := by decide
      have hdR : (2300000 : ℝ) ≤ (logLo 10 : ℝ) := by exact_mod_cast hd
      linarith
    have h12 : (27 : ℝ) ≤ Real.log ((10 : ℝ) ^ 12) := by
      rw [Real.log_pow]
      push_cast
      linarith
    exact h12.trans (Real.log_le_log (by positivity) ht_ge)
  have hanti : AntitoneOn f (Set.Ici x₀) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici x₀)
    · intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hx₀_pos ht
      have hd_log : ContinuousAt Real.log t := Real.continuousAt_log ht_pos.ne'
      have hd_num : ContinuousAt (fun u => A * (Real.log u) ^ 3 + B * (Real.log u) ^ 2 + C * Real.log u) t :=
        ((continuousAt_const.mul (hd_log.pow 3)).add (continuousAt_const.mul (hd_log.pow 2))).add
          (continuousAt_const.mul hd_log)
      exact (hd_num.div (Real.continuous_sqrt.continuousAt) (Real.sqrt_pos.mpr ht_pos).ne').continuousWithinAt
    · intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hx₀_pos (interior_subset ht)
      have hd_log : DifferentiableAt ℝ Real.log t := Real.differentiableAt_log ht_pos.ne'
      have hd_num : DifferentiableAt ℝ (fun u => A * (Real.log u) ^ 3 + B * (Real.log u) ^ 2 + C * Real.log u) t :=
        (((differentiableAt_const A).mul (hd_log.pow 3)).add
          ((differentiableAt_const B).mul (hd_log.pow 2))).add
          ((differentiableAt_const C).mul hd_log)
      have hd_den : DifferentiableAt ℝ Real.sqrt t := (Real.hasDerivAt_sqrt ht_pos.ne').differentiableAt
      exact (hd_num.div hd_den (Real.sqrt_pos.mpr ht_pos).ne').differentiableWithinAt
    · intro t ht
      have ht_mem : t ∈ Set.Ici x₀ := interior_subset ht
      have ht_pos : 0 < t := lt_of_lt_of_le hx₀_pos ht_mem
      have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
      have hL : (27 : ℝ) ≤ Real.log t := hlog_ge t ht_mem
      have hd_log : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
      have hd_p3 : HasDerivAt (fun u => A * (Real.log u) ^ 3) (A * (3 * (Real.log t) ^ 2 * t⁻¹)) t := by
        simpa [mul_assoc] using (hd_log.pow 3).const_mul A
      have hd_p2 : HasDerivAt (fun u => B * (Real.log u) ^ 2) (B * (2 * Real.log t * t⁻¹)) t := by
        simpa [mul_assoc, pow_one] using (hd_log.pow 2).const_mul B
      have hd_p1 : HasDerivAt (fun u => C * Real.log u) (C * t⁻¹) t := hd_log.const_mul C
      have hd_num : HasDerivAt (fun u => A * (Real.log u) ^ 3 + B * (Real.log u) ^ 2 + C * Real.log u)
          (A * (3 * (Real.log t) ^ 2 * t⁻¹) + B * (2 * Real.log t * t⁻¹) + C * t⁻¹) t :=
        (hd_p3.add hd_p2).add hd_p1
      have hd_den : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := Real.hasDerivAt_sqrt ht_pos.ne'
      have hd_f : HasDerivAt f
          (((A * (3 * (Real.log t) ^ 2 * t⁻¹) + B * (2 * Real.log t * t⁻¹) + C * t⁻¹) * Real.sqrt t -
            (A * (Real.log t) ^ 3 + B * (Real.log t) ^ 2 + C * Real.log t) * (1 / (2 * Real.sqrt t))) /
            (Real.sqrt t) ^ 2) t := hd_num.div hd_den hst_pos.ne'
      rw [hd_f.deriv]
      have hnum_eq :
          (A * (3 * (Real.log t) ^ 2 * t⁻¹) + B * (2 * Real.log t * t⁻¹) + C * t⁻¹) * Real.sqrt t -
            (A * (Real.log t) ^ 3 + B * (Real.log t) ^ 2 + C * Real.log t) * (1 / (2 * Real.sqrt t)) =
          (-(A / 2) * (Real.log t) ^ 3 + (3 * A - B / 2) * (Real.log t) ^ 2 +
            (2 * B - C / 2) * Real.log t + C) / (t * Real.sqrt t) * (Real.sqrt t) ^ 2 := by
        have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
        field_simp [ht_pos.ne', hst_pos.ne']
        rw [hsq]
        ring
      rw [hnum_eq]
      have hpoly_neg :
          -(A / 2) * (Real.log t) ^ 3 + (3 * A - B / 2) * (Real.log t) ^ 2 +
            (2 * B - C / 2) * Real.log t + C ≤ 0 := by
        have hL2 : (0 : ℝ) ≤ (Real.log t) ^ 2 := sq_nonneg _
        have h1 : (3 - Real.log t / 2) ≤ -10.5 := by linarith only [hL]
        have h2 : A * (Real.log t) ^ 2 * (3 - Real.log t / 2) ≤ 0.03 * (Real.log t) ^ 2 * (-10.5) := by
          have ha : A * (Real.log t) ^ 2 * (3 - Real.log t / 2) ≤ A * (Real.log t) ^ 2 * (-10.5) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          have hb : A * (Real.log t) ^ 2 * (-10.5) ≤ 0.03 * (Real.log t) ^ 2 * (-10.5) := by
            nlinarith only [hA, hL2]
          exact ha.trans hb
        have h3 : -(B / 2) * (Real.log t) ^ 2 ≤ 0.15 * (Real.log t) ^ 2 := by nlinarith only [hB_lo, hL2]
        have h4 : (2 * B - C / 2) * Real.log t ≤ 0.4 * Real.log t := by nlinarith only [hB_hi, hC_lo, hL]
        have h5 : -0.165 * (Real.log t) ^ 2 + 0.4 * Real.log t + C ≤ 0 := by nlinarith only [hL, hC_hi]
        linarith only [h2, h3, h4, h5]
      have hden_pos : 0 < (Real.sqrt t) ^ 2 := sq_pos_of_pos hst_pos
      have hts_pos : 0 < t * Real.sqrt t := mul_pos ht_pos hst_pos
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hpoly_neg hts_pos.le) hden_pos.le)
        hden_pos.le
  exact hanti (Set.mem_Ici.mpr le_rfl) hx hx

private lemma log_cube_div_sqrt_anti {x₀ x : ℝ} (hx₀ : (10 : ℝ) ^ 12 ≤ x₀) (hx : x₀ ≤ x) :
    (Real.log x) ^ 3 / Real.sqrt x ≤ (Real.log x₀) ^ 3 / Real.sqrt x₀ := by
  simpa using poly_log_div_sqrt_anti (A := 1) (B := 0) (C := 0) hx₀ hx
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma log_bounds_small (n : ℕ) (hn : 1 ≤ n) (lo hi : ℕ)
    (hlo : lo ≤ logLo n) (hhi : logHi n ≤ hi) :
    (lo : ℝ) / 1000000 ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ (hi : ℝ) / 1000000 := by
  obtain ⟨h1, h2⟩ := logLo_le_log_le_logHi hn
  have hloR : (lo : ℝ) ≤ (logLo n : ℝ) := by exact_mod_cast hlo
  have hhiR : (logHi n : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi
  exact ⟨by linarith only [h1, hloR], by linarith only [h2, hhiR]⟩

private lemma log10_bounds : (2.30255 : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ (2.30260 : ℝ) := by
  obtain ⟨h1, h2⟩ := log_bounds_small 10 (by norm_num) 2302550 2302600 (by decide) (by decide)
  exact ⟨by linarith only [h1], by linarith only [h2]⟩

private lemma log1e12_bounds : (27.6306 : ℝ) ≤ Real.log ((10 : ℝ) ^ 12) ∧ Real.log ((10 : ℝ) ^ 12) ≤ (27.6312 : ℝ) := by
  rw [Real.log_pow]
  push_cast
  obtain ⟨h1, h2⟩ := log10_bounds
  exact ⟨by linarith only [h1], by linarith only [h2]⟩

private lemma log2_bounds : (0.6931 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (0.6932 : ℝ) := by
  obtain ⟨h1, h2⟩ := log_bounds_small 2 (by norm_num) 693100 693200 (by decide) (by decide)
  exact ⟨by linarith only [h1], by linarith only [h2]⟩

private lemma log3_bounds : (1.0986 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ (1.0987 : ℝ) := by
  obtain ⟨h1, h2⟩ := log_bounds_small 3 (by norm_num) 1098600 1098700 (by decide) (by decide)
  exact ⟨by linarith only [h1], by linarith only [h2]⟩

private lemma log4_bounds : (1.3862 : ℝ) ≤ Real.log 4 ∧ Real.log 4 ≤ (1.3864 : ℝ) := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
  rw [h4, Real.log_pow]
  push_cast
  obtain ⟨h1, h2⟩ := log2_bounds
  exact ⟨by linarith only [h1], by linarith only [h2]⟩

private lemma log5_bounds : (1.6094 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ (1.6095 : ℝ) := by
  obtain ⟨h1, h2⟩ := log_bounds_small 5 (by norm_num) 1609400 1609500 (by decide) (by decide)
  exact ⟨by linarith only [h1], by linarith only [h2]⟩

private lemma log7_bounds : (1.9459 : ℝ) ≤ Real.log 7 ∧ Real.log 7 ≤ (1.9460 : ℝ) := by
  obtain ⟨h1, h2⟩ := log_bounds_small 7 (by norm_num) 1945900 1946000 (by decide) (by decide)
  exact ⟨by linarith only [h1], by linarith only [h2]⟩

private lemma log8_bounds : (2.0793 : ℝ) ≤ Real.log 8 ∧ Real.log 8 ≤ (2.0796 : ℝ) := by
  have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
  rw [h8, Real.log_pow]
  push_cast
  obtain ⟨h1, h2⟩ := log2_bounds
  exact ⟨by linarith only [h1], by linarith only [h2]⟩

private lemma log9_bounds : (2.1972 : ℝ) ≤ Real.log 9 ∧ Real.log 9 ≤ (2.1974 : ℝ) := by
  have h9 : (9 : ℝ) = (3 : ℝ) ^ 2 := by norm_num
  rw [h9, Real.log_pow]
  push_cast
  obtain ⟨h1, h2⟩ := log3_bounds
  exact ⟨by linarith only [h1], by linarith only [h2]⟩

private lemma sqrt_1e12 : Real.sqrt ((10 : ℝ) ^ 12) = (10 : ℝ) ^ 6 := by
  have h : (10 : ℝ) ^ 12 = ((10 : ℝ) ^ 6) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

private lemma p123_expand {x c qm : ℝ} (hc : 0 < c) (hx : 0 < x) :
    let δ : ℝ := c / Real.sqrt x
    let β : ℝ := Real.log (c / 2)
    (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log qm * Real.log (2 / δ)) -
      0.416 * Real.log (2 / δ) + 1.922 * Real.log qm + 11.232 =
    (1 / (8 * Real.pi)) * (Real.log x) ^ 2 +
      ((Real.log qm - β) / (2 * Real.pi) - 0.208) * Real.log x +
      (β ^ 2 / (2 * Real.pi) - β * Real.log qm / Real.pi + 0.416 * β + 1.922 * Real.log qm + 11.232) := by
  intro δ β
  have hlog : Real.log (2 / δ) = Real.log x / 2 - β := part2_p123_bound_eq hc hx
  rw [hlog]
  ring

private lemma p123_nonneg_of_bounds {x c qm : ℝ}
    (hx : (10 : ℝ) ^ 12 ≤ x) (hc1 : 2 ≤ c) (hc2 : c ≤ 6) (hq1 : 3 ≤ qm) (hq2 : qm ≤ 10) :
    let δ : ℝ := c / Real.sqrt x
    0 ≤ (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log qm * Real.log (2 / δ)) -
      0.416 * Real.log (2 / δ) + 1.922 * Real.log qm + 11.232 := by
  intro δ
  have hx0 : 0 < x := by linarith only [hx]
  have hc0 : 0 < c := by linarith only [hc1]
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hβ_lo : 0 ≤ Real.log (c / 2) := Real.log_nonneg (by linarith only [hc1])
  have hβ_hi : Real.log (c / 2) ≤ 1.0987 :=
    (Real.log_le_log (by linarith only [hc1]) (by linarith only [hc2] : c / 2 ≤ 3)).trans log3_bounds.2
  have hq_lo : 1.0986 ≤ Real.log qm :=
    log3_bounds.1.trans (Real.log_le_log (by norm_num) hq1)
  have hq_hi : Real.log qm ≤ 2.30260 :=
    (Real.log_le_log (by linarith only [hq1]) hq2).trans log10_bounds.2
  have hL : 27.6306 ≤ Real.log x :=
    log1e12_bounds.1.trans (Real.log_le_log (by positivity) hx)
  have hA : (0.03 : ℝ) ≤ 1 / (8 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]; linarith only [hpi_hi]
  have hB : (-0.3 : ℝ) ≤ (Real.log qm - Real.log (c / 2)) / (2 * Real.pi) - 0.208 := by
    have h1 : (-0.01 : ℝ) ≤ Real.log qm - Real.log (c / 2) := by linarith only [hq_lo, hβ_hi]
    have h2 : (-0.01 : ℝ) / (2 * Real.pi) ≤ (Real.log qm - Real.log (c / 2)) / (2 * Real.pi) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    have h3 : (-0.01 : ℝ) ≤ (-0.01 : ℝ) / (2 * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hpi_lo]
    linarith only [h2, h3]
  have hC : (0 : ℝ) ≤ (Real.log (c / 2)) ^ 2 / (2 * Real.pi) -
      Real.log (c / 2) * Real.log qm / Real.pi +
      0.416 * Real.log (c / 2) + 1.922 * Real.log qm + 11.232 := by
    have hmul : Real.log (c / 2) * Real.log qm / Real.pi ≤ 1.0987 * 2.30260 / 3.141592 :=
      div_le_div₀ (by norm_num) (mul_le_mul hβ_hi hq_hi (by linarith only [hq_lo]) (by norm_num))
        (by norm_num) hpi_lo.le
    have hsq : 0 ≤ (Real.log (c / 2)) ^ 2 / (2 * Real.pi) := by positivity
    linarith only [hmul, hsq, hβ_lo, hq_lo]
  rw [p123_expand (qm := qm) hc0 hx0]
  nlinarith only [hA, hB, hC, hL]

private lemma p123_times_log_div_sqrt_le {x c qm : ℝ}
    (hx : (10 : ℝ) ^ 12 ≤ x) (hc1 : 2 ≤ c) (hc2 : c ≤ 6)
    (hq1 : 3 ≤ qm) (hq2 : qm ≤ 10) :
    let δ : ℝ := c / Real.sqrt x
    let β : ℝ := Real.log (c / 2)
    let p123 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log qm * Real.log (2 / δ)) -
      0.416 * Real.log (2 / δ) + 1.922 * Real.log qm + 11.232
    let L0 : ℝ := Real.log ((10 : ℝ) ^ 12)
    p123 * Real.log x / Real.sqrt x ≤
      ((1 / (8 * Real.pi)) * L0 ^ 3 +
        ((Real.log qm - β) / (2 * Real.pi) - 0.208) * L0 ^ 2 +
        (β ^ 2 / (2 * Real.pi) - β * Real.log qm / Real.pi + 0.416 * β + 1.922 * Real.log qm + 11.232) * L0) /
      (10 : ℝ) ^ 6 := by
  intro δ β p123 L0
  have hx0 : 0 < x := by linarith only [hx]
  have hc0 : 0 < c := by linarith only [hc1]
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hβ_lo : (0 : ℝ) ≤ β := Real.log_nonneg (by linarith only [hc1])
  have hβ_hi : β ≤ (1.0987 : ℝ) :=
    (Real.log_le_log (by linarith only [hc1]) (by linarith only [hc2] : c / 2 ≤ 3)).trans log3_bounds.2
  have hq_lo : (1.0986 : ℝ) ≤ Real.log qm := log3_bounds.1.trans (Real.log_le_log (by norm_num) hq1)
  have hq_hi : Real.log qm ≤ (2.30260 : ℝ) := (Real.log_le_log (by linarith only [hq1]) hq2).trans log10_bounds.2
  have hA : (0.03 : ℝ) ≤ 1 / (8 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hpi_hi]
  have hB_lo : (-0.3 : ℝ) ≤ (Real.log qm - β) / (2 * Real.pi) - 0.208 := by
    have h1 : (-0.01 : ℝ) ≤ Real.log qm - β := by linarith only [hq_lo, hβ_hi]
    have h2 : (-0.01 : ℝ) / (2 * Real.pi) ≤ (Real.log qm - β) / (2 * Real.pi) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    have h3 : (-0.01 : ℝ) ≤ (-0.01 : ℝ) / (2 * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hpi_lo]
    linarith only [h2, h3]
  have hB_hi : (Real.log qm - β) / (2 * Real.pi) - 0.208 ≤ (0.2 : ℝ) := by
    have h1 : Real.log qm - β ≤ 2.30260 := by linarith only [hq_hi, hβ_lo]
    have h2 : (Real.log qm - β) / (2 * Real.pi) ≤ 2.30260 / (2 * 3.141592) :=
      div_le_div₀ (by norm_num) h1 (by positivity) (by linarith only [hpi_lo])
    linarith only [h2]
  have hC_lo : (0 : ℝ) ≤ β ^ 2 / (2 * Real.pi) - β * Real.log qm / Real.pi + 0.416 * β + 1.922 * Real.log qm + 11.232 := by
    have h1 : β * Real.log qm / Real.pi ≤ 1.0987 * 2.30260 / 3.141592 :=
      div_le_div₀ (by norm_num) (mul_le_mul hβ_hi hq_hi (by linarith only [hq_lo]) (by norm_num))
        (by norm_num) hpi_lo.le
    have h2 : (0 : ℝ) ≤ β ^ 2 / (2 * Real.pi) := by positivity
    linarith only [h1, h2, hβ_lo, hq_lo]
  have hC_hi : β ^ 2 / (2 * Real.pi) - β * Real.log qm / Real.pi + 0.416 * β + 1.922 * Real.log qm + 11.232 ≤ (20 : ℝ) := by
    have h1 : β ^ 2 / (2 * Real.pi) ≤ 1.0987 ^ 2 / (2 * 3.141592) :=
      div_le_div₀ (by norm_num) (by nlinarith only [hβ_lo, hβ_hi]) (by positivity) (by linarith only [hpi_lo])
    have h2 : (0 : ℝ) ≤ β * Real.log qm / Real.pi := by
      have : 0 ≤ Real.log qm := by linarith only [hq_lo]
      positivity
    linarith only [h1, h2, hβ_hi, hq_hi]
  have hexp := p123_expand (qm := qm) hc0 hx0
  have hrew : p123 * Real.log x / Real.sqrt x =
      ((1 / (8 * Real.pi)) * (Real.log x) ^ 3 +
        ((Real.log qm - β) / (2 * Real.pi) - 0.208) * (Real.log x) ^ 2 +
        (β ^ 2 / (2 * Real.pi) - β * Real.log qm / Real.pi + 0.416 * β + 1.922 * Real.log qm + 11.232) * Real.log x) /
      Real.sqrt x := by
    dsimp [p123]
    rw [hexp]
    ring
  rw [hrew, ← sqrt_1e12]
  exact poly_log_div_sqrt_anti le_rfl hx hA hB_lo hB_hi hC_lo hC_hi

private lemma bound_from_err_cap {x d a : ℕ} {err : ℝ}
    (hx : (10 : ℝ) ^ 12 ≤ (x : ℝ))
    (hlo : (x : ℝ) / (d.totient : ℝ) - Real.sqrt (x : ℝ) * err ≤ psiAP (x : ℝ) d a)
    (hhi : psiAP (x : ℝ) d a ≤ (x : ℝ) / (d.totient : ℝ) + Real.sqrt (x : ℝ) * err)
    (hcap : err * Real.log (x : ℝ) / Real.sqrt (x : ℝ) ≤ 1 / 840) :
    |psiAP (x : ℝ) d a - (x : ℝ) / (d.totient : ℝ)| ≤ (x : ℝ) / (840 * Real.log (x : ℝ)) := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by linarith only [hx]
  have hsx_pos : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.mpr hx_pos
  have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith only [hx])
  have habs : |psiAP (x : ℝ) d a - (x : ℝ) / (d.totient : ℝ)| ≤ Real.sqrt (x : ℝ) * err :=
    abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩
  refine habs.trans ?_
  rw [le_div_iff₀ (by positivity)]
  have h1 : err * Real.log (x : ℝ) ≤ Real.sqrt (x : ℝ) / 840 := by
    have := (div_le_iff₀ hsx_pos).mp hcap
    linarith only [this]
  have h2 := mul_le_mul_of_nonneg_left h1 hsx_pos.le
  have hsq : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = (x : ℝ) := Real.mul_self_sqrt hx_pos.le
  nlinarith only [h2, hsq]

private lemma tail_terms_cap {x : ℝ} {d : ℕ} (hx : (10 : ℝ) ^ 12 ≤ x)
    (hd3 : 3 ≤ d) (hd10 : d ≤ 10) (hq : qmaxNat d ≤ 10) :
    let c : ℝ := min (d.totient : ℝ) 32
    let δ : ℝ := c / Real.sqrt x
    let extra : ℝ := (3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
      5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)
    let φ : ℝ := (d.totient : ℝ)
    δ ≤ 6 / (10 : ℝ) ^ 6 ∧
    Real.exp (δ / 2) * (1 + δ ^ 2 / 8) ≤ 1.00001 ∧
    Real.exp δ ≤ 1.00001 ∧
    (c / φ) * (1 + 1.2 * δ) ≤ 1.00001 ∧
    extra / Real.sqrt x * (Real.log x / Real.sqrt x) ≤ 0.0000001 ∧
    (1 / φ) * (Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x * (Real.log x / Real.sqrt x) ≤ 0.0000001 ∧
    Real.exp δ * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) * (Real.log x / Real.sqrt x) ≤ 0.0008395 := by
  intro c δ extra φ
  have hx_pos : 0 < x := by linarith only [hx]
  have hsx_ge : (10 : ℝ) ^ 6 ≤ Real.sqrt x := by
    rw [← sqrt_1e12]
    exact Real.sqrt_le_sqrt hx
  have hsx_pos : 0 < Real.sqrt x := by linarith only [hsx_ge]
  have hφ_le6 : d.totient ≤ 6 := by
    have : d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hφ_ge2 : 2 ≤ d.totient := totient_ge_two_of_three_le hd3
  have hφR_le : φ ≤ 6 := by dsimp [φ]; exact_mod_cast hφ_le6
  have hφR_ge : 2 ≤ φ := by dsimp [φ]; exact_mod_cast hφ_ge2
  have hc_eq : c = φ := min_eq_left (by linarith only [hφR_le])
  have hδ_nn : 0 ≤ δ := by dsimp [δ]; rw [hc_eq]; positivity
  have hδ_le : δ ≤ 6 / (10 : ℝ) ^ 6 := by
    dsimp [δ]; rw [hc_eq]
    exact div_le_div₀ (by norm_num) hφR_le (by norm_num) hsx_ge
  have hexp_d : Real.exp δ ≤ 1.00001 := by
    have h1 := exp_sub_one_le_of_nonneg_le_half hδ_nn (by linarith only [hδ_le])
    nlinarith only [h1, hδ_nn, hδ_le]
  have hexp_d2 : Real.exp (δ / 2) * (1 + δ ^ 2 / 8) ≤ 1.00001 := by
    have h1 := exp_sub_one_le_of_nonneg_le_half (by linarith only [hδ_nn] : 0 ≤ δ / 2) (by linarith only [hδ_le] : δ / 2 ≤ 1 / 2)
    have h2 : Real.exp (δ / 2) ≤ 1.000005 := by nlinarith only [h1, hδ_nn, hδ_le]
    have h3 : 1 + δ ^ 2 / 8 ≤ 1.000001 := by nlinarith only [hδ_nn, hδ_le]
    nlinarith only [h2, h3, Real.exp_pos (δ / 2)]
  have hc_div : (c / φ) * (1 + 1.2 * δ) ≤ 1.00001 := by
    rw [hc_eq, div_self (by linarith only [hφR_ge] : φ ≠ 0), one_mul]
    linarith only [hδ_le]
  have hlogx_ge : (27.6306 : ℝ) ≤ Real.log x :=
    log1e12_bounds.1.trans (Real.log_le_log (by positivity) hx)
  have hlogx_div : Real.log x / Real.sqrt x ≤ 27.6312 / (10 : ℝ) ^ 6 := by
    have h1 := log_pow_div_sqrt_anti 1 (by norm_num) (by norm_num : (340000 : ℝ) ≤ (10 : ℝ) ^ 12) hx
    rw [pow_one, pow_one, sqrt_1e12] at h1
    exact h1.trans (div_le_div_of_nonneg_right log1e12_bounds.2 (by norm_num))
  have hlogx2_div : (Real.log x) ^ 2 / Real.sqrt x ≤ 27.6312 ^ 2 / (10 : ℝ) ^ 6 := by
    have h1 := log_pow_div_sqrt_anti 2 (by norm_num) (by norm_num : (340000 : ℝ) ≤ (10 : ℝ) ^ 12) hx
    rw [sqrt_1e12] at h1
    exact h1.trans (div_le_div_of_nonneg_right (by nlinarith only [log1e12_bounds.1, log1e12_bounds.2]) (by norm_num))
  have hlogx3_div : (Real.log x) ^ 3 / Real.sqrt x ≤ 27.6312 ^ 3 / (10 : ℝ) ^ 6 := by
    have h1 := log_cube_div_sqrt_anti le_rfl hx
    rw [sqrt_1e12] at h1
    have hL0_nn : (0 : ℝ) ≤ Real.log ((10 : ℝ) ^ 12) := Real.log_nonneg (by norm_num)
    have hcube : (Real.log ((10 : ℝ) ^ 12)) ^ 3 ≤ 27.6312 ^ 3 :=
      pow_le_pow_left₀ hL0_nn log1e12_bounds.2 3
    exact h1.trans (div_le_div_of_nonneg_right hcube (by norm_num))
  have hlogd_le : Real.log (d : ℝ) ≤ 2.30260 :=
    (Real.log_le_log (by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast hd10)).trans log10_bounds.2
  have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hlogq_le : Real.log (qmaxNat d : ℝ) ≤ 2.30260 := by
    by_cases hq0 : qmaxNat d = 0
    · rw [hq0, Nat.cast_zero, Real.log_zero]; norm_num
    · exact (Real.log_le_log (by exact_mod_cast (by omega : 0 < qmaxNat d)) (by exact_mod_cast hq)).trans log10_bounds.2
  have hdiv2 : Real.log (d : ℝ) / Real.log 2 ≤ 3.4 := by
    have h1 : Real.log (d : ℝ) / Real.log 2 ≤ 2.30260 / 0.6931 :=
      div_le_div₀ (by norm_num) hlogd_le (by norm_num) log2_bounds.1
    linarith only [h1]
  have hextra_le : extra ≤ 27 + 9 * Real.log x := by
    dsimp [extra]
    have h1 : (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ) ≤ 3.4 * (Real.log x + 2 * δ) :=
      mul_le_mul_of_nonneg_right hdiv2 (by linarith only [hlogx_ge, hδ_nn])
    linarith only [h1, hlogq_le, hδ_le, hlogx_ge]
  have hextra_cap : extra / Real.sqrt x * (Real.log x / Real.sqrt x) ≤ 0.0000001 := by
    have he_div : extra / Real.sqrt x ≤ 27 / (10 : ℝ) ^ 6 + 9 * (27.6312 / (10 : ℝ) ^ 6) := by
      calc extra / Real.sqrt x ≤ (27 + 9 * Real.log x) / Real.sqrt x :=
            div_le_div_of_nonneg_right hextra_le hsx_pos.le
        _ = 27 / Real.sqrt x + 9 * (Real.log x / Real.sqrt x) := by ring
        _ ≤ 27 / (10 : ℝ) ^ 6 + 9 * (27.6312 / (10 : ℝ) ^ 6) := by
            have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 27) (by norm_num) hsx_ge
            linarith only [h1, hlogx_div]
    have hnn1 : 0 ≤ Real.log x / Real.sqrt x := by positivity
    have h1 : extra / Real.sqrt x * (Real.log x / Real.sqrt x) ≤
        (27 / (10 : ℝ) ^ 6 + 9 * (27.6312 / (10 : ℝ) ^ 6)) * (27.6312 / (10 : ℝ) ^ 6) :=
      mul_le_mul he_div hlogx_div hnn1 (by norm_num)
    linarith only [h1]
  have hprinc_e_cap : (1 / φ) * (Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x *
      (Real.log x / Real.sqrt x) ≤ 0.0000001 := by
    have h1 : (1 / φ) * (Real.log (d : ℝ) / Real.log 2) ≤ 3.4 := by
      have hφ1 : 1 / φ ≤ 1 := div_le_one_of_le₀ (by linarith only [hφR_ge]) (by linarith only [hφR_ge])
      have hnn : 0 ≤ Real.log (d : ℝ) / Real.log 2 := div_nonneg hlogd_nn (by linarith only [log2_bounds.1])
      nlinarith only [hφ1, hnn, hdiv2]
    have hrew : (1 / φ) * (Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x *
        (Real.log x / Real.sqrt x) =
        ((1 / φ) * (Real.log (d : ℝ) / Real.log 2)) * ((Real.log x / Real.sqrt x) * (Real.log x / Real.sqrt x)) := by ring
    rw [hrew]
    have hsq : (Real.log x / Real.sqrt x) * (Real.log x / Real.sqrt x) ≤ (27.6312 / (10 : ℝ) ^ 6) ^ 2 := by
      rw [sq]; exact mul_le_mul hlogx_div hlogx_div (by positivity) (by norm_num)
    have hnn_sq : 0 ≤ (Real.log x / Real.sqrt x) * (Real.log x / Real.sqrt x) := by positivity
    nlinarith only [h1, hsq, hnn_sq]
  have hprinc_main_cap : Real.exp δ * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) *
      (Real.log x / Real.sqrt x) ≤ 0.0008395 := by
    have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
    have hexp_sq : (Real.log x + 2 * δ) ^ 2 * Real.log x / Real.sqrt x ≤
        (Real.log x) ^ 3 / Real.sqrt x + 4 * (6 / (10 : ℝ) ^ 6) * ((Real.log x) ^ 2 / Real.sqrt x) +
        4 * (6 / (10 : ℝ) ^ 6) ^ 2 * (Real.log x / Real.sqrt x) := by
      have hring : (Real.log x + 2 * δ) ^ 2 * Real.log x / Real.sqrt x =
          (Real.log x) ^ 3 / Real.sqrt x + 4 * δ * ((Real.log x) ^ 2 / Real.sqrt x) +
          4 * δ ^ 2 * (Real.log x / Real.sqrt x) := by ring
      rw [hring]
      have h1 : 4 * δ * ((Real.log x) ^ 2 / Real.sqrt x) ≤ 4 * (6 / (10 : ℝ) ^ 6) * ((Real.log x) ^ 2 / Real.sqrt x) :=
        mul_le_mul_of_nonneg_right (by linarith only [hδ_le]) (by positivity)
      have h2 : 4 * δ ^ 2 * (Real.log x / Real.sqrt x) ≤ 4 * (6 / (10 : ℝ) ^ 6) ^ 2 * (Real.log x / Real.sqrt x) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hδ_nn, hδ_le]) (by positivity)
      linarith only [h1, h2]
    have hnum : (Real.log x + 2 * δ) ^ 2 * Real.log x / Real.sqrt x ≤ 0.021097 := by
      linarith only [hexp_sq, hlogx3_div, hlogx2_div, hlogx_div]
    have hrew : Real.exp δ * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) * (Real.log x / Real.sqrt x) =
        (Real.exp δ / (8 * Real.pi)) * ((Real.log x + 2 * δ) ^ 2 * Real.log x / Real.sqrt x) := by ring
    rw [hrew]
    have hcoef : Real.exp δ / (8 * Real.pi) ≤ 1.00001 / (8 * 3.141592) :=
      div_le_div₀ (by norm_num) hexp_d (by positivity) (by linarith only [hpi_lo])
    have hnn_num : 0 ≤ (Real.log x + 2 * δ) ^ 2 * Real.log x / Real.sqrt x := by positivity
    have hprod := mul_le_mul hcoef hnum hnn_num (by positivity)
    linarith only [hprod]
  exact ⟨hδ_le, hexp_d2, hexp_d, hc_div, hextra_cap, hprinc_e_cap, hprinc_main_cap⟩

private lemma p123_num_bound_negB {x c qm β_lo β_hi q_lo q_hi cap : ℝ}
    (hx : (10 : ℝ) ^ 12 ≤ x) (hc1 : 2 ≤ c) (hc2 : c ≤ 6) (hq1 : 3 ≤ qm) (hq2 : qm ≤ 10)
    (hβ1 : β_lo ≤ Real.log (c / 2)) (hβ2 : Real.log (c / 2) ≤ β_hi) (hβ_nn : 0 ≤ β_lo)
    (hq_l : q_lo ≤ Real.log qm) (hq_h : Real.log qm ≤ q_hi) (hq_nn : 0 ≤ q_lo)
    (hB_neg : (q_hi - β_lo) / (2 * 3.141592) - 0.208 ≤ 0)
    (hcap : (1 / (8 * 3.141592) * 27.6312 ^ 3 +
      ((q_hi - β_lo) / (2 * 3.141592) - 0.208) * 27.6306 ^ 2 +
      (β_hi ^ 2 / (2 * 3.141592) - β_lo * q_lo / 3.141593 + 0.416 * β_hi + 1.922 * q_hi + 11.232) * 27.6312) /
      (10 : ℝ) ^ 6 ≤ cap) :
    let δ : ℝ := c / Real.sqrt x
    ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log qm * Real.log (2 / δ)) -
      0.416 * Real.log (2 / δ) + 1.922 * Real.log qm + 11.232) * Real.log x / Real.sqrt x ≤ cap := by
  intro δ
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  obtain ⟨hL0_lo, hL0_hi⟩ := log1e12_bounds
  have hp := p123_times_log_div_sqrt_le hx hc1 hc2 hq1 hq2
  have h1 : 1 / (8 * Real.pi) * Real.log ((10 : ℝ) ^ 12) ^ 3 ≤ 1 / (8 * 3.141592) * 27.6312 ^ 3 :=
    mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hpi_lo]))
      (pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) hL0_hi 3) (by positivity) (by positivity)
  have h2a : (Real.log qm - Real.log (c / 2)) / (2 * Real.pi) - 0.208 ≤ (q_hi - β_lo) / (2 * 3.141592) - 0.208 := by
    have hdiff : Real.log qm - Real.log (c / 2) ≤ q_hi - β_lo := by linarith only [hq_h, hβ1]
    have hlog_ge : Real.log (c / 2) ≤ Real.log qm :=
      Real.log_le_log (by linarith only [hc1]) (by linarith only [hq1, hc2])
    have hqb_nn : 0 ≤ q_hi - β_lo := by linarith only [hq_h, hβ1, hlog_ge]
    have hdiv : (Real.log qm - Real.log (c / 2)) / (2 * Real.pi) ≤ (q_hi - β_lo) / (2 * 3.141592) :=
      div_le_div₀ hqb_nn hdiff (by positivity) (by linarith only [hpi_lo])
    linarith only [hdiv]
  have h2 : ((Real.log qm - Real.log (c / 2)) / (2 * Real.pi) - 0.208) * Real.log ((10 : ℝ) ^ 12) ^ 2 ≤
      ((q_hi - β_lo) / (2 * 3.141592) - 0.208) * 27.6306 ^ 2 := by
    have hsq : 27.6306 ^ 2 ≤ Real.log ((10 : ℝ) ^ 12) ^ 2 := by nlinarith only [hL0_lo]
    nlinarith only [h2a, hB_neg, hsq]
  have h3a : (Real.log (c / 2)) ^ 2 / (2 * Real.pi) ≤ β_hi ^ 2 / (2 * 3.141592) :=
    div_le_div₀ (by positivity) (by nlinarith only [hβ_nn, hβ1, hβ2]) (by positivity) (by linarith only [hpi_lo])
  have h3b : β_lo * q_lo / 3.141593 ≤ Real.log (c / 2) * Real.log qm / Real.pi :=
    div_le_div₀ (by nlinarith only [hβ_nn, hq_nn, hβ1, hq_l]) (by nlinarith only [hβ_nn, hq_nn, hβ1, hq_l])
      (by positivity) hpi_hi.le
  have hC_nn : 0 ≤ β_hi ^ 2 / (2 * 3.141592) - β_lo * q_lo / 3.141593 + 0.416 * β_hi + 1.922 * q_hi + 11.232 := by
    have h1' : β_lo * q_lo / 3.141593 ≤ 1.0987 * 2.30260 / 3.141593 := by
      have hβ_u : β_lo ≤ 1.0987 := hβ1.trans ((Real.log_le_log (by linarith only [hc1]) (by linarith only [hc2] : c / 2 ≤ 3)).trans log3_bounds.2)
      have hq_u : q_lo ≤ 2.30260 := hq_l.trans ((Real.log_le_log (by linarith only [hq1]) hq2).trans log10_bounds.2)
      exact div_le_div_of_nonneg_right (mul_le_mul hβ_u hq_u hq_nn (by norm_num)) (by norm_num)
    have h2' : 0 ≤ β_hi ^ 2 / (2 * 3.141592) := by positivity
    linarith only [h1', h2', hβ_nn, hβ1, hβ2, hq_nn, hq_l, hq_h]
  have h3 : ((Real.log (c / 2)) ^ 2 / (2 * Real.pi) - Real.log (c / 2) * Real.log qm / Real.pi +
      0.416 * Real.log (c / 2) + 1.922 * Real.log qm + 11.232) * Real.log ((10 : ℝ) ^ 12) ≤
      (β_hi ^ 2 / (2 * 3.141592) - β_lo * q_lo / 3.141593 + 0.416 * β_hi + 1.922 * q_hi + 11.232) * 27.6312 := by
    nlinarith only [h3a, h3b, hβ2, hq_h, hL0_lo, hL0_hi, hC_nn]
  have hsum : ((1 / (8 * Real.pi)) * Real.log ((10 : ℝ) ^ 12) ^ 3 +
      ((Real.log qm - Real.log (c / 2)) / (2 * Real.pi) - 0.208) * Real.log ((10 : ℝ) ^ 12) ^ 2 +
      ((Real.log (c / 2)) ^ 2 / (2 * Real.pi) - Real.log (c / 2) * Real.log qm / Real.pi +
        0.416 * Real.log (c / 2) + 1.922 * Real.log qm + 11.232) * Real.log ((10 : ℝ) ^ 12)) / (10 : ℝ) ^ 6 ≤ cap := by
    linarith only [h1, h2, h3, hcap]
  exact hp.trans hsum

private lemma p123_num_bound_posB {x c qm β_lo β_hi q_lo q_hi cap : ℝ}
    (hx : (10 : ℝ) ^ 12 ≤ x) (hc1 : 2 ≤ c) (hc2 : c ≤ 6) (hq1 : 3 ≤ qm) (hq2 : qm ≤ 10)
    (hβ1 : β_lo ≤ Real.log (c / 2)) (hβ2 : Real.log (c / 2) ≤ β_hi) (hβ_nn : 0 ≤ β_lo)
    (hq_l : q_lo ≤ Real.log qm) (hq_h : Real.log qm ≤ q_hi) (hq_nn : 0 ≤ q_lo)
    (hB_pos : 0 ≤ (q_hi - β_lo) / (2 * 3.141592) - 0.208)
    (hcap : (1 / (8 * 3.141592) * 27.6312 ^ 3 +
      ((q_hi - β_lo) / (2 * 3.141592) - 0.208) * 27.6312 ^ 2 +
      (β_hi ^ 2 / (2 * 3.141592) - β_lo * q_lo / 3.141593 + 0.416 * β_hi + 1.922 * q_hi + 11.232) * 27.6312) /
      (10 : ℝ) ^ 6 ≤ cap) :
    let δ : ℝ := c / Real.sqrt x
    ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log qm * Real.log (2 / δ)) -
      0.416 * Real.log (2 / δ) + 1.922 * Real.log qm + 11.232) * Real.log x / Real.sqrt x ≤ cap := by
  intro δ
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  obtain ⟨hL0_lo, hL0_hi⟩ := log1e12_bounds
  have hp := p123_times_log_div_sqrt_le hx hc1 hc2 hq1 hq2
  have h1 : 1 / (8 * Real.pi) * Real.log ((10 : ℝ) ^ 12) ^ 3 ≤ 1 / (8 * 3.141592) * 27.6312 ^ 3 :=
    mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hpi_lo]))
      (pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) hL0_hi 3) (by positivity) (by positivity)
  have h2a : (Real.log qm - Real.log (c / 2)) / (2 * Real.pi) - 0.208 ≤ (q_hi - β_lo) / (2 * 3.141592) - 0.208 := by
    have hdiff : Real.log qm - Real.log (c / 2) ≤ q_hi - β_lo := by linarith only [hq_h, hβ1]
    have hpos : 0 ≤ q_hi - β_lo := by
      have hlog_ge : Real.log (c / 2) ≤ Real.log qm :=
        Real.log_le_log (by linarith only [hc1]) (by linarith only [hq1, hc2])
      linarith only [hq_h, hβ1, hlog_ge]
    have hdiv : (Real.log qm - Real.log (c / 2)) / (2 * Real.pi) ≤ (q_hi - β_lo) / (2 * 3.141592) :=
      div_le_div₀ hpos hdiff (by positivity) (by linarith only [hpi_lo])
    linarith only [hdiv]
  have h2 : ((Real.log qm - Real.log (c / 2)) / (2 * Real.pi) - 0.208) * Real.log ((10 : ℝ) ^ 12) ^ 2 ≤
      ((q_hi - β_lo) / (2 * 3.141592) - 0.208) * 27.6312 ^ 2 := by
    have hsq : Real.log ((10 : ℝ) ^ 12) ^ 2 ≤ 27.6312 ^ 2 := by nlinarith only [hL0_lo, hL0_hi]
    nlinarith only [h2a, hB_pos, hsq, sq_nonneg (Real.log ((10 : ℝ) ^ 12))]
  have h3a : (Real.log (c / 2)) ^ 2 / (2 * Real.pi) ≤ β_hi ^ 2 / (2 * 3.141592) :=
    div_le_div₀ (by positivity) (by nlinarith only [hβ_nn, hβ1, hβ2]) (by positivity) (by linarith only [hpi_lo])
  have h3b : β_lo * q_lo / 3.141593 ≤ Real.log (c / 2) * Real.log qm / Real.pi :=
    div_le_div₀ (by nlinarith only [hβ_nn, hq_nn, hβ1, hq_l]) (by nlinarith only [hβ_nn, hq_nn, hβ1, hq_l])
      (by positivity) hpi_hi.le
  have hC_nn : 0 ≤ β_hi ^ 2 / (2 * 3.141592) - β_lo * q_lo / 3.141593 + 0.416 * β_hi + 1.922 * q_hi + 11.232 := by
    have h1' : β_lo * q_lo / 3.141593 ≤ 1.0987 * 2.30260 / 3.141593 := by
      have hβ_u : β_lo ≤ 1.0987 := hβ1.trans ((Real.log_le_log (by linarith only [hc1]) (by linarith only [hc2] : c / 2 ≤ 3)).trans log3_bounds.2)
      have hq_u : q_lo ≤ 2.30260 := hq_l.trans ((Real.log_le_log (by linarith only [hq1]) hq2).trans log10_bounds.2)
      exact div_le_div_of_nonneg_right (mul_le_mul hβ_u hq_u hq_nn (by norm_num)) (by norm_num)
    have h2' : 0 ≤ β_hi ^ 2 / (2 * 3.141592) := by positivity
    linarith only [h1', h2', hβ_nn, hβ1, hβ2, hq_nn, hq_l, hq_h]
  have h3 : ((Real.log (c / 2)) ^ 2 / (2 * Real.pi) - Real.log (c / 2) * Real.log qm / Real.pi +
      0.416 * Real.log (c / 2) + 1.922 * Real.log qm + 11.232) * Real.log ((10 : ℝ) ^ 12) ≤
      (β_hi ^ 2 / (2 * 3.141592) - β_lo * q_lo / 3.141593 + 0.416 * β_hi + 1.922 * q_hi + 11.232) * 27.6312 := by
    nlinarith only [h3a, h3b, hβ2, hq_h, hL0_lo, hL0_hi, hC_nn]
  have hsum : ((1 / (8 * Real.pi)) * Real.log ((10 : ℝ) ^ 12) ^ 3 +
      ((Real.log qm - Real.log (c / 2)) / (2 * Real.pi) - 0.208) * Real.log ((10 : ℝ) ^ 12) ^ 2 +
      ((Real.log (c / 2)) ^ 2 / (2 * Real.pi) - Real.log (c / 2) * Real.log qm / Real.pi +
        0.416 * Real.log (c / 2) + 1.922 * Real.log qm + 11.232) * Real.log ((10 : ℝ) ^ 12)) / (10 : ℝ) ^ 6 ≤ cap := by
    linarith only [h1, h2, h3, hcap]
  exact hp.trans hsum

private lemma part2_case_not9 (hGRH : GRHHyp) {d a n : ℕ}
    (hd3 : 3 ≤ d) (hd10 : d ≤ 10) (hd9 : d ≠ 9) (ha : a.Coprime d)
    (hn : (10 : ℕ) ^ 12 < n) :
    |psiAP (n : ℝ) d a - (n : ℝ) / (d.totient : ℝ)| ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) := by
  have hx12 : (10 : ℝ) ^ 12 ≤ (n : ℝ) := by exact_mod_cast hn.le
  have hx340 : (340000 : ℝ) ≤ (n : ℝ) := by linarith only [hx12]
  have hsx_ge : (10 : ℝ) ^ 6 ≤ Real.sqrt (n : ℝ) := by
    rw [← sqrt_1e12]; exact Real.sqrt_le_sqrt hx12
  have hd_lt : (d : ℝ) < Real.sqrt (n : ℝ) := by
    have : (d : ℝ) ≤ 10 := by exact_mod_cast hd10
    linarith only [this, hsx_ge]
  have hqm_le10 : qmaxNat d ≤ 10 := by unfold qmaxNat; split_ifs <;> omega
  have hqm_ge3 : 3 ≤ qmaxNat d := by
    have : d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hbnd := part2_norm_error_bound hGRH hd3 ha hx340 hd_lt
  obtain ⟨_, hexp_d2, _, hc_div, hextra_cap, hprinc_e_cap, hprinc_main_cap⟩ :=
    tail_terms_cap hx12 hd3 hd10 hqm_le10
  set c : ℝ := min (d.totient : ℝ) 32
  set δ : ℝ := c / Real.sqrt (n : ℝ)
  set φ : ℝ := (d.totient : ℝ)
  set p123 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (qmaxNat d : ℝ) * Real.log (2 / δ)) -
    0.416 * Real.log (2 / δ) + 1.922 * Real.log (qmaxNat d : ℝ) + 11.232
  set extra : ℝ := (3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
    5 * (Real.log (n : ℝ) + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log (n : ℝ) + 2 * δ)
  have hφ_le6 : d.totient ≤ 6 := by
    have : d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hφ_ge2 : 2 ≤ d.totient := totient_ge_two_of_three_le hd3
  have hφR_ge : 2 ≤ φ := by dsimp [φ]; exact_mod_cast hφ_ge2
  have hφR_le : φ ≤ 6 := by dsimp [φ]; exact_mod_cast hφ_le6
  have hc_eq : c = φ := min_eq_left (by linarith only [hφR_le])
  have hδ_nn : 0 ≤ δ := by dsimp [δ]; rw [hc_eq]; positivity
  have hlog_div : Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ 27.6312 / (10 : ℝ) ^ 6 := by
    have h1 := log_pow_div_sqrt_anti 1 (by norm_num) (by norm_num : (340000 : ℝ) ≤ (10 : ℝ) ^ 12) hx12
    rw [pow_one, pow_one, sqrt_1e12] at h1
    exact h1.trans (div_le_div_of_nonneg_right log1e12_bounds.2 (by norm_num))
  have hp123_nn : 0 ≤ p123 :=
    p123_nonneg_of_bounds hx12 (by linarith only [hc_eq, hφR_ge]) (by linarith only [hc_eq, hφR_le])
      (by exact_mod_cast hqm_ge3) (by exact_mod_cast hqm_le10)
  set err : ℝ := ((φ - 1) / φ) * (Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt (n : ℝ)) +
    (1 / φ) * Real.exp δ * (Real.log (n : ℝ) + 2 * δ) ^ 2 / (8 * Real.pi) +
    (1 / φ) * (Real.log (d : ℝ) / Real.log 2) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) +
    (c / φ) * (1 + 1.2 * δ)
  have hlo : (n : ℝ) / φ - Real.sqrt (n : ℝ) * err ≤ psiAP (n : ℝ) d a := by
    have h1 := hbnd.1
    change (n : ℝ) / φ - Real.sqrt (n : ℝ) *
      (((φ - 1) / φ) * ((1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt (n : ℝ)) +
        (1 / φ) * (Real.log (n : ℝ)) ^ 2 / (8 * Real.pi) +
        (1 / φ) * (Real.log (d : ℝ) / Real.log 2) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) + c / φ) ≤
      psiAP (n : ℝ) d a at h1
    have he1 : 1 ≤ Real.exp (δ / 2) := Real.one_le_exp (by linarith only [hδ_nn])
    have he2 : 1 ≤ Real.exp δ := Real.one_le_exp hδ_nn
    have hp1 : (1 + δ ^ 2 / 8) * p123 ≤ Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123 := by
      have hnn : 0 ≤ (1 + δ ^ 2 / 8) * p123 := by positivity
      nlinarith only [he1, hnn]
    have hL_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith only [hx12])
    have hp2 : (Real.log (n : ℝ)) ^ 2 ≤ Real.exp δ * (Real.log (n : ℝ) + 2 * δ) ^ 2 := by
      have hsq : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ) + 2 * δ) ^ 2 := by nlinarith only [hL_nn, hδ_nn]
      nlinarith only [he2, hsq, sq_nonneg (Real.log (n : ℝ) + 2 * δ)]
    have hp2' : (1 / φ) * (Real.log (n : ℝ)) ^ 2 / (8 * Real.pi) ≤
        (1 / φ) * Real.exp δ * (Real.log (n : ℝ) + 2 * δ) ^ 2 / (8 * Real.pi) := by
      have ha' : (1 / φ) * (Real.log (n : ℝ)) ^ 2 ≤ (1 / φ) * Real.exp δ * (Real.log (n : ℝ) + 2 * δ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hp2 (by positivity : 0 ≤ 1 / φ)
        linarith only [this]
      exact div_le_div_of_nonneg_right ha' (by positivity)
    have hp3 : c / φ ≤ (c / φ) * (1 + 1.2 * δ) := by
      have hnn : 0 ≤ c / φ := by rw [hc_eq]; positivity
      nlinarith only [hnn, hδ_nn]
    have hcoef_nn : 0 ≤ (φ - 1) / φ := by apply div_nonneg <;> linarith only [hφR_ge]
    have hterm1 : ((φ - 1) / φ) * ((1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt (n : ℝ)) ≤
        ((φ - 1) / φ) * (Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hp1]) hcoef_nn
    have herr_le :
        ((φ - 1) / φ) * ((1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt (n : ℝ)) +
          (1 / φ) * (Real.log (n : ℝ)) ^ 2 / (8 * Real.pi) +
          (1 / φ) * (Real.log (d : ℝ) / Real.log 2) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) + c / φ ≤ err := by
      dsimp [err]; linarith only [hterm1, hp2', hp3]
    have hsx_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    nlinarith only [h1, herr_le, hsx_nn]
  have hhi : psiAP (n : ℝ) d a ≤ (n : ℝ) / φ + Real.sqrt (n : ℝ) * err := by
    have h1 := hbnd.2
    change psiAP (n : ℝ) d a ≤ (n : ℝ) / φ + Real.sqrt (n : ℝ) *
      (((φ - 1) / φ) * (Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt (n : ℝ)) +
        (1 / φ) * Real.exp δ * (Real.log (n : ℝ) + 2 * δ) ^ 2 / (8 * Real.pi) +
        (c / φ) * (1 + 1.2 * δ)) at h1
    have hnn_term : 0 ≤ (1 / φ) * (Real.log (d : ℝ) / Real.log 2) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
      have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
      have hlog2_pos : 0 < Real.log 2 := by linarith only [log2_bounds.1]
      have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith only [hx12])
      positivity
    have hsx_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    have hsub : err - (((φ - 1) / φ) * (Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt (n : ℝ)) +
        (1 / φ) * Real.exp δ * (Real.log (n : ℝ) + 2 * δ) ^ 2 / (8 * Real.pi) + (c / φ) * (1 + 1.2 * δ)) =
        (1 / φ) * (Real.log (d : ℝ) / Real.log 2) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
      dsimp [err]; ring
    nlinarith only [h1, hsub, hnn_term, hsx_nn]
  apply bound_from_err_cap hx12 hlo hhi
  have hL_nn : 0 ≤ Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
    have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith only [hx12])
    positivity
  have herr_split : err * Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤
      ((φ - 1) / φ) * (1.00001 * (p123 * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) + 0.0000001) +
      (1 / φ) * 0.0008395 + 0.0000001 + 1.00001 * (27.6312 / (10 : ℝ) ^ 6) := by
    have hring : err * Real.log (n : ℝ) / Real.sqrt (n : ℝ) =
        ((φ - 1) / φ) * ((Real.exp (δ / 2) * (1 + δ ^ 2 / 8)) * (p123 * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) +
          extra / Real.sqrt (n : ℝ) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ))) +
        (1 / φ) * (Real.exp δ * (Real.log (n : ℝ) + 2 * δ) ^ 2 / (8 * Real.pi) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ))) +
        (1 / φ) * (Real.log (d : ℝ) / Real.log 2) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) +
        ((c / φ) * (1 + 1.2 * δ)) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
      dsimp [err]; ring
    rw [hring]
    have hcoef_nn : 0 ≤ (φ - 1) / φ := by apply div_nonneg <;> linarith only [hφR_ge]
    have hp_nn : 0 ≤ p123 * Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
      have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith only [hx12])
      positivity
    have ht1 : (Real.exp (δ / 2) * (1 + δ ^ 2 / 8)) * (p123 * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) ≤
        1.00001 * (p123 * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hexp_d2 hp_nn
    have ht2 : ((φ - 1) / φ) * ((Real.exp (δ / 2) * (1 + δ ^ 2 / 8)) * (p123 * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) +
        extra / Real.sqrt (n : ℝ) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ))) ≤
        ((φ - 1) / φ) * (1.00001 * (p123 * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) + 0.0000001) :=
      mul_le_mul_of_nonneg_left (by linarith only [ht1, hextra_cap]) hcoef_nn
    have ht3 : (1 / φ) * (Real.exp δ * (Real.log (n : ℝ) + 2 * δ) ^ 2 / (8 * Real.pi) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ))) ≤
        (1 / φ) * 0.0008395 :=
      mul_le_mul_of_nonneg_left hprinc_main_cap (by positivity)
    have ht4 : ((c / φ) * (1 + 1.2 * δ)) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) ≤
        1.00001 * (27.6312 / (10 : ℝ) ^ 6) :=
      mul_le_mul hc_div hlog_div hL_nn (by norm_num)
    linarith only [ht2, ht3, ht4, hprinc_e_cap]
  refine herr_split.trans ?_
  have hcases : d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- d = 3
    have hφv : φ = 2 := by dsimp [φ]; rw [show (3 : ℕ).totient = 2 by decide]; norm_num
    have hcv : c = 2 := by rw [hc_eq, hφv]
    have hqmv : (qmaxNat 3 : ℝ) = 3 := by norm_num [qmaxNat]
    have hp : p123 * Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ 0.001205 := by
      dsimp [p123, δ]; rw [hcv, hqmv]
      exact p123_num_bound_negB (β_lo := 0) (β_hi := 0) hx12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) log3_bounds.1 log3_bounds.2 (by norm_num)
        (by norm_num) (by norm_num)
    rw [hφv]; linarith only [hp]
  · -- d = 4
    have hφv : φ = 2 := by dsimp [φ]; rw [show (4 : ℕ).totient = 2 by decide]; norm_num
    have hcv : c = 2 := by rw [hc_eq, hφv]
    have hqmv : (qmaxNat 4 : ℝ) = 4 := by norm_num [qmaxNat]
    have hp : p123 * Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ 0.001240 := by
      dsimp [p123, δ]; rw [hcv, hqmv]
      exact p123_num_bound_posB (β_lo := 0) (β_hi := 0) hx12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) log4_bounds.1 log4_bounds.2 (by norm_num)
        (by norm_num) (by norm_num)
    rw [hφv]; linarith only [hp]
  · -- d = 5
    have hφv : φ = 4 := by dsimp [φ]; rw [show (5 : ℕ).totient = 4 by decide]; norm_num
    have hcv : c = 4 := by rw [hc_eq, hφv]
    have hqmv : (qmaxNat 5 : ℝ) = 5 := by norm_num [qmaxNat]
    have hp : p123 * Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ 0.001190 := by
      dsimp [p123, δ]; rw [hcv, hqmv]
      exact p123_num_bound_negB hx12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num; exact log2_bounds.1) (by norm_num; exact log2_bounds.2) (by norm_num)
        log5_bounds.1 log5_bounds.2 (by norm_num) (by norm_num) (by norm_num)
    rw [hφv]; linarith only [hp]
  · -- d = 6
    have hφv : φ = 2 := by dsimp [φ]; rw [show (6 : ℕ).totient = 2 by decide]; norm_num
    have hcv : c = 2 := by rw [hc_eq, hφv]
    have hqmv : (qmaxNat 6 : ℝ) = 3 := by norm_num [qmaxNat]
    have hp : p123 * Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ 0.001205 := by
      dsimp [p123, δ]; rw [hcv, hqmv]
      exact p123_num_bound_negB (β_lo := 0) (β_hi := 0) hx12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) log3_bounds.1 log3_bounds.2 (by norm_num)
        (by norm_num) (by norm_num)
    rw [hφv]; linarith only [hp]
  · -- d = 7
    have hφv : φ = 6 := by dsimp [φ]; rw [show (7 : ℕ).totient = 6 by decide]; norm_num
    have hcv : c = 6 := by rw [hc_eq, hφv]
    have hqmv : (qmaxNat 7 : ℝ) = 7 := by norm_num [qmaxNat]
    have hp : p123 * Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ 0.001205 := by
      dsimp [p123, δ]; rw [hcv, hqmv]
      exact p123_num_bound_negB hx12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num; exact log3_bounds.1) (by norm_num; exact log3_bounds.2) (by norm_num)
        log7_bounds.1 log7_bounds.2 (by norm_num) (by norm_num) (by norm_num)
    rw [hφv]; linarith only [hp]
  · -- d = 8
    have hφv : φ = 4 := by dsimp [φ]; rw [show (8 : ℕ).totient = 4 by decide]; norm_num
    have hcv : c = 4 := by rw [hc_eq, hφv]
    have hqmv : (qmaxNat 8 : ℝ) = 8 := by norm_num [qmaxNat]
    have hp : p123 * Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ 0.001269 := by
      dsimp [p123, δ]; rw [hcv, hqmv]
      exact p123_num_bound_posB hx12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num; exact log2_bounds.1) (by norm_num; exact log2_bounds.2) (by norm_num)
        log8_bounds.1 log8_bounds.2 (by norm_num) (by norm_num) (by norm_num)
    rw [hφv]; linarith only [hp]
  · -- d = 10
    have hφv : φ = 4 := by dsimp [φ]; rw [show (10 : ℕ).totient = 4 by decide]; norm_num
    have hcv : c = 4 := by rw [hc_eq, hφv]
    have hqmv : (qmaxNat 10 : ℝ) = 5 := by norm_num [qmaxNat]
    have hp : p123 * Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ 0.001190 := by
      dsimp [p123, δ]; rw [hcv, hqmv]
      exact p123_num_bound_negB hx12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num; exact log2_bounds.1) (by norm_num; exact log2_bounds.2) (by norm_num)
        log5_bounds.1 log5_bounds.2 (by norm_num) (by norm_num) (by norm_num)
    rw [hφv]; linarith only [hp]

private lemma exists_mod9_conductor3_char :
    ∃ (χ₀ : DirichletCharacter ℂ 9) (χ₃ : DirichletCharacter ℂ 3),
      χ₀ ≠ 1 ∧ χ₃ ≠ 1 ∧ ∀ n : ℕ, χ₀ (n : ZMod 9) = χ₃ (n : ZMod 3) := by
  classical
  have hcard3 : (Finset.univ : Finset (DirichletCharacter ℂ 3)).card = 2 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    decide
  have hne : ((Finset.univ : Finset (DirichletCharacter ℂ 3)).erase 1).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h1 := Finset.card_erase_of_mem (Finset.mem_univ (1 : DirichletCharacter ℂ 3))
    rw [hemp, Finset.card_empty, hcard3] at h1
    omega
  obtain ⟨χ₃, hχ₃_mem⟩ := hne
  have hχ₃_ne1 : χ₃ ≠ 1 := (Finset.mem_erase.mp hχ₃_mem).1
  let h39 : 3 ∣ 9 := by decide
  let χ₀ : DirichletCharacter ℂ 9 := DirichletCharacter.changeLevel h39 χ₃
  have hagree : ∀ n : ℕ, χ₀ (n : ZMod 9) = χ₃ (n : ZMod 3) := by
    intro n
    by_cases hcop : Nat.Coprime n 3
    · have hcop9 : Nat.Coprime n 9 := by
        have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
        rw [h9]
        exact hcop.pow_right 2
      have hu9 : IsUnit (n : ZMod 9) := (ZMod.isUnit_iff_coprime n 9).mpr hcop9
      obtain ⟨u, hu⟩ := hu9
      rw [← hu]
      dsimp [χ₀]
      rw [DirichletCharacter.changeLevel_eq_cast_of_dvd]
      simp [hu]
    · have hncop9 : ¬ Nat.Coprime n 9 := by
        intro hc9
        exact hcop (hc9.coprime_dvd_right h39)
      have hnu9 : ¬ IsUnit (n : ZMod 9) := fun hu => hncop9 ((ZMod.isUnit_iff_coprime n 9).mp hu)
      have hnu3 : ¬ IsUnit (n : ZMod 3) := fun hu => hcop ((ZMod.isUnit_iff_coprime n 3).mp hu)
      rw [MulChar.map_nonunit χ₀ hnu9, MulChar.map_nonunit χ₃ hnu3]
  have hχ₀_ne1 : χ₀ ≠ 1 := by
    intro heq
    apply hχ₃_ne1
    ext x
    let m : ℕ := ZMod.val (x : ZMod 3)
    have hm : (m : ZMod 3) = (x : ZMod 3) := ZMod.natCast_zmod_val (x : ZMod 3)
    rw [← hm]
    have h1 := hagree m
    rw [heq] at h1
    by_cases hcop : Nat.Coprime m 3
    · have hcop9 : Nat.Coprime m 9 := by
        have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
        rw [h9]; exact hcop.pow_right 2
      have hu9 : IsUnit (m : ZMod 9) := (ZMod.isUnit_iff_coprime m 9).mpr hcop9
      have hu3 : IsUnit (m : ZMod 3) := (ZMod.isUnit_iff_coprime m 3).mpr hcop
      rw [MulChar.one_apply hu9] at h1
      rw [← h1, MulChar.one_apply hu3]
    · have hnu3 : ¬ IsUnit (m : ZMod 3) := fun hu => hcop ((ZMod.isUnit_iff_coprime m 3).mp hu)
      rw [MulChar.map_nonunit χ₃ hnu3, MulChar.map_nonunit (1 : DirichletCharacter ℂ 3) hnu3]
  exact ⟨χ₀, χ₃, hχ₀_ne1, hχ₃_ne1, hagree⟩

private lemma part2_orth_sum_mod9 (hGRH : GRHHyp) {a : ℕ} (ha : a.Coprime 9)
    {x y : ℝ} (hx : (10 : ℝ) ^ 12 ≤ x)
    (hyl : x * Real.exp (-(6 / Real.sqrt x)) ≤ y)
    (hyh : y ≤ x * Real.exp (6 / Real.sqrt x)) :
    let δ : ℝ := 6 / Real.sqrt x
    let p9 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (9 : ℝ) * Real.log (2 / δ)) -
      0.416 * Real.log (2 / δ) + 1.922 * Real.log (9 : ℝ) + 11.232
    let p3 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (3 : ℝ) * Real.log (2 / δ)) -
      0.416 * Real.log (2 / δ) + 1.922 * Real.log (3 : ℝ) + 11.232
    let extra9 : ℝ := (3 / 2 : ℝ) * (2.62 * Real.log (9 : ℝ) + 11.78) + 0.012 +
      5 * (Real.log x + 2 * δ) + (Real.log (9 : ℝ) / Real.log 2) * (Real.log x + 2 * δ)
    let S_ap := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      if Nat.ModEq 9 n a then ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) else (0 : ℝ)
    let S_princ := (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
        (1 : DirichletCharacter ℂ 9) (n : ZMod 9)).re
    |(6 : ℝ) * S_ap - S_princ| ≤ Real.sqrt y * (1 + δ ^ 2 / 8) * (4 * p9 + p3) + 5 * extra9 := by
  classical
  intro δ p9 p3 extra9 S_ap S_princ
  have hx340 : (340000 : ℝ) ≤ x := by linarith only [hx]
  have hsx_ge : (10 : ℝ) ^ 6 ≤ Real.sqrt x := by rw [← sqrt_1e12]; exact Real.sqrt_le_sqrt hx
  have hd9_lt : (9 : ℝ) < Real.sqrt x := by linarith only [hsx_ge]
  have hd3_lt : (3 : ℝ) < Real.sqrt x := by linarith only [hsx_ge]
  have hδ_lo : 2 / Real.sqrt x ≤ δ := by dsimp [δ]; gcongr; norm_num
  have hδ_hi : δ ≤ 32 / Real.sqrt x := by dsimp [δ]; gcongr; norm_num
  have hφ9 : ((9 : ℕ).totient : ℝ) = 6 := by rw [show (9 : ℕ).totient = 6 by decide]; norm_num
  have horth := smooth_orthogonality (d := 9) ha y δ
  have hS_ap_re : ((6 : ℝ) * S_ap : ℝ) = (((9 : ℕ).totient : ℂ) *
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        if Nat.ModEq 9 n a then
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ)
        else 0)).re := by
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Complex.re_sum, hφ9]
    congr 1; refine Finset.sum_congr rfl fun n _ => ?_; split_ifs <;> simp
  have hsplit_char :
      ∑ χ : DirichletCharacter ℂ 9, χ (a : ZMod 9)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod 9) =
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
          (1 : DirichletCharacter ℂ 9) (n : ZMod 9)) +
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ 9 => χ ≠ 1), χ (a : ZMod 9)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod 9) := by
    have ha1 : (1 : DirichletCharacter ℂ 9) (a : ZMod 9)⁻¹ = 1 := by
      have hu : IsUnit (a : ZMod 9)⁻¹ := by
        obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a 9).mpr ha
        rw [← hu, ZMod.inv_coe_unit]; exact (u⁻¹).isUnit
      exact MulChar.one_apply hu
    have h1 := Finset.add_sum_erase Finset.univ (fun χ : DirichletCharacter ℂ 9 => χ (a : ZMod 9)⁻¹ *
      ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod 9))
      (Finset.mem_univ 1)
    have heq_f : Finset.univ.erase (1 : DirichletCharacter ℂ 9) =
        Finset.univ.filter (fun χ : DirichletCharacter ℂ 9 => χ ≠ 1) := by ext χ; simp
    rw [← h1, ha1, one_mul, heq_f]
  have hdiff_eq : |(6 : ℝ) * S_ap - S_princ| =
      |(∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ 9 => χ ≠ 1), χ (a : ZMod 9)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod 9)).re| := by
    rw [hS_ap_re, horth, hsplit_char, Complex.add_re]; congr 1; dsimp [S_princ]; ring
  rw [hdiff_eq]
  obtain ⟨χ₀, χ₃, hχ₀_ne1, hχ₃_ne1, hagree⟩ := exists_mod9_conductor3_char
  set S_np := Finset.univ.filter (fun χ : DirichletCharacter ℂ 9 => χ ≠ 1)
  have hχ₀_mem : χ₀ ∈ S_np := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ₀_ne1⟩
  have hcard_np : S_np.card = 5 := by
    have hc1 := Finset.card_filter_add_card_filter_not (fun χ : DirichletCharacter ℂ 9 => χ ≠ 1) (s := Finset.univ)
    have heq1 : (Finset.univ.filter (fun χ : DirichletCharacter ℂ 9 => ¬ χ ≠ 1)) = {1} := by ext χ; simp
    rw [heq1, Finset.card_singleton] at hc1
    have hcard_univ : (Finset.univ : Finset (DirichletCharacter ℂ 9)).card = 6 := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      decide
    rw [hcard_univ] at hc1
    change S_np.card + 1 = 6 at hc1
    omega
  have hcard_er : (S_np.erase χ₀).card = 4 := by
    rw [Finset.card_erase_of_mem hχ₀_mem, hcard_np]
  let g : DirichletCharacter ℂ 9 → ℂ := fun χ => χ (a : ZMod 9)⁻¹ *
    ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod 9)
  have hbound_χ₀ : ‖g χ₀‖ ≤ Real.sqrt y * (1 + δ ^ 2 / 8) * p3 + extra9 := by
    dsimp [g]
    rw [norm_mul]
    have h1 : ‖χ₀ (a : ZMod 9)⁻¹‖ * ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ₀ (n : ZMod 9)‖ ≤
        ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ₃ (n : ZMod 3)‖ := by
      have hsum_eq : ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ₀ (n : ZMod 9) =
          ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ₃ (n : ZMod 3) :=
        Finset.sum_congr rfl fun n _ => by rw [hagree n]
      rw [hsum_eq]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ₀.norm_le_one (a : ZMod 9)⁻¹)
    have h2 := nonprincipal_smooth_bound hGRH (d := 3) (by norm_num) χ₃ hχ₃_ne1 hx340 hd3_lt hδ_lo hδ_hi hyl hyh
    have hqm3 : (qmaxNat 3 : ℝ) = 3 := by norm_num [qmaxNat]
    rw [hqm3] at h2
    have h3cast : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
    rw [h3cast] at h2
    have hextra_mono :
        (3 / 2 : ℝ) * (2.62 * Real.log (3 : ℝ) + 11.78) + 0.012 +
          5 * (Real.log x + 2 * δ) + (Real.log (3 : ℝ) / Real.log 2) * (Real.log x + 2 * δ) ≤ extra9 := by
      have h39 : Real.log (3 : ℝ) ≤ Real.log (9 : ℝ) := Real.log_le_log (by norm_num) (by norm_num)
      have hlogx_nn : 0 ≤ Real.log x + 2 * δ := by
        have h1x : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
        have h1' : 0 ≤ Real.log x := Real.log_nonneg h1x
        have h2' : 0 ≤ δ := by dsimp [δ]; positivity
        linarith only [h1', h2']
      have hdiv : Real.log (3 : ℝ) / Real.log 2 ≤ Real.log (9 : ℝ) / Real.log 2 :=
        div_le_div_of_nonneg_right h39 (by linarith only [log2_bounds.1])
      dsimp [extra9]
      nlinarith only [h39, hlogx_nn, hdiv]
    have h2' : ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ₃ (n : ZMod 3)‖ ≤
        Real.sqrt y * (1 + δ ^ 2 / 8) * p3 + extra9 := by
      change ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ₃ (n : ZMod 3)‖ ≤
        Real.sqrt y * (1 + δ ^ 2 / 8) * p3 +
          ((3 / 2 : ℝ) * (2.62 * Real.log (3 : ℝ) + 11.78) + 0.012 +
            5 * (Real.log x + 2 * δ) + (Real.log (3 : ℝ) / Real.log 2) * (Real.log x + 2 * δ)) at h2
      linarith only [h2, hextra_mono]
    exact h1.trans h2'
  have hbound_other : ∀ χ ∈ S_np.erase χ₀, ‖g χ‖ ≤ Real.sqrt y * (1 + δ ^ 2 / 8) * p9 + extra9 := by
    intro χ hχ
    have hχ1 : χ ≠ 1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hχ)).2
    dsimp [g]
    rw [norm_mul]
    have h2 := nonprincipal_smooth_bound hGRH (d := 9) (by norm_num) χ hχ1 hx340 hd9_lt hδ_lo hδ_hi hyl hyh
    have hqm9 : (qmaxNat 9 : ℝ) = 9 := by norm_num [qmaxNat]
    rw [hqm9] at h2
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one (a : ZMod 9)⁻¹)).trans h2
  calc |(∑ χ ∈ S_np, g χ).re|
      ≤ ‖∑ χ ∈ S_np, g χ‖ := Complex.abs_re_le_norm _
    _ = ‖g χ₀ + ∑ χ ∈ S_np.erase χ₀, g χ‖ := by rw [Finset.add_sum_erase S_np g hχ₀_mem]
    _ ≤ ‖g χ₀‖ + ‖∑ χ ∈ S_np.erase χ₀, g χ‖ := norm_add_le _ _
    _ ≤ ‖g χ₀‖ + ∑ χ ∈ S_np.erase χ₀, ‖g χ‖ := by
      have hns := norm_sum_le (S_np.erase χ₀) g
      linarith only [hns]
    _ ≤ (Real.sqrt y * (1 + δ ^ 2 / 8) * p3 + extra9) +
        ∑ _χ ∈ S_np.erase χ₀, (Real.sqrt y * (1 + δ ^ 2 / 8) * p9 + extra9) := by
      have hss := Finset.sum_le_sum hbound_other
      linarith only [hbound_χ₀, hss]
    _ = Real.sqrt y * (1 + δ ^ 2 / 8) * (4 * p9 + p3) + 5 * extra9 := by
      rw [Finset.sum_const, hcard_er, nsmul_eq_mul]; push_cast; ring

private lemma part2_case_9_hi (hGRH : GRHHyp) {a n : ℕ} (ha : a.Coprime 9) (hn : (10 : ℕ) ^ 12 < n) :
    let δ : ℝ := 6 / Real.sqrt (n : ℝ)
    let p9 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (9 : ℝ) * Real.log (2 / δ)) -
      0.416 * Real.log (2 / δ) + 1.922 * Real.log (9 : ℝ) + 11.232
    let p3 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (3 : ℝ) * Real.log (2 / δ)) -
      0.416 * Real.log (2 / δ) + 1.922 * Real.log (3 : ℝ) + 11.232
    let extra9 : ℝ := (3 / 2 : ℝ) * (2.62 * Real.log (9 : ℝ) + 11.78) + 0.012 +
      5 * (Real.log (n : ℝ) + 2 * δ) + (Real.log (9 : ℝ) / Real.log 2) * (Real.log (n : ℝ) + 2 * δ)
    psiAP (n : ℝ) 9 a ≤ (n : ℝ) / 6 + Real.sqrt (n : ℝ) *
      ((Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * (4 * p9 + p3) + 5 * extra9 / Real.sqrt (n : ℝ)) / 6 +
        (1 / 6) * Real.exp δ * (Real.log (n : ℝ) + 2 * δ) ^ 2 / (8 * Real.pi) +
        (1 + 1.2 * δ)) := by
  intro δ p9 p3 extra9
  have hx12 : (10 : ℝ) ^ 12 ≤ (n : ℝ) := by exact_mod_cast hn.le
  have hx0 : (0 : ℝ) < (n : ℝ) := by linarith only [hx12]
  have hsx_ge : (10 : ℝ) ^ 6 ≤ Real.sqrt (n : ℝ) := by rw [← sqrt_1e12]; exact Real.sqrt_le_sqrt hx12
  have hsx_pos : 0 < Real.sqrt (n : ℝ) := by linarith only [hsx_ge]
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 6 / (10 : ℝ) ^ 6 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_ge
  have hδ18 : δ ≤ 1 / 18 := by linarith only [hδ_le]
  have hsinh2 : ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 ≤ 1 + δ ^ 2 / 8 := by
    have heq : (Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ =
        (Real.exp (δ / 2) - Real.exp (-(δ / 2))) / (2 * (δ / 2)) := by ring
    rw [heq]
    have hs := sinh_div_sq_le (by positivity : 0 < δ / 2) (by linarith only [hδ18])
    linarith only [hs]
  have hsw := (smoothPhi_ap_sandwich (by linarith only [hx12] : (2 : ℝ) ≤ (n : ℝ)) hδ0 9 a).2
  set y : ℝ := (n : ℝ) * Real.exp δ
  have hsy_sq : Real.sqrt y = Real.sqrt (n : ℝ) * Real.exp (δ / 2) := by
    dsimp [y]; rw [Real.sqrt_mul hx0.le]; congr 1
    refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
    rw [← Real.exp_add]; ring_nf
  have hyl : (n : ℝ) * Real.exp (-δ) ≤ y :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hδ0])) hx0.le
  have ho_raw := part2_orth_sum_mod9 hGRH ha hx12 hyl le_rfl
  change |(6 : ℝ) * (∑ k ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      if Nat.ModEq 9 k a then ArithmeticFunction.vonMangoldt k * smoothPhi δ (Real.log ((k : ℝ) / y)) else (0 : ℝ)) -
    (∑ k ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt k * smoothPhi δ (Real.log ((k : ℝ) / y)) : ℝ) : ℂ) *
        (1 : DirichletCharacter ℂ 9) (k : ZMod 9)).re| ≤
    Real.sqrt y * (1 + δ ^ 2 / 8) * (4 * p9 + p3) + 5 * extra9 at ho_raw
  have ho := (abs_le.mp ho_raw).2
  have hylo : 73.2 ≤ y * Real.exp (-δ) := by
    have h1 : y * Real.exp (-δ) = (n : ℝ) := by dsimp [y]; rw [mul_assoc, ← Real.exp_add]; simp
    have h2 : (73.2 : ℝ) ≤ (10 : ℝ) ^ 12 := by norm_num
    linarith only [h1, h2, hx12]
  have hprinc := (smooth_principal_avg_bounds hGRH (d := 9) (by norm_num) hylo hδ0).2
  have hyexp : y * Real.exp δ = (n : ℝ) * Real.exp (2 * δ) := by
    dsimp [y]; rw [mul_assoc, ← Real.exp_add, two_mul]
  have hsq2 : Real.sqrt ((n : ℝ) * Real.exp (2 * δ)) = Real.sqrt (n : ℝ) * Real.exp δ := by
    rw [Real.sqrt_mul hx0.le]; congr 1
    refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
    rw [← Real.exp_add]; ring_nf
  have hlog2 : Real.log ((n : ℝ) * Real.exp (2 * δ)) = Real.log (n : ℝ) + 2 * δ := by
    rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
  conv at hprinc => rhs; rw [hyexp, hsq2, hlog2]
  have hexp12 : Real.exp δ * (1 + δ ^ 2 / 8) - 1 ≤ δ * (1 + 1.2 * δ) := by
    have he1 := exp_sub_one_le_of_nonneg_le_half hδ0.le (by linarith only [hδ18])
    have h18_sq : δ ^ 2 ≤ 1 / 324 := by nlinarith only [hδ0, hδ18]
    have hprod : Real.exp δ * (1 + δ ^ 2 / 8) ≤ (1 + δ + δ ^ 2) * (1 + δ ^ 2 / 8) :=
      mul_le_mul (by linarith only [he1]) le_rfl (by positivity) (by positivity)
    have hring : (1 + δ + δ ^ 2) * (1 + δ ^ 2 / 8) - 1 = δ + (9 / 8 : ℝ) * δ ^ 2 + (δ ^ 2 * (δ + δ ^ 2)) / 8 := by ring
    have hdeg : δ ^ 2 * (δ + δ ^ 2) ≤ δ ^ 2 * (1 / 18 + 1 / 324) :=
      mul_le_mul_of_nonneg_left (by linarith only [hδ18, h18_sq]) (sq_nonneg δ)
    linarith only [hprod, hring, hdeg, sq_nonneg δ]
  have hsh : y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 - (n : ℝ) ≤
      6 * Real.sqrt (n : ℝ) * (1 + 1.2 * δ) := by
    have hy_nn : 0 ≤ y := by dsimp [y]; positivity
    have h1 : y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 - (n : ℝ) ≤
        (n : ℝ) * (δ * (1 + 1.2 * δ)) := by
      calc y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 - (n : ℝ)
          ≤ y * (1 + δ ^ 2 / 8) - (n : ℝ) := sub_le_sub_right (mul_le_mul_of_nonneg_left hsinh2 hy_nn) _
        _ = (n : ℝ) * (Real.exp δ * (1 + δ ^ 2 / 8) - 1) := by dsimp [y]; ring
        _ ≤ (n : ℝ) * (δ * (1 + 1.2 * δ)) := mul_le_mul_of_nonneg_left hexp12 hx0.le
    have h2 : (n : ℝ) * (δ * (1 + 1.2 * δ)) = 6 * Real.sqrt (n : ℝ) * (1 + 1.2 * δ) := by
      dsimp [δ]; field_simp [hsx_pos.ne']; exact (Real.sq_sqrt hx0.le).symm
    linarith only [h1, h2]
  rw [hsy_sq] at ho
  have hsw' : psiAP (n : ℝ) 9 a ≤ ∑ k ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      if Nat.ModEq 9 k a then ArithmeticFunction.vonMangoldt k * smoothPhi δ (Real.log ((k : ℝ) / y)) else (0 : ℝ) := by
    simpa only [y] using hsw
  have h6 : 6 * psiAP (n : ℝ) 9 a - (n : ℝ) ≤
      6 * Real.sqrt (n : ℝ) * (1 + 1.2 * δ) +
      Real.sqrt (n : ℝ) * Real.exp δ * (Real.log (n : ℝ) + 2 * δ) ^ 2 / (8 * Real.pi) +
      (Real.sqrt (n : ℝ) * Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * (4 * p9 + p3) + 5 * extra9) := by
    linarith only [hsw', ho, hprinc, hsh]
  have hdiv : Real.sqrt (n : ℝ) * (5 * extra9 / Real.sqrt (n : ℝ)) = 5 * extra9 := by
    field_simp [hsx_pos.ne']
  have halg : Real.sqrt (n : ℝ) *
      ((Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * (4 * p9 + p3) + 5 * extra9 / Real.sqrt (n : ℝ)) / 6 +
        (1 / 6) * Real.exp δ * (Real.log (n : ℝ) + 2 * δ) ^ 2 / (8 * Real.pi) + (1 + 1.2 * δ)) * 6 =
      6 * Real.sqrt (n : ℝ) * (1 + 1.2 * δ) +
      Real.sqrt (n : ℝ) * Real.exp δ * (Real.log (n : ℝ) + 2 * δ) ^ 2 / (8 * Real.pi) +
      (Real.sqrt (n : ℝ) * Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * (4 * p9 + p3) + 5 * extra9) := by
    have hring : Real.sqrt (n : ℝ) *
        ((Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * (4 * p9 + p3) + 5 * extra9 / Real.sqrt (n : ℝ)) / 6 +
          (1 / 6) * Real.exp δ * (Real.log (n : ℝ) + 2 * δ) ^ 2 / (8 * Real.pi) + (1 + 1.2 * δ)) * 6 =
        6 * Real.sqrt (n : ℝ) * (1 + 1.2 * δ) +
        Real.sqrt (n : ℝ) * Real.exp δ * (Real.log (n : ℝ) + 2 * δ) ^ 2 / (8 * Real.pi) +
        (Real.sqrt (n : ℝ) * Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * (4 * p9 + p3) +
          Real.sqrt (n : ℝ) * (5 * extra9 / Real.sqrt (n : ℝ))) := by ring
    rw [hring, hdiv]
  linarith only [h6, halg]

private lemma part2_case_9_lo (hGRH : GRHHyp) {a n : ℕ} (ha : a.Coprime 9) (hn : (10 : ℕ) ^ 12 < n) :
    let δ : ℝ := 6 / Real.sqrt (n : ℝ)
    let p9 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (9 : ℝ) * Real.log (2 / δ)) -
      0.416 * Real.log (2 / δ) + 1.922 * Real.log (9 : ℝ) + 11.232
    let p3 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (3 : ℝ) * Real.log (2 / δ)) -
      0.416 * Real.log (2 / δ) + 1.922 * Real.log (3 : ℝ) + 11.232
    let extra9 : ℝ := (3 / 2 : ℝ) * (2.62 * Real.log (9 : ℝ) + 11.78) + 0.012 +
      5 * (Real.log (n : ℝ) + 2 * δ) + (Real.log (9 : ℝ) / Real.log 2) * (Real.log (n : ℝ) + 2 * δ)
    (n : ℝ) / 6 - Real.sqrt (n : ℝ) *
      (((1 + δ ^ 2 / 8) * (4 * p9 + p3) + 5 * extra9 / Real.sqrt (n : ℝ)) / 6 +
        (1 / 6) * (Real.log (n : ℝ)) ^ 2 / (8 * Real.pi) +
        (1 / 6) * (Real.log (9 : ℝ) / Real.log 2) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) + 1) ≤
      psiAP (n : ℝ) 9 a := by
  intro δ p9 p3 extra9
  have hx12 : (10 : ℝ) ^ 12 ≤ (n : ℝ) := by exact_mod_cast hn.le
  have hx0 : (0 : ℝ) < (n : ℝ) := by linarith only [hx12]
  have hsx_ge : (10 : ℝ) ^ 6 ≤ Real.sqrt (n : ℝ) := by rw [← sqrt_1e12]; exact Real.sqrt_le_sqrt hx12
  have hsx_pos : 0 < Real.sqrt (n : ℝ) := by linarith only [hsx_ge]
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 6 / (10 : ℝ) ^ 6 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_ge
  have hδ18 : δ ≤ 1 / 18 := by linarith only [hδ_le]
  have hp9_nn : 0 ≤ p9 := p123_nonneg_of_bounds hx12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp3_nn : 0 ≤ p3 := p123_nonneg_of_bounds hx12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp_nn : 0 ≤ 4 * p9 + p3 := by linarith only [hp9_nn, hp3_nn]
  have hsinh_ge1 : (1 : ℝ) ≤ ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 := by
    have h3 : 1 ≤ (Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ := by
      rw [one_le_div hδ0]
      have hpos : 0 < Real.exp (δ / 2) := Real.exp_pos _
      have hsq : 1 + δ / 2 + (δ / 2) ^ 2 / 2 ≤ Real.exp (δ / 2) := by
        have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ δ / 2) 3
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        linarith only [hsum]
      have hinv : Real.exp (-(δ / 2)) ≤ 1 - δ / 2 + (δ / 2) ^ 2 / 2 := by
        rw [Real.exp_neg, inv_le_iff_one_le_mul₀ hpos]
        have hprod : (1 - δ / 2 + (δ / 2) ^ 2 / 2) * (1 + δ / 2 + (δ / 2) ^ 2 / 2) = 1 + (δ / 2) ^ 4 / 4 := by ring
        have hmul := mul_le_mul_of_nonneg_left hsq (by nlinarith only [hδ0, hδ18] : 0 ≤ 1 - δ / 2 + (δ / 2) ^ 2 / 2)
        have h4 : 0 ≤ (δ / 2) ^ 4 / 4 := by positivity
        linarith only [hprod, hmul, h4]
      linarith only [hsq, hinv]
    nlinarith only [h3]
  have hcard9 : ((9 : ℕ).primeFactors.card : ℝ) ≤ Real.log (9 : ℝ) / Real.log 2 :=
    card_primeFactors_le_log_div_log2 9 (by norm_num)
  have hsw := (smoothPhi_ap_sandwich (by linarith only [hx12] : (2 : ℝ) ≤ (n : ℝ)) hδ0 9 a).1
  set y : ℝ := (n : ℝ) * Real.exp (-δ)
  have hsy_le : Real.sqrt y ≤ Real.sqrt (n : ℝ) := by
    apply Real.sqrt_le_sqrt
    have : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hδ0])
    dsimp [y]; nlinarith only [this, hx0]
  have hyh : y ≤ (n : ℝ) * Real.exp δ :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hδ0])) hx0.le
  have ho_raw := part2_orth_sum_mod9 hGRH ha hx12 le_rfl hyh
  change |(6 : ℝ) * (∑ k ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      if Nat.ModEq 9 k a then ArithmeticFunction.vonMangoldt k * smoothPhi δ (Real.log ((k : ℝ) / y)) else (0 : ℝ)) -
    (∑ k ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt k * smoothPhi δ (Real.log ((k : ℝ) / y)) : ℝ) : ℂ) *
        (1 : DirichletCharacter ℂ 9) (k : ZMod 9)).re| ≤
    Real.sqrt y * (1 + δ ^ 2 / 8) * (4 * p9 + p3) + 5 * extra9 at ho_raw
  have ho := (abs_le.mp ho_raw).1
  have hylo : 73.2 ≤ y * Real.exp (-δ) := by
    have h1 : 1 - 2 * δ ≤ Real.exp (-2 * δ) := by linarith only [Real.add_one_le_exp (-2 * δ)]
    have h2 : y * Real.exp (-δ) = (n : ℝ) * Real.exp (-2 * δ) := by
      dsimp [y]; rw [mul_assoc, ← Real.exp_add]; ring_nf
    have h3 : (1000 : ℝ) ≤ (10 : ℝ) ^ 12 := by norm_num
    rw [h2]; nlinarith only [h1, hδ18, hx12, h3]
  have hprinc := (smooth_principal_avg_bounds hGRH (d := 9) (by norm_num) hylo hδ0).1
  have hyexp : y * Real.exp δ = (n : ℝ) := by dsimp [y]; rw [mul_assoc, ← Real.exp_add]; simp
  have hyexp' : Real.exp δ * y = (n : ℝ) := by rw [mul_comm]; exact hyexp
  rw [hyexp, hyexp'] at hprinc
  rw [hyexp'] at ho
  have hsw' : (∑ k ∈ Finset.Icc 1 ⌊(n : ℝ)⌋₊,
      if Nat.ModEq 9 k a then ArithmeticFunction.vonMangoldt k * smoothPhi δ (Real.log ((k : ℝ) / y)) else (0 : ℝ)) ≤
      psiAP (n : ℝ) 9 a := by
    have hrew : Real.exp δ * ((n : ℝ) * Real.exp (-δ)) = (n : ℝ) := hyexp'
    rw [hrew] at hsw
    exact hsw
  have hsh_lo : (n : ℝ) - 6 * Real.sqrt (n : ℝ) ≤ y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 := by
    have h1 : (n : ℝ) * (1 - δ) ≤ y := by
      have := one_sub_exp_neg_le_of_nonneg (u := δ)
      dsimp [y]; nlinarith only [this, hx0]
    have h2 : (n : ℝ) * δ = 6 * Real.sqrt (n : ℝ) := by
      dsimp [δ]; field_simp [hsx_pos.ne']; exact (Real.sq_sqrt hx0.le).symm
    have h3 : (n : ℝ) - 6 * Real.sqrt (n : ℝ) ≤ y := by linarith only [h1, h2]
    have hy_nn : 0 ≤ y := by dsimp [y]; positivity
    nlinarith only [h3, hsinh_ge1, hy_nn]
  have hsy_mul : Real.sqrt y * (1 + δ ^ 2 / 8) * (4 * p9 + p3) ≤
      Real.sqrt (n : ℝ) * (1 + δ ^ 2 / 8) * (4 * p9 + p3) := by
    have hnn : 0 ≤ (1 + δ ^ 2 / 8) * (4 * p9 + p3) := by positivity
    nlinarith only [hsy_le, hnn]
  have hcard_mul : ((9 : ℕ).primeFactors.card : ℝ) * Real.log (n : ℝ) ≤
      (Real.log (9 : ℝ) / Real.log 2) * Real.log (n : ℝ) :=
    mul_le_mul_of_nonneg_right hcard9 (Real.log_nonneg (le_trans (by norm_num) hx12))
  have hdiv1 : Real.sqrt (n : ℝ) * (5 * extra9 / Real.sqrt (n : ℝ)) = 5 * extra9 := by
    field_simp [hsx_pos.ne']
  have hdiv2 : Real.sqrt (n : ℝ) * ((Real.log (9 : ℝ) / Real.log 2) * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) =
      (Real.log (9 : ℝ) / Real.log 2) * Real.log (n : ℝ) := by
    field_simp [hsx_pos.ne']
  have h6 : (n : ℝ) - 6 * Real.sqrt (n : ℝ) - Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (8 * Real.pi) -
      (Real.log (9 : ℝ) / Real.log 2) * Real.log (n : ℝ) -
      (Real.sqrt (n : ℝ) * (1 + δ ^ 2 / 8) * (4 * p9 + p3) + 5 * extra9) ≤ 6 * psiAP (n : ℝ) 9 a := by
    linarith only [hsw', ho, hprinc, hsh_lo, hsy_mul, hcard_mul]
  have halg : Real.sqrt (n : ℝ) *
      (((1 + δ ^ 2 / 8) * (4 * p9 + p3) + 5 * extra9 / Real.sqrt (n : ℝ)) / 6 +
        (1 / 6) * (Real.log (n : ℝ)) ^ 2 / (8 * Real.pi) +
        (1 / 6) * (Real.log (9 : ℝ) / Real.log 2) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) + 1) * 6 =
      6 * Real.sqrt (n : ℝ) + Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (8 * Real.pi) +
      (Real.log (9 : ℝ) / Real.log 2) * Real.log (n : ℝ) +
      (Real.sqrt (n : ℝ) * (1 + δ ^ 2 / 8) * (4 * p9 + p3) + 5 * extra9) := by
    have hring : Real.sqrt (n : ℝ) *
        (((1 + δ ^ 2 / 8) * (4 * p9 + p3) + 5 * extra9 / Real.sqrt (n : ℝ)) / 6 +
          (1 / 6) * (Real.log (n : ℝ)) ^ 2 / (8 * Real.pi) +
          (1 / 6) * (Real.log (9 : ℝ) / Real.log 2) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) + 1) * 6 =
        6 * Real.sqrt (n : ℝ) + Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / (8 * Real.pi) +
        Real.sqrt (n : ℝ) * ((Real.log (9 : ℝ) / Real.log 2) * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) +
        (Real.sqrt (n : ℝ) * (1 + δ ^ 2 / 8) * (4 * p9 + p3) + Real.sqrt (n : ℝ) * (5 * extra9 / Real.sqrt (n : ℝ))) := by ring
    rw [hring, hdiv1, hdiv2]
  linarith only [h6, halg]

private lemma part2_case_9 (hGRH : GRHHyp) {a n : ℕ} (ha : a.Coprime 9) (hn : (10 : ℕ) ^ 12 < n) :
    |psiAP (n : ℝ) 9 a - (n : ℝ) / ((9 : ℕ).totient : ℝ)| ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) := by
  have hx12 : (10 : ℝ) ^ 12 ≤ (n : ℝ) := by exact_mod_cast hn.le
  have hsx_ge : (10 : ℝ) ^ 6 ≤ Real.sqrt (n : ℝ) := by rw [← sqrt_1e12]; exact Real.sqrt_le_sqrt hx12
  have hsx_pos : 0 < Real.sqrt (n : ℝ) := by linarith only [hsx_ge]
  set δ : ℝ := 6 / Real.sqrt (n : ℝ)
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 6 / (10 : ℝ) ^ 6 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_ge
  set p9 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (9 : ℝ) * Real.log (2 / δ)) -
    0.416 * Real.log (2 / δ) + 1.922 * Real.log (9 : ℝ) + 11.232
  set p3 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (3 : ℝ) * Real.log (2 / δ)) -
    0.416 * Real.log (2 / δ) + 1.922 * Real.log (3 : ℝ) + 11.232
  set extra9 : ℝ := (3 / 2 : ℝ) * (2.62 * Real.log (9 : ℝ) + 11.78) + 0.012 +
    5 * (Real.log (n : ℝ) + 2 * δ) + (Real.log (9 : ℝ) / Real.log 2) * (Real.log (n : ℝ) + 2 * δ)
  have hφ9 : ((9 : ℕ).totient : ℝ) = 6 := by rw [show (9 : ℕ).totient = 6 by decide]; norm_num
  have hp9_nn : 0 ≤ p9 := p123_nonneg_of_bounds hx12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp3_nn : 0 ≤ p3 := p123_nonneg_of_bounds hx12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp_nn : 0 ≤ 4 * p9 + p3 := by linarith only [hp9_nn, hp3_nn]
  have hpsi_hi := part2_case_9_hi hGRH ha hn
  change psiAP (n : ℝ) 9 a ≤ (n : ℝ) / 6 + Real.sqrt (n : ℝ) *
      ((Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * (4 * p9 + p3) + 5 * extra9 / Real.sqrt (n : ℝ)) / 6 +
        (1 / 6) * Real.exp δ * (Real.log (n : ℝ) + 2 * δ) ^ 2 / (8 * Real.pi) +
        (1 + 1.2 * δ)) at hpsi_hi
  have hpsi_lo := part2_case_9_lo hGRH ha hn
  change (n : ℝ) / 6 - Real.sqrt (n : ℝ) *
      (((1 + δ ^ 2 / 8) * (4 * p9 + p3) + 5 * extra9 / Real.sqrt (n : ℝ)) / 6 +
        (1 / 6) * (Real.log (n : ℝ)) ^ 2 / (8 * Real.pi) +
        (1 / 6) * (Real.log (9 : ℝ) / Real.log 2) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) + 1) ≤
      psiAP (n : ℝ) 9 a at hpsi_lo
  set err : ℝ := (Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * (4 * p9 + p3) + 5 * extra9 / Real.sqrt (n : ℝ)) / 6 +
    (1 / 6) * Real.exp δ * (Real.log (n : ℝ) + 2 * δ) ^ 2 / (8 * Real.pi) +
    (1 / 6) * (Real.log (9 : ℝ) / Real.log 2) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) +
    (1 + 1.2 * δ)
  have hlo : (n : ℝ) / ((9 : ℕ).totient : ℝ) - Real.sqrt (n : ℝ) * err ≤ psiAP (n : ℝ) 9 a := by
    rw [hφ9]
    have he1 : 1 ≤ Real.exp (δ / 2) := Real.one_le_exp (by linarith only [hδ0])
    have he2 : 1 ≤ Real.exp δ := Real.one_le_exp hδ0.le
    have hL_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith only [hx12])
    have hsq_le : (Real.log (n : ℝ)) ^ 2 ≤ Real.exp δ * (Real.log (n : ℝ) + 2 * δ) ^ 2 := by
      have : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ) + 2 * δ) ^ 2 := by nlinarith only [hL_nn, hδ0]
      nlinarith only [he2, this, sq_nonneg (Real.log (n : ℝ) + 2 * δ)]
    have hsq_div : (1 / 6) * (Real.log (n : ℝ)) ^ 2 / (8 * Real.pi) ≤
        (1 / 6) * Real.exp δ * (Real.log (n : ℝ) + 2 * δ) ^ 2 / (8 * Real.pi) := by
      have : (1 / 6 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (1 / 6) * Real.exp δ * (Real.log (n : ℝ) + 2 * δ) ^ 2 := by
        linarith only [hsq_le]
      exact div_le_div_of_nonneg_right this (by positivity)
    have h1 : (1 + δ ^ 2 / 8) * (4 * p9 + p3) ≤ Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * (4 * p9 + p3) := by
      have : 0 ≤ (1 + δ ^ 2 / 8) * (4 * p9 + p3) := by positivity
      nlinarith only [he1, this]
    have herr_le :
        ((1 + δ ^ 2 / 8) * (4 * p9 + p3) + 5 * extra9 / Real.sqrt (n : ℝ)) / 6 +
          (1 / 6) * (Real.log (n : ℝ)) ^ 2 / (8 * Real.pi) +
          (1 / 6) * (Real.log (9 : ℝ) / Real.log 2) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) + 1 ≤ err := by
      dsimp [err]; linarith only [h1, hsq_div, hδ0]
    nlinarith only [hpsi_lo, herr_le, hsx_pos]
  have hhi : psiAP (n : ℝ) 9 a ≤ (n : ℝ) / ((9 : ℕ).totient : ℝ) + Real.sqrt (n : ℝ) * err := by
    rw [hφ9]
    have hnn_t : 0 ≤ (1 / 6 : ℝ) * (Real.log (9 : ℝ) / Real.log 2) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
      have : 0 ≤ Real.log (9 : ℝ) := Real.log_nonneg (by norm_num)
      have : 0 < Real.log 2 := by linarith only [log2_bounds.1]
      have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith only [hx12])
      positivity
    have hsub : err - ((Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * (4 * p9 + p3) + 5 * extra9 / Real.sqrt (n : ℝ)) / 6 +
        (1 / 6) * Real.exp δ * (Real.log (n : ℝ) + 2 * δ) ^ 2 / (8 * Real.pi) + (1 + 1.2 * δ)) =
        (1 / 6) * (Real.log (9 : ℝ) / Real.log 2) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
      dsimp [err]; ring
    nlinarith only [hpsi_hi, hsub, hnn_t, hsx_pos]
  apply bound_from_err_cap hx12 hlo hhi
  obtain ⟨_, hexp_d2, _, _, hextra_cap, hprinc_e_cap, hprinc_main_cap⟩ :=
    tail_terms_cap hx12 (d := 9) (by norm_num) (by norm_num) (by decide : qmaxNat 9 ≤ 10)
  have hc9 : min ((9 : ℕ).totient : ℝ) 32 = 6 := by rw [hφ9]; norm_num
  have hqm9 : (qmaxNat 9 : ℝ) = 9 := by norm_num [qmaxNat]
  rw [hc9] at hexp_d2 hextra_cap hprinc_main_cap
  rw [hqm9] at hextra_cap
  rw [hφ9] at hprinc_e_cap
  push_cast at hextra_cap hprinc_e_cap
  change Real.exp (δ / 2) * (1 + δ ^ 2 / 8) ≤ 1.00001 at hexp_d2
  change extra9 / Real.sqrt (n : ℝ) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) ≤ 0.0000001 at hextra_cap
  change Real.exp δ * (Real.log (n : ℝ) + 2 * δ) ^ 2 / (8 * Real.pi) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) ≤ 0.0008395 at hprinc_main_cap
  have hlog_div : Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ 27.6312 / (10 : ℝ) ^ 6 := by
    have h1 := log_pow_div_sqrt_anti 1 (by norm_num) (by norm_num : (340000 : ℝ) ≤ (10 : ℝ) ^ 12) hx12
    rw [pow_one, pow_one, sqrt_1e12] at h1
    exact h1.trans (div_le_div_of_nonneg_right log1e12_bounds.2 (by norm_num))
  have hp9_num : p9 * Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ 0.001245 := by
    dsimp [p9, δ]
    exact p123_num_bound_negB hx12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num; exact log3_bounds.1) (by norm_num; exact log3_bounds.2) (by norm_num)
      log9_bounds.1 log9_bounds.2 (by norm_num) (by norm_num) (by norm_num)
  have hp3_num : p3 * Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ 0.001065 := by
    dsimp [p3, δ]
    exact p123_num_bound_negB hx12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num; exact log3_bounds.1) (by norm_num; exact log3_bounds.2) (by norm_num)
      log3_bounds.1 log3_bounds.2 (by norm_num) (by norm_num) (by norm_num)
  have hring : err * Real.log (n : ℝ) / Real.sqrt (n : ℝ) =
      (Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * (4 * (p9 * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) +
        p3 * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) +
        5 * (extra9 / Real.sqrt (n : ℝ) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)))) / 6 +
      (1 / 6) * (Real.exp δ * (Real.log (n : ℝ) + 2 * δ) ^ 2 / (8 * Real.pi) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ))) +
      (1 / 6) * (Real.log (9 : ℝ) / Real.log 2) * Real.log (n : ℝ) / Real.sqrt (n : ℝ) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) +
      (1 + 1.2 * δ) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
    dsimp [err]; ring
  rw [hring]
  have hL_nn : 0 ≤ Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
    have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith only [hx12])
    positivity
  have hnn_sum : 0 ≤ 4 * (p9 * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) + p3 * Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
    have h1 : 4 * (p9 * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) + p3 * Real.log (n : ℝ) / Real.sqrt (n : ℝ) =
        (4 * p9 + p3) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by ring
    rw [h1]; exact mul_nonneg hp_nn hL_nn
  have hm1 : Real.exp (δ / 2) * (1 + δ ^ 2 / 8) *
      (4 * (p9 * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) + p3 * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) ≤
      1.00001 * (4 * 0.001245 + 0.001065) :=
    mul_le_mul hexp_d2 (by linarith only [hp9_num, hp3_num]) hnn_sum (by norm_num)
  have hm2 : (1 + 1.2 * δ) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) ≤ 1.00001 * (27.6312 / (10 : ℝ) ^ 6) :=
    mul_le_mul (by linarith only [hδ_le]) hlog_div hL_nn (by norm_num)
  linarith only [hm1, hm2, hextra_cap, hprinc_main_cap, hprinc_e_cap]

private lemma range_sum_eq_psiAP (n d a : ℕ) :
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.ModEq d k a), ArithmeticFunction.vonMangoldt k) =
      psiAP (n : ℝ) d a := by
  unfold psiAP
  have hf : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
  rw [hf]
  symm
  refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hk ⊢
    exact ⟨by omega, hk.2⟩
  · intro k hk
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hk
    have hnot : ¬ (1 ≤ k ∧ k ≤ n) := fun h => hk.2 ⟨h, hk.1.2⟩
    have hk0 : k = 0 := by omega
    subst hk0
    exact ArithmeticFunction.map_zero

theorem main_of_grh (hGRH : GRHHyp) :
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) → x2 < x1 → x2.Coprime x1 →
      (8000000000 : ℕ) ≤ x3 → ¬x3 ≤ (10 : ℕ) ^ (12 : ℕ) →
      |∑ x10 ∈ (Finset.range (x3 + (1 : ℕ))).filter (fun x10 => Nat.ModEq x1 x10 x2),
        ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3) := by
  intro d a n hd3 hd10 _ ha _ hn_gt
  have hn : (10 : ℕ) ^ 12 < n := Nat.lt_of_not_ge hn_gt
  rw [range_sum_eq_psiAP n d a]
  by_cases hd9 : d = 9
  · subst hd9
    exact part2_case_9 hGRH ha hn
  · exact part2_case_not9 hGRH hd3 hd10 hd9 ha hn

end Taskfe7fb958Aux


theorem Conjectures.Cuts.Taskfe7fb958998088468bdb4fc6 : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) → ¬Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → ¬x3 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) :=
  fun x1 x2 x3 h3 h10 _ hlt hcop h8 h12 =>
    Taskfe7fb958Aux.main_of_grh LFunction_ne_zero_of_half_lt_re x1 x2 x3 h3 h10 hlt hcop h8 h12
