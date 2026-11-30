import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Cuts.Task5ec7200ff0d3a3308cbcb1f7


namespace Conjectures.Cuts.RhMertensUniversal

open Real

private lemma riemannZeta_ne_zero_of_half_lt_re :
    ∀ s : ℂ, (1 / 2 : ℝ) < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs hne1 hz
  have hnt : ¬∃ n : ℕ, s = -2 * (↑n + 1) := by
    rintro ⟨n, rfl⟩
    have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.re_ofNat, Complex.add_re,
        Complex.natCast_re, Complex.one_re, Complex.neg_im, Complex.im_ofNat,
        Complex.add_im, Complex.natCast_im, Complex.one_im]
      ring
    have hneg : (-2 * ((n : ℝ) + 1)) ≤ -2 := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    linarith
  have hhalf := riemannHypothesis s hz hnt hne1
  linarith

private lemma log_ten_gt_two : (2 : ℝ) < Real.log 10 := by
  have h1 : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : Real.exp 2 < (10 : ℝ) := by
    have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hsq]
    nlinarith [Real.exp_pos 1]
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 10)]
  exact h2

private lemma log_ten_lt_seven_thirds : Real.log 10 < (7 / 3 : ℝ) := by
  have h1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h7 : (10 : ℝ) ^ 3 < Real.exp 7 := by
    have hpow : Real.exp 7 = (Real.exp 1) ^ 7 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hpow]
    have h1pow : (2.718 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    have hnum : (10 : ℝ) ^ 3 < (2.718 : ℝ) ^ 7 := by norm_num
    linarith
  have hlog : Real.log ((10 : ℝ) ^ 3) < 7 := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    exact h7
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma log_four_lt_two : Real.log 4 < (2 : ℝ) := by
  have h1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2 : (4 : ℝ) < Real.exp 2 := by
    have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hsq]
    nlinarith [Real.exp_pos 1]
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 4)]
  exact h2

private lemma theta_sum_eq_chebyshev (t : ℝ) :
    (∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) = Chebyshev.theta t := by
  unfold Chebyshev.theta
  have hset : (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime =
      (Finset.Ioc 0 ⌊t⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      exact ⟨⟨by omega, h2⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      exact ⟨⟨by omega, h2⟩, hp⟩
  rw [hset]

private lemma theta_err_rh_of_ge_ten_pow_15 (t : ℝ) (ht : (10 : ℝ) ^ (15 : ℕ) ≤ t) :
    |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤
      (1 / 20 : ℝ) * Real.sqrt t * (Real.log t) ^ 2 := by
  rw [theta_sum_eq_chebyshev]
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have ht2 : (2 : ℝ) ≤ t := le_trans (by norm_num) ht
  have ht73 : (73.2 : ℝ) ≤ t := le_trans (by norm_num) ht
  have hlog15 : (30 : ℝ) < Real.log ((10 : ℝ) ^ (15 : ℕ)) := by
    rw [Real.log_pow]
    push_cast
    linarith [log_ten_gt_two]
  have hlogt_gt : (30 : ℝ) < Real.log t :=
    lt_of_lt_of_le hlog15 (Real.log_le_log (by norm_num) ht)
  have hlogt_pos : 0 < Real.log t := by linarith
  have hpsi_raw := Conjectures.Goldbach.RhSchoenfeldPsi riemannZeta_ne_zero_of_half_lt_re t ht73
  have hpsi_eq : (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) = Chebyshev.psi t :=
    Conjectures.Goldbach.ExplicitPsiSubTheta_aux.psi_sum_eq_chebyshev t
  rw [hpsi_eq] at hpsi_raw
  have hdiff := Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound ht2
  have habs_diff : |Chebyshev.psi t - Chebyshev.theta t| ≤
      Real.log 4 * Real.sqrt t + 2 * t ^ (1 / 3 : ℝ) * Real.log t := by
    rw [abs_of_nonneg hdiff.1]
    exact hdiff.2
  have htri : |Chebyshev.theta t - t| ≤
      |Chebyshev.psi t - t| + |Chebyshev.psi t - Chebyshev.theta t| := by
    have hsplit : Chebyshev.theta t - t = (Chebyshev.psi t - t) - (Chebyshev.psi t - Chebyshev.theta t) := by ring
    rw [hsplit]
    exact abs_sub _ _
  have hcomb : |Chebyshev.theta t - t| ≤
      Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) +
      Real.log 4 * Real.sqrt t + 2 * t ^ (1 / 3 : ℝ) * Real.log t := by
    linarith
  have hpi : (25 : ℝ) < 8 * Real.pi := by linarith [Real.pi_gt_d2]
  have hterm1 : Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) ≤
      (1 / 25 : ℝ) * Real.sqrt t * (Real.log t) ^ 2 := by
    have h1 : Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) ≤
        Real.sqrt t * (Real.log t) ^ 2 / 25 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi.le
    linarith
  have hterm2 : Real.log 4 * Real.sqrt t ≤
      (2 / 900 : ℝ) * Real.sqrt t * (Real.log t) ^ 2 := by
    have hsq : (900 : ℝ) ≤ (Real.log t) ^ 2 := by nlinarith
    have h4 : Real.log 4 ≤ 2 := log_four_lt_two.le
    have hs : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
    calc Real.log 4 * Real.sqrt t
        ≤ 2 * Real.sqrt t := mul_le_mul_of_nonneg_right h4 hs
      _ = (2 / 900 : ℝ) * Real.sqrt t * 900 := by ring
      _ ≤ (2 / 900 : ℝ) * Real.sqrt t * (Real.log t) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
  have hterm3 : 2 * t ^ (1 / 3 : ℝ) * Real.log t ≤
      (2 / 3000 : ℝ) * Real.sqrt t * (Real.log t) ^ 2 := by
    have h100 : (100 : ℝ) * t ^ (1 / 3 : ℝ) ≤ Real.sqrt t := by
      rw [Real.sqrt_eq_rpow]
      have ht12 : ((100 : ℝ) ^ (6 : ℕ)) ≤ t := le_trans (by norm_num) ht
      have hpow6 : (100 : ℝ) ≤ t ^ (1 / 6 : ℝ) := by
        have h1 : ((100 : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) ≤ t ^ (1 / 6 : ℝ) :=
          Real.rpow_le_rpow (by positivity) ht12 (by norm_num)
        rw [← Real.rpow_natCast (100 : ℝ) 6, ← Real.rpow_mul (by norm_num)] at h1
        norm_num at h1
        exact h1
      calc (100 : ℝ) * t ^ (1 / 3 : ℝ)
          ≤ t ^ (1 / 6 : ℝ) * t ^ (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right hpow6 (by positivity)
        _ = t ^ ((1 / 6 : ℝ) + (1 / 3 : ℝ)) := (Real.rpow_add ht_pos _ _).symm
        _ = t ^ (1 / 2 : ℝ) := by norm_num
    have h30 : (30 : ℝ) ≤ Real.log t := hlogt_gt.le
    calc 2 * t ^ (1 / 3 : ℝ) * Real.log t
        = (2 / 100 : ℝ) * ((100 : ℝ) * t ^ (1 / 3 : ℝ)) * Real.log t := by ring
      _ ≤ (2 / 100 : ℝ) * Real.sqrt t * Real.log t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h100 (by norm_num)) hlogt_pos.le
      _ = (2 / 3000 : ℝ) * Real.sqrt t * (30 * Real.log t) := by ring
      _ ≤ (2 / 3000 : ℝ) * Real.sqrt t * (Real.log t * Real.log t) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h30 hlogt_pos.le) (by positivity)
      _ = (2 / 3000 : ℝ) * Real.sqrt t * (Real.log t) ^ 2 := by ring
  have hsum : (1 / 25 : ℝ) + (2 / 900 : ℝ) + (2 / 3000 : ℝ) ≤ (1 / 20 : ℝ) := by norm_num
  have hpos_rhs : 0 ≤ Real.sqrt t * (Real.log t) ^ 2 := by positivity
  nlinarith

private lemma antideriv_tail (t : ℝ) (ht : 2 ≤ t) :
    HasDerivAt (fun u : ℝ => -((1 / 20 : ℝ) * ((2 * Real.log u + 6) / Real.sqrt u)))
      (((1 / 20 : ℝ) * Real.sqrt t * (Real.log t) ^ 2) * (Real.log t + 1) /
        (t ^ 2 * (Real.log t) ^ 2)) t := by
  have ht_pos : 0 < t := by linarith
  have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hd_num : HasDerivAt (fun u : ℝ => 2 * Real.log u + 6) (2 * t⁻¹) t := by
    have h1 := (Real.hasDerivAt_log ht_pos.ne').const_mul (2 : ℝ)
    have h2 := h1.add (hasDerivAt_const t (6 : ℝ))
    convert h2 using 1
    ring
  have hd_den : HasDerivAt (fun u : ℝ => Real.sqrt u) (1 / (2 * Real.sqrt t)) t :=
    Real.hasDerivAt_sqrt ht_pos.ne'
  have hd_quot := hd_num.div hd_den hs_pos.ne'
  have hd_all := (hd_quot.const_mul (1 / 20 : ℝ)).neg
  convert hd_all using 1
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have hs_ne : Real.sqrt t ≠ 0 := hs_pos.ne'
  have hl_ne : Real.log t ≠ 0 := hlog_pos.ne'
  have hsq4 : (Real.sqrt t) ^ 4 = t ^ 2 := by
    calc (Real.sqrt t) ^ 4 = ((Real.sqrt t) ^ 2) ^ 2 := by ring
      _ = t ^ 2 := by rw [Real.sq_sqrt ht_pos.le]
  field_simp
  rw [hsq4, Real.sq_sqrt ht_pos.le]
  ring

private lemma tendsto_log_div_sqrt_zero :
    Filter.Tendsto (fun y : ℝ => Real.log y / Real.sqrt y) Filter.atTop (nhds (0 : ℝ)) := by
  have h0 : Filter.Tendsto (fun y : ℝ => (4 : ℝ) * y ^ (-(1 / 4 : ℝ))) Filter.atTop (nhds 0) := by
    have hr := tendsto_rpow_neg_atTop (show (0 : ℝ) < (1 / 4 : ℝ) by norm_num)
    have hm := hr.const_mul (4 : ℝ)
    convert hm using 1
    ring
  refine squeeze_zero' ?_ ?_ h0
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
    exact div_nonneg (Real.log_nonneg hy) (Real.sqrt_nonneg y)
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
    have hy_pos : 0 < y := by linarith
    have hq_pos : 0 < y ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hy_pos _
    have hlog_q : Real.log (y ^ (1 / 4 : ℝ)) ≤ y ^ (1 / 4 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos hq_pos
      linarith
    have hlog_y : Real.log y ≤ 4 * y ^ (1 / 4 : ℝ) := by
      rw [Real.log_rpow hy_pos] at hlog_q
      linarith
    have hsqrt_eq : Real.sqrt y = y ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hy_pos]
      norm_num
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hy_pos)]
    calc Real.log y
        ≤ 4 * y ^ (1 / 4 : ℝ) := hlog_y
      _ = 4 * (y ^ (-(1 / 4 : ℝ)) * (y ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ))) := by
          rw [← Real.rpow_add hy_pos, ← Real.rpow_add hy_pos]
          norm_num
      _ = 4 * y ^ (-(1 / 4 : ℝ)) * Real.sqrt y := by rw [← hsqrt_eq]; ring

private lemma rh_mertens_tail (x : ℝ) (hx : (10 : ℝ) ^ (15 : ℕ) ≤ x) :
    |(∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
      (Real.log (Real.log x) +
        (Real.eulerMascheroniConstant +
          ∑' (p : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑p) + (1 : ℝ) / ↑↑p)))| ≤
      (1 / 6 : ℝ) * Real.log x / Real.sqrt x := by
  let M : ℝ := Real.eulerMascheroniConstant +
    ∑' (p : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑p) + (1 : ℝ) / ↑↑p)
  let S : ℝ → ℝ := fun u =>
    ∑ p ∈ (Finset.range (⌊u⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx2 : (2 : ℝ) ≤ x := le_trans (by norm_num) hx
  have hlogx_gt : (30 : ℝ) < Real.log x := by
    have h15 : (30 : ℝ) < Real.log ((10 : ℝ) ^ (15 : ℕ)) := by
      rw [Real.log_pow]
      push_cast
      linarith [log_ten_gt_two]
    exact lt_of_lt_of_le h15 (Real.log_le_log (by norm_num) hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  have hdiff_bound : ∀ y : ℝ, x ≤ y →
      |(S y - Real.log (Real.log y)) - (S x - Real.log (Real.log x))| ≤
        (1 / 20 : ℝ) * (3 * Real.log x + 6) / Real.sqrt x +
        (1 / 20 : ℝ) * (Real.log y / Real.sqrt y) := by
    intro y hxy
    have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
    have hlogy_pos : 0 < Real.log y := lt_of_lt_of_le hlogx_pos (Real.log_le_log hx_pos hxy)
    let E : ℝ → ℝ := fun t => (1 / 20 : ℝ) * Real.sqrt t * (Real.log t) ^ 2
    have hE_cont : ContinuousOn E (Set.Icc x y) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hx_pos ht.1
      have h1 : ContinuousAt (fun u : ℝ => (1 / 20 : ℝ) * Real.sqrt u) t :=
        continuousAt_const.mul Real.continuous_sqrt.continuousAt
      have h2 : ContinuousAt (fun u : ℝ => (Real.log u) ^ 2) t :=
        (Real.continuousAt_log ht_pos.ne').pow 2
      exact (h1.mul h2).continuousWithinAt
    have hE_bound : ∀ t ∈ Set.Icc x y,
        |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤ E t := by
      intro t ht
      exact theta_err_rh_of_ge_ten_pow_15 t (hx.trans ht.1)
    have hbridge := Conjectures.Goldbach.MertensAbelBridge x y E hx2 hxy hE_cont hE_bound
    have hsum_split : S y - S x =
        ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
      have hfl : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hxy
      have hdisj : Disjoint ((Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime)
          ((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hp1 hp2
        omega
      have hunion : (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime =
          (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime ∪ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]
        constructor
        · rintro ⟨hpy, hp⟩
          by_cases hpx : p < ⌊x⌋₊ + 1
          · exact Or.inl ⟨hpx, hp⟩
          · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
        · rintro (⟨hpx, hp⟩ | ⟨⟨_, hpy⟩, hp⟩)
          · exact ⟨by omega, hp⟩
          · exact ⟨by omega, hp⟩
      change (∑ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        (∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) = _
      rw [hunion, Finset.sum_union hdisj]
      ring
    have hlhs_eq : (S y - Real.log (Real.log y)) - (S x - Real.log (Real.log x)) =
        (∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        (Real.log (Real.log y) - Real.log (Real.log x)) := by
      linarith
    rw [hlhs_eq]
    have hcont_int : ContinuousOn
        (fun t : ℝ => E t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) (Set.Icc x y) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hx_pos ht.1
      have hlogt_pos : 0 < Real.log t := lt_of_lt_of_le hlogx_pos (Real.log_le_log hx_pos ht.1)
      have hden_ne : t ^ 2 * (Real.log t) ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 ht_pos.ne') (pow_ne_zero 2 hlogt_pos.ne')
      have hnum : ContinuousWithinAt (fun t : ℝ => E t * (Real.log t + 1)) (Set.Icc x y) t :=
        (hE_cont t ht).mul
          (((Real.continuousAt_log ht_pos.ne').add continuousAt_const).continuousWithinAt)
      have hden : ContinuousAt (fun t : ℝ => t ^ 2 * (Real.log t) ^ 2) t :=
        (continuousAt_id.pow 2).mul ((Real.continuousAt_log ht_pos.ne').pow 2)
      exact hnum.div hden.continuousWithinAt hden_ne
    have hint_eq :
        ∫ t in x..y, E t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2) =
        -((1 / 20 : ℝ) * ((2 * Real.log y + 6) / Real.sqrt y)) -
        (-((1 / 20 : ℝ) * ((2 * Real.log x + 6) / Real.sqrt x))) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro t ht
        rw [Set.uIcc_of_le hxy] at ht
        exact antideriv_tail t (hx2.trans ht.1)
      · exact hcont_int.intervalIntegrable_of_Icc hxy
    have hint_le :
        ∫ t in x..y, E t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2) ≤
        (1 / 20 : ℝ) * ((2 * Real.log x + 6) / Real.sqrt x) := by
      rw [hint_eq]
      have hpos_y : 0 ≤ (1 / 20 : ℝ) * ((2 * Real.log y + 6) / Real.sqrt y) := by positivity
      linarith
    have hEx : E x / (x * Real.log x) = (1 / 20 : ℝ) * Real.log x / Real.sqrt x := by
      dsimp only [E]
      have hx_ne : x ≠ 0 := hx_pos.ne'
      have hsx_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
      have hlx_ne : Real.log x ≠ 0 := hlogx_pos.ne'
      field_simp
      rw [Real.sq_sqrt hx_pos.le]
    have hEy : E y / (y * Real.log y) = (1 / 20 : ℝ) * (Real.log y / Real.sqrt y) := by
      dsimp only [E]
      have hy_ne : y ≠ 0 := hy_pos.ne'
      have hsy_ne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy_pos).ne'
      have hly_ne : Real.log y ≠ 0 := hlogy_pos.ne'
      field_simp
      rw [Real.sq_sqrt hy_pos.le]
    calc |(∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
          (Real.log (Real.log y) - Real.log (Real.log x))|
        ≤ E y / (y * Real.log y) + E x / (x * Real.log x) +
          ∫ t in x..y, E t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2) := hbridge
      _ ≤ (1 / 20 : ℝ) * (Real.log y / Real.sqrt y) + (1 / 20 : ℝ) * Real.log x / Real.sqrt x +
          (1 / 20 : ℝ) * ((2 * Real.log x + 6) / Real.sqrt x) := by
          rw [hEx, hEy]
          linarith
      _ = (1 / 20 : ℝ) * (3 * Real.log x + 6) / Real.sqrt x +
          (1 / 20 : ℝ) * (Real.log y / Real.sqrt y) := by ring
  have htend_lhs : Filter.Tendsto
      (fun y : ℝ => |(S y - Real.log (Real.log y)) - (S x - Real.log (Real.log x))|)
      Filter.atTop (nhds |M - (S x - Real.log (Real.log x))|) := by
    have hlim : Filter.Tendsto (fun y : ℝ => S y - Real.log (Real.log y)) Filter.atTop (nhds M) :=
      Conjectures.Cuts.Task5ec7200ff0d3a3308cbcb1f7
    exact (hlim.sub_const (S x - Real.log (Real.log x))).abs
  have htend_rhs : Filter.Tendsto
      (fun y : ℝ => (1 / 20 : ℝ) * (3 * Real.log x + 6) / Real.sqrt x +
        (1 / 20 : ℝ) * (Real.log y / Real.sqrt y))
      Filter.atTop (nhds ((1 / 20 : ℝ) * (3 * Real.log x + 6) / Real.sqrt x)) := by
    have h0 := tendsto_log_div_sqrt_zero.const_mul (1 / 20 : ℝ)
    have h1 := (tendsto_const_nhds (x := (1 / 20 : ℝ) * (3 * Real.log x + 6) / Real.sqrt x)).add h0
    convert h1 using 1
    ring
  have hlim_le : |M - (S x - Real.log (Real.log x))| ≤
      (1 / 20 : ℝ) * (3 * Real.log x + 6) / Real.sqrt x := by
    apply le_of_tendsto_of_tendsto htend_lhs htend_rhs
    filter_upwards [Filter.eventually_ge_atTop x] with y hxy
    exact hdiff_bound y hxy
  have habs_eq : |S x - (Real.log (Real.log x) + M)| = |M - (S x - Real.log (Real.log x))| := by
    rw [← abs_neg]
    congr 1
    ring
  rw [show |S x - (Real.log (Real.log x) + M)| = |M - (S x - Real.log (Real.log x))| from habs_eq]
  have hfinal : (1 / 20 : ℝ) * (3 * Real.log x + 6) / Real.sqrt x ≤
      (1 / 6 : ℝ) * Real.log x / Real.sqrt x := by
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg x)
    linarith
  exact hlim_le.trans hfinal

private lemma log_pow4_div_sqrt_antitone :
    AntitoneOn (fun t : ℝ => (Real.log t) ^ 4 / Real.sqrt t) (Set.Ici (Real.exp 8)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici (Real.exp 8))
  · intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 8) ht
    have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
    exact (((Real.continuousAt_log ht_pos.ne').pow 4).div
      Real.continuous_sqrt.continuousAt hsqrt_ne).continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := lt_trans (Real.exp_pos 8) ht
    have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
    have h1 : DifferentiableAt ℝ (fun u : ℝ => (Real.log u) ^ 4) t :=
      (Real.differentiableAt_log ht_pos.ne').pow 4
    have h2 : DifferentiableAt ℝ Real.sqrt t :=
      (Real.hasDerivAt_sqrt ht_pos.ne').differentiableAt
    exact (h1.div h2 hsqrt_ne).differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := lt_trans (Real.exp_pos 8) ht
    have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have hlog_gt : 8 < Real.log t := by
      rw [← Real.log_exp 8]
      exact Real.log_lt_log (Real.exp_pos 8) ht
    have hd1 : HasDerivAt (fun u : ℝ => (Real.log u) ^ 4)
        (4 * (Real.log t) ^ 3 * t⁻¹) t := by
      have h := (Real.hasDerivAt_log ht_pos.ne').fun_pow 4
      convert h using 1
    have hd2 : HasDerivAt (fun u : ℝ => Real.sqrt u) (1 / (2 * Real.sqrt t)) t :=
      Real.hasDerivAt_sqrt ht_pos.ne'
    have hdiv : HasDerivAt (fun u : ℝ => (Real.log u) ^ 4 / Real.sqrt u)
        (((4 * (Real.log t) ^ 3 * t⁻¹) * Real.sqrt t -
          (Real.log t) ^ 4 * (1 / (2 * Real.sqrt t))) / (Real.sqrt t) ^ 2) t :=
      hd1.div hd2 hsqrt_pos.ne'
    rw [hdiv.deriv]
    apply div_nonpos_of_nonpos_of_nonneg
    · have hnum : (4 * (Real.log t) ^ 3 * t⁻¹) * Real.sqrt t -
          (Real.log t) ^ 4 * (1 / (2 * Real.sqrt t)) =
          (Real.log t) ^ 3 * (8 - Real.log t) / (2 * Real.sqrt t) := by
        have ht_ne : t ≠ 0 := ht_pos.ne'
        have hs_ne : Real.sqrt t ≠ 0 := hsqrt_pos.ne'
        field_simp
        rw [Real.sq_sqrt ht_pos.le]
        ring
      rw [hnum]
      apply div_nonpos_of_nonpos_of_nonneg
      · exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by linarith) 3) (by linarith)
      · positivity
    · positivity

private lemma err_le_axler (x : ℝ) (hx : (10 : ℝ) ^ (15 : ℕ) ≤ x) :
    (1 / 6 : ℝ) * Real.log x / Real.sqrt x ≤
      (1 : ℝ) / ((20 : ℝ) * Real.log x ^ (3 : ℕ)) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hlog15_gt : (30 : ℝ) < Real.log ((10 : ℝ) ^ (15 : ℕ)) := by
    rw [Real.log_pow]
    push_cast
    linarith [log_ten_gt_two]
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (by linarith) (Real.log_le_log (by norm_num) hx)
  have hexp8 : Real.exp 8 ≤ (10 : ℝ) ^ (15 : ℕ) := by
    have h1 : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h8 : Real.exp 8 = (Real.exp 1) ^ 8 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h8]
    have hpow : (Real.exp 1) ^ 8 < (3 : ℝ) ^ 8 :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
    linarith [show (3 : ℝ) ^ 8 ≤ (10 : ℝ) ^ (15 : ℕ) by norm_num]
  have hanti : (Real.log x) ^ 4 / Real.sqrt x ≤
      (Real.log ((10 : ℝ) ^ (15 : ℕ))) ^ 4 / Real.sqrt ((10 : ℝ) ^ (15 : ℕ)) :=
    log_pow4_div_sqrt_antitone hexp8 (hexp8.trans hx) hx
  have hlog15_lt : Real.log ((10 : ℝ) ^ (15 : ℕ)) < 35 := by
    rw [Real.log_pow]
    push_cast
    linarith [log_ten_lt_seven_thirds]
  have hsqrt15_gt : (3 : ℝ) * (10 : ℝ) ^ (7 : ℕ) < Real.sqrt ((10 : ℝ) ^ (15 : ℕ)) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hratio : (Real.log x) ^ 4 / Real.sqrt x ≤ (3 / 10 : ℝ) := by
    have hnum : (Real.log ((10 : ℝ) ^ (15 : ℕ))) ^ 4 ≤ (35 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by linarith) hlog15_lt.le 4
    calc (Real.log x) ^ 4 / Real.sqrt x
        ≤ (Real.log ((10 : ℝ) ^ (15 : ℕ))) ^ 4 / Real.sqrt ((10 : ℝ) ^ (15 : ℕ)) := hanti
      _ ≤ (35 : ℝ) ^ 4 / ((3 : ℝ) * (10 : ℝ) ^ (7 : ℕ)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hsqrt15_gt.le
      _ ≤ (3 / 10 : ℝ) := by norm_num
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hx_pos) (by positivity)]
  have h1 := (div_le_iff₀ (Real.sqrt_pos.mpr hx_pos)).mp hratio
  calc (1 / 6 : ℝ) * Real.log x * ((20 : ℝ) * Real.log x ^ (3 : ℕ))
      = (10 / 3 : ℝ) * (Real.log x) ^ 4 := by ring
    _ ≤ (10 / 3 : ℝ) * ((3 / 10 : ℝ) * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = (1 : ℝ) * Real.sqrt x := by ring

private lemma err_le_6836e9 (x : ℝ) (hx : Real.exp (100 : ℝ) < x) :
    (1 / 6 : ℝ) * Real.log x / Real.sqrt x ≤ 6836e-9 / Real.log x := by
  have hx_pos : 0 < x := lt_trans (Real.exp_pos 100) hx
  have hlogx_gt : (100 : ℝ) < Real.log x := by
    rw [← Real.log_exp 100]
    exact Real.log_lt_log (Real.exp_pos 100) hx
  have hlogx_pos : 0 < Real.log x := by linarith
  have hexp8_100 : Real.exp 8 ≤ Real.exp 100 := Real.exp_le_exp.mpr (by norm_num)
  have hanti : (Real.log x) ^ 4 / Real.sqrt x ≤
      (Real.log (Real.exp 100)) ^ 4 / Real.sqrt (Real.exp 100) :=
    log_pow4_div_sqrt_antitone hexp8_100 (hexp8_100.trans hx.le) hx.le
  have hsqrt100 : Real.sqrt (Real.exp 100) = Real.exp 50 := by
    rw [show (100 : ℝ) = 50 + 50 by norm_num, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos 50).le]
  have hexp50_gt : (2 : ℝ) ^ (50 : ℕ) < Real.exp 50 := by
    have h1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h50 : Real.exp 50 = (Real.exp 1) ^ 50 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h50]
    exact pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have hratio : (Real.log x) ^ 4 / Real.sqrt x ≤ (1e-6 : ℝ) := by
    rw [Real.log_exp, hsqrt100] at hanti
    calc (Real.log x) ^ 4 / Real.sqrt x
        ≤ (100 : ℝ) ^ 4 / Real.exp 50 := hanti
      _ ≤ (100 : ℝ) ^ 4 / (2 : ℝ) ^ (50 : ℕ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hexp50_gt.le
      _ ≤ (1e-6 : ℝ) := by norm_num
  have hsq_le : (Real.log x) ^ 2 ≤ (Real.log x) ^ 4 := by
    have h1 : (1 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith
    nlinarith
  have h2ratio : (Real.log x) ^ 2 / Real.sqrt x ≤ (1e-6 : ℝ) :=
    (div_le_div_of_nonneg_right hsq_le (Real.sqrt_nonneg x)).trans hratio
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hx_pos) hlogx_pos]
  have h1 := (div_le_iff₀ (Real.sqrt_pos.mpr hx_pos)).mp h2ratio
  calc (1 / 6 : ℝ) * Real.log x * Real.log x
      = (1 / 6 : ℝ) * (Real.log x) ^ 2 := by ring
    _ ≤ (1 / 6 : ℝ) * ((1e-6 : ℝ) * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ ≤ 6836e-9 * Real.sqrt x := by nlinarith [Real.sqrt_nonneg x]

private lemma exp_100_ge_ten_pow_15 : (10 : ℝ) ^ (15 : ℕ) ≤ Real.exp (100 : ℝ) := by
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
  push_cast
  linarith [log_ten_lt_seven_thirds]

end Conjectures.Cuts.RhMertensUniversal

theorem Conjectures.Cuts.Task1d166684165fec52eeb6c1ea :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1);
    ∀ (x2 : ℕ), (10 : ℕ) ^ (40 : ℕ) ≤ x2 → ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)) with Nat.Prime x4, (1 : ℝ) / ↑x4 ≤ Real.log (Real.log ↑x2) + x1 + (1 : ℝ) / ((20 : ℝ) * Real.log ↑x2 ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * Real.log ↑x2 ^ (4 : ℕ)) := by
  dsimp only
  intro x2 hx40
  have hxR : (10 : ℝ) ^ (15 : ℕ) ≤ (x2 : ℝ) := by
    have h15 : (10 : ℕ) ^ (15 : ℕ) ≤ x2 := le_trans (by norm_num) hx40
    exact_mod_cast h15
  have htail := Conjectures.Cuts.RhMertensUniversal.rh_mertens_tail (x2 : ℝ) hxR
  rw [Nat.floor_natCast] at htail
  have hhi := (abs_le.mp htail).2
  have hax := Conjectures.Cuts.RhMertensUniversal.err_le_axler (x2 : ℝ) hxR
  have hlog_pos : 0 < Real.log (x2 : ℝ) := Real.log_pos (by linarith [show (1 : ℝ) < (10 : ℝ) ^ (15 : ℕ) by norm_num])
  have h4pos : (0 : ℝ) ≤ (3 : ℝ) / ((16 : ℝ) * Real.log (x2 : ℝ) ^ (4 : ℕ)) := by positivity
  linarith
