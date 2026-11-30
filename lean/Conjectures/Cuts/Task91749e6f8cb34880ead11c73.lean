import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184

namespace Task91749e6fImpl
noncomputable section

private lemma rh_nonvanishing (hRH : RiemannHypothesis) :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs hs1 hz
  have hntriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by
      norm_num
    linarith
  have hhalf := hRH s hz hntriv hs1
  linarith

private lemma exp_43_lt_ten19 : Real.exp 43 < (10 : ℝ) ^ (19 : ℕ) := by
  have h1 : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : Real.exp 43 = (Real.exp 1) ^ 43 := by
    simp [← Real.exp_nat_mul]
  rw [hpow]
  have h43 : (Real.exp 1) ^ 43 < (2.7183 : ℝ) ^ 43 :=
    pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
  exact h43.trans_le (by norm_num)

private lemma log_ten19_gt_43 : (43 : ℝ) < Real.log ((10 : ℝ) ^ (19 : ℕ)) := by
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  exact exp_43_lt_ten19

private lemma exp_43_ge : (4.7089e18 : ℝ) ≤ Real.exp 43 := by
  have h1 : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : Real.exp 43 = (Real.exp 1) ^ 43 := by
    simp [← Real.exp_nat_mul]
  rw [hpow]
  have h43 : (2.71828 : ℝ) ^ 43 < (Real.exp 1) ^ 43 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h43.le

private lemma exp_43_half_ge : (2.17e9 : ℝ) ≤ Real.exp (43 / 2) := by
  have hsq : (2.17e9 : ℝ) ^ 2 ≤ (Real.exp (43 / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
    exact le_trans (by norm_num) exp_43_ge
  nlinarith [Real.exp_pos (43 / 2)]

private lemma exp_86_third_ge : (2.7e12 : ℝ) ≤ Real.exp (86 / 3) := by
  have hcube : (2.7e12 : ℝ) ^ 3 ≤ (Real.exp (86 / 3)) ^ 3 := by
    rw [← Real.exp_nat_mul]
    have h86 : (3 : ℕ) * (86 / 3 : ℝ) = (2 : ℕ) * (43 : ℝ) := by norm_num
    rw [h86, Real.exp_nat_mul]
    have h43 : (2.7e12 : ℝ) ^ 3 ≤ (4.7089e18 : ℝ) ^ 2 := by norm_num
    exact h43.trans (pow_le_pow_left₀ (by norm_num) exp_43_ge 2)
  have hpos : 0 ≤ Real.exp (86 / 3) := (Real.exp_pos _).le
  by_contra hlt
  push Not at hlt
  have hpow : (Real.exp (86 / 3)) ^ 3 < (2.7e12 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hlt hpos (by norm_num)
  linarith

private lemma antitone_pow_mul_exp_neg (k : ℕ) (hk : 1 ≤ k) (α : ℝ) (hα : 0 < α) :
    AntitoneOn (fun u : ℝ => u ^ k * Real.exp (-α * u)) (Set.Ici ((k : ℝ) / α)) := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun x : ℝ => x ^ k * Real.exp (-α * x))
      ((k : ℝ) * u ^ (k - 1) * Real.exp (-α * u) + u ^ k * (Real.exp (-α * u) * (-α))) u := by
    intro u
    have hp := hasDerivAt_pow k u
    have hlin : HasDerivAt (fun x : ℝ => -α * x) (-α) u := by
      simpa using (hasDerivAt_id u).const_mul (-α)
    have he := (Real.hasDerivAt_exp (-α * u)).comp u hlin
    exact hp.mul he
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · fun_prop
  · intro u _
    exact (hderiv u).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Ici] at hu
    rw [(hderiv u).deriv]
    have hk_lt : (k : ℝ) < u * α := (div_lt_iff₀ hα).mp hu
    have hu_nn : 0 ≤ u := by
      have h0 : 0 ≤ (k : ℝ) / α := div_nonneg (Nat.cast_nonneg k) hα.le
      exact h0.trans hu.le
    have hfac : (k : ℝ) * u ^ (k - 1) * Real.exp (-α * u) + u ^ k * (Real.exp (-α * u) * (-α))
        = u ^ (k - 1) * ((k : ℝ) - α * u) * Real.exp (-α * u) := by
      cases k with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel, pow_succ]
        ring
    rw [hfac]
    have hpow_nn : 0 ≤ u ^ (k - 1) := pow_nonneg hu_nn _
    have hsub_np : (k : ℝ) - α * u ≤ 0 := by linarith
    have hexp_nn : 0 ≤ Real.exp (-α * u) := (Real.exp_pos _).le
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hpow_nn hsub_np) hexp_nn

private lemma theta_error_ge_ten19 (hRH : RiemannHypothesis) :
    ∀ t : ℝ, (10 : ℝ) ^ (19 : ℕ) ≤ t → |Chebyshev.theta t - t| ≤ (2e-6 : ℝ) * t / Real.log t := by
  intro t ht
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
  have ht2 : (2 : ℝ) ≤ t := le_trans (by norm_num) ht
  have ht73 : (73.2 : ℝ) ≤ t := le_trans (by norm_num) ht
  set u : ℝ := Real.log t
  have hu43 : (43 : ℝ) ≤ u :=
    le_trans log_ten19_gt_43.le (Real.log_le_log (by positivity) ht)
  have hu_pos : 0 < u := by linarith
  have hpsi := Conjectures.Goldbach.RhSchoenfeldPsi (rh_nonvanishing hRH) t ht73
  have hdiff := Conjectures.Goldbach.ExplicitPsiSubTheta t ht2
  dsimp only at hdiff
  have htheta_eq : (∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) = Chebyshev.theta t := by
    have hrng : Finset.Ioc 0 ⌊t⌋₊ = Finset.Icc 1 ⌊t⌋₊ := by
      ext n
      simp [Nat.succ_le_iff]
    rw [Chebyshev.theta, hrng]
  rw [htheta_eq] at hdiff
  have hpsi_bounds := abs_le.mp hpsi
  have hexp_u : Real.exp u = t := Real.exp_log ht_pos
  have hsqrt_u : Real.sqrt t = Real.exp (u / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht_pos]
    congr 1
    ring
  have hrpow3_u : t ^ (1 / 3 : ℝ) = Real.exp (u / 3) := by
    rw [Real.rpow_def_of_pos ht_pos]
    congr 1
    ring
  have hbound3 : u ^ 3 * Real.exp (-(1 / 2 : ℝ) * u) ≤ 43 ^ 3 * Real.exp (-(1 / 2 : ℝ) * 43) :=
    antitone_pow_mul_exp_neg 3 (by norm_num) (1 / 2) (by norm_num)
      (show ((3 : ℕ) : ℝ) / (1 / 2) ≤ 43 by norm_num)
      (show ((3 : ℕ) : ℝ) / (1 / 2) ≤ u by linarith) hu43
  have hbound1 : u ^ 1 * Real.exp (-(1 / 2 : ℝ) * u) ≤ 43 ^ 1 * Real.exp (-(1 / 2 : ℝ) * 43) :=
    antitone_pow_mul_exp_neg 1 (by norm_num) (1 / 2) (by norm_num)
      (show ((1 : ℕ) : ℝ) / (1 / 2) ≤ 43 by norm_num)
      (show ((1 : ℕ) : ℝ) / (1 / 2) ≤ u by linarith) hu43
  have hbound2 : u ^ 2 * Real.exp (-(2 / 3 : ℝ) * u) ≤ 43 ^ 2 * Real.exp (-(2 / 3 : ℝ) * 43) :=
    antitone_pow_mul_exp_neg 2 (by norm_num) (2 / 3) (by norm_num)
      (show ((2 : ℕ) : ℝ) / (2 / 3) ≤ 43 by norm_num)
      (show ((2 : ℕ) : ℝ) / (2 / 3) ≤ u by linarith) hu43
  have hexp43_inv : Real.exp (-(1 / 2 : ℝ) * 43) ≤ 1 / 2.17e9 := by
    have hneg : -(1 / 2 : ℝ) * 43 = -(43 / 2) := by ring
    rw [hneg, Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) exp_43_half_ge
  have hexp86_inv : Real.exp (-(2 / 3 : ℝ) * 43) ≤ 1 / 2.7e12 := by
    have hneg : -(2 / 3 : ℝ) * 43 = -(86 / 3) := by ring
    rw [hneg, Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) exp_86_third_ge
  have hu3_val : u ^ 3 * Real.exp (-(1 / 2 : ℝ) * u) ≤ 3.7e-5 := by
    calc u ^ 3 * Real.exp (-(1 / 2 : ℝ) * u)
        ≤ 43 ^ 3 * Real.exp (-(1 / 2 : ℝ) * 43) := hbound3
      _ ≤ 43 ^ 3 * (1 / 2.17e9) := by gcongr
      _ ≤ 3.7e-5 := by norm_num
  have hu1_val : u * Real.exp (-(1 / 2 : ℝ) * u) ≤ 2e-8 := by
    calc u * Real.exp (-(1 / 2 : ℝ) * u)
        = u ^ 1 * Real.exp (-(1 / 2 : ℝ) * u) := by ring
      _ ≤ 43 ^ 1 * Real.exp (-(1 / 2 : ℝ) * 43) := hbound1
      _ ≤ 43 ^ 1 * (1 / 2.17e9) := by gcongr
      _ ≤ 2e-8 := by norm_num
  have hu2_val : u ^ 2 * Real.exp (-(2 / 3 : ℝ) * u) ≤ 7e-10 := by
    calc u ^ 2 * Real.exp (-(2 / 3 : ℝ) * u)
        ≤ 43 ^ 2 * Real.exp (-(2 / 3 : ℝ) * 43) := hbound2
      _ ≤ 43 ^ 2 * (1 / 2.7e12) := by gcongr
      _ ≤ 7e-10 := by norm_num
  have ht_inv_exp : t / u * Real.exp (-(1 / 2 : ℝ) * u) = Real.sqrt t / u := by
    rw [hsqrt_u, ← hexp_u]
    have h1 : Real.exp u * Real.exp (-(1 / 2 : ℝ) * u) = Real.exp (u / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [div_mul_eq_mul_div, h1]
  have ht_inv_exp2 : t / u * Real.exp (-(2 / 3 : ℝ) * u) = t ^ (1 / 3 : ℝ) / u := by
    rw [hrpow3_u, ← hexp_u]
    have h1 : Real.exp u * Real.exp (-(2 / 3 : ℝ) * u) = Real.exp (u / 3) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [div_mul_eq_mul_div, h1]
  have hpi : (24 : ℝ) < 8 * Real.pi := by linarith [Real.pi_gt_three]
  have hterm1 : Real.sqrt t * u ^ 2 / (8 * Real.pi) ≤ 1.6e-6 * t / u := by
    have hratio : u ^ 3 * Real.exp (-(1 / 2 : ℝ) * u) / (8 * Real.pi) ≤ 1.6e-6 := by
      calc u ^ 3 * Real.exp (-(1 / 2 : ℝ) * u) / (8 * Real.pi)
          ≤ 3.7e-5 / 24 := div_le_div₀ (by norm_num) hu3_val (by norm_num) hpi.le
        _ ≤ 1.6e-6 := by norm_num
    have hmul := mul_le_mul_of_nonneg_left hratio (div_nonneg ht_pos.le hu_pos.le)
    have hleft : (t / u) * (u ^ 3 * Real.exp (-(1 / 2 : ℝ) * u) / (8 * Real.pi)) =
        Real.sqrt t * u ^ 2 / (8 * Real.pi) := by
      calc (t / u) * (u ^ 3 * Real.exp (-(1 / 2 : ℝ) * u) / (8 * Real.pi))
          = (t / u * Real.exp (-(1 / 2 : ℝ) * u)) * u ^ 3 / (8 * Real.pi) := by ring
        _ = (Real.sqrt t / u) * u ^ 3 / (8 * Real.pi) := by rw [ht_inv_exp]
        _ = Real.sqrt t * u ^ 2 / (8 * Real.pi) := by field_simp
    rw [hleft] at hmul
    linarith [show (t / u) * 1.6e-6 = 1.6e-6 * t / u by ring]
  have hterm2 : Real.log 4 * Real.sqrt t ≤ 1e-7 * t / u := by
    have hlog4_le : Real.log 4 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hratio : Real.log 4 * (u * Real.exp (-(1 / 2 : ℝ) * u)) ≤ 1e-7 := by
      calc Real.log 4 * (u * Real.exp (-(1 / 2 : ℝ) * u))
          ≤ 3 * 2e-8 := mul_le_mul hlog4_le hu1_val (mul_nonneg hu_pos.le (Real.exp_pos _).le) (by norm_num)
        _ ≤ 1e-7 := by norm_num
    have hmul := mul_le_mul_of_nonneg_left hratio (div_nonneg ht_pos.le hu_pos.le)
    have hleft : (t / u) * (Real.log 4 * (u * Real.exp (-(1 / 2 : ℝ) * u))) =
        Real.log 4 * Real.sqrt t := by
      calc (t / u) * (Real.log 4 * (u * Real.exp (-(1 / 2 : ℝ) * u)))
          = Real.log 4 * ((t / u * Real.exp (-(1 / 2 : ℝ) * u)) * u) := by ring
        _ = Real.log 4 * ((Real.sqrt t / u) * u) := by rw [ht_inv_exp]
        _ = Real.log 4 * Real.sqrt t := by field_simp
    rw [hleft] at hmul
    linarith [show (t / u) * 1e-7 = 1e-7 * t / u by ring]
  have hterm3 : 2 * t ^ (1 / 3 : ℝ) * u ≤ 1e-7 * t / u := by
    have hratio : 2 * (u ^ 2 * Real.exp (-(2 / 3 : ℝ) * u)) ≤ 1e-7 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hratio (div_nonneg ht_pos.le hu_pos.le)
    have hleft : (t / u) * (2 * (u ^ 2 * Real.exp (-(2 / 3 : ℝ) * u))) =
        2 * t ^ (1 / 3 : ℝ) * u := by
      calc (t / u) * (2 * (u ^ 2 * Real.exp (-(2 / 3 : ℝ) * u)))
          = 2 * ((t / u * Real.exp (-(2 / 3 : ℝ) * u)) * u ^ 2) := by ring
        _ = 2 * ((t ^ (1 / 3 : ℝ) / u) * u ^ 2) := by rw [ht_inv_exp2]
        _ = 2 * t ^ (1 / 3 : ℝ) * u := by field_simp
    rw [hleft] at hmul
    linarith [show (t / u) * 1e-7 = 1e-7 * t / u by ring]
  have hsum : 1.6e-6 * t / u + (1e-7 * t / u + 1e-7 * t / u) ≤ 2e-6 * t / u := by
    have htu : 0 ≤ t / u := div_nonneg ht_pos.le hu_pos.le
    calc 1.6e-6 * t / u + (1e-7 * t / u + 1e-7 * t / u)
        = (1.6e-6 + 1e-7 + 1e-7) * (t / u) := by ring
      _ ≤ 2e-6 * (t / u) := mul_le_mul_of_nonneg_right (by norm_num) htu
      _ = 2e-6 * t / u := by ring
  have hdiff_nonneg : 0 ≤ Real.log 4 * Real.sqrt t + 2 * t ^ (1 / 3 : ℝ) * u := by positivity
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [hpsi_bounds.1, hdiff.2, hterm1, hterm2, hterm3, hsum]
  · linarith only [hpsi_bounds.2, hdiff.1, hterm1, hterm2, hterm3, hsum, hdiff_nonneg]

theorem main_of_rh (hRH : RiemannHypothesis) :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) < x1 → x1 ≤ Real.exp (100 : ℝ) →
      ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4 ≤
        Real.log (Real.log x1) + (Real.eulerMascheroniConstant +
          ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x4) + (1 : ℝ) / ↑↑x4)) +
          6836e-9 / Real.log x1 := by
  intro x1 hlo hhi
  set L : ℝ := Real.log x1
  have hx0 : 0 < x1 := lt_trans (by positivity) hlo
  have hx2 : (2 : ℝ) ≤ x1 := by linarith [show (2 : ℝ) ≤ (10 : ℝ) ^ (19 : ℕ) by norm_num]
  have hL43 : (43 : ℝ) ≤ L :=
    le_trans log_ten19_gt_43.le (Real.log_le_log (by positivity) hlo.le)
  have hL100 : L ≤ 100 := (Real.log_le_iff_le_exp hx0).mpr hhi
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have htr := MertensLowerTransfer.strict_transfer x1 (2e-6 : ℝ) hx2 hL1 (by norm_num)
    (fun t ht => theta_error_ge_ten19 hRH t (hlo.le.trans ht))
  have hquad : 3 * (2e-6 : ℝ) / (2 * L ^ 2) ≤ (2e-6 : ℝ) / L :=
    (div_le_div_iff₀ (by positivity) hL0).2 (by nlinarith)
  have hinv : 1 / x1 ≤ (1e-6 : ℝ) / L :=
    (div_le_div_iff₀ hx0 hL0).2 (by nlinarith [show (10 : ℝ) ^ (19 : ℕ) ≤ x1 from hlo.le])
  have herr : (2e-6 : ℝ) / L + 3 * (2e-6 : ℝ) / (2 * L ^ 2) + 1 / x1 ≤ (6836e-9 : ℝ) / L := by
    have h5 : (2e-6 : ℝ) / L + (2e-6 : ℝ) / L + (1e-6 : ℝ) / L = (5e-6 : ℝ) / L := by ring
    exact (by linarith only [hquad, hinv, h5] :
      (2e-6 : ℝ) / L + 3 * (2e-6 : ℝ) / (2 * L ^ 2) + 1 / x1 ≤ (5e-6 : ℝ) / L).trans
      (div_le_div_of_nonneg_right (by norm_num) hL0.le)
  have hb := (abs_le.mp htr).2
  simp only [MertensLowerTransfer.strictSum, MertensLowerTransfer.mertensConstant] at hb
  linarith

end
end Task91749e6fImpl

theorem Conjectures.Cuts.Task91749e6f8cb34880ead11c73 : ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) < x1 → x1 ≤ Real.exp (100 : ℝ) → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x4) + (1 : ℝ) / ↑↑x4)) + 6836e-9 / Real.log x1 := by
  exact Task91749e6fImpl.main_of_rh riemannHypothesis
