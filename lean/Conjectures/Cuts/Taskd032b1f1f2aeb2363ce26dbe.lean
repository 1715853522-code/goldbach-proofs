import Main
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184

open Finset

namespace MertensLargeTail

private theorem log_ten_le : Real.log 10 ≤ (7 / 3 : ℝ) := by
  apply (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 10)).2
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 3) 7)
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]

private theorem log_relative_le {t : ℝ} (ht : (10 : ℝ) ^ 19 ≤ t) :
    Real.log t ≤ 45 * (t / (10 : ℝ) ^ 19) ^ (1 / 12 : ℝ) := by
  let B : ℝ := 10 ^ 19
  let r : ℝ := t / B
  have hB : 0 < B := by norm_num [B]
  have hr : 1 ≤ r := (le_div_iff₀ hB).2 (by simpa using ht)
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have ht_eq : t = B * r := by dsimp [r]; field_simp
  have hlogB : Real.log B ≤ 45 := by
    dsimp [B]
    rw [Real.log_pow]
    norm_num
    linarith [log_ten_le]
  have hlogr := Real.log_nonneg hr
  let u : ℝ := Real.log r * (1 / 12)
  have hlinear : Real.log r ≤ 45 * u := by dsimp [u]; linarith
  have hlogsplit : Real.log t = Real.log B + Real.log r :=
    (congrArg Real.log ht_eq).trans (Real.log_mul hB.ne' hr₀.ne')
  change Real.log t ≤ 45 * r ^ (1 / 12 : ℝ)
  rw [hlogsplit, Real.rpow_def_of_pos hr₀]
  change Real.log B + Real.log r ≤ 45 * Real.exp u
  have hjoin : Real.log B + Real.log r ≤ 45 + 45 * u := add_le_add hlogB hlinear
  rw [show 45 + 45 * u = 45 * (u + 1) by ring] at hjoin
  exact hjoin.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp u) (by norm_num))

private theorem relative_log_bounds {t : ℝ} (ht : (10 : ℝ) ^ 19 ≤ t) :
    (Real.log t ^ 3 ≤ (45 ^ 3 / 3000000000 : ℝ) * Real.sqrt t) ∧
    (Real.log t ≤ (45 / 3000000000 : ℝ) * Real.sqrt t) ∧
    Real.log t ^ 2 ≤ (45 ^ 2 / 1000000000000 : ℝ) * t ^ (2 / 3 : ℝ) := by
  let B : ℝ := 10 ^ 19
  let r : ℝ := t / B
  have hB : 0 < B := by norm_num [B]
  have hr : 1 ≤ r := (le_div_iff₀ hB).2 (by simpa using ht)
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hr_eq : B * r = t := by dsimp [r]; field_simp
  have hL : 0 ≤ Real.log t := Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ 19).trans ht)
  have hlog : Real.log t ≤ 45 * r ^ (1 / 12 : ℝ) := log_relative_le ht
  have hB₂ : (3000000000 : ℝ) ≤ Real.sqrt B := by
    have hsq := Real.sq_sqrt hB.le
    by_contra! h
    have hsmall := pow_lt_pow_left₀ h (Real.sqrt_nonneg B) (by decide : (2 : ℕ) ≠ 0)
    norm_num [B] at hsq hsmall
  have hsqrt : (3000000000 : ℝ) * r ^ (1 / 2 : ℝ) ≤ Real.sqrt t := by
    rw [← hr_eq, Real.sqrt_mul hB.le, Real.sqrt_eq_rpow r]
    exact mul_le_mul_of_nonneg_right hB₂ (Real.rpow_nonneg hr₀ _)
  have hB₃ : (1000000000000 : ℝ) ≤ B ^ (2 / 3 : ℝ) := by
    have hx : (10 : ℝ) ^ 18 ≤ B := by norm_num [B]
    have hh := Real.rpow_le_rpow (by positivity : 0 ≤ (10 : ℝ) ^ 18) hx
      (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have hleft : ((10 : ℝ) ^ (18 : ℕ)) ^ (2 / 3 : ℝ) = 1000000000000 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
      rw [show (↑(18 : ℕ) : ℝ) * (2 / 3) = ↑(12 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [hleft] at hh
    exact hh
  have htwoThird : (1000000000000 : ℝ) * r ^ (2 / 3 : ℝ) ≤ t ^ (2 / 3 : ℝ) := by
    rw [← hr_eq, Real.mul_rpow hB.le hr₀]
    exact mul_le_mul_of_nonneg_right hB₃ (Real.rpow_nonneg hr₀ _)
  have hroot (a : ℝ) (ha : a ≤ 1 / 2) :
      r ^ a ≤ Real.sqrt t / 3000000000 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 3000000000)).2
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr ha) (by norm_num)).trans hsqrt
  have hroot' : r ^ (1 / 6 : ℝ) ≤ t ^ (2 / 3 : ℝ) / 1000000000000 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000)).2
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (1/6:ℝ) ≤ 2/3)) (by norm_num)).trans htwoThird
  have hpow (n : ℕ) : Real.log t ^ n ≤ (45 : ℝ) ^ n * r ^ ((1 / 12 : ℝ) * n) := by
    calc
      _ ≤ (45 * r ^ (1 / 12 : ℝ)) ^ n := pow_le_pow_left₀ hL hlog n
      _ = _ := by rw [mul_pow, ← Real.rpow_natCast (r ^ (1 / 12 : ℝ)) n, ← Real.rpow_mul hr₀]
  constructor
  · have h := hpow 3
    norm_num at h
    refine h.trans ?_
    convert mul_le_mul_of_nonneg_left (hroot (1 / 4) (by norm_num))
      (by norm_num : (0 : ℝ) ≤ 45 ^ 3) using 1 <;> ring
  constructor
  · refine hlog.trans ?_
    convert mul_le_mul_of_nonneg_left (hroot (1 / 12) (by norm_num))
      (by norm_num : (0 : ℝ) ≤ 45) using 1
    ring
  · have h := hpow 2
    norm_num at h
    refine h.trans ?_
    convert mul_le_mul_of_nonneg_left hroot' (by norm_num : (0 : ℝ) ≤ 45 ^ 2) using 1 <;> ring

private theorem theta_error_bound
    (hz : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {t : ℝ} (ht : (10 : ℝ) ^ 19 ≤ t) :
    |Chebyshev.theta t - t| ≤ (15 / 10000000 : ℝ) * t / Real.log t := by
  have htpos : 0 < t := (by norm_num : (0 : ℝ) < (10 : ℝ) ^ 19).trans_le ht
  have ht2 : 2 ≤ t := (by norm_num : (2 : ℝ) ≤ (10 : ℝ) ^ 19).trans ht
  have hL : 0 < Real.log t := Real.log_pos (by linarith)
  have hψ := Conjectures.Goldbach.RhSchoenfeldPsi hz t
    ((by norm_num : (73.2 : ℝ) ≤ (10 : ℝ) ^ 19).trans ht)
  rw [Conjectures.Goldbach.ExplicitPsiSubTheta_aux.psi_sum_eq_chebyshev] at hψ
  have hθ := Conjectures.Goldbach.ExplicitPsiSubTheta t ht2
  simp only [Conjectures.Goldbach.ExplicitPsiSubTheta_aux.psi_sum_eq_chebyshev,
    Conjectures.Goldbach.ExplicitPsiSubTheta_aux.theta_sum_eq_chebyshev] at hθ
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    linarith
  obtain ⟨hcube, hone, htwo⟩ := relative_log_bounds ht
  have hmain : |Chebyshev.psi t - t| * Real.log t ≤ (45 ^ 3 / (3000000000 * 24) : ℝ) * t := by
    calc
      _ ≤ (Real.sqrt t * Real.log t ^ 2 / (8 * Real.pi)) * Real.log t :=
        mul_le_mul_of_nonneg_right hψ hL.le
      _ = (Real.sqrt t * Real.log t ^ 3) / (8 * Real.pi) := by ring
      _ ≤ (Real.sqrt t * Real.log t ^ 3) / 24 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [Real.pi_gt_three])
      _ ≤ (Real.sqrt t * ((45 ^ 3 / 3000000000 : ℝ) * Real.sqrt t)) / 24 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcube (Real.sqrt_nonneg _)) (by norm_num)
      _ = _ := by
        rw [show Real.sqrt t * ((45 ^ 3 / 3000000000 : ℝ) * Real.sqrt t) =
          (45 ^ 3 / 3000000000 : ℝ) * (Real.sqrt t)^2 by ring, Real.sq_sqrt htpos.le]
        ring
  have hsquare : Real.log 4 * Real.sqrt t * Real.log t ≤ (2 * 45 / 3000000000 : ℝ) * t := by
    calc
      _ ≤ 2 * Real.sqrt t * ((45 / 3000000000 : ℝ) * Real.sqrt t) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hlog4 (Real.sqrt_nonneg _)) hone hL.le (by positivity)
      _ = (2 * 45 / 3000000000 : ℝ) * (Real.sqrt t)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt htpos.le]
  have hcubes : 2 * t ^ (1 / 3 : ℝ) * Real.log t * Real.log t ≤
      (2 * 45 ^ 2 / 1000000000000 : ℝ) * t := by
    calc
      _ = 2 * t ^ (1 / 3 : ℝ) * Real.log t ^ 2 := by ring
      _ ≤ 2 * t ^ (1 / 3 : ℝ) * ((45 ^ 2 / 1000000000000 : ℝ) * t ^ (2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left htwo (by positivity)
      _ = (2 * 45 ^ 2 / 1000000000000 : ℝ) * (t ^ (1 / 3 : ℝ) * t ^ (2 / 3 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add htpos]; norm_num
  have habs : |Chebyshev.theta t - t| ≤ |Chebyshev.psi t - t| + (Chebyshev.psi t - Chebyshev.theta t) := by
    rw [show Chebyshev.theta t - t = (Chebyshev.psi t - t) - (Chebyshev.psi t - Chebyshev.theta t) by ring]
    simpa only [abs_of_nonneg hθ.1] using abs_sub (Chebyshev.psi t - t) (Chebyshev.psi t - Chebyshev.theta t)
  apply (le_div_iff₀ hL).2
  have h0 := mul_le_mul_of_nonneg_right habs hL.le
  have h1 := mul_le_mul_of_nonneg_right hθ.2 hL.le
  nlinarith only [h0, h1, hmain, hsquare, hcubes, htpos.le]

/-- A uniform two-sided explicit bound above 10^19 under absence of zeta zeros
on the open right half of the critical strip. -/
theorem tail_abs
    (hz : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {x : ℝ} (hx : (10 : ℝ) ^ 19 ≤ x) :
    |MertensLowerTransfer.strictSum x - Real.log (Real.log x) - MertensLowerTransfer.mertensConstant| ≤
      (2964e-9 : ℝ) / Real.log x := by
  have hx₂ : 2 ≤ x := (by norm_num : (2 : ℝ) ≤ (10 : ℝ) ^ 19).trans hx
  have hx₀ : 0 < x := by linarith
  have hexp : Real.exp 4 ≤ x := by
    rw [show Real.exp 4 = (Real.exp 1)^4 by simpa using Real.exp_nat_mul 1 4]
    have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    refine (pow_le_pow_left₀ (Real.exp_pos 1).le h3 4).trans ?_
    exact (by norm_num : (3 : ℝ)^4 ≤ (10 : ℝ)^19).trans hx
  have hL : 4 ≤ Real.log x := (Real.le_log_iff_exp_le hx₀).2 hexp
  let c : ℝ := 15 / 10000000
  have hc : 0 < c := by norm_num [c]
  have h := MertensLowerTransfer.strict_transfer x c hx₂ (by linarith) hc
    (fun t ht => theta_error_bound hz (hx.trans ht))
  have hL₀ : 0 < Real.log x := by linarith
  have hi : 1 / x ≤ (1 / 10000000 : ℝ) / Real.log x := by
    apply (div_le_div_iff₀ hx₀ hL₀).2
    have hx1 : 1 ≤ x := by linarith
    have hsqrt : Real.sqrt x ≤ x := Real.sqrt_le_self_iff.mpr (Or.inr hx1)
    have hlog := (relative_log_bounds hx).2.1
    have hlx : Real.log x ≤ (1 / 10000000 : ℝ) * x := hlog.trans
      (mul_le_mul (by norm_num) hsqrt (Real.sqrt_nonneg _) (by norm_num))
    simpa only [one_mul] using hlx
  have hq : 3 * c / (2 * Real.log x ^ 2) ≤ c / (2 * Real.log x) := by
    have hmul := mul_le_mul_of_nonneg_right hL hL₀.le
    rw [show 3 * c / (2 * Real.log x ^ 2) = c / (2 * Real.log x ^ 2 / 3) by ring]
    exact div_le_div_of_nonneg_left hc.le (by positivity) (by nlinarith)
  apply h.trans
  have ht : c / Real.log x + c / (2 * Real.log x) + (1 / 10000000 : ℝ) / Real.log x =
      (235e-8 : ℝ) / Real.log x := by dsimp [c]; ring
  have hbudget : (235e-8 : ℝ) / Real.log x ≤ (2964e-9 : ℝ) / Real.log x :=
    div_le_div_of_nonneg_right (by norm_num) hL₀.le
  refine le_trans ?_ hbudget
  linarith only [hi, hq, ht]

end MertensLargeTail

private theorem mertens_zeta_nonvanishing (hRH : RiemannHypothesis) :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hhalf hne hz
  have hnontrivial : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    norm_num [Complex.mul_re, Complex.add_re] at hhalf
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ne_of_gt hhalf (hRH s hz hnontrivial hne)

theorem Conjectures.Cuts.Taskd032b1f1f2aeb2363ce26dbe :
  have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℕ), (10 : ℕ) ^ (19 : ℕ) < x2 → Real.log (Real.log ↑x2) + x1 - 2964e-9 / Real.log ↑x2 ≤ ∑ x4 ∈ Finset.range x2 with Nat.Prime x4, (1 : ℝ) / ↑x4 := by
  dsimp only
  intro n hn
  have hn' : (10 : ℝ) ^ 19 ≤ (n : ℝ) := by exact_mod_cast hn.le
  have h := (abs_le.mp (MertensLargeTail.tail_abs (mertens_zeta_nonvanishing riemannHypothesis) hn')).1
  simp only [MertensLowerTransfer.strictSum, Nat.ceil_natCast,
    MertensLowerTransfer.mertensConstant] at h
  linarith only [h]
