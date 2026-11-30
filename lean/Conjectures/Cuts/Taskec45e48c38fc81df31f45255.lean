import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184

namespace Taskec45e48cHelper

private lemma zeta_ne_zero_of_half_lt (hRH : RiemannHypothesis) :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hre hs1 hzero
  have hntriv : ¬∃ n : ℕ, s = -2 * (↑n + 1) := by
    rintro ⟨n, rfl⟩
    have hre' : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hhalf := hRH s hzero hntriv hs1
  linarith

private lemma log_ge_43 {t : ℝ} (ht : (10 : ℝ) ^ (19 : ℕ) ≤ t) :
    (43 : ℝ) ≤ Real.log t := by
  have h2 : (2 : ℝ) ^ (63 : ℕ) ≤ t := by
    have h210 : (2 : ℝ) ^ (63 : ℕ) ≤ (10 : ℝ) ^ (19 : ℕ) := by norm_num
    linarith
  have hlog := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith [Real.log_two_gt_d9]

private lemma psi_sub_theta_le_18_sqrt {t : ℝ} (ht1 : 1 ≤ t) :
    Chebyshev.psi t - Chebyshev.theta t ≤ 18 * Real.sqrt t := by
  have h4 : Real.log 4 + 4 ≤ 6 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have hbound : ∀ r : ℝ, 0 < r → r ≤ (2 : ℝ)⁻¹ → Chebyshev.psi (t ^ r) ≤ 6 * Real.sqrt t := by
    intro r _ hr
    have hpow : t ^ r ≤ Real.sqrt t := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    have hpsi := Chebyshev.psi_le_const_mul_self (x := t ^ r) (by positivity)
    have h6 : Chebyshev.psi (t ^ r) ≤ 6 * t ^ r :=
      hpsi.trans (mul_le_mul_of_nonneg_right h4 (by positivity))
    linarith
  have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi t
  have h2 := hbound (2 : ℝ)⁻¹ (by norm_num) le_rfl
  have h3 := hbound (3 : ℝ)⁻¹ (by norm_num) (by norm_num)
  have h5 := hbound (5 : ℝ)⁻¹ (by norm_num) (by norm_num)
  linarith

private lemma log_cube_le_sqrt {t : ℝ} (ht : (10 : ℝ) ^ (19 : ℕ) ≤ t) :
    (Real.log t) ^ 3 ≤ (64e-6 : ℝ) * Real.sqrt t := by
  set y : ℝ := Real.sqrt t
  set y0 : ℝ := 3 * (10 : ℝ) ^ (9 : ℕ)
  have ht0 : 0 < t := by linarith [show (0 : ℝ) < (10 : ℝ) ^ (19 : ℕ) by norm_num]
  have hy0_pos : 0 < y0 := by positivity
  have hy_ge : y0 ≤ y := Real.le_sqrt_of_sq_le (by dsimp [y0]; norm_num; linarith)
  have hy_pos : 0 < y := hy0_pos.trans_le hy_ge
  set u : ℝ := Real.log (y / y0)
  have hu : 0 ≤ u := Real.log_nonneg ((one_le_div hy0_pos).2 hy_ge)
  have hexp_u : Real.exp u = y / y0 := Real.exp_log (div_pos hy_pos hy0_pos)
  have hy_eq : y = y0 * Real.exp u := by
    rw [hexp_u]
    field_simp [hy0_pos.ne']
  have hlog_y0 : Real.log y0 ≤ 23 := by
    have hle : y0 ≤ (2 : ℝ) ^ (32 : ℕ) := by dsimp [y0]; norm_num
    have hlog := Real.log_le_log hy0_pos hle
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith [Real.log_two_lt_d9]
  have hlog_y_eq : Real.log y = Real.log y0 + u := by
    dsimp [u]
    rw [Real.log_div hy_pos.ne' hy0_pos.ne']
    ring
  have hlog_y_nn : 0 ≤ Real.log y := Real.log_nonneg (by dsimp [y0] at hy_ge; linarith)
  have hlog_y_le : Real.log y ≤ 23 + u := by linarith
  have hexp_cube : (1 + u / 3) ^ 3 ≤ Real.exp u := by
    calc (1 + u / 3) ^ 3
        ≤ (Real.exp (u / 3)) ^ 3 :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (u / 3)]) 3
      _ = Real.exp (3 * (u / 3)) := by rw [← Real.exp_nat_mul]; norm_num
      _ = Real.exp u := by ring_nf
  have hpoly : (23 + u) ^ 3 ≤ 24000 * (1 + u / 3) ^ 3 := by
    nlinarith [sq_nonneg u, mul_nonneg hu (sq_nonneg u)]
  have hly3 : (Real.log y) ^ 3 ≤ 8e-6 * y := by
    have h1 : (Real.log y) ^ 3 ≤ (23 + u) ^ 3 := pow_le_pow_left₀ hlog_y_nn hlog_y_le 3
    have h2 : (24000 : ℝ) * Real.exp u = 8e-6 * y := by
      rw [hy_eq]
      dsimp [y0]
      ring
    nlinarith
  have hlog_t : Real.log t = 2 * Real.log y := by
    dsimp [y]
    rw [Real.log_sqrt ht0.le]
    ring
  rw [hlog_t]
  nlinarith

private lemma theta_bound_of_rh (hRH : RiemannHypothesis) {t : ℝ} (ht : (10 : ℝ) ^ (19 : ℕ) ≤ t) :
    |Chebyshev.theta t - t| ≤ (4e-6 : ℝ) * t / Real.log t := by
  have ht0 : 0 < t := by linarith [show (0 : ℝ) < (10 : ℝ) ^ (19 : ℕ) by norm_num]
  have ht1 : 1 ≤ t := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ (19 : ℕ) by norm_num]
  have ht73 : (73.2 : ℝ) ≤ t := by linarith [show (73.2 : ℝ) ≤ (10 : ℝ) ^ (19 : ℕ) by norm_num]
  have hL43 : (43 : ℝ) ≤ Real.log t := log_ge_43 ht
  have hL_pos : 0 < Real.log t := by linarith
  have hpsi_raw := Conjectures.Goldbach.RhSchoenfeldPsi (zeta_ne_zero_of_half_lt hRH) t ht73
  have hrng : Finset.Ioc 0 ⌊t⌋₊ = Finset.Icc 1 ⌊t⌋₊ := by
    ext n
    simp [Nat.succ_le_iff]
  have hpsi : |Chebyshev.psi t - t| ≤ Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) := by
    simpa only [Chebyshev.psi, hrng] using hpsi_raw
  have hpsi24 : |Chebyshev.psi t - t| ≤ Real.sqrt t * (Real.log t) ^ 2 / 24 := by
    refine hpsi.trans ?_
    have hpi : (24 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi
  have hθ_le : Chebyshev.theta t ≤ Chebyshev.psi t := Chebyshev.theta_le_psi t
  have hdiff : Chebyshev.psi t - Chebyshev.theta t ≤ 18 * Real.sqrt t := psi_sub_theta_le_18_sqrt ht1
  have hθ_abs : |Chebyshev.theta t - t| ≤ Real.sqrt t * (Real.log t) ^ 2 / 24 + 18 * Real.sqrt t := by
    rw [abs_le]
    obtain ⟨hl, hu⟩ := abs_le.mp hpsi24
    have hsq : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
    constructor <;> linarith
  have h18 : 18 * Real.sqrt t ≤ Real.sqrt t * (Real.log t) ^ 2 / 100 := by
    have hsqL : (1800 : ℝ) ≤ (Real.log t) ^ 2 := by nlinarith
    have hsq : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
    nlinarith
  have hθ16 : |Chebyshev.theta t - t| ≤ (1 / 16 : ℝ) * Real.sqrt t * (Real.log t) ^ 2 := by
    have hsq : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
    have hL2 : 0 ≤ (Real.log t) ^ 2 := sq_nonneg _
    nlinarith
  refine hθ16.trans ?_
  rw [le_div_iff₀ hL_pos]
  have hcube := log_cube_le_sqrt ht
  have hsq_mul : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
  have hsq_nn : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  nlinarith

private lemma mertens_upper_of_rh (hRH : RiemannHypothesis) :
    (∀ (x1 : ℕ), (10 : ℕ) ^ (19 : ℕ) ≤ x1 →
      ∑ x3 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x3, (1 : ℝ) / ↑x3 ≤
        Real.log (Real.log ↑x1) +
        (Real.eulerMascheroniConstant +
          ∑' (x3 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x3) + (1 : ℝ) / ↑↑x3)) +
        6836e-9 / Real.log ↑x1) := by
  intro x1 hx1
  let x : ℝ := (x1 : ℝ)
  have hx19 : (10 : ℝ) ^ (19 : ℕ) ≤ x := by
    dsimp [x]
    exact_mod_cast hx1
  have ha : 2 ≤ x := by linarith [show (2 : ℝ) ≤ (10 : ℝ) ^ (19 : ℕ) by norm_num]
  have hL43 : (43 : ℝ) ≤ Real.log x := log_ge_43 hx19
  have hl : 1 ≤ Real.log x := by linarith
  have hL_pos : 0 < Real.log x := by linarith
  let c : ℝ := 4e-6
  have hc : 0 < c := by norm_num [c]
  have hE := MertensLowerTransfer.transfer x c ha hl hc
    (fun t ht => theta_bound_of_rh hRH (hx19.trans ht))
  have hbound : MertensLowerTransfer.primeSum x - Real.log (Real.log x) - Mertens.M ≤
      c / Real.log x + 3 * c / (2 * (Real.log x) ^ 2) := (abs_le.mp hE).2
  have hsum_eq : MertensLowerTransfer.primeSum x =
      ∑ x3 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x3, (1 : ℝ) / ↑x3 := by
    unfold MertensLowerTransfer.primeSum
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range, x, Nat.floor_natCast,
      Nat.lt_succ_iff]
    constructor
    · rintro ⟨⟨_, hle⟩, hp⟩
      exact ⟨hle, hp⟩
    · rintro ⟨hle, hp⟩
      exact ⟨⟨hp.pos, hle⟩, hp⟩
  have herr : c / Real.log x + 3 * c / (2 * (Real.log x) ^ 2) ≤ 6836e-9 / Real.log x := by
    have hquad : 3 * c / (2 * (Real.log x) ^ 2) ≤ (2e-7 : ℝ) / Real.log x := by
      rw [div_le_div_iff₀ (by positivity) hL_pos]
      dsimp [c]
      nlinarith
    have hsum_c : c / Real.log x + (2e-7 : ℝ) / Real.log x ≤ 6836e-9 / Real.log x := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hL_pos.le
      norm_num [c]
    linarith
  rw [hsum_eq, ← MertensLowerTransfer.constant_eq] at hbound
  unfold MertensLowerTransfer.mertensConstant at hbound
  change ∑ x3 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x3, (1 : ℝ) / ↑x3 ≤
    Real.log (Real.log x) +
    (Real.eulerMascheroniConstant +
      ∑' (x3 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x3) + (1 : ℝ) / ↑↑x3)) +
    6836e-9 / Real.log x
  linarith

end Taskec45e48cHelper

theorem Conjectures.Cuts.Taskec45e48c38fc81df31f45255 : (∀ (x1 : ℕ), (10 : ℕ) ^ (19 : ℕ) ≤ x1 → ∑ x3 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x3, (1 : ℝ) / ↑x3 ≤ Real.log (Real.log ↑x1) + (Real.eulerMascheroniConstant + ∑' (x3 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x3) + (1 : ℝ) / ↑↑x3)) + 6836e-9 / Real.log ↑x1) := by
  exact Taskec45e48cHelper.mertens_upper_of_rh riemannHypothesis
