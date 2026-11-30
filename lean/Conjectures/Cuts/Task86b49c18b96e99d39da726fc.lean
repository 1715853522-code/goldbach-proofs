import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPsi

namespace Draft86b49c18Aux

open Real

private theorem exp_two_le_nine : Real.exp 2 ≤ 9 := by
  have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [h2]
  nlinarith

private theorem exp_seven_ge : (1096 : ℝ) ≤ Real.exp 7 := by
  have h1 : (2.7182818 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : (7.389055 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have h4 : (54.59813 : ℝ) ≤ Real.exp 4 := by
    rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
    nlinarith
  rw [show (7 : ℝ) = 4 + 2 + 1 by norm_num, Real.exp_add, Real.exp_add]
  have h42 : (54.59813 : ℝ) * 7.389055 ≤ Real.exp 4 * Real.exp 2 := by
    nlinarith
  nlinarith

private theorem exp_nineteen_and_twenty_three_ge :
    (178481900 : ℝ) ≤ Real.exp 19 ∧ (9744700000 : ℝ) ≤ Real.exp 23 := by
  have h1 : (2.7182818 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : (7.389055 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have h4 : (54.59813 : ℝ) ≤ Real.exp 4 := by
    rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
    nlinarith
  have h8 : (2980.955 : ℝ) ≤ Real.exp 8 := by
    rw [show (8 : ℝ) = 4 + 4 by norm_num, Real.exp_add]
    nlinarith
  have h16 : (8886092 : ℝ) ≤ Real.exp 16 := by
    rw [show (16 : ℝ) = 8 + 8 by norm_num, Real.exp_add]
    nlinarith
  have h19 : (178481900 : ℝ) ≤ Real.exp 19 := by
    rw [show (19 : ℝ) = 16 + 2 + 1 by norm_num, Real.exp_add, Real.exp_add]
    have h162 : (8886092 : ℝ) * 7.389055 ≤ Real.exp 16 * Real.exp 2 := by
      nlinarith
    nlinarith
  have h23 : (9744700000 : ℝ) ≤ Real.exp 23 := by
    rw [show (23 : ℝ) = 19 + 4 by norm_num, Real.exp_add]
    nlinarith
  exact ⟨h19, h23⟩

private theorem log_ten_pow_nineteen_le : Real.log ((10 : ℝ) ^ (19 : ℕ)) ≤ 43.75 := by
  have h23 : (9744700000 : ℝ) ≤ Real.exp 23 := exp_nineteen_and_twenty_three_ge.2
  have hpos : (0 : ℝ) < (10 : ℝ) ^ (10 : ℕ) / Real.exp 23 := by positivity
  have h1 := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_div (by positivity) (Real.exp_ne_zero 23), Real.log_pow, Real.log_exp] at h1
  have hdiv : (10 : ℝ) ^ (10 : ℕ) / Real.exp 23 ≤ 1.0262 := by
    calc (10 : ℝ) ^ (10 : ℕ) / Real.exp 23
        ≤ (10 : ℝ) ^ (10 : ℕ) / 9744700000 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) h23
      _ ≤ 1.0262 := by norm_num
  have hlog10 : Real.log 10 ≤ 2.30262 := by
    push_cast at h1
    linarith
  rw [Real.log_pow]
  push_cast
  linarith

private theorem log_div_sqrt_anti {a x : ℝ} (ha : Real.exp 2 ≤ a) (hax : a ≤ x) :
    Real.log x / Real.sqrt x ≤ Real.log a / Real.sqrt a := by
  have ha0 : 0 < a := (Real.exp_pos 2).trans_le ha
  have hx0 : 0 < x := ha0.trans_le hax
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsle : Real.sqrt a ≤ Real.sqrt x := Real.sqrt_le_sqrt hax
  have hloga : 2 ≤ Real.log a := (Real.le_log_iff_exp_le ha0).mpr ha
  have h1 := Real.log_le_sub_one_of_pos (div_pos hsx hsa)
  rw [Real.log_div hsx.ne' hsa.ne', Real.log_sqrt hx0.le, Real.log_sqrt ha0.le] at h1
  have h2 : Real.log x ≤ (Real.log a - 2) + 2 * (Real.sqrt x / Real.sqrt a) := by linarith
  calc Real.log x / Real.sqrt x
      ≤ ((Real.log a - 2) + 2 * (Real.sqrt x / Real.sqrt a)) / Real.sqrt x :=
        div_le_div_of_nonneg_right h2 hsx.le
    _ = (Real.log a - 2) / Real.sqrt x + 2 / Real.sqrt a := by
        rw [add_div]
        congr 1
        field_simp [hsx.ne', hsa.ne']
    _ ≤ (Real.log a - 2) / Real.sqrt a + 2 / Real.sqrt a := by
        gcongr
    _ = Real.log a / Real.sqrt a := by
        rw [← add_div]
        ring

private theorem theta_sqrt_le (hRH : RiemannHypothesis) {x : ℝ} (hx : (10 : ℝ) ^ (19 : ℕ) ≤ x) :
    Chebyshev.theta (Real.sqrt x) ≤ 1.015 * Real.sqrt x := by
  set y : ℝ := Real.sqrt x with hy_def
  have hx0 : 0 < x := by positivity
  have hy_lb : (3162277000 : ℝ) ≤ y := Real.le_sqrt_of_sq_le (by norm_num at hx ⊢; linarith)
  have hy0 : 0 < y := by linarith
  have hy3 : (30000 : ℝ) ≤ y := by linarith
  have hth : Chebyshev.theta y ≤ Chebyshev.psi y := Chebyshev.theta_le_psi y
  have hpsi : Chebyshev.psi y - y ≤ Real.sqrt y * Real.log y ^ 2 / (8 * Real.pi) :=
    (abs_lt.mp (SchoenfeldRH.schoenfeld_large_of_RH hRH y hy3)).2.le
  set w : ℝ := y ^ (1 / 8 : ℝ) with hw_def
  have hw0 : 0 < w := Real.rpow_pos_of_pos hy0 _
  have hlogw : Real.log w ≤ w := by linarith [Real.log_le_sub_one_of_pos hw0]
  have hlogy : Real.log y ≤ 8 * w := by
    have hlw : Real.log w = (1 / 8 : ℝ) * Real.log y := Real.log_rpow hy0 _
    linarith
  have hlogy0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hlogsq : Real.log y ^ 2 ≤ 64 * y ^ (1 / 4 : ℝ) := by
    have hsq : Real.log y ^ 2 ≤ (8 * w) ^ 2 := pow_le_pow_left₀ hlogy0 hlogy 2
    have hwsq : w ^ 2 = y ^ (1 / 4 : ℝ) := by
      rw [hw_def, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le]
      norm_num
    nlinarith
  have hq : (200 : ℝ) ≤ y ^ (1 / 4 : ℝ) := by
    have hpow : (200 : ℝ) ^ (4 : ℕ) ≤ y := by norm_num; linarith
    have hr := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
    simpa only [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 200),
      Nat.cast_ofNat, show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] using hr
  have hsplit : Real.sqrt y * y ^ (1 / 4 : ℝ) = y ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hy0]
    norm_num
  have hprod : y ^ (3 / 4 : ℝ) * y ^ (1 / 4 : ℝ) = y := by
    rw [← Real.rpow_add hy0]
    norm_num
  have hy34 : 0 ≤ y ^ (3 / 4 : ℝ) := Real.rpow_nonneg hy0.le _
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have herr : Real.sqrt y * Real.log y ^ 2 / (8 * Real.pi) ≤ 0.015 * y := by
    calc Real.sqrt y * Real.log y ^ 2 / (8 * Real.pi)
        ≤ Real.sqrt y * (64 * y ^ (1 / 4 : ℝ)) / (8 * Real.pi) := by gcongr
      _ = 8 * (Real.sqrt y * y ^ (1 / 4 : ℝ)) / Real.pi := by ring
      _ = 8 * y ^ (3 / 4 : ℝ) / Real.pi := by rw [hsplit]
      _ ≤ 8 * y ^ (3 / 4 : ℝ) / 3 := by gcongr
      _ ≤ 0.015 * (y ^ (3 / 4 : ℝ) * 200) := by linarith
      _ ≤ 0.015 * (y ^ (3 / 4 : ℝ) * y ^ (1 / 4 : ℝ)) := by gcongr
      _ = 0.015 * y := by rw [hprod]
  linarith

private theorem sixth_root_tail {x : ℝ} (hx : (10 : ℝ) ^ (19 : ℕ) ≤ x) :
    2 * x ^ (1 / 3 : ℝ) * Real.log x ≤ 0.065 * Real.sqrt x := by
  have hx0 : 0 < x := by positivity
  set v : ℝ := x ^ (1 / 6 : ℝ) with hv_def
  have hv_lb : (1467 : ℝ) ≤ v := by
    have hpow : (1467 : ℝ) ^ (6 : ℕ) ≤ x := by norm_num at hx ⊢; linarith
    have hr := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 6)
    simpa only [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1467),
      Nat.cast_ofNat, show (6 : ℝ) * (1 / 6) = 1 by norm_num, Real.rpow_one, hv_def] using hr
  have hv0 : 0 < v := by linarith
  have h7 : (1096 : ℝ) ≤ Real.exp 7 := exp_seven_ge
  have hsmall := Real.log_le_sub_one_of_pos (div_pos hv0 (Real.exp_pos 7))
  rw [Real.log_div hv0.ne' (Real.exp_ne_zero 7), Real.log_exp] at hsmall
  have hdiv : v / Real.exp 7 ≤ v / 1096 :=
    div_le_div_of_nonneg_left hv0.le (by norm_num) h7
  have hlogv : Real.log v = (1 / 6 : ℝ) * Real.log x := Real.log_rpow hx0 _
  have hlogx : 2 * Real.log x ≤ 0.065 * v := by linarith
  have hroot : x ^ (1 / 3 : ℝ) * v = Real.sqrt x := by
    rw [hv_def, Real.sqrt_eq_rpow, ← Real.rpow_add hx0]
    norm_num
  calc 2 * x ^ (1 / 3 : ℝ) * Real.log x
      = x ^ (1 / 3 : ℝ) * (2 * Real.log x) := by ring
    _ ≤ x ^ (1 / 3 : ℝ) * (0.065 * v) := by gcongr
    _ = 0.065 * Real.sqrt x := by rw [← hroot]; ring

private theorem psi_sub_theta_le (hRH : RiemannHypothesis) {x : ℝ} (hx : (10 : ℝ) ^ (19 : ℕ) ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 1.08 * Real.sqrt x := by
  have hx0 : 0 < x := by positivity
  have hx1 : 1 ≤ x := by norm_num at hx ⊢; linarith
  have hx2 : 2 ≤ x := by norm_num at hx ⊢; linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv : 0 ≤ Real.log x / Real.log 2 := div_nonneg hlog hlog2.le
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  set N : ℕ := ⌊Real.log x / Real.log 2⌋₊
  have hNle : (N : ℝ) ≤ Real.log x / Real.log 2 := Nat.floor_le hdiv
  have hdiff : Chebyshev.psi x - Chebyshev.theta x =
      ∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := by
    rw [Chebyshev.psi_eq_theta_add_sum_theta hx2]
    ring
  have hsplit : (∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / n))) ≤
      Chebyshev.theta (Real.sqrt x) +
        ∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := by
    let f : ℕ → ℝ := fun n => Chebyshev.theta (x ^ ((1 : ℝ) / n))
    by_cases hN : 2 ≤ N
    · have h2 : Finset.Icc 3 N = Finset.Ioc 2 N := Finset.Icc_succ_left_eq_Ioc 2 N
      calc (∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)))
          = f 2 + ∑ n ∈ Finset.Ioc 2 N, f n :=
            (Finset.add_sum_Ioc_eq_sum_Icc (f := f) hN).symm
        _ = Chebyshev.theta (Real.sqrt x) +
              ∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := by
            rw [h2]
            simp only [f, Nat.cast_ofNat, Real.sqrt_eq_rpow]
        _ ≤ _ := le_rfl
    · have hempty : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]
      exact add_nonneg (Chebyshev.theta_nonneg _)
        (Finset.sum_nonneg fun _ _ => Chebyshev.theta_nonneg _)
  have hhigh : (∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / n))) ≤
      2 * x ^ (1 / 3 : ℝ) * Real.log x := by
    have hterm : ∀ n ∈ Finset.Icc 3 N,
        Chebyshev.theta (x ^ ((1 : ℝ) / n)) ≤ Real.log 4 * x ^ (1 / 3 : ℝ) := by
      intro n hn
      have hn3 : (3 : ℕ) ≤ n := (Finset.mem_Icc.mp hn).1
      have hn3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
      have hexp : (1 : ℝ) / (n : ℝ) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ hnpos (by norm_num)]
        linarith
      calc Chebyshev.theta (x ^ ((1 : ℝ) / n))
          ≤ Real.log 4 * x ^ ((1 : ℝ) / n) :=
            Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0.le ((1 : ℝ) / (n : ℝ)))
        _ ≤ Real.log 4 * x ^ (1 / 3 : ℝ) := by gcongr
    have hcard : ((Finset.Icc 3 N).card : ℝ) ≤ Real.log x / Real.log 2 := by
      rw [Nat.card_Icc]
      have hc : ((N + 1 - 3 : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (by omega : N + 1 - 3 ≤ N)
      linarith
    calc (∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)))
        ≤ ∑ _n ∈ Finset.Icc 3 N, Real.log 4 * x ^ (1 / 3 : ℝ) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc 3 N).card : ℝ) * (Real.log 4 * x ^ (1 / 3 : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.log x / Real.log 2) * (Real.log 4 * x ^ (1 / 3 : ℝ)) := by gcongr
      _ = 2 * x ^ (1 / 3 : ℝ) * Real.log x := by
          rw [hlog4]
          field_simp [hlog2.ne']
  have hsq := theta_sqrt_le hRH hx
  have htail := sixth_root_tail hx
  linarith

private theorem theta_sub_abs_le (hRH : RiemannHypothesis) {x : ℝ}
    (hx : (10 : ℝ) ^ (19 : ℕ) ≤ x) :
    |Chebyshev.theta x - x| ≤ x / (560700000 - 1 / 2) + 58.99 * Real.sqrt x := by
  let lam : ℝ := 560700000 + 1 / 2
  have hlam : 2 < lam := by norm_num [lam]
  have hne : ∀ k : ℕ, lam ≠ 2 * (k : ℝ) := by
    intro k hk
    have h2 : ((1121400001 : ℕ) : ℝ) = ((4 * k : ℕ) : ℝ) := by
      push_cast
      dsimp [lam] at hk
      linarith
    have h3 : 1121400001 = 4 * k := by exact_mod_cast h2
    omega
  have hpi4 := Real.pi_gt_d4
  have hpi_lt := Real.pi_lt_four
  have h19 : (178481900 : ℝ) ≤ Real.exp 19 := exp_nineteen_and_twenty_three_ge.1
  have hlog_hi : Real.log ((lam + 1 / 2) / Real.pi) ≤ 19 := by
    rw [Real.log_le_iff_le_exp (div_pos (by norm_num [lam]) Real.pi_pos)]
    rw [div_le_iff₀ Real.pi_pos]
    dsimp [lam]
    nlinarith
  have hlog_lo : Real.log ((lam - 1 / 2) / Real.pi) ≤ 19 := by
    have hmono : Real.log ((lam - 1 / 2) / Real.pi) ≤ Real.log ((lam + 1 / 2) / Real.pi) :=
      Real.log_le_log (div_pos (by norm_num [lam]) Real.pi_pos)
        (div_le_div_of_nonneg_right (by norm_num [lam]) Real.pi_pos.le)
    exact hmono.trans hlog_hi
  have hlog_lo0 : 0 ≤ Real.log ((lam - 1 / 2) / Real.pi) :=
    Real.log_nonneg ((one_le_div Real.pi_pos).mpr (by dsimp [lam]; linarith))
  have hlog_hi0 : 0 ≤ Real.log ((lam + 1 / 2) / Real.pi) :=
    Real.log_nonneg ((one_le_div Real.pi_pos).mpr (by dsimp [lam]; linarith))
  have hZconst : (19 : ℝ) ^ 2 / (2 * Real.pi) + 9 / 20 ≤ 57.907 := by
    have hdiv : (19 : ℝ) ^ 2 / (2 * Real.pi) ≤ (19 : ℝ) ^ 2 / (2 * 3.1415) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    norm_num at hdiv ⊢
    linarith
  have hZlo : (lam - 1 / 2) * SchoenfeldRH.zeroSumW (lam - 1 / 2) ≤ 57.907 := by
    have h1 := SchoenfeldRH.zeroSumW_le_of_RH' hRH (lam - 1 / 2) (by norm_num [lam])
    have hsq : Real.log ((lam - 1 / 2) / Real.pi) ^ 2 ≤ (19 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hlog_lo0 hlog_lo 2
    have h2 : Real.log ((lam - 1 / 2) / Real.pi) ^ 2 / (2 * Real.pi) ≤
        (19 : ℝ) ^ 2 / (2 * Real.pi) :=
      div_le_div_of_nonneg_right hsq (by positivity)
    linarith
  have hZhi : (lam + 1 / 2) * SchoenfeldRH.zeroSumW (lam + 1 / 2) ≤ 57.907 := by
    have h1 := SchoenfeldRH.zeroSumW_le_of_RH' hRH (lam + 1 / 2) (by norm_num [lam])
    have hsq : Real.log ((lam + 1 / 2) / Real.pi) ^ 2 ≤ (19 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hlog_hi0 hlog_hi 2
    have h2 : Real.log ((lam + 1 / 2) / Real.pi) ^ 2 / (2 * Real.pi) ≤
        (19 : ℝ) ^ 2 / (2 * Real.pi) :=
      div_le_div_of_nonneg_right hsq (by positivity)
    linarith
  have hWlo : lam * SchoenfeldRH.zeroSumW (lam - 1 / 2) ≤ (lam / (lam - 1 / 2)) * 57.907 := by
    have heq : lam * SchoenfeldRH.zeroSumW (lam - 1 / 2) =
        (lam / (lam - 1 / 2)) * ((lam - 1 / 2) * SchoenfeldRH.zeroSumW (lam - 1 / 2)) := by
      have hne0 : lam - 1 / 2 ≠ 0 := by norm_num [lam]
      rw [← mul_assoc, div_mul_cancel₀ _ hne0]
    rw [heq]
    exact mul_le_mul_of_nonneg_left hZlo (by norm_num [lam])
  have hWhi : lam * SchoenfeldRH.zeroSumW (lam + 1 / 2) ≤ 57.907 := by
    have hnn := SchoenfeldRH.zeroSumW_nonneg (lam + 1 / 2)
    have h1 : lam * SchoenfeldRH.zeroSumW (lam + 1 / 2) ≤
        (lam + 1 / 2) * SchoenfeldRH.zeroSumW (lam + 1 / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hnn
    exact h1.trans hZhi
  set n : ℕ := ⌊x⌋₊ with hn_def
  have hx0 : 0 < x := by positivity
  have hn2 : 2 ≤ n := Nat.le_floor (by norm_num at hx ⊢; linarith)
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxn : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hpsi : Chebyshev.psi x = Chebyshev.psi (n : ℝ) := Chebyshev.psi_eq_psi_coe_floor x
  have hsn : Real.sqrt (n : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hnx
  have hsx_lb : (3162277000 : ℝ) ≤ Real.sqrt x :=
    Real.le_sqrt_of_sq_le (by norm_num at hx ⊢; linarith)
  have hu := SchoenfeldRH.psi_sub_le_of_RH hRH n hn2 lam hlam
  have hl := SchoenfeldRH.sub_psi_le_of_RH hRH n hn2 lam hlam hne
  have hth_le : Chebyshev.theta x ≤ Chebyshev.psi x := Chebyshev.theta_le_psi x
  have hdiff := psi_sub_theta_le hRH hx
  have hlam_eq : lam - 1 = 560700000 - 1 / 2 := by norm_num [lam]
  have hup : Chebyshev.theta x - x ≤ x / (560700000 - 1 / 2) + 58.99 * Real.sqrt x := by
    have h1 : (n : ℝ) / (lam - 1) ≤ x / (lam - 1) :=
      div_le_div_of_nonneg_right hnx (by norm_num [lam])
    have h2 : Real.sqrt (n : ℝ) * (lam * SchoenfeldRH.zeroSumW (lam - 1 / 2)) ≤
        Real.sqrt x * ((lam / (lam - 1 / 2)) * 57.907) := by
      have hWnn : 0 ≤ lam * SchoenfeldRH.zeroSumW (lam - 1 / 2) :=
        mul_nonneg (by norm_num [lam]) (SchoenfeldRH.zeroSumW_nonneg _)
      exact mul_le_mul hsn hWlo hWnn (Real.sqrt_nonneg x)
    have h3 : Real.sqrt x * ((lam / (lam - 1 / 2)) * 57.907) + 3 ≤ 58.99 * Real.sqrt x := by
      dsimp [lam]
      linarith
    rw [← hlam_eq]
    linarith
  have hlo : x - Chebyshev.theta x ≤ x / (560700000 - 1 / 2) + 58.99 * Real.sqrt x := by
    have h1 : (n : ℝ) / (lam + 1) ≤ x / (lam - 1) := by
      calc (n : ℝ) / (lam + 1) ≤ x / (lam + 1) :=
            div_le_div_of_nonneg_right hnx (by norm_num [lam])
        _ ≤ x / (lam - 1) :=
            div_le_div_of_nonneg_left hx0.le (by norm_num [lam]) (by linarith)
    have h2 : (Real.sqrt (n : ℝ) + 1) * (lam * SchoenfeldRH.zeroSumW (lam + 1 / 2)) ≤
        (Real.sqrt x + 1) * 57.907 := by
      have hWnn : 0 ≤ lam * SchoenfeldRH.zeroSumW (lam + 1 / 2) :=
        mul_nonneg (by norm_num [lam]) (SchoenfeldRH.zeroSumW_nonneg _)
      exact mul_le_mul (by linarith) hWhi hWnn (by positivity)
    have h3 : (Real.sqrt x + 1) * 57.907 + 4 + 1.08 * Real.sqrt x ≤ 58.99 * Real.sqrt x := by
      linarith
    rw [← hlam_eq]
    linarith
  rw [abs_le]
  constructor <;> linarith

end Draft86b49c18Aux

private theorem draft_86b49c18 (hRH : RiemannHypothesis) :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → x1 ≤ Real.exp (100 : ℝ) →
      |Chebyshev.theta x1 - x1| ≤ 9e-7 * x1 / Real.log x1 := by
  intro x1 hx1 hx2
  have hx0 : 0 < x1 := by positivity
  have hx1' : 1 < x1 := by norm_num at hx1 ⊢; linarith
  have hlogpos : 0 < Real.log x1 := Real.log_pos hx1'
  have hsx0 : 0 < Real.sqrt x1 := Real.sqrt_pos.mpr hx0
  have hmain := Draft86b49c18Aux.theta_sub_abs_le hRH hx1
  have hcoeff : Real.log x1 / (560700000 - 1 / 2) + 58.99 * (Real.log x1 / Real.sqrt x1) ≤ 9e-7 := by
    by_cases hsplit : x1 ≤ Real.exp 46
    · have hlog_ub : Real.log x1 ≤ 46 := by
        calc Real.log x1 ≤ Real.log (Real.exp 46) := Real.log_le_log hx0 hsplit
          _ = 46 := Real.log_exp 46
      have he2 : Real.exp 2 ≤ (10 : ℝ) ^ (19 : ℕ) := by
        have := Draft86b49c18Aux.exp_two_le_nine
        norm_num
        linarith
      have hq1 := Draft86b49c18Aux.log_div_sqrt_anti he2 hx1
      have hlog19 := Draft86b49c18Aux.log_ten_pow_nineteen_le
      have hs19 : (3162277000 : ℝ) ≤ Real.sqrt ((10 : ℝ) ^ (19 : ℕ)) :=
        Real.le_sqrt_of_sq_le (by norm_num)
      have hq2 : Real.log ((10 : ℝ) ^ (19 : ℕ)) / Real.sqrt ((10 : ℝ) ^ (19 : ℕ)) ≤
          43.75 / 3162277000 := by
        calc Real.log ((10 : ℝ) ^ (19 : ℕ)) / Real.sqrt ((10 : ℝ) ^ (19 : ℕ))
            ≤ 43.75 / Real.sqrt ((10 : ℝ) ^ (19 : ℕ)) :=
              div_le_div_of_nonneg_right hlog19 (Real.sqrt_nonneg _)
          _ ≤ 43.75 / 3162277000 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs19
      have hq : Real.log x1 / Real.sqrt x1 ≤ 43.75 / 3162277000 := hq1.trans hq2
      calc Real.log x1 / (560700000 - 1 / 2) + 58.99 * (Real.log x1 / Real.sqrt x1)
          ≤ 46 / (560700000 - 1 / 2) + 58.99 * (43.75 / 3162277000) := by gcongr
        _ ≤ 9e-7 := by norm_num
    · have hge : Real.exp 46 ≤ x1 := le_of_not_ge hsplit
      have hlog_ub : Real.log x1 ≤ 100 := by
        calc Real.log x1 ≤ Real.log (Real.exp 100) := Real.log_le_log hx0 hx2
          _ = 100 := Real.log_exp 100
      have he2 : Real.exp 2 ≤ Real.exp 46 := Real.exp_le_exp.mpr (by norm_num)
      have hq1 := Draft86b49c18Aux.log_div_sqrt_anti he2 hge
      have hs46 : Real.sqrt (Real.exp 46) = Real.exp 23 := by
        rw [show (46 : ℝ) = 23 + 23 by norm_num, Real.exp_add,
          Real.sqrt_mul_self (Real.exp_pos 23).le]
      rw [Real.log_exp, hs46] at hq1
      have h23 : (9744700000 : ℝ) ≤ Real.exp 23 :=
        Draft86b49c18Aux.exp_nineteen_and_twenty_three_ge.2
      have hq2 : (46 : ℝ) / Real.exp 23 ≤ 46 / 9744700000 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) h23
      have hq : Real.log x1 / Real.sqrt x1 ≤ 46 / 9744700000 := hq1.trans hq2
      calc Real.log x1 / (560700000 - 1 / 2) + 58.99 * (Real.log x1 / Real.sqrt x1)
          ≤ 100 / (560700000 - 1 / 2) + 58.99 * (46 / 9744700000) := by gcongr
        _ ≤ 9e-7 := by norm_num
  have hmul : x1 / (560700000 - 1 / 2) + 58.99 * Real.sqrt x1 ≤ 9e-7 * x1 / Real.log x1 := by
    rw [le_div_iff₀ hlogpos]
    have hlhs : (x1 / (560700000 - 1 / 2) + 58.99 * Real.sqrt x1) * Real.log x1 =
        x1 * (Real.log x1 / (560700000 - 1 / 2) + 58.99 * (Real.log x1 / Real.sqrt x1)) := by
      have hsq : Real.sqrt x1 * Real.sqrt x1 = x1 := Real.mul_self_sqrt hx0.le
      field_simp [hsx0.ne']
      nlinarith [hsq]
    rw [hlhs]
    calc x1 * (Real.log x1 / (560700000 - 1 / 2) + 58.99 * (Real.log x1 / Real.sqrt x1))
        ≤ x1 * 9e-7 := mul_le_mul_of_nonneg_left hcoeff hx0.le
      _ = 9e-7 * x1 := by ring
  exact hmain.trans hmul

theorem Conjectures.Cuts.Task86b49c18b96e99d39da726fc :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → x1 ≤ Real.exp (100 : ℝ) →
      |Chebyshev.theta x1 - x1| ≤ 9e-7 * x1 / Real.log x1 :=
  draft_86b49c18 riemannHypothesis
