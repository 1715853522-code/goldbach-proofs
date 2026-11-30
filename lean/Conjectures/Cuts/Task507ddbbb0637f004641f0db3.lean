import Main
import Conjectures.Cuts.Taskaf04e0ec70187a1d65c84a11

theorem Conjectures.Cuts.Task507ddbbb0637f004641f0db3 :
    ∀ (x1 : ℕ), (10 : ℕ) ^ (19 : ℕ) < x1 → (10 : ℕ) ^ (20 : ℕ) < x1 → ((1 : ℝ) - 2e-7) * ↑x1 ≤ ∑ x4 ∈ Finset.range x1 with Nat.Prime x4, Real.log ↑x4 := by
  intro n _ hn20
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm20_nat : (10 : ℕ) ^ (20 : ℕ) ≤ m := by omega
  have hfilt : (Finset.range (m + 1)).filter Nat.Prime = (Finset.Ioc 0 m).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h2.pos, by omega⟩, h2⟩
    · rintro ⟨⟨_, h2⟩, h3⟩
      exact ⟨by omega, h3⟩
  have hsum : (∑ x4 ∈ Finset.range (m + 1) with Nat.Prime x4, Real.log (x4 : ℝ)) =
      Chebyshev.theta (m : ℝ) := by
    rw [Chebyshev.theta, Nat.floor_natCast, hfilt]
  rw [hsum]
  have hm20 : (10 : ℝ) ^ (20 : ℕ) ≤ (m : ℝ) := by exact_mod_cast hm20_nat
  have hm10 : (10 : ℝ) ^ (10 : ℕ) ≤ (m : ℝ) := le_trans (by norm_num) hm20
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by norm_num) hm20
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := le_trans (by norm_num) hm20
  have hlog_nn : (0 : ℝ) ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
  have habs := Conjectures.Cuts.Taskaf04e0ec70187a1d65c84a11 LFunction_ne_zero_of_half_lt_re (m : ℝ) hm10
  have hlow1 : (m : ℝ) - Chebyshev.theta (m : ℝ) ≤
      √(m : ℝ) * (Real.log (m : ℝ) ^ (2 : ℕ) - (2 : ℝ) * Real.log (m : ℝ)) / ((8 : ℝ) * Real.pi) := by
    linarith [(abs_le.mp habs).1]
  have hpi : (24 : ℝ) < (8 : ℝ) * Real.pi := by linarith [Real.pi_gt_three]
  have hlow2 : (m : ℝ) - Chebyshev.theta (m : ℝ) ≤
      √(m : ℝ) * Real.log (m : ℝ) ^ (2 : ℕ) / (24 : ℝ) := by
    have hnum : √(m : ℝ) * (Real.log (m : ℝ) ^ (2 : ℕ) - (2 : ℝ) * Real.log (m : ℝ)) ≤
        √(m : ℝ) * Real.log (m : ℝ) ^ (2 : ℕ) := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      linarith
    have h1 : √(m : ℝ) * (Real.log (m : ℝ) ^ (2 : ℕ) - (2 : ℝ) * Real.log (m : ℝ)) / ((8 : ℝ) * Real.pi) ≤
        √(m : ℝ) * Real.log (m : ℝ) ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    have h2 : √(m : ℝ) * Real.log (m : ℝ) ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) ≤
        √(m : ℝ) * Real.log (m : ℝ) ^ (2 : ℕ) / (24 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi.le
    linarith
  let u : ℝ := (m : ℝ) / (10 : ℝ) ^ (20 : ℕ)
  have hu1 : (1 : ℝ) ≤ u := by
    dsimp [u]
    rw [one_le_div (by positivity : (0 : ℝ) < (10 : ℝ) ^ (20 : ℕ))]
    exact hm20
  have hu_pos : (0 : ℝ) < u := lt_of_lt_of_le (by norm_num) hu1
  let r : ℝ := √(√u)
  have hr1 : (1 : ℝ) ≤ r := by
    dsimp [r]
    exact Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hu1)
  have hr_pos : (0 : ℝ) < r := lt_of_lt_of_le (by norm_num) hr1
  have hr_sq : r ^ (2 : ℕ) = √u := Real.sq_sqrt (Real.sqrt_nonneg u)
  have hr4 : r ^ (4 : ℕ) = u := by
    calc r ^ (4 : ℕ) = (r ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
      _ = (√u) ^ (2 : ℕ) := by rw [hr_sq]
      _ = u := Real.sq_sqrt hu_pos.le
  have hlog_u : Real.log u ≤ (4 : ℝ) * r := by
    rw [← hr4, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    have hlr : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr_pos
    linarith
  have hlog10 : Real.log (10 : ℝ) < (24 / 10 : ℝ) := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hlog_m : Real.log (m : ℝ) ≤ (52 : ℝ) * r := by
    have hm_eq : (m : ℝ) = (10 : ℝ) ^ (20 : ℕ) * u := by
      dsimp [u]; field_simp
    rw [hm_eq, Real.log_mul (by positivity) hu_pos.ne', Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith
  have hsqrt_u : √u = √(m : ℝ) / (10 : ℝ) ^ (10 : ℕ) := by
    dsimp [u]
    rw [Real.sqrt_div hm_pos.le]
    have h10 : √((10 : ℝ) ^ (20 : ℕ)) = (10 : ℝ) ^ (10 : ℕ) := by
      rw [show (10 : ℝ) ^ (20 : ℕ) = ((10 : ℝ) ^ (10 : ℕ)) ^ (2 : ℕ) by norm_num,
        Real.sqrt_sq (by positivity)]
    rw [h10]
  have hlog_sq : Real.log (m : ℝ) ^ (2 : ℕ) ≤ (2704 : ℝ) * √(m : ℝ) / (10 : ℝ) ^ (10 : ℕ) := by
    have hsq : Real.log (m : ℝ) ^ (2 : ℕ) ≤ ((52 : ℝ) * r) ^ (2 : ℕ) :=
      pow_le_pow_left₀ hlog_nn hlog_m 2
    calc Real.log (m : ℝ) ^ (2 : ℕ) ≤ ((52 : ℝ) * r) ^ (2 : ℕ) := hsq
      _ = (2704 : ℝ) * r ^ (2 : ℕ) := by ring
      _ = (2704 : ℝ) * √u := by rw [hr_sq]
      _ = (2704 : ℝ) * √(m : ℝ) / (10 : ℝ) ^ (10 : ℕ) := by rw [hsqrt_u]; ring
  have herr : √(m : ℝ) * Real.log (m : ℝ) ^ (2 : ℕ) / (24 : ℝ) ≤ (1e-7 : ℝ) * (m : ℝ) := by
    have hmul : √(m : ℝ) * Real.log (m : ℝ) ^ (2 : ℕ) ≤
        √(m : ℝ) * ((2704 : ℝ) * √(m : ℝ) / (10 : ℝ) ^ (10 : ℕ)) :=
      mul_le_mul_of_nonneg_left hlog_sq (Real.sqrt_nonneg _)
    have hsq_m : √(m : ℝ) * √(m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    have hmul' : √(m : ℝ) * Real.log (m : ℝ) ^ (2 : ℕ) ≤ (2704 : ℝ) * (m : ℝ) / (10 : ℝ) ^ (10 : ℕ) := by
      calc √(m : ℝ) * Real.log (m : ℝ) ^ (2 : ℕ)
          ≤ √(m : ℝ) * ((2704 : ℝ) * √(m : ℝ) / (10 : ℝ) ^ (10 : ℕ)) := hmul
        _ = (2704 : ℝ) * (√(m : ℝ) * √(m : ℝ)) / (10 : ℝ) ^ (10 : ℕ) := by ring
        _ = (2704 : ℝ) * (m : ℝ) / (10 : ℝ) ^ (10 : ℕ) := by rw [hsq_m]
    linarith
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  linarith
