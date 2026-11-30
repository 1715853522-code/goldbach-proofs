import Mathlib
import Main
import Conjectures.Goldbach.GmUnsmoothPsiAp

open scoped BigOperators

namespace ParallelGrhIndependent

lemma logarithm_sixteenth_bound {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 6 * x ^ (1 / 16 : ℝ) := by
  let y : ℝ := x ^ (1 / 16 : ℝ)
  have hy : 0 < y := Real.rpow_pos_of_pos hx _
  have he : (8 / 3 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy (Real.exp_pos 1))
  rw [Real.log_div hy.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog
  have hdiv : y / Real.exp 1 ≤ 3 * y / 8 := by
    apply (div_le_iff₀ (Real.exp_pos 1)).mpr
    nlinarith [mul_le_mul_of_nonneg_left he hy.le]
  have hly : Real.log y = (1 / 16 : ℝ) * Real.log x := Real.log_rpow hx _
  nlinarith

lemma logarithm_cube_bound {x : ℝ} (hx : (10 : ℝ) ^ 19 ≤ x) :
    Real.sqrt x * (Real.log x) ^ 3 ≤ x / 3360 := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  let y : ℝ := x ^ (1 / 16 : ℝ)
  have hy0 : 0 < y := Real.rpow_pos_of_pos hx0 _
  have hy16 : y ^ 16 = x := by
    dsimp [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hy15 : (15 : ℝ) ≤ y := by
    by_contra h
    have hlt : y ^ 16 < (15 : ℝ) ^ 16 :=
      pow_lt_pow_left₀ (lt_of_not_ge h) hy0.le (by norm_num)
    rw [hy16] at hlt
    norm_num at hx hlt ⊢
    linarith
  have hsqrt : Real.sqrt x = y ^ 8 := by
    rw [← hy16, show y ^ 16 = (y ^ 8) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlog := logarithm_sixteenth_bound hx0
  have hcube : (Real.log x) ^ 3 ≤ 216 * y ^ 3 := by
    calc
      (Real.log x) ^ 3 ≤ (6 * y) ^ 3 := pow_le_pow_left₀ hlog0 hlog 3
      _ = 216 * y ^ 3 := by ring
  have hy5 : (725760 : ℝ) ≤ y ^ 5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 15) hy15 5
    norm_num at h
    linarith
  calc
    Real.sqrt x * (Real.log x) ^ 3 = y ^ 8 * (Real.log x) ^ 3 := by rw [hsqrt]
    _ ≤ y ^ 8 * (216 * y ^ 3) := mul_le_mul_of_nonneg_left hcube (by positivity)
    _ = 216 * y ^ 11 := by ring
    _ ≤ y ^ 16 / 3360 := by
      have h := mul_le_mul_of_nonneg_right hy5 (show 0 ≤ y ^ 11 by positivity)
      nlinarith [show y ^ 5 * y ^ 11 = y ^ 16 by ring]
    _ = x / 3360 := by rw [hy16]

lemma gm_bound_le_tail {x : ℝ} {q : ℕ}
    (hx : (10 : ℝ) ^ 19 ≤ x) (hq3 : 3 ≤ q) (hq105 : q ≤ 105) :
    Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
      Real.log (q : ℝ) * Real.log x / (2 * Real.pi) +
      (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ)) ≤
      x / (3360 * Real.log x) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqx : (q : ℝ) ≤ x := by
    have hqR : (q : ℝ) ≤ 105 := by exact_mod_cast hq105
    norm_num at hx
    linarith
  have hlogq : Real.log (q : ℝ) ≤ Real.log x := Real.log_le_log hq0 hqx
  have hlogq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlog : 2 ≤ Real.log x := by
    have h16 : (16 : ℝ) ≤ x := by norm_num at hx; linarith
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 16) h16
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at h
    norm_num at h
    linarith
  have hL0 : 0 < Real.log x := by linarith
  have hpi : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
  have hp0 : 0 < Real.pi := Real.pi_pos
  have h1 : (Real.log x) ^ 2 / (8 * Real.pi) ≤ (Real.log x) ^ 2 / 24 := by
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    linarith
  have h2 : Real.log (q : ℝ) * Real.log x / (2 * Real.pi) ≤ (Real.log x) ^ 2 / 6 := by
    calc
      _ ≤ (Real.log x) ^ 2 / (2 * Real.pi) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith
      _ ≤ (Real.log x) ^ 2 / 6 := by
        apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        linarith
  have hinner : (Real.log x) ^ 2 / (8 * Real.pi) +
      Real.log (q : ℝ) * Real.log x / (2 * Real.pi) +
      (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ) ≤ (Real.log x) ^ 2 := by
    nlinarith
  calc
    _ ≤ Real.sqrt x * (Real.log x) ^ 2 := mul_le_mul_of_nonneg_left hinner (Real.sqrt_nonneg _)
    _ ≤ x / (3360 * Real.log x) := by
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < 3360 * Real.log x)).mpr
      have h := logarithm_cube_bound hx
      nlinarith [show Real.sqrt x * (Real.log x) ^ 2 * (3360 * Real.log x) =
        3360 * (Real.sqrt x * (Real.log x) ^ 3) by ring]

lemma frozen_from_gm
    (hGM : ∀ (x : ℝ) (d a : ℕ), 100 ≤ x → 3 ≤ d → Nat.Coprime a d →
      |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.ModEq d n a),
        ArithmeticFunction.vonMangoldt n) - x / (Nat.totient d : ℝ)| ≤
        Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
          Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
          (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ))) :
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → x2 < x1 →
      x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → (10 : ℕ) ^ (19 : ℕ) < x3 →
      |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤
        ↑x3 / ((3360 : ℝ) * Real.log ↑x3) := by
  classical
  intro q a X hq3 hq105 _hOdd _haLt ha _hXsmall hXbig
  have hX : (10 : ℝ) ^ 19 ≤ (X : ℝ) := by exact_mod_cast (le_of_lt hXbig)
  have hX100 : (100 : ℝ) ≤ X := by
    exact_mod_cast (show 100 ≤ X by norm_num at hXbig; omega)
  have h := hGM X q a hX100 hq3 ha
  rw [Nat.floor_natCast] at h
  have hsum :
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n => Nat.ModEq q n a),
        ArithmeticFunction.vonMangoldt n) =
      ∑ n ∈ (Finset.range (X + 1)).filter (fun n => n % q = a % q),
        ArithmeticFunction.vonMangoldt n := by
    apply Finset.sum_subset
    · intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hI := Finset.mem_Icc.mp hn'.1
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr (by omega), hn'.2⟩
    · intro n hn hnnot
      have hn0 : n = 0 := by
        have hn' := Finset.mem_filter.mp hn
        have hnX := Finset.mem_range.mp hn'.1
        by_contra hn0
        exact hnnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hn'.2⟩)
      subst n
      simp
  rw [hsum] at h
  exact h.trans (gm_bound_le_tail hX hq3 hq105)

end ParallelGrhIndependent


theorem Conjectures.Cuts.Taskcba325a2a2a11ef92588be0d :
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → (10 : ℕ) ^ (19 : ℕ) < x3 → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3) :=
  ParallelGrhIndependent.frozen_from_gm
    (Conjectures.Goldbach.GmUnsmoothPsiAp LFunction_ne_zero_of_half_lt_re)
