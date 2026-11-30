import Mathlib
import Main
import Conjectures.Cuts.Taskaf04e0ec70187a1d65c84a11
import Conjectures.Cuts.Task6a8e353356cd9be8910d6a57

private theorem cutoff_log : (40 : ℝ) < Real.log ((10 : ℝ) ^ (19 : ℕ)) ∧
    Real.log ((10 : ℝ) ^ (19 : ℕ)) ≤ 45 := by
  rw [Real.log_pow, Real.log_ten_eq]
  push_cast
  constructor
  · linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  · linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]

private theorem sqrt_exp_half {x : ℝ} (hx : 0 < x) :
    Real.sqrt x = Real.exp (Real.log x / 2) := by
  rw [← Real.log_sqrt hx.le, Real.exp_log (Real.sqrt_pos.mpr hx)]

private theorem large_theta (x : ℝ) (hx : (10 : ℝ) ^ (19 : ℕ) ≤ x) :
    |Chebyshev.theta x - x| ≤ (1 / 500000 : ℝ) * x / Real.log x := by
  let a : ℝ := (10 : ℝ) ^ (19 : ℕ)
  let A := Real.log a
  let L := Real.log x
  let u := (L - A) / 6
  let C : ℝ := (1 / 500000 : ℝ) * (8 * Real.pi)
  have ha : 0 < a := by positivity
  have hx0 : 0 < x := ha.trans_le hx
  have hAL : A ≤ L := Real.log_le_log ha hx
  have hA40 : 40 < A := cutoff_log.1
  have hA45 : A ≤ 45 := cutoff_log.2
  have hA0 : 0 ≤ A := by linarith
  have hL0 : 0 < L := by linarith
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hLu : L ≤ A * (1 + u) := by
    have he : L = A + 6 * u := by dsimp [u]; ring
    have h := mul_le_mul_of_nonneg_right (show (6 : ℝ) ≤ A by linarith) hu
    nlinarith only [he, h]
  have hUexp : (1 + u) ^ 3 ≤ Real.exp ((L - A) / 2) := by
    calc
      _ ≤ (Real.exp u) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by simpa only [add_comm] using Real.add_one_le_exp u) 3
      _ = _ := by
        rw [pow_succ, pow_two, ← Real.exp_add, ← Real.exp_add]
        congr 1 <;> dsimp [u] <;> ring
  have hsa : (3000000000 : ℝ) ≤ Real.sqrt a :=
    (Real.le_sqrt (by norm_num) ha.le).2 (by norm_num [a])
  have hC : (48 / 1000000 : ℝ) ≤ C := by dsimp [C]; linarith [Real.pi_gt_three]
  have hbase : A ^ 3 ≤ C * Real.sqrt a := by
    calc
      _ ≤ (45 : ℝ) ^ 3 := pow_le_pow_left₀ hA0 hA45 3
      _ ≤ (48 / 1000000 : ℝ) * 3000000000 := by norm_num
      _ ≤ _ := mul_le_mul hC hsa (by norm_num) (by positivity)
  have hgrowth : L ^ 3 ≤ C * Real.sqrt x := by
    calc
      _ ≤ (A * (1 + u)) ^ 3 := pow_le_pow_left₀ hL0.le hLu 3
      _ = A ^ 3 * (1 + u) ^ 3 := by ring
      _ ≤ (C * Real.sqrt a) * Real.exp ((L - A) / 2) :=
        mul_le_mul hbase hUexp (by positivity) (by positivity)
      _ = _ := by
        rw [mul_assoc, sqrt_exp_half ha, sqrt_exp_half hx0, ← Real.exp_add]
        congr 2 <;> dsimp [L, A] <;> ring
  have hx10 : (10 : ℝ) ^ (10 : ℕ) ≤ x := (by norm_num [a] : (10 : ℝ) ^ (10 : ℕ) ≤ a).trans hx
  have htheta :=
    Conjectures.Cuts.Taskaf04e0ec70187a1d65c84a11 LFunction_ne_zero_of_half_lt_re x hx10
  let s := Real.sqrt x
  have hs0 : 0 ≤ s := Real.sqrt_nonneg x
  have hss : s * s = x := Real.mul_self_sqrt hx0.le
  have hpi : 0 < (8 : ℝ) * Real.pi := by positivity
  change |Chebyshev.theta x - x| ≤ (1 / 500000 : ℝ) * x / L
  apply htheta.trans
  change s * (L ^ 2 - 2 * L) / (8 * Real.pi) ≤ _
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith : L ^ 2 - 2 * L ≤ L ^ 2) hs0) hpi.le).trans ?_
  apply (le_div_iff₀ hL0).2
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hpi).2
  calc
    s * L ^ 2 * L = s * L ^ 3 := by ring
    _ ≤ s * (C * s) := mul_le_mul_of_nonneg_left hgrowth hs0
    _ = (1 / 500000 : ℝ) * (s * s) * (8 * Real.pi) := by dsimp [C]; ring
    _ = _ := by rw [hss]

private theorem reciprocal_tail (x : ℝ) (hx : (10 : ℝ) ^ (19 : ℕ) < x) :
    |ExplicitReciprocalTail.strictSum x - Real.log (Real.log x) -
        ExplicitReciprocalTail.mertensConstant| ≤ (23 / 10000000 : ℝ) / Real.log x := by
  let L := Real.log x
  let s := Real.sqrt x
  let c : ℝ := 1 / 500000
  have hx2 : 2 ≤ x := (by norm_num : (2 : ℝ) ≤ (10 : ℝ) ^ (19 : ℕ)).trans hx.le
  have hx0 : 0 < x := by linarith
  have hL40 : 40 < L := cutoff_log.1.trans_le (Real.log_le_log (by positivity) hx.le)
  have hL0 : 0 < L := by linarith
  have ht := ExplicitReciprocalTail.strict_transfer x c hx2 (show 1 ≤ L by linarith)
    (by norm_num [c]) (fun t ht => large_theta t (hx.le.trans ht))
  have hquad : 3 * c / (2 * L ^ 2) ≤ (1 / 5000000 : ℝ) / L := by
    apply (le_div_iff₀ hL0).2
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < 2 * L ^ 2)).2
    have h : 3 * c ≤ (1 / 5000000 : ℝ) * 2 * L := by dsimp [c]; linarith
    nlinarith only [mul_le_mul_of_nonneg_right h hL0.le]
  have hs : 0 < s := Real.sqrt_pos.mpr hx0
  have hsmin : (3000000000 : ℝ) ≤ s :=
    (Real.le_sqrt (by norm_num) hx0.le).2
      ((by norm_num : (3000000000 : ℝ) ^ 2 ≤ (10 : ℝ) ^ (19 : ℕ)).trans hx.le)
  have hss : s * s = x := Real.mul_self_sqrt hx0.le
  have hslog : Real.log s = L / 2 := Real.log_sqrt hx0.le
  have hLle : L ≤ 2 * s := by linarith [Real.log_le_sub_one_of_pos hs]
  have hscale : (3000000000 : ℝ) * s ≤ x :=
    (mul_le_mul_of_nonneg_right hsmin hs.le).trans_eq hss
  have hend : (1 : ℝ) / x ≤ (1 / 10000000 : ℝ) / L := by
    apply (le_div_iff₀ hL0).2
    rw [div_mul_eq_mul_div, one_mul]
    apply (div_le_iff₀ hx0).2
    linarith only [hLle, hscale, hs.le]
  change _ ≤ (23 / 10000000 : ℝ) / L
  refine ht.trans ?_
  calc
    _ ≤ c / L + (1 / 5000000 : ℝ) / L + (1 / 10000000 : ℝ) / L := add_le_add (add_le_add le_rfl hquad) hend
    _ = _ := by dsimp [c]; ring

theorem Conjectures.Cuts.Task4a9c67565015260b8c907986 :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) < x1 → x1 ≤ Real.exp (100 : ℝ) → Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x4) + (1 : ℝ) / ↑↑x4)) - 2964e-9 / Real.log x1 ≤ ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4) := by
  intro x hx _
  have h := (abs_le.mp (reciprocal_tail x hx)).1
  have hl : 0 ≤ Real.log x := Real.log_nonneg
    ((by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (19 : ℕ)).trans hx.le)
  have hc : (23 / 10000000 : ℝ) / Real.log x ≤ 2964e-9 / Real.log x :=
    div_le_div_of_nonneg_right (by norm_num) hl
  unfold ExplicitReciprocalTail.strictSum ExplicitReciprocalTail.mertensConstant at h
  linarith only [h, hc]
