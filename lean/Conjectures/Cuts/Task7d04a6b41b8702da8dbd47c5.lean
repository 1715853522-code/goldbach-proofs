import Mathlib
import Main
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Cuts.Taskaf04e0ec70187a1d65c84a11
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184

/-!
# Explicit Mertens reciprocal-prime upper bound on (10^15, 10^19]

Combines `Main.LFunction_ne_zero_of_half_lt_re` (grh_show_term),
`Conjectures.Cuts.Taskaf04e0ec70187a1d65c84a11` (Schoenfeld-type theta bound),
`Conjectures.Goldbach.MertensAbelBridge`, and `MertensLowerTransfer` from
`Conjectures.Cuts.Taskc98e29c7c40440bfed306184` via the exact antiderivative
`-2 * (log t + 3) / (8 * pi * sqrt t)`.
-/

open Finset Real Filter Topology MeasureTheory Asymptotics
open scoped Interval
open Mertens

namespace Conjectures.Cuts.Task7d04a6b41b8702da8dbd47c5_aux

private lemma tendsto_log_div_sqrt :
    Tendsto (fun b : ℝ => Real.log b / (8 * Real.pi * Real.sqrt b)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun b : ℝ => Real.log b / b ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa [Real.rpow_neg_one] using isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num) |>.tendsto_div_nhds_zero
  have h2 : Tendsto (fun b : ℝ => (1 / (8 * Real.pi)) * (Real.log b / b ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using h1.const_mul (1 / (8 * Real.pi))
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
  rw [Real.sqrt_eq_rpow]
  ring

private lemma mertens_sqrt_transfer (a : ℝ) (ha : (10 : ℝ) ^ (10 : ℕ) ≤ a)
    (hθ : ∀ t ≥ a, |Chebyshev.theta t - t| ≤ Real.sqrt t * Real.log t ^ 2 / (8 * Real.pi)) :
    |E₂p a| ≤ (3 * Real.log a + 6) / (8 * Real.pi * Real.sqrt a) := by
  have ha2 : (2 : ℝ) ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlim : Tendsto (fun b : ℝ => |E₂p b - E₂p a| - Real.log b / (8 * Real.pi * Real.sqrt b))
      atTop (𝓝 (|0 - E₂p a| - 0)) := by
    have hE : Tendsto E₂p atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp E₂p.bound'
    exact ((hE.sub_const (E₂p a)).abs).sub tendsto_log_div_sqrt
  rw [zero_sub, abs_neg, sub_zero] at hlim
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop a] with b hab
  let E : ℝ → ℝ := fun t => Real.sqrt t * Real.log t ^ 2 / (8 * Real.pi)
  have hpos : ∀ t ∈ Set.Icc a b, 0 < t ∧ 0 < Real.log t := by
    intro t ht
    have ht1 : (1 : ℝ) < t := by linarith [ht.1]
    exact ⟨by linarith, Real.log_pos ht1⟩
  have hEcont : ContinuousOn E (Set.Icc a b) := by
    intro t ht
    have ht0 : t ≠ 0 := (hpos t ht).1.ne'
    exact (((Real.continuous_sqrt.continuousAt.mul
      ((Real.continuousAt_log ht0).pow 2)).div_const (8 * Real.pi)).continuousWithinAt)
  have hinc := Conjectures.Goldbach.MertensAbelBridge a b E ha2 hab hEcont (fun t ht => by
    have eq : Ioc 0 ⌊t⌋₊ = Icc 1 ⌊t⌋₊ := by
      ext p; simp [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
    simpa only [Chebyshev.theta, eq] using hθ t ht.1)
  let F : ℝ → ℝ := fun t => E t * (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)
  let G : ℝ → ℝ := fun t => -(2 * (Real.log t + 3) / (8 * Real.pi * Real.sqrt t))
  have hint : IntervalIntegrable F volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro t ht
    obtain ⟨hp, hL⟩ := hpos t ht
    have hd : t ^ 2 * Real.log t ^ 2 ≠ 0 := by positivity
    exact ((hEcont t ht).mul ((Real.continuousAt_log hp.ne').continuousWithinAt.add continuousWithinAt_const)).div
      ((continuousWithinAt_id.pow 2).mul ((Real.continuousAt_log hp.ne').continuousWithinAt.pow 2)) hd
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt G (F t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    obtain ⟨hp, hL⟩ := hpos t ht
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 hp
    have h1 : HasDerivAt (fun x => Real.log x + 3) (t⁻¹) t :=
      (Real.hasDerivAt_log hp.ne').add_const 3
    have h2 : HasDerivAt (fun x => 2 * (Real.log x + 3)) (2 * t⁻¹) t := h1.const_mul 2
    have h3 : HasDerivAt (fun x => 8 * Real.pi * Real.sqrt x) (8 * Real.pi * (1 / (2 * Real.sqrt t))) t :=
      (Real.hasDerivAt_sqrt hp.ne').const_mul (8 * Real.pi)
    have h4 : HasDerivAt G
        (-((2 * t⁻¹ * (8 * Real.pi * Real.sqrt t) - 2 * (Real.log t + 3) * (8 * Real.pi * (1 / (2 * Real.sqrt t)))) /
          (8 * Real.pi * Real.sqrt t) ^ 2)) t :=
      (h2.div h3 (by positivity)).neg
    refine h4.congr_deriv ?_
    dsimp [F, E]
    have hsq2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt hp.le
    have hsq4 : Real.sqrt t ^ 4 = t ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hsq2]
    field_simp [hp.ne', hL.ne', hs.ne', hpi.ne']
    rw [hsq2, hsq4]
    ring
  have hftc : ∫ t in a..b, F t = G b - G a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hGb : G b ≤ 0 := by
    dsimp [G]
    have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
    have hLb : 0 < Real.log b := Real.log_pos (by linarith)
    have : 0 ≤ 2 * (Real.log b + 3) / (8 * Real.pi * Real.sqrt b) := by positivity
    linarith
  have hE_eq : ∀ x : ℝ, 0 < x → 0 < Real.log x →
      E x / (x * Real.log x) = Real.log x / (8 * Real.pi * Real.sqrt x) := by
    intro x hx hLx
    dsimp [E]
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
    field_simp [hx.ne', hLx.ne', hs.ne', hpi.ne']
    nlinarith [hsq]
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have hLb : 0 < Real.log b := Real.log_pos (by linarith)
  have hLa : 0 < Real.log a := Real.log_pos (by linarith)
  have hsum : (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p) -
      (Real.log (Real.log b) - Real.log (Real.log a)) = E₂p b - E₂p a := by
    have hfl : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
    have hsplit : (Ioc 0 ⌊b⌋₊).filter Nat.Prime =
        (Ioc 0 ⌊a⌋₊).filter Nat.Prime ∪ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
      ext p
      simp only [mem_filter, mem_union, mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases h3 : p ≤ ⌊a⌋₊
        · exact Or.inl ⟨⟨h1, h3⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, le_trans h2 hfl⟩, hp⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
    have hdisj : Disjoint ((Ioc 0 ⌊a⌋₊).filter Nat.Prime) ((Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [mem_filter, mem_Ioc] at hp1 hp2
      omega
    have hcard := Finset.sum_union hdisj (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
    rw [← hsplit] at hcard
    have hEa : E₂p a = (∑ p ∈ (Ioc 0 ⌊a⌋₊).filter Nat.Prime, (1 : ℝ) / p) - Real.log (Real.log a) - M := by
      simp [E₂p]
    have hEb : E₂p b = (∑ p ∈ (Ioc 0 ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p) - Real.log (Real.log b) - M := by
      simp [E₂p]
    linarith
  rw [hsum, hftc, hE_eq b hb0 hLb, hE_eq a ha0 hLa] at hinc
  dsimp [G] at hinc hGb
  have hcomb : Real.log a / (8 * Real.pi * Real.sqrt a) +
      2 * (Real.log a + 3) / (8 * Real.pi * Real.sqrt a) =
      (3 * Real.log a + 6) / (8 * Real.pi * Real.sqrt a) := by ring
  linarith

end Conjectures.Cuts.Task7d04a6b41b8702da8dbd47c5_aux

theorem Conjectures.Cuts.Task7d04a6b41b8702da8dbd47c5 : (∀ (x1 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x4) + (1 : ℝ) / ↑↑x4)) + 6836e-9 / Real.log x1) := by
  intro x1 hx15 hx19
  have hx10 : (10 : ℝ) ^ (10 : ℕ) ≤ x1 := by linarith [show (10 : ℝ) ^ (10 : ℕ) ≤ (10 : ℝ) ^ (15 : ℕ) by norm_num]
  have hx0 : 0 < x1 := by linarith
  have hLpos : 0 < Real.log x1 := Real.log_pos (by linarith)
  have hθ : ∀ t ≥ x1, |Chebyshev.theta t - t| ≤ Real.sqrt t * Real.log t ^ 2 / (8 * Real.pi) := by
    intro t ht
    have ht10 : (10 : ℝ) ^ (10 : ℕ) ≤ t := le_trans hx10 ht
    have hrh := Conjectures.Cuts.Taskaf04e0ec70187a1d65c84a11 LFunction_ne_zero_of_half_lt_re t ht10
    have hLt : 0 < Real.log t := Real.log_pos (by linarith)
    have hstep : Real.sqrt t * (Real.log t ^ 2 - 2 * Real.log t) / (8 * Real.pi) ≤
        Real.sqrt t * Real.log t ^ 2 / (8 * Real.pi) := by
      gcongr
      linarith
    exact le_trans hrh hstep
  have htr := Conjectures.Cuts.Task7d04a6b41b8702da8dbd47c5_aux.mertens_sqrt_transfer x1 hx10 hθ
  obtain ⟨hstrict, _⟩ := MertensLowerTransfer.strict_endpoints x1 (by linarith)
  have hup := (abs_le.mp htr).2
  change MertensLowerTransfer.primeSum x1 - Real.log (Real.log x1) - M ≤ _ at hup
  rw [← MertensLowerTransfer.constant_eq] at hup
  have hpi : (3.1415 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hlog2 : Real.log 2 < 0.69315 := by linarith [Real.log_two_lt_d9]
  have herr : (3 * Real.log x1 + 6) / (8 * Real.pi * Real.sqrt x1) ≤ 6836e-9 / Real.log x1 := by
    rw [div_le_div_iff₀ (by positivity) hLpos]
    by_cases h17 : x1 ≤ (10 : ℝ) ^ (17 : ℕ)
    · have h257 : x1 ≤ (2 : ℝ) ^ (57 : ℕ) := le_trans h17 (by norm_num)
      have hL39 : Real.log x1 ≤ 39.51 := by
        have hl := Real.log_le_log hx0 h257
        rw [Real.log_pow] at hl
        push_cast at hl
        linarith
      have hsq : (3.162e7 : ℝ) ≤ Real.sqrt x1 := by
        rw [Real.le_sqrt (by norm_num) hx0.le]
        linarith [show (3.162e7 : ℝ) ^ 2 ≤ (10 : ℝ) ^ (15 : ℕ) by norm_num]
      have hden : (8 * (3.1415 : ℝ) * 3.162e7) ≤ 8 * Real.pi * Real.sqrt x1 := by
        nlinarith [Real.sqrt_nonneg x1]
      nlinarith
    · have hx17 : (10 : ℝ) ^ (17 : ℕ) < x1 := lt_of_not_ge h17
      have h264 : x1 ≤ (2 : ℝ) ^ (64 : ℕ) := le_trans hx19 (by norm_num)
      have hL45 : Real.log x1 ≤ 44.37 := by
        have hl := Real.log_le_log hx0 h264
        rw [Real.log_pow] at hl
        push_cast at hl
        linarith
      have hsq : (3.162e8 : ℝ) ≤ Real.sqrt x1 := by
        rw [Real.le_sqrt (by norm_num) hx0.le]
        linarith [show (3.162e8 : ℝ) ^ 2 ≤ (10 : ℝ) ^ (17 : ℕ) by norm_num]
      have hden : (8 * (3.1415 : ℝ) * 3.162e8) ≤ 8 * Real.pi * Real.sqrt x1 := by
        nlinarith [Real.sqrt_nonneg x1]
      nlinarith
  unfold MertensLowerTransfer.strictSum at hstrict
  unfold MertensLowerTransfer.mertensConstant at hup
  linarith
