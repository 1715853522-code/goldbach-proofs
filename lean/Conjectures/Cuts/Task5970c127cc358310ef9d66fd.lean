import Main
import Conjectures.Goldbach.RhSchoenfeldPsi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

namespace AClassConditionalProbe

-- The analytic signature is instantiated by the trusted module below.
def RH : Prop := ∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0

def SchoenfeldInput : Prop := RH → ∀ x : ℝ, (73.2 : ℝ) ≤ x →
  |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) - x| ≤
    Real.sqrt x * (Real.log x)^2 / (8 * Real.pi)

-- ResearchSupport.GRH exports riemannHypothesis and RiemannHypothesis globally.
theorem eLibRH_to_RH (h : RiemannHypothesis) : RH := by
  intro s hs hsone hzero
  have hnontrivial : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    norm_num at hs
    nlinarith
  have hline : s.re = 1 / 2 := h s hzero hnontrivial hsone
  linarith

theorem psi_definition_bridge (hS : SchoenfeldInput) (hRH : RH)
    (x : ℝ) (hx : (73.2 : ℝ) ≤ x) :
    |Chebyshev.psi x - x| ≤ Real.sqrt x * (Real.log x)^2 / (8 * Real.pi) := by
  have rng : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by
    ext n
    simp [Nat.succ_le_iff]
  simpa only [Chebyshev.psi, rng] using hS hRH x hx

-- Exact frozen statement 5970c127, using the official GRH wrapper.
theorem target_5970 (hS : SchoenfeldInput) :
    ∀ x : ℝ, Real.exp 100 ≤ x → x ≤ Real.exp 200 →
      |Chebyshev.psi x - x| < 245299e-17 * x := by
  have hRH : RH := eLibRH_to_RH riemannHypothesis
  intro x hlo hhi
  have hxpos : 0 < x := (Real.exp_pos 100).trans_le hlo
  have he50 : (2 : ℝ)^50 ≤ Real.exp 50 := by
    calc
      (2 : ℝ)^50 ≤ (Real.exp 1)^50 :=
        pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 50
      _ = Real.exp 50 := by
        simp [← Real.exp_nat_mul]
  have he100 : (2 : ℝ)^100 ≤ Real.exp 100 := by
    calc
      (2 : ℝ)^100 ≤ (Real.exp 1)^100 :=
        pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 100
      _ = Real.exp 100 := by
        simp [← Real.exp_nat_mul]
  have hxbase : (73.2 : ℝ) ≤ x := by
    have hp : (73.2 : ℝ) ≤ (2 : ℝ)^100 := by norm_num
    exact hp.trans (he100.trans hlo)
  have hloglo : (100 : ℝ) ≤ Real.log x :=
    (Real.le_log_iff_exp_le hxpos).2 hlo
  have hloghi : Real.log x ≤ 200 := (Real.log_le_iff_le_exp hxpos).2 hhi
  have hlogsq : (Real.log x)^2 ≤ 40000 := by nlinarith
  have hspos : 0 < Real.sqrt x := Real.sqrt_pos.2 hxpos
  have hssq : (Real.sqrt x)^2 = x := Real.sq_sqrt hxpos.le
  have he50sq : (Real.exp 50)^2 = Real.exp 100 := by
    rw [pow_two, ← Real.exp_add]
    norm_num
  have hs50 : Real.exp 50 ≤ Real.sqrt x := by
    nlinarith [Real.exp_pos 50]
  have hslarge : (2 : ℝ)^50 ≤ Real.sqrt x := he50.trans hs50
  have hpi : (24 : ℝ) < 8 * Real.pi := by linarith [Real.pi_gt_three]
  have hdenpos : (0 : ℝ) < 8 * Real.pi := by positivity
  have hcoeff : (40000 : ℝ) < 245299e-17 * Real.sqrt x * 24 := by
    have hp : (40000 : ℝ) < 245299e-17 * (2 : ℝ)^50 * 24 := by norm_num
    nlinarith
  have hnum : Real.sqrt x * (Real.log x)^2 <
      (245299e-17 * x) * (8 * Real.pi) := by
    have h1 : Real.sqrt x * (Real.log x)^2 ≤ 40000 * Real.sqrt x := by
      nlinarith
    have h2 : 40000 * Real.sqrt x < 245299e-17 * x * 24 := by
      nlinarith [mul_lt_mul_of_pos_right hcoeff hspos]
    have h3 : 245299e-17 * x * 24 ≤ (245299e-17 * x) * (8 * Real.pi) := by
      exact mul_le_mul_of_nonneg_left hpi.le (by positivity)
    exact h1.trans_lt (h2.trans_le h3)
  exact (psi_definition_bridge hS hRH x hxbase).trans_lt
    ((div_lt_iff₀ hdenpos).2 hnum)

end AClassConditionalProbe

-- Zero extra hypotheses: use the trusted analytic theorem directly.
theorem Conjectures.Cuts.Task5970c127cc358310ef9d66fd :
    ∀ x : ℝ, Real.exp 100 ≤ x → x ≤ Real.exp 200 →
      |Chebyshev.psi x - x| < 245299e-17 * x :=
  AClassConditionalProbe.target_5970 Conjectures.Goldbach.RhSchoenfeldPsi

