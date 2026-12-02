import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta

/-!
# Erdős Problem 462

Under the Riemann hypothesis (`riemannHypothesis` from `Main`), Schoenfeld's bound
`Conjectures.Goldbach.RhSchoenfeldPsi` together with the explicit comparison of `ψ` and `θ`
in `Conjectures.Goldbach.ExplicitPsiSubTheta` puts a prime in `(x, x + √x (log x)²]` for all
`x ≥ e²⁰`. A prime `p` contributes `p.minFac / p = 1` to the sum, so `C = c = 1` works.
-/

namespace Erdos462Aux

open Real

noncomputable def psiI (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n

noncomputable def thetaI (x : ℝ) : ℝ := ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ)

theorem zeta_ne_zero : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hhalf hne hz
  have hnontrivial : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    norm_num [Complex.mul_re, Complex.add_re] at hhalf
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ne_of_gt hhalf (riemannHypothesis s hz hnontrivial hne)

theorem psi_abs (x : ℝ) (hx : (73.2 : ℝ) ≤ x) :
    |psiI x - x| ≤ √x * (log x) ^ 2 / (8 * π) :=
  Conjectures.Goldbach.RhSchoenfeldPsi zeta_ne_zero x hx

theorem psi_sub_theta (x : ℝ) (hx : 2 ≤ x) :
    0 ≤ psiI x - thetaI x ∧ psiI x - thetaI x ≤ log 4 * √x + 2 * x ^ (1 / 3 : ℝ) * log x :=
  Conjectures.Goldbach.ExplicitPsiSubTheta x hx

theorem log_four_le : log 4 ≤ 7 / 5 := by
  have h2 : log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [h4]
  linarith

/-- Under the Riemann hypothesis there is a prime in `(x, x + √x (log x)²]` once `x ≥ e²⁰`. -/
theorem exists_prime (x : ℕ) (hx : Real.exp 20 ≤ (x : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ (x : ℝ) + 1 * √(x : ℝ) * (log (x : ℝ)) ^ 2 := by
  set X : ℝ := (x : ℝ) with hXdef
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hx
  set L : ℝ := log X with hLdef
  have hL20 : 20 ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at this
  set s : ℝ := √X with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.mpr hX0
  have hss : s * s = X := Real.mul_self_sqrt hX0.le
  -- s = exp (L / 2)
  have hsexp : s = Real.exp (L / 2) := by
    rw [Real.exp_half, hLdef, Real.exp_log hX0]
  -- L ^ 2 ≤ s, via exp t ≥ t ^ 4 / 24 with t = L / 2 ≥ 10
  have ht10 : (10 : ℝ) ≤ L / 2 := by linarith
  have hexp4 : (L / 2) ^ 4 / 24 ≤ s := by
    have := Real.pow_div_factorial_le_exp (L / 2) (show (0 : ℝ) ≤ L / 2 by linarith) 4
    rw [hsexp]
    simpa [Nat.factorial] using this
  have hLs : L ^ 2 ≤ s := by
    have hsq : (100 : ℝ) ≤ (L / 2) ^ 2 := by nlinarith
    have : L ^ 2 ≤ (L / 2) ^ 4 / 24 := by nlinarith
    linarith
  set h : ℝ := s * L ^ 2 with hhdef
  have hh0 : 0 < h := by positivity
  have hhX : h ≤ X := by
    rw [← hss]
    exact mul_le_mul_of_nonneg_left hLs hs0.le
  set Y : ℝ := X + h with hYdef
  have hXY : X ≤ Y := by linarith
  have hY2X : Y ≤ 2 * X := by linarith
  have hY0 : 0 < Y := by linarith
  have hX73 : (73.2 : ℝ) ≤ X := by
    have : (73.2 : ℝ) ≤ Real.exp 20 := by
      have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 20 by norm_num)
      norm_num at this
      linarith
    linarith
  have hY73 : (73.2 : ℝ) ≤ Y := le_trans hX73 hXY
  -- logarithm of Y
  have hlogY : log Y ≤ L + 1 := by
    have h1 : log Y ≤ log (2 * X) := Real.log_le_log hY0 hY2X
    have h2 : log (2 * X) = log 2 + L := by
      rw [Real.log_mul (by norm_num) hX0.ne']
    have h3 : log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    linarith
  have hlogY0 : 0 ≤ log Y := Real.log_nonneg (by linarith)
  -- square root of Y
  have hsqY : √Y ≤ (3 / 2) * s := by
    have h1 : √Y ≤ √(2 * X) := Real.sqrt_le_sqrt hY2X
    have h2 : √(2 * X) = √2 * s := by
      rw [Real.sqrt_mul (by norm_num)]
    have h3 : √2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    calc √Y ≤ √2 * s := h1.trans h2.le
      _ ≤ (3 / 2) * s := mul_le_mul_of_nonneg_right h3 hs0.le
  have hsqY0 : 0 ≤ √Y := Real.sqrt_nonneg _
  -- cube root of Y is at most its square root
  have hcube : Y ^ (1 / 3 : ℝ) ≤ √Y := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  -- the four error terms
  have hpi : (3 : ℝ) ≤ π := le_of_lt Real.pi_gt_three
  have hψY := (abs_le.mp (psi_abs Y hY73)).1
  have hψX := (abs_le.mp (psi_abs X hX73)).2
  have hθY := (psi_sub_theta Y (by linarith)).2
  have hθX := (psi_sub_theta X (by linarith)).1
  have hlog4 := log_four_le
  -- bound each error term by a multiple of s * L ^ 2
  have e1 : √Y * (log Y) ^ 2 / (8 * π) ≤ (3 / 2) * s * (L + 1) ^ 2 / 24 := by
    have hnum : √Y * (log Y) ^ 2 ≤ (3 / 2) * s * (L + 1) ^ 2 := by
      have hsq : (log Y) ^ 2 ≤ (L + 1) ^ 2 := pow_le_pow_left₀ hlogY0 hlogY 2
      calc √Y * (log Y) ^ 2 ≤ (3 / 2) * s * (log Y) ^ 2 :=
            mul_le_mul_of_nonneg_right hsqY (sq_nonneg _)
        _ ≤ (3 / 2) * s * (L + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
    calc √Y * (log Y) ^ 2 / (8 * π) ≤ √Y * (log Y) ^ 2 / 24 := by
          apply div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _ ≤ (3 / 2) * s * (L + 1) ^ 2 / 24 := by
          apply div_le_div_of_nonneg_right hnum (by norm_num)
  have e2 : √X * (log X) ^ 2 / (8 * π) ≤ s * L ^ 2 / 24 := by
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have e3 : log 4 * √Y ≤ (7 / 5) * ((3 / 2) * s) := by
    apply mul_le_mul hlog4 hsqY hsqY0 (by norm_num)
  have e4 : 2 * Y ^ (1 / 3 : ℝ) * log Y ≤ 2 * ((3 / 2) * s) * (L + 1) := by
    have hc0 : 0 ≤ Y ^ (1 / 3 : ℝ) := Real.rpow_nonneg hY0.le _
    have h1 : Y ^ (1 / 3 : ℝ) ≤ (3 / 2) * s := hcube.trans hsqY
    have h2 : Y ^ (1 / 3 : ℝ) * log Y ≤ ((3 / 2) * s) * (L + 1) :=
      mul_le_mul h1 hlogY hlogY0 (by positivity)
    linarith
  -- the gap in theta is positive
  have hgap : thetaI X < thetaI Y := by
    have hsum : (3 / 2) * s * (L + 1) ^ 2 / 24 + s * L ^ 2 / 24 + (7 / 5) * ((3 / 2) * s)
        + 2 * ((3 / 2) * s) * (L + 1) < s * L ^ 2 := by
      have hpoly : (3 / 2) * (L + 1) ^ 2 / 24 + L ^ 2 / 24 + (7 / 5) * (3 / 2)
          + 2 * (3 / 2) * (L + 1) < L ^ 2 := by nlinarith
      have := mul_lt_mul_of_pos_left hpoly hs0
      nlinarith
    have hYX : Y - X = h := by rw [hYdef]; ring
    have : thetaI Y - thetaI X ≥ h - ((3 / 2) * s * (L + 1) ^ 2 / 24 + s * L ^ 2 / 24
        + (7 / 5) * ((3 / 2) * s) + 2 * ((3 / 2) * s) * (L + 1)) := by
      have hsx : √X = s := rfl
      have hlx : log X = L := rfl
      rw [hsx, hlx] at e2
      linarith
    linarith
  -- extract a prime from the theta gap
  have hfloorX : ⌊X⌋₊ = x := by rw [hXdef]; exact Nat.floor_natCast x
  by_contra hno
  push Not at hno
  have hsub : (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime ⊆ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpI, hpp⟩
    rcases Finset.mem_Icc.mp hpI with ⟨hp1, hpY⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1, ?_⟩, hpp⟩
    rw [hfloorX]
    by_contra hpx
    push Not at hpx
    have hle : (p : ℝ) ≤ Y := by
      have : (p : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by exact_mod_cast hpY
      exact this.trans (Nat.floor_le hY0.le)
    have := hno p hpp hpx
    have hYeq : Y = (x : ℝ) + 1 * √(x : ℝ) * (log (x : ℝ)) ^ 2 := by
      rw [hYdef, hhdef, one_mul]
    linarith
  have hle : thetaI Y ≤ thetaI X := by
    unfold thetaI
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p hp _
    exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)
  linarith

theorem main : (letI := Classical.propDecidable;
    open Filter in
    open scoped BigOperators in
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ x : ℕ in atTop,
      c ≤ ∑ n ∈ Finset.Icc x
        ⌊(x : ℝ) + C * Real.sqrt x * (Real.log x) ^ 2⌋₊, (n.minFac : ℝ) / n) := by
  refine ⟨1, 1, one_pos, one_pos, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨⌈Real.exp 20⌉₊, fun x hx => ?_⟩
  have hxe : Real.exp 20 ≤ (x : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hx)
  obtain ⟨p, hp, hxp, hpY⟩ := exists_prime x hxe
  have hmem : p ∈ Finset.Icc x ⌊(x : ℝ) + 1 * Real.sqrt x * (Real.log x) ^ 2⌋₊ := by
    refine Finset.mem_Icc.mpr ⟨hxp.le, ?_⟩
    exact Nat.le_floor hpY
  have hterm : ((p.minFac : ℝ) / p) = 1 := by
    rw [hp.minFac_eq]
    have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp
  calc (1 : ℝ) = (p.minFac : ℝ) / p := hterm.symm
    _ ≤ ∑ n ∈ Finset.Icc x ⌊(x : ℝ) + 1 * Real.sqrt x * (Real.log x) ^ 2⌋₊,
          (n.minFac : ℝ) / n := by
        apply Finset.single_le_sum (f := fun n : ℕ => (n.minFac : ℝ) / n) _ hmem
        intro n _
        positivity

end Erdos462Aux

theorem Conjectures.Erdos.P462 : (letI := Classical.propDecidable;
open Filter in
open scoped BigOperators in
∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ x : ℕ in atTop,
      c ≤ ∑ n ∈ Finset.Icc x
        ⌊(x : ℝ) + C * Real.sqrt x * (Real.log x) ^ 2⌋₊, (n.minFac : ℝ) / n) :=
  Erdos462Aux.main
