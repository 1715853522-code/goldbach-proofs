import Statements
import Conjectures.Goldbach.RhSchoenfeldPsi
import Main

theorem Conjectures.Cuts.Taskbb5c020a9ae7315fa15ec1c3 : (∀ (x1 : ℝ), Real.exp (100 : ℝ) ≤ x1 → x1 ≤ Real.exp (2500 : ℝ) → x1 - Chebyshev.psi x1 < 245299e-17 * x1) := by
  intro x1 hlo hhi
  have hRH_hp : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s hs hs1
    have hL := LFunction_ne_zero_of_half_lt_re 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hs1)
    rwa [DirichletCharacter.LFunction_modOne_eq] at hL
  have hx73 : (73.2 : ℝ) ≤ x1 := by
    linarith [Real.add_one_le_exp (100 : ℝ)]
  have hsch := Conjectures.Goldbach.RhSchoenfeldPsi hRH_hp x1 hx73
  have rng : Finset.Ioc 0 ⌊x1⌋₊ = Finset.Icc 1 ⌊x1⌋₊ := by
    ext n
    simp [Nat.succ_le_iff]
  have hpsi : |Chebyshev.psi x1 - x1| ≤ Real.sqrt x1 * (Real.log x1) ^ 2 / (8 * Real.pi) := by
    rw [Chebyshev.psi, rng]
    exact hsch
  have hsub : x1 - Chebyshev.psi x1 ≤ Real.sqrt x1 * (Real.log x1) ^ 2 / (8 * Real.pi) := by
    linarith [(abs_le.mp hpsi).1]
  have hx_pos : 0 < x1 := lt_of_lt_of_le (Real.exp_pos 100) hlo
  have hlog_nonneg : 0 ≤ Real.log x1 := by
    apply Real.log_nonneg
    linarith [Real.add_one_le_exp (100 : ℝ)]
  have hlog_le : Real.log x1 ≤ 2500 := (Real.log_le_iff_le_exp hx_pos).2 hhi
  have hlog_sq : (Real.log x1) ^ 2 ≤ (2500 : ℝ) ^ 2 := by
    nlinarith
  have hexp50_sq : Real.exp 50 * Real.exp 50 = Real.exp 100 := by
    rw [← Real.exp_add]
    norm_num
  have hexp50_le_sqrt : Real.exp 50 ≤ Real.sqrt x1 := by
    have hexp50_nn : 0 ≤ Real.exp 50 := (Real.exp_pos 50).le
    rw [← Real.sqrt_mul_self hexp50_nn]
    exact Real.sqrt_le_sqrt (by linarith [hexp50_sq, hlo])
  have h27_le_exp1 : (2.7 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have hpow27_le_exp50 : (2.7 : ℝ) ^ (50 : ℕ) ≤ Real.exp 50 := by
    have hpow : (2.7 : ℝ) ^ (50 : ℕ) ≤ (Real.exp 1) ^ (50 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) h27_le_exp1 50
    have hexp : (Real.exp 1) ^ (50 : ℕ) = Real.exp 50 := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith
  have hpow27_le_sqrt : (2.7 : ℝ) ^ (50 : ℕ) ≤ Real.sqrt x1 :=
    le_trans hpow27_le_exp50 hexp50_le_sqrt
  have hsqrt_pos : 0 < Real.sqrt x1 := Real.sqrt_pos.mpr hx_pos
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hden_pos : 0 < 8 * Real.pi := by linarith
  have hx_eq_sq : Real.sqrt x1 * Real.sqrt x1 = x1 := Real.mul_self_sqrt hx_pos.le
  have hnum_lt : Real.sqrt x1 * (Real.log x1) ^ 2 < 245299e-17 * x1 * (8 * Real.pi) := by
    have h1 : Real.sqrt x1 * (Real.log x1) ^ 2 ≤ Real.sqrt x1 * (2500 : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hlog_sq hsqrt_pos.le
    have h2 : (2500 : ℝ) ^ 2 < 245299e-17 * (2.7 : ℝ) ^ (50 : ℕ) * (8 * 3) := by
      norm_num
    have h3 : 245299e-17 * (2.7 : ℝ) ^ (50 : ℕ) * (8 * 3) ≤ 245299e-17 * Real.sqrt x1 * (8 * Real.pi) := by
      nlinarith
    have h4 : Real.sqrt x1 * (2500 : ℝ) ^ 2 < Real.sqrt x1 * (245299e-17 * Real.sqrt x1 * (8 * Real.pi)) :=
      mul_lt_mul_of_pos_left (lt_of_lt_of_le h2 h3) hsqrt_pos
    have h5 : Real.sqrt x1 * (245299e-17 * Real.sqrt x1 * (8 * Real.pi)) =
        245299e-17 * x1 * (8 * Real.pi) := by
      calc Real.sqrt x1 * (245299e-17 * Real.sqrt x1 * (8 * Real.pi))
          = 245299e-17 * (Real.sqrt x1 * Real.sqrt x1) * (8 * Real.pi) := by ring
        _ = 245299e-17 * x1 * (8 * Real.pi) := by rw [hx_eq_sq]
    linarith
  have hdiv_lt : Real.sqrt x1 * (Real.log x1) ^ 2 / (8 * Real.pi) < 245299e-17 * x1 :=
    (div_lt_iff₀ hden_pos).2 hnum_lt
  linarith
