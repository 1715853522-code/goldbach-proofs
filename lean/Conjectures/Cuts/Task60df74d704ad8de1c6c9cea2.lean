import Mathlib
import Main
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task5ec7200ff0d3a3308cbcb1f7

namespace AxlerMertensLower

open Real MeasureTheory Filter Topology

noncomputable def M0 : ℝ :=
  Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes),
    (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ))

noncomputable def recipSumFloor (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

noncomputable def E_schoenfeld (t : ℝ) : ℝ :=
  (1 / 10 : ℝ) * Real.sqrt t * (Real.log t) ^ 2

lemma hasDerivAt_schoenfeld_prim {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => -((2 * Real.log u + 6) / Real.sqrt u))
      ((Real.log t + 1) / (t * Real.sqrt t)) t := by
  have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsq_mul : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  have hnum : HasDerivAt (fun u : ℝ => 2 * Real.log u + 6) (2 * t⁻¹) t :=
    ((Real.hasDerivAt_log ht.ne').const_mul 2).add_const 6
  have hden : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t :=
    Real.hasDerivAt_sqrt ht.ne'
  have hdiv := (hnum.div hden hsq_pos.ne').neg
  have hval : -(((2 * t⁻¹) * Real.sqrt t - (2 * Real.log t + 6) * (1 / (2 * Real.sqrt t))) /
        (Real.sqrt t) ^ 2) = (Real.log t + 1) / (t * Real.sqrt t) := by
    have h1 : (2 * t⁻¹) * Real.sqrt t - (2 * Real.log t + 6) * (1 / (2 * Real.sqrt t))
        = -(Real.log t + 1) / Real.sqrt t := by
      field_simp
      nlinarith [hsq_mul]
    rw [h1]
    have hsq2 : (Real.sqrt t) ^ 2 = t := by rw [sq]; exact hsq_mul
    rw [hsq2]
    field_simp
  rw [← hval]
  exact hdiv

theorem abel_integral_schoenfeld_le {x B : ℝ} (hx : 2 ≤ x) (hxB : x ≤ B) :
    ∫ t in x..B, E_schoenfeld t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2) ≤
      (1 / 10 : ℝ) * ((2 * Real.log x + 6) / Real.sqrt x) := by
  have hx_pos : 0 < x := by linarith
  have hB_pos : 0 < B := by linarith
  have hcongr : ∀ t ∈ Set.uIcc x B,
      E_schoenfeld t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2) =
      (1 / 10 : ℝ) * ((Real.log t + 1) / (t * Real.sqrt t)) := by
    intro t ht
    rw [Set.uIcc_of_le hxB] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have hsq_mul : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
    unfold E_schoenfeld
    field_simp [ht_pos.ne', hlog_pos.ne', hsq_pos.ne']
    nlinarith [hsq_mul]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  have hderiv : ∀ t ∈ Set.uIcc x B,
      HasDerivAt (fun u : ℝ => -((2 * Real.log u + 6) / Real.sqrt u))
        ((Real.log t + 1) / (t * Real.sqrt t)) t := by
    intro t ht; rw [Set.uIcc_of_le hxB] at ht
    exact hasDerivAt_schoenfeld_prim (by linarith [ht.1])
  have hint : IntervalIntegrable (fun t : ℝ => (Real.log t + 1) / (t * Real.sqrt t)) volume x B := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hxB]; intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have hden_ne : t * Real.sqrt t ≠ 0 := mul_ne_zero ht_pos.ne' hsq_pos.ne'
    apply ContinuousAt.continuousWithinAt; fun_prop (disch := assumption)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hlogB_nonneg : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  have hB_tail : 0 ≤ (2 * Real.log B + 6) / Real.sqrt B := by positivity
  linarith

lemma tendsto_schoenfeld_boundary_zero :
    Tendsto (fun B : ℝ => E_schoenfeld B / (B * Real.log B)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => u * Real.exp (-u)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hlog : Tendsto (fun B : ℝ => Real.log B / 2) atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by norm_num)
  have hcomp : Tendsto (fun B : ℝ => (1 / 5 : ℝ) * ((Real.log B / 2) * Real.exp (-(Real.log B / 2))))
      atTop (𝓝 0) := by
    simpa using (h1.comp hlog).const_mul (1 / 5 : ℝ)
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with B hB
  have hB_pos : 0 < B := by linarith
  have hlog_pos : 0 < Real.log B := Real.log_pos (by linarith)
  have hsq_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
  have hsq_eq : Real.exp (-(Real.log B / 2)) = (Real.sqrt B)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hB_pos, ← Real.exp_neg]
    congr 1; ring
  have hsq_mul : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB_pos.le
  unfold E_schoenfeld
  rw [hsq_eq]
  field_simp [hB_pos.ne', hlog_pos.ne', hsq_pos.ne']
  nlinarith [hsq_mul]

private theorem theta_eq (t : ℝ) : GoldbachMertensSum.theta t = Chebyshev.theta t := by
  rfl

private theorem forty_le_log {x : ℝ} (hx : 10^19 ≤ x) : 40 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith [show (0 : ℝ) < 10^19 by norm_num])]
  have he : Real.exp 40 = (Real.exp 1)^40 := by rw [← Real.exp_nat_mul]; norm_num
  rw [he]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le
    (show Real.exp 1 ≤ 2.72 by linarith [Real.exp_one_lt_d9]) 40).trans
    ((show (2.72:ℝ)^40 ≤ 10^19 by norm_num).trans hx)

private theorem theta_bound_of_RH
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {t : ℝ} (ht : 10^19 ≤ t) : |Chebyshev.theta t - t| ≤ E_schoenfeld t := by
  have hL := forty_le_log ht
  have ht73 : (73.2 : ℝ) ≤ t := (by norm_num : (73.2 : ℝ) ≤ 10^19).trans ht
  have ht1 : 1 ≤ t := by linarith
  have hψ := Conjectures.Goldbach.RhSchoenfeldPsi hRH t ht73
  change |Chebyshev.psi t - t| ≤ _ at hψ
  have hdiff := Chebyshev.psi_sub_theta_le ht1
  have hπ : 1/(8*Real.pi) ≤ (1/24 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
  have hL₀ : 0 ≤ Real.log t := by linarith
  have hs := Real.sqrt_nonneg t
  have hlog_sq : 2 * Real.log t ≤ (1/20 : ℝ) * (Real.log t)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hL) hL₀]
  have he : Real.sqrt t * Real.log t ^ 2 / (8*Real.pi) =
      (1/(8*Real.pi))*(Real.sqrt t*Real.log t^2) := by ring
  rw [he] at hψ
  have hmain := mul_le_mul_of_nonneg_right hπ (mul_nonneg hs (sq_nonneg (Real.log t)))
  have hprime := mul_le_mul_of_nonneg_right hlog_sq hs
  unfold E_schoenfeld
  have h := abs_le.mp hψ
  exact abs_le.mpr ⟨by nlinarith only [h.1, hmain, hprime, hdiff, mul_nonneg hs (sq_nonneg (Real.log t))],
    by nlinarith only [h.2, hmain, Chebyshev.theta_le_psi t, mul_nonneg hs (sq_nonneg (Real.log t))]⟩

private theorem error_budget {x : ℝ} (hx : 10^19 ≤ x) :
    (1/10 : ℝ) * ((3*Real.log x+6)/Real.sqrt x) ≤
      1/(20*Real.log x^3) + 3/(16*Real.log x^4) := by
  let L := Real.log x
  have hL : 40 ≤ L := forty_le_log hx
  have hL₀ : 0 < L := by linarith
  have hx₀ : 0 < x := by linarith [show (0 : ℝ) < 10^19 by norm_num]
  have hs := Real.sqrt_pos.mpr hx₀
  have hroot : Real.sqrt x = Real.exp (L/2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx₀]
    congr 1
    dsimp [L]
    ring
  have ht := Real.pow_div_factorial_le_exp (L/2) (by positivity) 16
  have hpow : (40:ℝ)^12 ≤ L^12 := pow_le_pow_left₀ (by norm_num) hL 12
  have hn : (8:ℝ) * (2^16 * (Nat.factorial 16 : ℝ)) ≤ L^12 :=
    (by norm_num [Nat.factorial] : (8:ℝ)*(2^16*(Nat.factorial 16 : ℝ)) ≤ 40^12).trans hpow
  have hmul := mul_le_mul_of_nonneg_right hn (show 0 ≤ L^4 by positivity)
  have hkey : 8*L^4 ≤ Real.sqrt x := by
    rw [hroot]
    apply le_trans _ ht
    apply (le_div_iff₀ (by norm_num [Nat.factorial])).mpr
    have he : (L/2)^16 = L^12*L^4/2^16 := by ring
    rw [he, le_div_iff₀ (by norm_num : (0:ℝ) < 2^16)]
    convert hmul using 1; ring
  change (1/10 : ℝ) * ((3*L+6)/Real.sqrt x) ≤ 1/(20*L^3) + 3/(16*L^4)
  calc
    _ = ((3*L+6)/10)/Real.sqrt x := by ring
    _ ≤ ((2/5 : ℝ)*L)/Real.sqrt x := div_le_div_of_nonneg_right (by linarith) hs.le
    _ ≤ 1/(20*L^3) := by
      apply (div_le_div_iff₀ hs (by positivity)).mpr
      nlinarith only [hkey]
    _ ≤ _ := le_add_of_nonneg_right (by positivity)

private theorem lower_of_RH
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {x : ℝ} (hx : 10^19 ≤ x) :
    Real.log (Real.log x) + M0 - 1/(20*Real.log x^3) - 3/(16*Real.log x^4) ≤ recipSumFloor x := by
  have hx_pos : 0 < x := by linarith [show (0 : ℝ) < 10^19 by norm_num]
  have hx2 : (2 : ℝ) ≤ x := (by norm_num : (2 : ℝ) ≤ 10^19).trans hx
  have hB_bound : ∀ᶠ B : ℝ in atTop,
      (recipSumFloor B - Real.log (Real.log B)) - (recipSumFloor x - Real.log (Real.log x))
        ≤ E_schoenfeld B / (B * Real.log B) + (1 / 10 : ℝ) * ((3 * Real.log x + 6) / Real.sqrt x) := by
    filter_upwards [eventually_ge_atTop x] with B hxB
    have hcontE : ContinuousOn E_schoenfeld (Set.Icc x B) := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      unfold E_schoenfeld
      apply ContinuousAt.continuousWithinAt; fun_prop (disch := assumption)
    have htheta_on : ∀ t ∈ Set.Icc x B, |GoldbachMertensSum.theta t - t| ≤ E_schoenfeld t := by
      intro t ht
      have hEq : GoldbachMertensSum.theta t = Chebyshev.theta t := theta_eq t
      rw [hEq]
      exact theta_bound_of_RH hRH (le_trans hx ht.1)
    have hbridge := Conjectures.Goldbach.MertensAbelBridge x B E_schoenfeld hx2 hxB hcontE htheta_on
    have hint := abel_integral_schoenfeld_le hx2 hxB

    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hsqx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hsqx_mul : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
    have hEx : E_schoenfeld x / (x * Real.log x) = (1 / 10 : ℝ) * (Real.log x / Real.sqrt x) := by
      unfold E_schoenfeld
      field_simp [hx_pos.ne', hlogx_pos.ne', hsqx_pos.ne']
      nlinarith [hsqx_mul]

    have hsum_diff :
        (∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊B⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
        recipSumFloor B - recipSumFloor x := by
      unfold recipSumFloor
      have hmono : ⌊x⌋₊ ≤ ⌊B⌋₊ := Nat.floor_mono hxB
      have hdisj : Disjoint ((Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime)
          ((Finset.Ioc ⌊x⌋₊ ⌊B⌋₊).filter Nat.Prime) := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hp1 hp2
        omega
      have hunion : ((Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime) ∪
          ((Finset.Ioc ⌊x⌋₊ ⌊B⌋₊).filter Nat.Prime) =
          (Finset.range (⌊B⌋₊ + 1)).filter Nat.Prime := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
        constructor
        · rintro (⟨h1, hp⟩ | ⟨⟨_, h2⟩, hp⟩) <;> exact ⟨by omega, hp⟩
        · rintro ⟨hB, hp⟩
          by_cases hx_le : p ≤ ⌊x⌋₊
          · exact Or.inl ⟨by omega, hp⟩
          · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
      have hadd := Finset.sum_union hdisj (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
      rw [hunion] at hadd
      linarith
    rw [hsum_diff, hEx] at hbridge
    have hupper := (abs_le.mp hbridge).2
    have hcomb : (1 / 10 : ℝ) * (Real.log x / Real.sqrt x) +
        (1 / 10 : ℝ) * ((2 * Real.log x + 6) / Real.sqrt x)
        = (1 / 10 : ℝ) * ((3 * Real.log x + 6) / Real.sqrt x) := by
      have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
      field_simp
      ring
    linarith [hupper, hint, hcomb]

  have hlim_lhs : Tendsto
      (fun B : ℝ => (recipSumFloor B - Real.log (Real.log B)) - (recipSumFloor x - Real.log (Real.log x)))
      atTop (𝓝 (M0 - (recipSumFloor x - Real.log (Real.log x)))) := by
    have hmert : Tendsto (fun B : ℝ => recipSumFloor B - Real.log (Real.log B)) atTop (𝓝 M0) :=
      Conjectures.Cuts.Task5ec7200ff0d3a3308cbcb1f7
    exact hmert.sub_const _
  have hlim_rhs : Tendsto
      (fun B : ℝ => E_schoenfeld B / (B * Real.log B) + (1 / 10 : ℝ) * ((3 * Real.log x + 6) / Real.sqrt x))
      atTop (𝓝 ((1 / 10 : ℝ) * ((3 * Real.log x + 6) / Real.sqrt x))) := by
    simpa using tendsto_schoenfeld_boundary_zero.add_const _
  have hfloor_gap : M0 - (recipSumFloor x - Real.log (Real.log x)) ≤
      (1 / 10 : ℝ) * ((3 * Real.log x + 6) / Real.sqrt x) :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hB_bound

  linarith [error_budget hx]

private theorem halfPlane_of_RH (h : RiemannHypothesis) :
    ∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs h₁ hz
  have hn : ¬ ∃ n : ℕ, s = -2*(n+1) := by
    rintro ⟨n, he⟩
    have hreal := congrArg Complex.re he
    simp at hreal
    linarith [Nat.cast_nonneg (α := ℝ) n]
  linarith [h s hz hn h₁]

end AxlerMertensLower

theorem Conjectures.Cuts.Task60df74d704ad8de1c6c9cea2 : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℕ), (10 : ℕ) ^ (19 : ℕ) ≤ x2 → Real.log (Real.log ↑x2) + x1 - (1 : ℝ) / ((20 : ℝ) * Real.log ↑x2 ^ (3 : ℕ)) - (3 : ℝ) / ((16 : ℝ) * Real.log ↑x2 ^ (4 : ℕ)) ≤ ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)) with Nat.Prime x4, (1 : ℝ) / ↑x4) := by
  dsimp only
  intro n hn
  have h : (10:ℝ)^19 ≤ (n:ℝ) := by exact_mod_cast hn
  simpa only [AxlerMertensLower.M0, AxlerMertensLower.recipSumFloor, Nat.floor_natCast] using
    AxlerMertensLower.lower_of_RH (AxlerMertensLower.halfPlane_of_RH riemannHypothesis) h
