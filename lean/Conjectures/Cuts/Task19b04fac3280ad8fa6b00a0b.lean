import Main
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184

/- Copyright (c) xzx34 and the Goldbach project contributors. Apache-2.0.
   The finite Abel bridge and explicit Schoenfeld formula come from the Goldbach
   source modules MertensAbelBridge and RhSchoenfeldPsi. The strict-endpoint
   and constant-identification lemmas are from lunachensun's Taskc98e29c7c40440bfed306184. -/
namespace MertensTail19b0Lower

section

/- The Cesàro specialization uses SchoenfeldRH.Explicit.explicit_formula_mu and the
   public Hadamard sum from Task RhSchoenfeldPsi (Apache-2.0). -/
open Complex ArithmeticFunction MeasureTheory Finset Real
open scoped Interval ArithmeticFunction.vonMangoldt

namespace MertensCesaro
open SchoenfeldRH SchoenfeldRH.Explicit

private theorem zero_norm {x : ℝ} (hx : 1 ≤ x) (rh : RiemannHypothesis) :
    ‖∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x 1 ρ‖ ≤
      (Real.sqrt x + 1) / 20 := by
  let z (ρ : {ρ : ℂ // riemannXi ρ = 0}) := (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x 1 ρ
  let w (ρ : {ρ : ℂ // riemannXi ρ = 0}) := (analyticOrderNatAt riemannXi ρ : ℝ) / ‖(ρ : ℂ)‖^2
  have hw := (summable_zero_inv_norm_sq rh).mul_left (Real.sqrt x + 1)
  have hz (ρ) : ‖z ρ‖ ≤ (Real.sqrt x + 1) * w ρ := by
    have hr := riemannXi_zero_re_of_RH rh ρ.2
    have hn : ‖(ρ : ℂ)‖ ≤ ‖(ρ : ℂ) + 1‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
      simp [Complex.normSq_apply, hr]
      ring_nf
      linarith
    have hden := norm_pos_iff.mpr (riemannXi_zero_ne_zero ρ.2)
    have hnum : ‖(x : ℂ) ^ (ρ : ℂ) - (x : ℂ) ^ (-(1 : ℂ))‖ ≤ Real.sqrt x + 1 := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_cpow_eq_rpow_re_of_pos (by linarith), hr, Real.sqrt_eq_rpow]
      · rw [norm_cpow_eq_rpow_re_of_pos (by linarith)]
        exact Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
    change ‖(analyticOrderNatAt riemannXi ρ : ℂ) * pairE x 1 ρ‖ ≤ _
    simp only [pairE, Complex.ofReal_one, one_mul, norm_mul, Complex.norm_natCast, norm_div]
    calc _ ≤ (analyticOrderNatAt riemannXi ρ : ℝ) * ((Real.sqrt x + 1) / (‖(ρ : ℂ)‖ * ‖(ρ : ℂ)‖)) := by gcongr
      _ = _ := by dsimp [w]; ring
  have hs := Summable.of_nonneg_of_le (fun i => norm_nonneg (z i)) hz hw
  calc _ ≤ ∑' ρ, ‖z ρ‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' ρ, (Real.sqrt x + 1) * w ρ := hs.tsum_le_tsum hz hw
    _ ≤ _ := by
      rw [tsum_mul_left, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (tsum_zero_inv_norm_sq_le rh) (by positivity)

private theorem trivial_norm {x : ℝ} (hx : 1 ≤ x) :
    ‖∑' k : ℕ, pairE x 1 (trivZero k)‖ ≤ 4 := by
  let v (k : ℕ) := (1 : ℝ) / ((k : ℝ) + 1)^2
  have hsum : HasSum v (Real.pi^2/6) := by
    have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simpa [v] using h
  have hpoint (k : ℕ) : ‖pairE x 1 (trivZero k)‖ ≤ v k := by
    rw [trivZero_eq_ofReal, pairE_ofReal (by linarith)]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div]
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have hd : 0 < -(2*((k:ℝ)+1)) * (-(2*((k:ℝ)+1))+1) := by nlinarith [sq_nonneg (k:ℝ)]
    rw [abs_of_pos hd]
    apply (div_le_div_iff₀ hd (by positivity : 0 < ((k:ℝ)+1)^2)).mpr
    have p := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith : -(2*((k:ℝ)+1)) ≤ 0)
    have q := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num : -(1:ℝ) ≤ 0)
    have u := Real.rpow_nonneg (by linarith : 0 ≤ x) (-(2*((k:ℝ)+1)))
    have u' := Real.rpow_nonneg (by linarith : 0 ≤ x) (-(1:ℝ))
    have ha : |1 * (x ^ (-(2*((k:ℝ)+1))) - x^(-(1:ℝ)))| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc _ ≤ 1 * ((k:ℝ)+1)^2 := mul_le_mul_of_nonneg_right ha (sq_nonneg _)
      _ ≤ _ := by nlinarith
  have hs := Summable.of_nonneg_of_le (fun k => norm_nonneg _) hpoint hsum.summable
  calc _ ≤ ∑' k, ‖pairE x 1 (trivZero k)‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' k, v k := hs.tsum_le_tsum hpoint hsum.summable
    _ ≤ _ := by rw [hsum.tsum_eq]; nlinarith [Real.pi_lt_four, Real.pi_pos, mul_self_le_mul_self Real.pi_pos.le Real.pi_lt_four.le]



private theorem smooth_nat (rh : RiemannHypothesis) (n : ℕ) (hn : 1 ≤ n) :
    |(∑ k ∈ Ioc 0 n, (ArithmeticFunction.vonMangoldt k : ℝ) * (1 - ((k : ℝ) / n))) - n/2| ≤ (Real.sqrt n + 1)/20 + 7 := by
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : (0 : ℝ) < n := by linarith
  have hne (k : ℕ) : trivZero k + ((1 : ℝ) : ℂ) ≠ 0 := by
    intro h
    have e := congrArg Complex.re h
    rw [add_re, trivZero_re, ofReal_re, zero_re] at e
    have := k.cast_nonneg (α := ℝ)
    linarith
  obtain ⟨_, _, he⟩ := explicit_formula_mu n hn 1 (Or.inl (by norm_num)) hne
  set Z := ∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * pairE n 1 ρ
  set T := ∑' k : ℕ, pairE n 1 (trivZero k)
  have hm : pairE n 1 1 = ((((n:ℝ) - (n:ℝ)^(-(1:ℝ))) / 2 : ℝ) : ℂ) := by
    convert pairE_ofReal hx0 1 1 using 1
    norm_num
  rw [hm, ← ofReal_mul, ← ofReal_sub] at he
  have hre := congrArg Complex.re he
  rw [sum_Ioo_eq_sum_Ioc n hn 1] at hre
  simp only [Real.rpow_one, ofReal_re, sub_re] at hre
  change _ = _ - _ - Z.re - T.re at hre
  have hZ := abs_le.mp ((Complex.abs_re_le_norm Z).trans (zero_norm hx rh))
  have hT := abs_le.mp ((Complex.abs_re_le_norm T).trans (trivial_norm hx))
  have hp := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num : -(1:ℝ) ≤ 0)
  have hq := Real.rpow_nonneg hx0.le (-(1:ℝ))
  have hh : 0 ≤ Real.log (2 * π) * (1 - (n:ℝ)^(-(1:ℝ))) := mul_nonneg log_two_pi_nonneg (by linarith)
  have hh' : Real.log (2 * π) * (1 - (n:ℝ)^(-(1:ℝ))) ≤ 2 :=
    (mul_le_mul_of_nonneg_left (by linarith : 1 - (n:ℝ)^(-(1:ℝ)) ≤ 1) log_two_pi_nonneg).trans (by simpa using log_two_pi_le_two)
  apply abs_le.mpr
  constructor <;> linarith [hZ.1, hZ.2, hT.1, hT.2]

private lemma psi_prefix (x : ℝ) :
    ∑ k ∈ Icc 0 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt k : ℝ) = Chebyshev.psi x := by
  rw [Icc_eq_cons_Ioc (Nat.zero_le _), sum_cons, Chebyshev.psi]
  simp

private theorem primitive {t : ℝ} (ht : 1 ≤ t) :
    (∫ u in (1:ℝ)..t, Chebyshev.psi u) =
      t * Chebyshev.psi t - ∑ k ∈ Ioc 0 ⌊t⌋₊, (k : ℝ) * (ArithmeticFunction.vonMangoldt k : ℝ) := by
  have h := sum_mul_eq_sub_integral_mul₀ (fun k => (ArithmeticFunction.vonMangoldt k : ℝ)) (f := fun u : ℝ => u)
    (by simp) t (fun _ _ => differentiableAt_id) (by simp)
  simp only [deriv_id'', one_mul, psi_prefix] at h
  rw [Icc_eq_cons_Ioc (Nat.zero_le _), sum_cons] at h
  simp only [Nat.cast_zero, zero_mul, zero_add] at h
  rw [intervalIntegral.integral_of_le ht]
  linarith

theorem psi_integral_bound (rh : RiemannHypothesis) {t : ℝ} (ht : (10 : ℝ)^15 ≤ t) :
    |∫ u in (1 : ℝ)..t, (Chebyshev.psi u - u)| ≤ t * Real.sqrt t := by
  let n := ⌊t⌋₊
  have ht1 : 1 ≤ t := by linarith
  have hn : 1 ≤ n := (Nat.one_le_floor_iff t).mpr ht1
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnt : (n:ℝ) ≤ t := Nat.floor_le (by linarith)
  have htn : t < (n:ℝ) + 1 := Nat.lt_floor_add_one t
  have hs := smooth_nat rh n hn
  have he : (n:ℝ)*((∑ k ∈ Ioc 0 n, (ArithmeticFunction.vonMangoldt k : ℝ)*(1-(k:ℝ)/n)) - (n:ℝ)/2) =
      (n:ℝ)*Chebyshev.psi t - (∑ k ∈ Ioc 0 n, (k:ℝ)*(ArithmeticFunction.vonMangoldt k:ℝ)) - (n:ℝ)^2/2 := by
    rw [Chebyshev.psi, mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro k _
      field_simp [show (n:ℝ) ≠ 0 by linarith]
    · ring
  have herr : |(n:ℝ)*Chebyshev.psi t - (∑ k ∈ Ioc 0 n, (k:ℝ)*(ArithmeticFunction.vonMangoldt k:ℝ)) - (n:ℝ)^2/2| ≤
      (n:ℝ)*((Real.sqrt n + 1)/20 + 7) := by
    rw [← he, abs_mul, abs_of_nonneg (by linarith : 0 ≤ (n:ℝ))]
    exact mul_le_mul_of_nonneg_left hs (by linarith)
  have hpsi := Chebyshev.psi_le_const_mul_self (by linarith : 0 ≤ t)
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : 0 < (4:ℝ))
  have hp : Chebyshev.psi t ≤ 7 * t := hpsi.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hgap : 0 ≤ (t-n)*Chebyshev.psi t := mul_nonneg (by linarith) (Chebyshev.psi_nonneg t)
  have hgap' : (t-n)*Chebyshev.psi t ≤ 7*t := (mul_le_mul_of_nonneg_right (by linarith : t-(n:ℝ) ≤ 1) (Chebyshev.psi_nonneg t)).trans (by simpa using hp)
  have hd : 0 ≤ (t-(n:ℝ))*(t+n) := mul_nonneg (by linarith) (by linarith)
  have hd' : (t-(n:ℝ))*(t+n) ≤ 2*t := (mul_le_mul_of_nonneg_right (by linarith : t-(n:ℝ) ≤ 1) (by linarith : 0 ≤ t+n)).trans (by linarith)
  have hsq : 100 ≤ Real.sqrt t := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have ha : (n:ℝ) * ((Real.sqrt n + 1)/20 + 7) ≤ t * ((Real.sqrt t + 1)/20 + 7) := by
    gcongr
  have hb : t * ((Real.sqrt t + 1)/20 + 7) + 8*t ≤ t * Real.sqrt t := by
    rw [← mul_comm t 8, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rw [intervalIntegral.integral_sub (μ := volume) (f := Chebyshev.psi) (g := fun x : ℝ => x)
    Chebyshev.psi_mono.intervalIntegrable (continuous_id.intervalIntegrable 1 t),
    primitive ht1, integral_id]
  change |t * Chebyshev.psi t - (∑ k ∈ Ioc 0 n, (k:ℝ)*(ArithmeticFunction.vonMangoldt k:ℝ)) - (t^2-1^2)/2| ≤ _
  obtain ⟨hl, hu⟩ := abs_le.mp herr
  apply abs_le.mpr
  constructor <;> nlinarith only [hl, hu, ha, hb, hgap, hgap', hd, hd', ht1]

end MertensCesaro

end

section

open Real Filter Topology MeasureTheory Set
open scoped Interval

namespace MertensCesaro

private noncomputable def J (t : ℝ) := ∫ u in (1 : ℝ)..t, Chebyshev.psi u - u
private noncomputable def D (t : ℝ) :=
  (2 + 3 / log t + 2 / (log t)^2) / (t^3 * log t)

private theorem psiErrorInt (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => Chebyshev.psi t - t) volume a b :=
  (Chebyshev.psi_mono.intervalIntegrable (μ := volume)).sub (continuous_id.intervalIntegrable a b)

private theorem psi_right {x : ℝ} (hx : 0 ≤ x) : ContinuousWithinAt Chebyshev.psi (Ioi x) x := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (Nat.lt_floor_add_one x))] with y hy hy'
  rw [Chebyshev.psi_eq_psi_coe_floor x, Chebyshev.psi_eq_psi_coe_floor y]
  have hxy : x < y := hy
  rw [(Nat.floor_eq_iff (hx.trans hxy.le)).2 ⟨(Nat.floor_le hx).trans hxy.le, hy'⟩]

private theorem J_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt J (Chebyshev.psi x - x) (Ioi x) x := by
  have h := intervalIntegral.integral_hasDerivWithinAt_right (s := Ici x) (t := Ioi x)
    (psiErrorInt 1 x) ((Chebyshev.psi_mono.measurable.sub measurable_id).stronglyMeasurable.stronglyMeasurableAtFilter)
    ((psi_right hx).sub continuousWithinAt_id)
  exact h.mono Ioi_subset_Ici_self

private theorem g_deriv {t : ℝ} (ht : 0 < t) (hl : 0 < log t) :
    HasDerivAt GoldbachMertensSum.g (-D t) t := by
  have hd := ((Real.hasDerivAt_log ht.ne').add_const 1).fun_div
    (((hasDerivAt_id t).pow 2).fun_mul ((Real.hasDerivAt_log ht.ne').pow 2))
      (mul_ne_zero (pow_ne_zero _ ht.ne') (pow_ne_zero _ hl.ne'))
  convert hd using 1
  · rfl
  unfold D
  simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat]
  field_simp [ht.ne', hl.ne']
  ring

private theorem D_cont {t : ℝ} (ht : 0 < t) (hl : 0 < log t) : ContinuousAt D t := by
  unfold D
  have ht' := ht.ne'
  have hl' := hl.ne'
  fun_prop (disch := positivity)

private theorem g_nonneg {t : ℝ} (hl : 0 < log t) : 0 ≤ GoldbachMertensSum.g t := by
  unfold GoldbachMertensSum.g
  positivity

private theorem D_nonneg {t : ℝ} (ht : 0 < t) (hl : 0 < log t) : 0 ≤ D t := by
  unfold D
  positivity

private theorem endpoint_budget {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) (hl : 2 ≤ log a) :
    t * sqrt t * GoldbachMertensSum.g t ≤ 2 / (sqrt a * log a) := by
  have ht := ha.trans_le hat
  have hL := Real.log_le_log ha hat
  have hlt : 0 < log t := by linarith
  have hla : 0 < log a := by linarith
  have hs := Real.sqrt_pos.mpr ht
  have hsa := Real.sqrt_pos.mpr ha
  calc
    _ = (1 + 1/log t) / (sqrt t * log t) := by
      unfold GoldbachMertensSum.g
      field_simp [ht.ne', hs.ne', hlt.ne']
      nlinarith only [Real.sq_sqrt ht.le, congrArg (fun z : ℝ => z * log t) (Real.sq_sqrt ht.le)]
    _ ≤ 2 / (sqrt t * log t) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have := (div_le_one hlt).2 (show (1:ℝ) ≤ log t by linarith)
      linarith
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul (Real.sqrt_le_sqrt hat) hL hla.le hs.le)

private theorem density_budget {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) (hl : 2 ≤ log a) :
    D t * (t * sqrt t) ≤ 4 / (log a * t * sqrt t) := by
  have ht := ha.trans_le hat
  have hL := Real.log_le_log ha hat
  have hlt : 0 < log t := by linarith
  have hla : 0 < log a := by linarith
  have hs := Real.sqrt_pos.mpr ht
  have hs2 := Real.sq_sqrt ht.le
  have hnum : 2 + 3/log t + 2/(log t)^2 ≤ 4 := by
    have h1 : 3/log t ≤ 3/2 := (div_le_div_iff₀ hlt (by norm_num)).2 (by linarith)
    have h2 : 2/(log t)^2 ≤ 1/2 := (div_le_div_iff₀ (by positivity) (by norm_num)).2 (by nlinarith [sq_nonneg (log t - 2)])
    linarith
  calc
    _ = (2 + 3/log t + 2/(log t)^2) / (log t * t * sqrt t) := by
      unfold D
      field_simp [ht.ne', hlt.ne', hs.ne']
      ring_nf
      simp only [hs2]
    _ ≤ 4 / (log t * t * sqrt t) := div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL ht.le) hs.le)

private theorem primitive_deriv {a t : ℝ} (ht : 0 < t) (hl : 0 < log a) :
    HasDerivAt (fun s => -8/(log a * sqrt s)) (4/(log a*t*sqrt t)) t := by
  have hs := Real.sqrt_pos.mpr ht
  have hd := (hasDerivAt_const t (-8:ℝ)).fun_div
    ((Real.hasDerivAt_sqrt ht.ne').const_mul (log a)) (mul_ne_zero hl.ne' hs.ne')
  convert hd using 1
  field_simp [ht.ne', hl.ne', hs.ne']
  ring_nf
  simp only [Real.sq_sqrt ht.le]

theorem abel_kernel_upper {a b : ℝ} (ha : (10:ℝ)^15 ≤ a) (hab : a ≤ b)
    (hJ : ∀ t ≥ a, |∫ u in (1:ℝ)..t, (Chebyshev.psi u - u)| ≤ t*Real.sqrt t) :
    (∫ t in a..b, (Chebyshev.theta t-t)*GoldbachMertensSum.g t) ≤ 12/(Real.sqrt a*Real.log a) := by
  have hp : 0 < a := by linarith
  have hla : 2 ≤ log a := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^4)
      (show (2:ℝ)^4 ≤ a by linarith)
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith [Real.log_two_gt_d9]
  have hLa : 0 < log a := by linarith
  have htpos {t : ℝ} (ht : a ≤ t) : 0 < t := hp.trans_le ht
  have htlog {t : ℝ} (ht : a ≤ t) : 0 < log t := hLa.trans_le (Real.log_le_log hp ht)
  have hgc : ContinuousOn GoldbachMertensSum.g (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact GoldbachMertensSum.g_continuousOn (by linarith)
  have hdc : ContinuousOn D (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun t ht => (D_cont (htpos ht.1) (htlog ht.1)).continuousWithinAt
  have hjc : Continuous J := intervalIntegral.continuous_primitive psiErrorInt 1
  have hgder (x : ℝ) (hx : x ∈ Ioo (min a b) (max a b)) :
      HasDerivWithinAt GoldbachMertensSum.g (-D x) (Ioi x) x := by
    rw [min_eq_left hab, max_eq_right hab] at hx
    exact (g_deriv (htpos hx.1.le) (htlog hx.1.le)).hasDerivWithinAt
  have hjder (x : ℝ) (hx : x ∈ Ioo (min a b) (max a b)) :
      HasDerivWithinAt J (Chebyshev.psi x - x) (Ioi x) x := by
    rw [min_eq_left hab, max_eq_right hab] at hx
    exact J_deriv (htpos hx.1.le).le
  have hip := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right hgc
    hjc.continuousOn hgder hjder hdc.neg.intervalIntegrable (psiErrorInt a b)
  have hpos (t : ℝ) (ht : a ≤ t) : 0 ≤ GoldbachMertensSum.g t := g_nonneg (htlog ht)
  have hcmp : (∫ t in a..b, (Chebyshev.theta t-t)*GoldbachMertensSum.g t) ≤
      ∫ t in a..b, GoldbachMertensSum.g t*(Chebyshev.psi t-t) := by
    apply intervalIntegral.integral_mono_on hab
      (((Chebyshev.theta_mono.intervalIntegrable (μ := volume)).sub (continuous_id.intervalIntegrable a b)).mul_continuousOn hgc)
      ((psiErrorInt a b).continuousOn_mul hgc)
    intro t ht
    rw [mul_comm (GoldbachMertensSum.g t)]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right (Chebyshev.theta_le_psi t) t) (hpos t ht.1)
  have hend (t : ℝ) (ht : a ≤ t) : |GoldbachMertensSum.g t * J t| ≤ 2/(sqrt a*log a) := by
    rw [abs_mul, abs_of_nonneg (hpos t ht), mul_comm]
    exact (mul_le_mul_of_nonneg_right (hJ t ht) (hpos t ht)).trans (endpoint_budget hp ht hla)
  have hint : IntervalIntegrable (fun t => 4/(log a*t*sqrt t)) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro t ht
    have ht₀ := htpos ht.1
    have hst := Real.sqrt_pos.mpr ht₀
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have hdj := hdc.mul hjc.continuousOn
  have hdiff : (∫ t in a..b, D t * J t) ≤ ∫ t in a..b, 4/(log a*t*sqrt t) := by
    apply intervalIntegral.integral_mono_on hab hdj.intervalIntegrable hint
    intro t ht
    exact (mul_le_mul_of_nonneg_left ((le_abs_self (J t)).trans (hJ t ht.1))
      (D_nonneg (htpos ht.1) (htlog ht.1))).trans (density_budget hp ht.1 hla)
  have hprimitive : (∫ t in a..b, 4/(log a*t*sqrt t)) = -8/(log a*sqrt b)-(-8/(log a*sqrt a)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hint
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact primitive_deriv (htpos ht.1) hLa
  have hneg : (∫ t in a..b, -D t*J t) = -(∫ t in a..b, D t*J t) := by
    simp only [neg_mul, intervalIntegral.integral_neg]
  rw [hneg] at hip
  rw [hprimitive, mul_comm (log a) (sqrt a)] at hdiff
  have hb := (le_abs_self _).trans (hend b hab)
  have hA := (neg_le_abs _).trans (hend a le_rfl)
  have hB : 0 ≤ 8/(log a*sqrt b) := by positivity
  rw [hip] at hcmp
  simp only [div_eq_mul_inv, neg_mul] at hdiff hb hA hB ⊢
  linarith only [hcmp, hdiff, hb, hA, hB]

end MertensCesaro

end

section

/- Finite Abel summation and the Meissel–Mertens constant identification use
   MertensAbelBridge and Taskc98e29c7c40440bfed306184 (Apache-2.0). -/
open Real Finset Filter Topology MeasureTheory Asymptotics Mertens
open scoped Interval

namespace MertensCesaroFinal

/- Adapted from lifesize1's RhThetaBound (Goldbach, Apache-2.0).
   The prime-power correction and Schoenfeld estimate are certified public theorems. -/
private theorem rh_theta_bound (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    (x : ℝ) (hx : (73.2 : ℝ) ≤ x) :
    |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - x| ≤
      Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) +
        Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x := by
  have hψ := Conjectures.Goldbach.RhSchoenfeldPsi hRH x hx
  have hθ := Conjectures.Goldbach.ExplicitPsiSubTheta x (by linarith)
  have hdiff : |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ)) -
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n)| ≤
      Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x := by
    rw [abs_of_nonpos]
    · linarith [hθ.2]
    · linarith [hθ.1]
  have htri := abs_sub_le
    ((∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ)))
    ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n)) x
  linarith

theorem theta_envelope {x : ℝ} (hx : (10 : ℝ)^15 ≤ x) :
    Real.sqrt x * (Real.log x)^2 / (8 * Real.pi) + Real.log 4 * Real.sqrt x +
        2 * x^(1/3 : ℝ) * Real.log x ≤ Real.sqrt x * (Real.log x)^2 / 20 := by
  have hx₀ : 0 ≤ x := by linarith
  have hL : 24 ≤ Real.log x := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^40)
      (show (2:ℝ)^40 ≤ x from (by norm_num : (2:ℝ)^40 ≤ (10:ℝ)^15).trans hx)
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith [Real.log_two_gt_d9]
  have hfour : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  have hsix : (100:ℝ) ≤ x^(1/6:ℝ) := by
    calc
      (100:ℝ) = ((100:ℝ)^(6:ℝ))^(1/6:ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]
        norm_num
      _ ≤ x^(1/6:ℝ) := by
        apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
        norm_num
        linarith
  have hcubic : 100 * x^(1/3:ℝ) ≤ Real.sqrt x := by
    calc
      _ ≤ x^(1/6:ℝ) * x^(1/3:ℝ) :=
        mul_le_mul_of_nonneg_right hsix (Real.rpow_nonneg hx₀ _)
      _ = Real.sqrt x := by
        rw [← Real.rpow_add (by linarith : 0 < x), Real.sqrt_eq_rpow]
        norm_num
  have hc := mul_le_mul_of_nonneg_right hcubic (by linarith : 0 ≤ Real.log x)
  have hmain : Real.sqrt x * (Real.log x)^2 / (8 * Real.pi) ≤
      Real.sqrt x * (Real.log x)^2 / 24 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [Real.pi_gt_three])
  have hrest : (Real.log x)^2 / 24 + Real.log 4 + Real.log x / 50 ≤ (Real.log x)^2 / 20 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ Real.log x by linarith)]
  have hs := mul_le_mul_of_nonneg_left hrest (Real.sqrt_nonneg x)
  nlinarith only [hs, hc, hmain]

theorem nonzero_on_right (hRH : RiemannHypothesis) {s : ℂ}
    (hs : 1 / 2 < s.re) (hs₁ : s ≠ 1) : riemannZeta s ≠ 0 := by
  intro hz
  have hnontriv : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    norm_num [Complex.mul_re] at hs
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
    linarith
  linarith [hRH s hz hnontriv hs₁]


private theorem scalar {x : ℝ} (hx : (10:ℝ)^15 ≤ x) :
    log x / (20*sqrt x) + 12 / (sqrt x * log x) + 1/x ≤ 2964e-9 / log x := by
  let C : ℝ := 10^15
  have hC : 0 < C := by norm_num [C]
  have hxpos : 0 < x := hC.trans_le hx
  have hlog : 0 < Real.log x := Real.log_pos (by dsimp [C] at *; linarith)
  let u := Real.sqrt (Real.sqrt (x / C))
  have hy : 1 ≤ x / C := (one_le_div hC).mpr hx
  have hu : 1 ≤ u := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hy)
  have hu2 : u^2 = Real.sqrt (x / C) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu4 : u^4 = x / C := by
    calc u^4 = (u^2)^2 := by ring
         _ = _ := by rw [hu2, Real.sq_sqrt (by linarith : 0 ≤ x / C)]
  have hfactor : x = C * u^4 := by rw [hu4]; field_simp
  have hlogC : Real.log C ≤ 35 := by
    calc Real.log C ≤ Real.log ((2 : ℝ)^50) :=
           Real.log_le_log hC (by norm_num [C])
         _ = 50 * Real.log 2 := Real.log_pow _ _
         _ ≤ 35 := by linarith [Real.log_two_lt_d9]
  have hlogu : Real.log x ≤ 35 * u := by
    rw [hfactor, Real.log_mul hC.ne' (by positivity), Real.log_pow u 4]
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < u)
    change Real.log C + 4 * Real.log u ≤ 35 * u
    linarith
  have hsqrt : (31000000 : ℝ) * u^2 ≤ Real.sqrt x := by
    rw [hfactor, Real.sqrt_mul hC.le, show u^4 = (u^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg u)]
    exact mul_le_mul_of_nonneg_right ((Real.le_sqrt (by norm_num) hC.le).2 (by norm_num [C])) (sq_nonneg u)
  have hsq := mul_le_mul hlogu hlogu hlog.le (by positivity : 0 ≤ 35*u)
  have he : log x / (20 * sqrt x) ≤ 2e-6 / log x := by
    apply (div_le_div_iff₀ (by positivity : 0 < 20*sqrt x) hlog).2
    nlinarith only [hsq, hsqrt, sq_nonneg u]
  have hst : (31000000 : ℝ) ≤ sqrt x :=
    (Real.le_sqrt (by norm_num) hxpos.le).2 ((by norm_num [C] : (31000000:ℝ)^2 ≤ C).trans hx)
  have hk : 12 / (sqrt x * log x) ≤ 4e-7 / log x := by
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ hlog.le
    apply (div_le_iff₀ (by positivity : 0 < sqrt x)).2
    linarith only [hst]
  have hu4' : u ≤ u^4 := by
    calc u = u^1 := by ring
         _ ≤ _ := pow_le_pow_right₀ hu (by decide)
  have hstrict : 1/x ≤ 4e-8 / log x := by
    apply (div_le_div_iff₀ hxpos hlog).2
    dsimp [C] at hfactor
    linarith only [hlogu, hu4', hu, hfactor]
  calc _ ≤ 2e-6/log x + 4e-7/log x + 4e-8/log x := add_le_add (add_le_add he hk) hstrict
       _ ≤ _ := by rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hlog.le

private theorem weighed_theta {t : ℝ} (ht : (10:ℝ)^15 ≤ t) (rh : RiemannHypothesis) :
    |(GoldbachMertensSum.theta t - t)*GoldbachMertensSum.w t| ≤ log t / (20*sqrt t) := by
  have hp : 0 < t := by linarith
  have hl : 0 < log t := log_pos (by linarith)
  have hs := sqrt_pos.mpr hp
  have hθ := (rh_theta_bound (fun _ hs hs₁ =>
    nonzero_on_right rh hs hs₁) t (by linarith : 73.2 ≤ t)).trans (theta_envelope ht)
  rw [abs_mul, GoldbachMertensSum.w, abs_of_pos (by positivity : 0 < 1/(t*log t))]
  calc _ ≤ (sqrt t*(log t)^2/20) * (1/(t*log t)) :=
         mul_le_mul_of_nonneg_right hθ (by positivity)
       _ = _ := by field_simp [hp.ne', hl.ne', hs.ne']; rw [sq_sqrt hp.le]

private theorem finite_error {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    E₂p b - E₂p a =
      (GoldbachMertensSum.theta b-b)*GoldbachMertensSum.w b -
      (GoldbachMertensSum.theta a-a)*GoldbachMertensSum.w a +
      ∫ t in a..b, (Chebyshev.theta t-t)*GoldbachMertensSum.g t := by
  have hsums : (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ)/p) =
      MertensLowerTransfer.primeSum b - MertensLowerTransfer.primeSum a := by
    unfold MertensLowerTransfer.primeSum
    have eq : (Ioc 0 ⌊b⌋₊).filter Nat.Prime =
        (Ioc 0 ⌊a⌋₊).filter Nat.Prime ∪ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
      rw [← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono hab)]
    have dis := (Ioc_disjoint_Ioc_of_le (le_refl ⌊a⌋₊)).mono
      (filter_subset Nat.Prime (Ioc 0 ⌊a⌋₊)) (filter_subset Nat.Prime (Ioc ⌊a⌋₊ ⌊b⌋₊))
    rw [eq, sum_union dis]
    ring
  have hA := GoldbachMertensSum.abel_reciprocal_sum ha hab
  rw [hsums] at hA
  have hS := GoldbachMertensSmooth.baseline ha hab
  change b*GoldbachMertensSum.w b-a*GoldbachMertensSum.w a+
    (∫ t in a..b, t*GoldbachMertensSum.g t) = _ at hS
  have hI : (∫ t in a..b, (Chebyshev.theta t-t)*GoldbachMertensSum.g t) =
      (∫ t in a..b, GoldbachMertensSum.theta t*GoldbachMertensSum.g t) -
      (∫ t in a..b, t*GoldbachMertensSum.g t) := by
    have hθ : ∀ t, Chebyshev.theta t = GoldbachMertensSum.theta t :=
      fun t => (Conjectures.Goldbach.ExplicitPsiSubTheta_aux.theta_sum_eq_chebyshev t).symm
    simp only [hθ, sub_mul]
    exact intervalIntegral.integral_sub (GoldbachMertensSum.theta_mul_g_integrable ha hab)
      (GoldbachMertensSmooth.baseline_integrable ha hab)
  change (MertensLowerTransfer.primeSum b - log (log b) - M) -
    (MertensLowerTransfer.primeSum a - log (log a) - M) = _
  rw [hI]
  linarith only [hA, hS]

theorem reciprocal_bound (rh : RiemannHypothesis) {a : ℝ} (ha : (10:ℝ)^15 ≤ a)
    (hk : ∀ b ≥ a, (∫ t in a..b, (Chebyshev.theta t-t)*GoldbachMertensSum.g t) ≤
      12/(sqrt a*log a)) :
    log (log a) + MertensLowerTransfer.mertensConstant - 2964e-9/log a ≤
      MertensLowerTransfer.strictSum a := by
  have hlim : Tendsto E₂p atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp E₂p.bound'
  have hzero : Tendsto (fun b : ℝ => log b / (20*sqrt b)) atTop (𝓝 0) := by
    have h := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero).div_const 20
    simpa only [Real.sqrt_eq_rpow, Pi.div_apply, zero_div, div_div, mul_comm] using h
  have htarget : -E₂p a ≤ log a / (20*sqrt a) + 12/(sqrt a*log a) := by
    have h := (hlim.sub_const (E₂p a)).sub hzero
    rw [zero_sub, sub_zero] at h
    apply le_of_tendsto h
    filter_upwards [eventually_ge_atTop a] with b hab
    have hA := (abs_le.mp (weighed_theta ha rh)).1
    have hB := (abs_le.mp (weighed_theta (ha.trans hab) rh)).2
    change E₂p b - E₂p a - log b / (20 * sqrt b) ≤ _
    linarith only [finite_error (by linarith : 2 ≤ a) hab, hA, hB, hk b hab]
  change -(MertensLowerTransfer.primeSum a - log (log a) - M) ≤ _ at htarget
  rw [← MertensLowerTransfer.constant_eq] at htarget
  linarith only [htarget, scalar ha, (MertensLowerTransfer.strict_endpoints a (by linarith)).2]

end MertensCesaroFinal

end

end MertensTail19b0Lower

namespace MertensTail19b0Upper

/- Adapted from the finite Abel interval and limiting argument in MertensLowerTransfer.transfer
   (Taskc98e29c7c40440bfed306184, Apache-2.0). The primitive and the square-root error
   bound for this envelope are new. -/

open Finset Real Filter Topology MeasureTheory Asymptotics Mertens
open scoped Interval

namespace MertensSqrtTransfer

theorem strict_upper (a : ℝ) (ha : 2 ≤ a)
    (hθ : ∀ t ≥ a,
      |(∑ p ∈ (Icc 1 ⌊t⌋₊).filter Nat.Prime, log (p : ℝ)) - t| ≤
        sqrt t * (log t)^2 / 20) :
    MertensLowerTransfer.strictSum a ≤ log (log a) + MertensLowerTransfer.mertensConstant +
      (3 * log a + 6) / (20 * sqrt a) := by
  have error : |E₂p a| ≤ (3 * log a + 6) / (20 * sqrt a) := by
    have hlim : Tendsto E₂p atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp E₂p.bound'
    have hlim' := (hlim.sub_const (E₂p a)).abs
    rw [zero_sub, abs_neg] at hlim'
    apply le_of_tendsto hlim'
    filter_upwards [eventually_ge_atTop a] with b hab
    let E := fun t : ℝ => sqrt t * (log t)^2 / 20
    let F := fun t : ℝ => E t * (log t + 1) / (t^2 * (log t)^2)
    let G := fun t : ℝ => -(2 * (log t + 3)) / (20 * sqrt t)
    have htpos {t : ℝ} (ht : t ∈ Set.Icc a b) : 0 < t := by linarith [ht.1]
    have htlog {t : ℝ} (ht : t ∈ Set.Icc a b) : 0 < log t := log_pos (by linarith [ht.1])
    have hE : ContinuousOn E (Set.Icc a b) := by
      intro t ht
      exact ((Real.continuous_sqrt.continuousAt.mul
        ((continuousAt_log (htpos ht).ne').pow 2)).div_const 20).continuousWithinAt
    have hinc := Conjectures.Goldbach.MertensAbelBridge a b E ha hab hE (fun t ht => hθ t ht.1)
    have hint : IntervalIntegrable F volume a b := by
      apply ContinuousOn.intervalIntegrable_of_Icc hab
      intro t ht
      exact (((hE t ht).mul ((continuousAt_log (htpos ht).ne').add_const 1).continuousWithinAt).div
        (((continuousAt_id.pow 2).mul ((continuousAt_log (htpos ht).ne').pow 2)).continuousWithinAt)
        (mul_ne_zero (pow_ne_zero 2 (htpos ht).ne') (pow_ne_zero 2 (htlog ht).ne')))
    have hder (t : ℝ) (ht : t ∈ Set.uIcc a b) : HasDerivAt G (F t) t := by
      rw [Set.uIcc_of_le hab] at ht
      have hp := htpos ht
      have hl := htlog ht
      have hs := Real.sqrt_pos.mpr hp
      have hd := ((((Real.hasDerivAt_log hp.ne').add_const 3).const_mul 2).neg).div
        ((Real.hasDerivAt_sqrt hp.ne').const_mul 20) (mul_ne_zero (by norm_num) hs.ne')
      convert hd using 1
      unfold F E
      field_simp [ne_of_gt hp, ne_of_gt hl, ne_of_gt hs]
      simp only [Pi.neg_apply, show sqrt t ^ 4 = t ^ 2 by rw [show (4:ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hp.le], Real.sq_sqrt hp.le]
      ring
    have hi : (∫ t in a..b, F t) = G b - G a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
    have hsums : (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ)/p) =
        MertensLowerTransfer.primeSum b - MertensLowerTransfer.primeSum a := by
      unfold MertensLowerTransfer.primeSum
      have eq : (Ioc 0 ⌊b⌋₊).filter Nat.Prime =
          (Ioc 0 ⌊a⌋₊).filter Nat.Prime ∪ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
        rw [← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono hab)]
      have dis := (Ioc_disjoint_Ioc_of_le (le_refl ⌊a⌋₊)).mono
        (filter_subset Nat.Prime (Ioc 0 ⌊a⌋₊)) (filter_subset Nat.Prime (Ioc ⌊a⌋₊ ⌊b⌋₊))
      rw [eq, sum_union dis]
      ring
    have endpoint (t : ℝ) (ht : t ∈ Set.Icc a b) :
        E t / (t * log t) = log t / (20 * sqrt t) := by
      have hp := htpos ht
      have hl := htlog ht
      have hs := Real.sqrt_pos.mpr hp
      dsimp [E]
      field_simp [hp.ne', hl.ne', hs.ne']
      rw [Real.sq_sqrt hp.le]
    change _ ≤ E b / (b * log b) + E a / (a * log a) + ∫ t in a..b, F t at hinc
    rw [hi, endpoint a ⟨le_rfl, hab⟩, endpoint b ⟨hab, le_rfl⟩, hsums] at hinc
    have hid : E₂p b - E₂p a = (MertensLowerTransfer.primeSum b - MertensLowerTransfer.primeSum a) -
        (log (log b)-log (log a)) := by
      unfold E₂p MertensLowerTransfer.primeSum
      ring
    change |E₂p b - E₂p a| ≤ _
    rw [hid]
    apply hinc.trans
    dsimp [G]
    have hb₀ : 0 < b := by linarith
    have hs₀ : 0 < sqrt b := Real.sqrt_pos.mpr hb₀
    have ha₀ : 0 < sqrt a := Real.sqrt_pos.mpr (by linarith)
    have hlogb := htlog (t := b) ⟨hab, le_rfl⟩
    calc
      _ = (3 * log a + 6) / (20 * sqrt a) - (log b + 6) / (20 * sqrt b) := by ring
      _ ≤ _ := sub_le_self _ (by positivity)
  have h := (abs_le.mp error).2
  change MertensLowerTransfer.primeSum a - log (log a) - M ≤ _ at h
  rw [← MertensLowerTransfer.constant_eq] at h
  linarith only [h, (MertensLowerTransfer.strict_endpoints a (by linarith)).1]

end MertensSqrtTransfer

namespace MertensSqrtTransfer

/-- On the upper band the integrated square-root error fits the JS reciprocal-prime budget. -/
theorem scalar_budget {x : ℝ} (hx : (10 : ℝ)^15 ≤ x) :
    ((3 * Real.log x + 6) / (20 * Real.sqrt x)) ≤ 6836e-9 / Real.log x := by
  let C : ℝ := 10^15
  have hC : 0 < C := by norm_num [C]
  have hxpos : 0 < x := hC.trans_le hx
  have hlog : 0 < Real.log x := Real.log_pos (by dsimp [C] at *; linarith)
  let u := Real.sqrt (Real.sqrt (x / C))
  have hy : 1 ≤ x / C := (one_le_div hC).mpr hx
  have hu : 1 ≤ u := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hy)
  have hu2 : u^2 = Real.sqrt (x / C) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu4 : u^4 = x / C := by
    calc u^4 = (u^2)^2 := by ring
         _ = _ := by rw [hu2, Real.sq_sqrt (by linarith : 0 ≤ x / C)]
  have hfactor : x = C * u^4 := by rw [hu4]; field_simp
  have hlogC : Real.log C ≤ 35 := by
    calc Real.log C ≤ Real.log ((2 : ℝ)^50) :=
           Real.log_le_log hC (by norm_num [C])
         _ = 50 * Real.log 2 := Real.log_pow _ _
         _ ≤ 35 := by linarith [Real.log_two_lt_d9]
  have hlogu : Real.log x ≤ 35 * u := by
    rw [hfactor, Real.log_mul hC.ne' (by positivity), Real.log_pow u 4]
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < u)
    change Real.log C + 4 * Real.log u ≤ 35 * u
    linarith
  have hsqrt : (31000000 : ℝ) * u^2 ≤ Real.sqrt x := by
    rw [hfactor, Real.sqrt_mul hC.le, show u^4 = (u^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg u)]
    exact mul_le_mul_of_nonneg_right ((Real.le_sqrt (by norm_num) hC.le).2 (by norm_num [C])) (sq_nonneg u)
  have hp := mul_le_mul (show 3 * Real.log x + 6 ≤ 111 * u by linarith)
    hlogu hlog.le (by linarith : 0 ≤ 111 * u)
  apply (div_le_div_iff₀ (by positivity : 0 < 20 * Real.sqrt x) hlog).2
  nlinarith [sq_nonneg u]

end MertensSqrtTransfer

namespace MertensSqrtTransfer

theorem theta_envelope {x : ℝ} (hx : (10 : ℝ)^15 ≤ x) :
    Real.sqrt x * (Real.log x)^2 / (8 * Real.pi) + Real.log 4 * Real.sqrt x +
        2 * x^(1/3 : ℝ) * Real.log x ≤ Real.sqrt x * (Real.log x)^2 / 20 := by
  have hx₀ : 0 ≤ x := by linarith
  have hL : 24 ≤ Real.log x := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^40)
      (show (2:ℝ)^40 ≤ x from (by norm_num : (2:ℝ)^40 ≤ (10:ℝ)^15).trans hx)
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith [Real.log_two_gt_d9]
  have hfour : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  have hsix : (100:ℝ) ≤ x^(1/6:ℝ) := by
    calc
      (100:ℝ) = ((100:ℝ)^(6:ℝ))^(1/6:ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]
        norm_num
      _ ≤ x^(1/6:ℝ) := by
        apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
        norm_num
        linarith
  have hcubic : 100 * x^(1/3:ℝ) ≤ Real.sqrt x := by
    calc
      _ ≤ x^(1/6:ℝ) * x^(1/3:ℝ) :=
        mul_le_mul_of_nonneg_right hsix (Real.rpow_nonneg hx₀ _)
      _ = Real.sqrt x := by
        rw [← Real.rpow_add (by linarith : 0 < x), Real.sqrt_eq_rpow]
        norm_num
  have hc := mul_le_mul_of_nonneg_right hcubic (by linarith : 0 ≤ Real.log x)
  have hmain : Real.sqrt x * (Real.log x)^2 / (8 * Real.pi) ≤
      Real.sqrt x * (Real.log x)^2 / 24 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [Real.pi_gt_three])
  have hrest : (Real.log x)^2 / 24 + Real.log 4 + Real.log x / 50 ≤ (Real.log x)^2 / 20 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ Real.log x by linarith)]
  have hs := mul_le_mul_of_nonneg_left hrest (Real.sqrt_nonneg x)
  nlinarith only [hs, hc, hmain]

theorem nonzero_on_right (hRH : RiemannHypothesis) {s : ℂ}
    (hs : 1 / 2 < s.re) (hs₁ : s ≠ 1) : riemannZeta s ≠ 0 := by
  intro hz
  have hnontriv : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    norm_num [Complex.mul_re] at hs
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
    linarith
  linarith [hRH s hz hnontriv hs₁]

end MertensSqrtTransfer

theorem reciprocal_bound (hrh : RiemannHypothesis) (x : ℝ) (hx : (10:ℝ)^15 ≤ x) :
    MertensLowerTransfer.strictSum x ≤ Real.log (Real.log x) + MertensLowerTransfer.mertensConstant +
      6836e-9 / Real.log x := by
  -- The ψ-to-θ step follows lifesize1, RhThetaBound.lean, commit 391e208f (Apache-2.0).
  have h := MertensSqrtTransfer.strict_upper x (by linarith : 2 ≤ x) (fun t ht => by
    have hψ := abs_le.mp (Conjectures.Goldbach.RhSchoenfeldPsi
      (fun _ hs hs₁ => MertensSqrtTransfer.nonzero_on_right hrh hs hs₁) t (by linarith))
    have hcor := Conjectures.Goldbach.ExplicitPsiSubTheta t (by linarith)
    refine le_trans ?_ (MertensSqrtTransfer.theta_envelope (hx.trans ht))
    apply abs_le.mpr
    constructor <;> linarith only [hψ.1, hψ.2, hcor.1, hcor.2])
  linarith only [h, MertensSqrtTransfer.scalar_budget hx]

end MertensTail19b0Upper

theorem Conjectures.Cuts.Task19b04fac3280ad8fa6b00a0b : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ∧ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2) := by
  intro _ x hx
  refine ⟨?_, MertensTail19b0Upper.reciprocal_bound riemannHypothesis x hx.le⟩
  apply MertensTail19b0Lower.MertensCesaroFinal.reciprocal_bound riemannHypothesis hx.le
  intro b hb
  exact MertensTail19b0Lower.MertensCesaro.abel_kernel_upper hx.le hb
    (fun t ht => MertensTail19b0Lower.MertensCesaro.psi_integral_bound riemannHypothesis (hx.le.trans ht))
