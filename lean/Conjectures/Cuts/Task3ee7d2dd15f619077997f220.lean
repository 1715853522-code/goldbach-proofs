import Mathlib
import Main
import Conjectures.Cuts.Taskaf04e0ec70187a1d65c84a11
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Cuts.Task5ec7200ff0d3a3308cbcb1f7

open Finset Filter MeasureTheory Real
open scoped Topology Interval

namespace SupieMertensGrh3ee7

private noncomputable def M0 : ℝ :=
  Real.eulerMascheroniConstant +
    ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))

private noncomputable def primeRecipSumLe (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

private noncomputable def primeRecipSumLt (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

private lemma theta_eq_sum_Icc (t : ℝ) :
    Chebyshev.theta t = ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
  unfold Chebyshev.theta
  rw [Finset.sum_filter]
  have hsub : Finset.Ioc 0 ⌊t⌋₊ = Finset.Icc 1 ⌊t⌋₊ := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [hsub, ← Finset.sum_filter]

private lemma sum_Ioc_eq_sub_range {x y : ℝ} (hxy : x ≤ y) :
    (∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      primeRecipSumLe y - primeRecipSumLe x := by
  unfold primeRecipSumLe
  have hle : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hxy
  have hdisj : Disjoint (Finset.range (⌊x⌋₊ + 1)) (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_range, Finset.mem_Ioc] at ha1 ha2
    omega
  have hunion : Finset.range (⌊x⌋₊ + 1) ∪ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ = Finset.range (⌊y⌋₊ + 1) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]
    omega
  have hfilt :
      (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime =
        (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime ∪ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime := by
    rw [← Finset.filter_union, hunion]
  have hdisjF :
      Disjoint ((Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime)
        ((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime) :=
    hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [hfilt, Finset.sum_union hdisjF]
  ring

private lemma hasDerivAt_H {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => -(2 * Real.log u + 6) / (8 * Real.pi * Real.sqrt u))
      ((Real.log t + 1) / (8 * Real.pi * t * Real.sqrt t)) t := by
  have hsq : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  have hpi : (8 * Real.pi : ℝ) ≠ 0 := by positivity
  have hden : 8 * Real.pi * Real.sqrt t ≠ 0 := mul_ne_zero hpi hsq
  have hnum : HasDerivAt (fun u : ℝ => -(2 * Real.log u + 6)) (-(2 / t)) t := by
    have h1 := ((Real.hasDerivAt_log ht.ne').const_mul (2 : ℝ)).add_const (6 : ℝ)
    convert h1.neg using 1
    ring
  have hdenD : HasDerivAt (fun u : ℝ => 8 * Real.pi * Real.sqrt u)
      (8 * Real.pi * (1 / (2 * Real.sqrt t))) t := by
    have hsqD : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := by
      simpa using Real.hasDerivAt_sqrt ht.ne'
    exact hsqD.const_mul (8 * Real.pi)
  convert hnum.div hdenD hden using 1
  have hsq2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  field_simp [ht.ne', hsq, hpi]
  rw [hsq2]
  ring

private lemma tendsto_log_div_sqrt :
    Filter.Tendsto (fun y : ℝ => Real.log y / (8 * Real.pi * Real.sqrt y)) Filter.atTop (nhds 0) := by
  have hsqrt4 : Filter.Tendsto (fun y : ℝ => Real.sqrt (Real.sqrt y)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.2 fun b => ?_
    refine Filter.eventually_atTop.2 ⟨(max b 0) ^ 4, fun y hy => ?_⟩
    have hb : 0 ≤ max b 0 := le_max_right b 0
    have h1 : (max b 0) ^ 2 ≤ Real.sqrt y := by
      rw [Real.le_sqrt (by positivity) (by linarith [show (0 : ℝ) ≤ (max b 0) ^ 4 by positivity])]
      nlinarith [show ((max b 0) ^ 2) ^ 2 = (max b 0) ^ 4 by ring]
    have h2 : max b 0 ≤ Real.sqrt (Real.sqrt y) := by
      rw [Real.le_sqrt hb (Real.sqrt_nonneg y)]
      exact h1
    exact (le_max_left b 0).trans h2
  have hzero : Filter.Tendsto (fun y : ℝ => (4 : ℝ) / (8 * Real.pi * Real.sqrt (Real.sqrt y)))
      Filter.atTop (nhds 0) := by
    have hden : Filter.Tendsto (fun y : ℝ => 8 * Real.pi * Real.sqrt (Real.sqrt y))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) hsqrt4
    exact tendsto_const_nhds.div_atTop hden
  refine squeeze_zero' ?_ ?_ hzero
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
    have hlog : 0 ≤ Real.log y := Real.log_nonneg hy
    positivity
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
    have hy0 : 0 < y := by linarith
    have hs1 : 0 < Real.sqrt y := Real.sqrt_pos.2 hy0
    have hs2 : 0 < Real.sqrt (Real.sqrt y) := Real.sqrt_pos.2 hs1
    have hlog_eq : Real.log y = 4 * Real.log (Real.sqrt (Real.sqrt y)) := by
      rw [Real.log_sqrt hs1.le, Real.log_sqrt hy0.le]
      ring
    have hlog_le : Real.log (Real.sqrt (Real.sqrt y)) ≤ Real.sqrt (Real.sqrt y) := by
      linarith [Real.log_le_sub_one_of_pos hs2]
    have hsq_sq : Real.sqrt (Real.sqrt y) * Real.sqrt (Real.sqrt y) = Real.sqrt y :=
      Real.mul_self_sqrt hs1.le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpi : 0 < 8 * Real.pi := by positivity
    rw [hlog_eq]
    nlinarith [mul_le_mul_of_nonneg_left hlog_le (show 0 ≤ 4 * (8 * Real.pi * Real.sqrt (Real.sqrt y)) by positivity)]

private lemma mertens_abs_bound_of_grh
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      (1 / 2 : ℝ) < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0)
    {x : ℝ} (hx : (10 : ℝ) ^ (10 : ℕ) ≤ x) :
    |primeRecipSumLe x - (Real.log (Real.log x) + M0)| ≤
      (3 * Real.log x + 6) / (8 * Real.pi * Real.sqrt x) := by
  have hx2 : (2 : ℝ) ≤ x := by linarith [show (2 : ℝ) ≤ (10 : ℝ) ^ (10 : ℕ) by norm_num]
  have hx0 : (0 : ℝ) < x := by linarith
  let E : ℝ → ℝ := fun t => Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi)
  have hstep : ∀ y : ℝ, x ≤ y →
      |(primeRecipSumLe y - Real.log (Real.log y)) - (primeRecipSumLe x - Real.log (Real.log x))| ≤
        (3 * Real.log x + 6) / (8 * Real.pi * Real.sqrt x) +
          Real.log y / (8 * Real.pi * Real.sqrt y) := by
    intro y hxy
    have hy0 : (0 : ℝ) < y := by linarith
    have hEcont : ContinuousOn E (Set.Icc x y) := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      exact (((Real.continuous_sqrt.continuousAt.mul
        ((Real.continuousAt_log ht0).pow 2)).div_const (8 * Real.pi)).continuousWithinAt)
    have hEbound : ∀ t ∈ Set.Icc x y,
        |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤ E t := by
      intro t ht
      have ht10 : (10 : ℝ) ^ (10 : ℕ) ≤ t := hx.trans ht.1
      rw [← theta_eq_sum_Icc t]
      have hth := Conjectures.Cuts.Taskaf04e0ec70187a1d65c84a11 hGRH t ht10
      have hlogp : (0 : ℝ) ≤ Real.log t := Real.log_nonneg (by linarith [hx2.trans ht.1])
      have hsqnn : (0 : ℝ) ≤ Real.sqrt t := Real.sqrt_nonneg t
      have hpi : (0 : ℝ) < 8 * Real.pi := by positivity
      calc
        |Chebyshev.theta t - t|
            ≤ Real.sqrt t * (Real.log t ^ 2 - 2 * Real.log t) / (8 * Real.pi) := hth
        _ ≤ Real.sqrt t * Real.log t ^ 2 / (8 * Real.pi) := by
            apply div_le_div_of_nonneg_right _ hpi.le
            apply mul_le_mul_of_nonneg_left _ hsqnn
            linarith
    have hAbel := Conjectures.Goldbach.MertensAbelBridge x y E hx2 hxy hEcont hEbound
    rw [sum_Ioc_eq_sub_range hxy] at hAbel
    have hLHS :
        (primeRecipSumLe y - primeRecipSumLe x) - (Real.log (Real.log y) - Real.log (Real.log x)) =
          (primeRecipSumLe y - Real.log (Real.log y)) - (primeRecipSumLe x - Real.log (Real.log x)) := by
      ring
    rw [hLHS] at hAbel
    have hEx : E x / (x * Real.log x) = Real.log x / (8 * Real.pi * Real.sqrt x) := by
      have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
      have hsqx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx0).ne'
      have hsq2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
      dsimp only [E]
      field_simp [hx0.ne', hlogx, hsqx]
      nlinarith [hsq2]
    have hEy : E y / (y * Real.log y) = Real.log y / (8 * Real.pi * Real.sqrt y) := by
      have hlogy : Real.log y ≠ 0 := (Real.log_pos (by linarith)).ne'
      have hsqy : Real.sqrt y ≠ 0 := (Real.sqrt_pos.2 hy0).ne'
      have hsq2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy0.le
      dsimp only [E]
      field_simp [hy0.ne', hlogy, hsqy]
      nlinarith [hsq2]
    have hIntEq :
        (∫ t in x..y, E t * (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) =
          (∫ t in x..y, (Real.log t + 1) / (8 * Real.pi * t * Real.sqrt t)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hxy] at ht
      have ht0 : (0 : ℝ) < t := by linarith [ht.1]
      have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [hx2.trans ht.1])).ne'
      have hsqt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht0).ne'
      have hsq2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
      dsimp only [E]
      field_simp [ht0.ne', hlogt, hsqt]
      rw [hsq2]
      ring
    have hIntCont : ContinuousOn (fun t : ℝ => (Real.log t + 1) / (8 * Real.pi * t * Real.sqrt t))
        (Set.Icc x y) := by
      intro t ht
      have ht0 : (0 : ℝ) < t := by linarith [ht.1]
      have hden : 8 * Real.pi * t * Real.sqrt t ≠ 0 := by positivity
      exact ((((Real.continuousAt_log ht0.ne').add continuousAt_const).div
        (((continuousAt_const.mul continuousAt_id).mul Real.continuous_sqrt.continuousAt))
        hden).continuousWithinAt)
    have hIntVal :
        (∫ t in x..y, (Real.log t + 1) / (8 * Real.pi * t * Real.sqrt t)) =
          (-(2 * Real.log y + 6) / (8 * Real.pi * Real.sqrt y)) -
            (-(2 * Real.log x + 6) / (8 * Real.pi * Real.sqrt x)) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro t ht
        rw [Set.uIcc_of_le hxy] at ht
        exact hasDerivAt_H (by linarith [ht.1])
      · exact ContinuousOn.intervalIntegrable_of_Icc hxy hIntCont
    have hHy : -(2 * Real.log y + 6) / (8 * Real.pi * Real.sqrt y) ≤ 0 := by
      have hlogy : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
      have hden : 0 < 8 * Real.pi * Real.sqrt y := by positivity
      rw [div_nonpos_iff]
      right
      exact ⟨by linarith, hden.le⟩
    rw [hEx, hEy, hIntEq, hIntVal] at hAbel
    have hcombine :
        Real.log x / (8 * Real.pi * Real.sqrt x) -
          (-(2 * Real.log x + 6) / (8 * Real.pi * Real.sqrt x)) =
          (3 * Real.log x + 6) / (8 * Real.pi * Real.sqrt x) := by
      ring
    linarith
  have hlimF : Filter.Tendsto (fun y : ℝ => primeRecipSumLe y - Real.log (Real.log y))
      Filter.atTop (nhds M0) :=
    Conjectures.Cuts.Task5ec7200ff0d3a3308cbcb1f7
  have hlimLHS :
      Filter.Tendsto
        (fun y : ℝ => |(primeRecipSumLe y - Real.log (Real.log y)) -
          (primeRecipSumLe x - Real.log (Real.log x))|)
        Filter.atTop (nhds |M0 - (primeRecipSumLe x - Real.log (Real.log x))|) :=
    (hlimF.sub_const _).abs
  have hlimRHS :
      Filter.Tendsto
        (fun y : ℝ => (3 * Real.log x + 6) / (8 * Real.pi * Real.sqrt x) +
          Real.log y / (8 * Real.pi * Real.sqrt y))
        Filter.atTop (nhds ((3 * Real.log x + 6) / (8 * Real.pi * Real.sqrt x) + 0)) :=
    tendsto_const_nhds.add tendsto_log_div_sqrt
  rw [add_zero] at hlimRHS
  have hfinal := le_of_tendsto_of_tendsto hlimLHS hlimRHS (by
    filter_upwards [Filter.eventually_ge_atTop x] with y hy
    exact hstep y hy)
  have habs :
      |M0 - (primeRecipSumLe x - Real.log (Real.log x))| =
        |primeRecipSumLe x - (Real.log (Real.log x) + M0)| := by
    rw [← abs_neg]
    congr 1
    ring
  rwa [habs] at hfinal

private lemma primeRecipSumLe_sub_inv_le_primeRecipSumLt {x : ℝ} (hx : 1 ≤ x) :
    primeRecipSumLe x - 1 / x ≤ primeRecipSumLt x := by
  unfold primeRecipSumLe primeRecipSumLt
  by_cases hceil : ⌈x⌉₊ = ⌊x⌋₊ + 1
  · rw [hceil]
    have hinv : (0 : ℝ) ≤ 1 / x := by positivity
    linarith
  · have hle1 : ⌈x⌉₊ ≤ ⌊x⌋₊ + 1 := Nat.ceil_le.2 (by exact_mod_cast (Nat.lt_floor_add_one x).le)
    have hle2 : ⌊x⌋₊ ≤ ⌈x⌉₊ := Nat.floor_le_ceil x
    have heq : ⌈x⌉₊ = ⌊x⌋₊ := by omega
    rw [heq]
    have hfl_eq : (⌊x⌋₊ : ℝ) = x := by
      have h1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have h2 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
      rw [heq] at h2
      linarith
    have hrange : Finset.range (⌊x⌋₊ + 1) = insert ⌊x⌋₊ (Finset.range ⌊x⌋₊) :=
      Finset.range_add_one
    rw [hrange, Finset.filter_insert]
    split_ifs with hp
    · rw [Finset.sum_insert (by simp)]
      rw [hfl_eq]
      linarith
    · have hinv : (0 : ℝ) ≤ 1 / x := by positivity
      linarith

private lemma target_lower_1e19
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      (1 / 2 : ℝ) < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) :
    have x1 : ℝ := Real.eulerMascheroniConstant +
      ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ));
    ∀ (x2 : ℝ), (10 : ℝ) ^ (19 : ℕ) < x2 →
      Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤
        ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) := by
  dsimp only
  intro x hx
  have hx10 : (10 : ℝ) ^ (10 : ℕ) ≤ x := by linarith [show (10 : ℝ) ^ (10 : ℕ) ≤ (10 : ℝ) ^ (19 : ℕ) by norm_num]
  have hx1 : (1 : ℝ) ≤ x := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ (19 : ℕ) by norm_num]
  have hx0 : (0 : ℝ) < x := by linarith
  have hmain := mertens_abs_bound_of_grh hGRH hx10
  have hle_sum := primeRecipSumLe_sub_inv_le_primeRecipSumLt hx1
  have hlower : Real.log (Real.log x) + M0 - (3 * Real.log x + 6) / (8 * Real.pi * Real.sqrt x) ≤ primeRecipSumLe x := by
    linarith [(abs_le.1 hmain).1]
  have hu42 : (42 : ℝ) ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have he42 : Real.exp 42 = (Real.exp 1) ^ 42 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he42]
    calc
      (Real.exp 1) ^ 42 ≤ (2.7182818286 : ℝ) ^ 42 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 42
      _ ≤ (10 : ℝ) ^ (19 : ℕ) := by norm_num
      _ ≤ x := hx.le
  set u := Real.log x
  set v := u - 42
  have hv : 0 ≤ v := by linarith
  have hu_pos : 0 < u := by linarith
  have hsq : Real.sqrt x = Real.exp 21 * Real.exp (v / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_log hx0, ← Real.exp_mul, ← Real.exp_add]
    congr 1
    dsimp only [v, u]
    ring
  have he21 : (1300000000 : ℝ) ≤ Real.exp 21 := by
    have he1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : Real.exp 21 = (Real.exp 1) ^ 21 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hpow]
    calc
      (1300000000 : ℝ) ≤ (2.718 : ℝ) ^ 21 := by norm_num
      _ ≤ (Real.exp 1) ^ 21 := pow_le_pow_left₀ (by norm_num) he1 21
  have hexpv : 1 + v / 2 + (v / 2) ^ 2 / 2 ≤ Real.exp (v / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ v / 2 by linarith) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hpi : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
  have hinv_le : 1 / x ≤ 1 / (8 * Real.pi * Real.sqrt x) := by
    apply one_div_le_one_div_of_le (by positivity)
    have h8pi : 8 * Real.pi ≤ Real.sqrt x := by
      have hpiu : Real.pi < 4 := Real.pi_lt_four
      have hsq_ge : (10 : ℝ) ^ 9 ≤ Real.sqrt x := by
        rw [Real.le_sqrt (by positivity) hx0.le]
        linarith [show ((10 : ℝ) ^ 9) ^ 2 ≤ (10 : ℝ) ^ (19 : ℕ) by norm_num]
      linarith
    have hsq2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    nlinarith [Real.sqrt_nonneg x]
  have hnum_le : (3 * u + 7) * u ≤ 5586 * (1 + v / 2 + (v / 2) ^ 2 / 2) := by
    have hu_eq : u = 42 + v := by dsimp only [v]; ring
    rw [hu_eq]
    nlinarith
  have hconst : (5586 : ℝ) ≤ 2964e-9 * (8 * 3.1415 * 1300000000) := by norm_num
  have hden_le : (8 * 3.1415 * 1300000000) * (1 + v / 2 + (v / 2) ^ 2 / 2) ≤ 8 * Real.pi * Real.sqrt x := by
    rw [hsq]
    have hA : (8 * 3.1415 * 1300000000 : ℝ) ≤ 8 * Real.pi * Real.exp 21 := by
      nlinarith
    have hB : 0 ≤ 1 + v / 2 + (v / 2) ^ 2 / 2 := by nlinarith
    have hC : 0 ≤ 8 * Real.pi * Real.exp 21 := by positivity
    calc
      (8 * 3.1415 * 1300000000) * (1 + v / 2 + (v / 2) ^ 2 / 2)
          ≤ (8 * Real.pi * Real.exp 21) * (1 + v / 2 + (v / 2) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right hA hB
      _ ≤ (8 * Real.pi * Real.exp 21) * Real.exp (v / 2) :=
            mul_le_mul_of_nonneg_left hexpv hC
      _ = 8 * Real.pi * (Real.exp 21 * Real.exp (v / 2)) := by ring
  have herr : (3 * u + 7) / (8 * Real.pi * Real.sqrt x) ≤ 2964e-9 / u := by
    rw [div_le_div_iff₀ (by positivity) hu_pos]
    have hB : 0 ≤ 1 + v / 2 + (v / 2) ^ 2 / 2 := by nlinarith
    calc
      (3 * u + 7) * u ≤ 5586 * (1 + v / 2 + (v / 2) ^ 2 / 2) := hnum_le
      _ ≤ (2964e-9 * (8 * 3.1415 * 1300000000)) * (1 + v / 2 + (v / 2) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right hconst hB
      _ = 2964e-9 * ((8 * 3.1415 * 1300000000) * (1 + v / 2 + (v / 2) ^ 2 / 2)) := by ring
      _ ≤ 2964e-9 * (8 * Real.pi * Real.sqrt x) :=
            mul_le_mul_of_nonneg_left hden_le (by norm_num)
  have hsplit : (3 * u + 6) / (8 * Real.pi * Real.sqrt x) + 1 / (8 * Real.pi * Real.sqrt x) =
      (3 * u + 7) / (8 * Real.pi * Real.sqrt x) := by ring
  change Real.log (Real.log x) + M0 - (2964e-9 : ℝ) / Real.log x ≤ primeRecipSumLt x
  linarith

end SupieMertensGrh3ee7

theorem Conjectures.Cuts.Task3ee7d2dd15f619077997f220 : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (19 : ℕ) < x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ)) :=
  SupieMertensGrh3ee7.target_lower_1e19 LFunction_ne_zero_of_half_lt_re
