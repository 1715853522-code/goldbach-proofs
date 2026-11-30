import Mathlib
import Main
import Conjectures.Goldbach.GmUnsmoothPsiAp

namespace Draftda667fd7Aux

open Real Complex Finset ArithmeticFunction
open Conjectures.Goldbach.GmUnsmoothPsiApAux

private lemma sum_range_mod_eq_psiAP (d a N : ℕ) :
    (∑ n ∈ (Finset.range (N + 1)).filter (fun n => n % d = a % d),
      ArithmeticFunction.vonMangoldt n) =
    psiAP (N : ℝ) d a := by
  unfold psiAP
  rw [Nat.floor_natCast]
  have hsub : (Finset.Icc 1 N).filter (fun n => Nat.ModEq d n a) ⊆
      (Finset.range (N + 1)).filter (fun n => n % d = a % d) := by
    rw [Finset.subset_iff]
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hn.2⟩
  symm
  refine Finset.sum_subset hsub ?_
  intro n hn hnot
  rw [Finset.mem_filter, Finset.mem_range] at hn
  rw [Finset.mem_filter, Finset.mem_Icc] at hnot
  have hn0 : n = 0 := by
    by_contra hne
    exact hnot ⟨⟨by omega, by omega⟩, hn.2⟩
  subst hn0
  simp

private lemma zeroSum_bound_10000 {q : ℕ} (hq2 : 2 ≤ q) {U : ℝ} (hU : 10000 ≤ U) :
    zeroSumPart12 q U + zeroSumPart3 q U ≤
      (1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) -
        0.4257 * Real.log U + 1.9119 * Real.log (q : ℝ) + 11.047 := by
  have hpi_lo : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
  have hpi_hi : Real.pi ≤ (3.1416 : ℝ) := Real.pi_lt_d4.le
  have hinv_pi_lo : 1 / (3.1416 : ℝ) ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos hpi_hi
  have hinv_pi_hi : 1 / Real.pi ≤ 1 / (3.1415 : ℝ) := one_div_le_one_div_of_le (by norm_num) hpi_lo
  have hl2_lo : (0.693147 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 ≤ (0.693148 : ℝ) := by linarith [Real.log_two_lt_d9]
  obtain ⟨hK_lo, hK_hi⟩ := log_two_pi_e_bounds
  set K := Real.log (2 * Real.pi * Real.exp 1)
  have hU_pos : 0 < U := by linarith
  have hlogU_nn : 0 ≤ Real.log U := Real.log_nonneg (by linarith)
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hDq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hdiv_10k : ∀ a : ℝ, 0 ≤ a → a / U ≤ a / 10000 := fun a ha =>
    div_le_div_of_nonneg_left ha (by norm_num) hU
  have hlog_div1 : Real.log ((q : ℝ) * 2 / (2 * Real.pi * Real.exp 1)) =
      Real.log (q : ℝ) + Real.log 2 - K := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hq0.ne' (by norm_num)]
  have hlog_div2 : Real.log ((q : ℝ) / (2 * Real.pi * Real.exp 1)) = Real.log (q : ℝ) - K :=
    Real.log_div hq0.ne' (by positivity)
  have hlog_mul2 : Real.log ((q : ℝ) * 2) = Real.log (q : ℝ) + Real.log 2 :=
    Real.log_mul hq0.ne' (by norm_num)
  have hp12 : zeroSumPart12 q U =
      1.5 * ((2 / Real.pi) * (Real.log (q : ℝ) + Real.log 2 - K) + 0.35 * (Real.log (q : ℝ) + Real.log 2) + 6.5) +
      (1 / Real.pi) * ((Real.log (q : ℝ) - K) * (Real.log U - Real.log 2) + ((Real.log U) ^ 2 - (Real.log 2) ^ 2) / 2) +
      (0.35 * Real.log (q : ℝ) + 6.5) / 2 + 0.35 * (1 + Real.log 2) / 2 := by
    unfold zeroSumPart12 nUpper
    rw [hlog_div1, hlog_div2, hlog_mul2]
  have hp3 : zeroSumPart3 q U =
      (3 / (2 * Real.pi)) * (Real.log (q : ℝ) - K + Real.log U + 1 / 2) +
      (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 * (Real.log U + 1 / 3)) / U := by
    unfold zeroSumPart3
    rw [hlog_div2]
  have hpart3_div : (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 * (Real.log U + 1 / 3)) / U ≤
      (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 / 3) / 10000 + (0.35 / 10000) * Real.log U := by
    have ha : 0 ≤ 0.35 * Real.log (q : ℝ) + 6.5 + 0.35 / 3 := by linarith
    have hb : 0 ≤ 0.35 * Real.log U := by linarith
    calc (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 * (Real.log U + 1 / 3)) / U
        = (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 / 3) / U + (0.35 * Real.log U) / U := by ring
      _ ≤ (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 / 3) / 10000 + (0.35 * Real.log U) / 10000 :=
          (add_le_add (hdiv_10k _ ha) (hdiv_10k _ hb))
      _ = _ := by ring
  have hpi_alg :
      1.5 * ((2 / Real.pi) * (Real.log (q : ℝ) + Real.log 2 - K)) +
      (1 / Real.pi) * ((Real.log (q : ℝ) - K) * (Real.log U - Real.log 2) + ((Real.log U) ^ 2 - (Real.log 2) ^ 2) / 2) +
      (3 / (2 * Real.pi)) * (Real.log (q : ℝ) - K + Real.log U + 1 / 2) =
      (1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) +
        (1 / Real.pi) * (-(K - 1.5) * Real.log U) +
        (1 / Real.pi) * ((4.5 - Real.log 2) * Real.log (q : ℝ)) +
        (1 / Real.pi) * (3 * (Real.log 2 - K) + K * Real.log 2 - (Real.log 2) ^ 2 / 2 + 1.5 * (0.5 - K)) := by
    ring
  have hlinU : (1 / Real.pi) * (-(K - 1.5) * Real.log U) + (0.35 / 10000) * Real.log U ≤ -0.4257 * Real.log U := by
    have hK15 : 1.3377 ≤ K - 1.5 := by linarith
    have h1 : (1.3377 : ℝ) / 3.1416 ≤ (K - 1.5) / Real.pi := by
      calc (1.3377 : ℝ) / 3.1416 ≤ (K - 1.5) / 3.1416 := by gcongr
        _ ≤ (K - 1.5) / Real.pi := div_le_div_of_nonneg_left (by linarith) Real.pi_pos hpi_hi
    have h2 : (1 / Real.pi) * (-(K - 1.5)) + 0.35 / 10000 ≤ -0.4257 := by
      have : (K - 1.5) / Real.pi = (1 / Real.pi) * (K - 1.5) := by ring
      linarith
    calc (1 / Real.pi) * (-(K - 1.5) * Real.log U) + (0.35 / 10000) * Real.log U
        = ((1 / Real.pi) * (-(K - 1.5)) + 0.35 / 10000) * Real.log U := by ring
      _ ≤ -0.4257 * Real.log U := mul_le_mul_of_nonneg_right h2 hlogU_nn
  have hlinD : (1 / Real.pi) * ((4.5 - Real.log 2) * Real.log (q : ℝ)) +
      (1.5 * 0.35 + 0.35 / 2 + 0.35 / 10000) * Real.log (q : ℝ) ≤ 1.9119 * Real.log (q : ℝ) := by
    have hnum : 4.5 - Real.log 2 ≤ 4.5 - 0.693147 := by linarith
    have h1 : (1 / Real.pi) * (4.5 - Real.log 2) ≤ (4.5 - 0.693147) / 3.1415 := by
      calc (1 / Real.pi) * (4.5 - Real.log 2) ≤ (1 / Real.pi) * (4.5 - 0.693147) :=
            mul_le_mul_of_nonneg_left hnum (by positivity)
        _ ≤ (1 / 3.1415) * (4.5 - 0.693147) := mul_le_mul_of_nonneg_right hinv_pi_hi (by norm_num)
        _ = (4.5 - 0.693147) / 3.1415 := by ring
    have h2 : (1 / Real.pi) * (4.5 - Real.log 2) + (1.5 * 0.35 + 0.35 / 2 + 0.35 / 10000) ≤ 1.9119 := by linarith
    calc (1 / Real.pi) * ((4.5 - Real.log 2) * Real.log (q : ℝ)) +
          (1.5 * 0.35 + 0.35 / 2 + 0.35 / 10000) * Real.log (q : ℝ)
        = ((1 / Real.pi) * (4.5 - Real.log 2) + (1.5 * 0.35 + 0.35 / 2 + 0.35 / 10000)) * Real.log (q : ℝ) := by ring
      _ ≤ 1.9119 * Real.log (q : ℝ) := mul_le_mul_of_nonneg_right h2 hDq_nn
  have hconst_bnd :
      (1 / Real.pi) * (3 * (Real.log 2 - K) + K * Real.log 2 - (Real.log 2) ^ 2 / 2 + 1.5 * (0.5 - K)) +
      (1.5 * (0.35 * Real.log 2 + 6.5) + 6.5 / 2 + 0.35 * (1 + Real.log 2) / 2 + (6.5 + 0.35 / 3) / 10000) ≤ 11.047 := by
    change 2.8377 ≤ K at hK_lo
    change K ≤ 2.8380 at hK_hi
    have hl2_sq : (0.693147 : ℝ) ^ 2 ≤ (Real.log 2) ^ 2 := by nlinarith only [hl2_lo]
    have hKmul : K * Real.log 2 ≤ 2.8380 * 0.693148 := by nlinarith only [hK_lo, hK_hi, hl2_lo, hl2_hi]
    have hneg_val : 3 * (Real.log 2 - K) + K * Real.log 2 - (Real.log 2) ^ 2 / 2 + 1.5 * (0.5 - K) ≤ -8.213 := by
      linarith only [hl2_lo, hl2_hi, hK_lo, hK_hi, hl2_sq, hKmul]
    have hdiv_pi : (1 / Real.pi) * (3 * (Real.log 2 - K) + K * Real.log 2 - (Real.log 2) ^ 2 / 2 + 1.5 * (0.5 - K)) ≤
        -8.213 / 3.1416 := by
      calc _ ≤ (1 / Real.pi) * (-8.213) := mul_le_mul_of_nonneg_left hneg_val (by positivity)
        _ ≤ (1 / 3.1416) * (-8.213) := by nlinarith only [hinv_pi_lo]
        _ = -8.213 / 3.1416 := by ring
    linarith only [hdiv_pi, hl2_hi]
  linarith only [hp12, hp3, hpart3_div, hpi_alg, hlinU, hlinD, hconst_bnd]

private lemma primitiveCharacter_smooth_bound_10000 (hGRH : GRHHyp) {q d : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    (hqm : q ≤ qmaxNat d) (hqm2 : 2 ≤ qmaxNat d) (hqm_le_d : qmaxNat d ≤ d)
    (χq : DirichletCharacter ℂ q) (hχq : χq.IsPrimitive) {x y δ : ℝ}
    (hx : 340000 ≤ x) (hd_lt : (d : ℝ) < Real.sqrt x)
    (hδ_lo : 2 / Real.sqrt x ≤ δ) (hδ18 : δ ≤ 1 / 18) (hU10k : 10000 ≤ 2 / δ)
    (hy_lo : x * Real.exp (-δ) ≤ y) (hy_hi : y ≤ x * Real.exp δ) :
    ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q)‖ ≤
      Real.sqrt y * (1 + δ ^ 2 / 8) *
        ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (q : ℝ) * Real.log (2 / δ)) -
          0.4257 * Real.log (2 / δ) + 1.9119 * Real.log (q : ℝ) + 11.049) +
      ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
        5 * (Real.log x + 2 * δ)) := by
  have hx0 : 0 < x := by linarith only [hx]
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have hδ12 : δ ≤ 1 / 2 := hδ18.trans (by norm_num)
  have hU36 : 36 ≤ 2 / δ := by linarith only [hU10k]
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_lo
  have hexp_neg : 1 - δ ≤ Real.exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
  have hy2 : 2 ≤ y := by
    have : 17 / 18 ≤ Real.exp (-δ) := by linarith only [hexp_neg, hδ18]
    nlinarith only [this, hy_lo, hx]
  let T : ℝ := x ^ 2
  have hT2 : 2 ≤ T := by dsimp [T]; nlinarith only [hx]
  obtain ⟨Z, hZ_mem, hZ_bnd⟩ := smoothed_explicit_sharp hGRH hq2 hqm χq hχq hy2 hδ0 hδ12 hT2
  have hlog_y_ub : Real.log y + δ - 1 / 8 ≤ Real.log x + 2 * δ := by
    have : Real.log y ≤ Real.log x + δ := by
      calc Real.log y ≤ Real.log (x * Real.exp δ) := Real.log_le_log hy_pos hy_hi
        _ = Real.log x + δ := by rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith only [this, hδ0]
  have hlow_ub := zeroSum_bound_8 hqm2
  have hq_le_x : (q : ℝ) ≤ x := by
    have hqd : (q : ℝ) ≤ (d : ℝ) := by exact_mod_cast (hqm.trans hqm_le_d)
    have hsx_le_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith only [hx]⟩
    linarith only [hqd, hd_lt, hsx_le_x]
  have hgm_tail := primitiveCharacter_gm_tail (by omega : 1 ≤ q) hx hq_le_x hδ0 hδ_lo hδ18 hy_pos hy_hi
  let U := 2 / δ
  have hU_le_sx : U ≤ Real.sqrt x := by
    dsimp [U]; rw [div_le_iff₀ hδ0]
    have := (div_le_iff₀ (Real.sqrt_pos.mpr hx0)).mp hδ_lo
    linarith only [this]
  have hUT : U ≤ T := by
    have hsx_le_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith only [hx]⟩
    have hx_le_T : x ≤ T := by dsimp [T]; nlinarith only [hx]
    exact hU_le_sx.trans (hsx_le_x.trans hx_le_T)
  let w : ℂ → ℝ := fun z =>
    ‖((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖
  have hre_Z : ∀ ρ ∈ Z, ρ.re = 1 / 2 := fun ρ hρ => by
    rcases (hZ_mem ρ).mp hρ with ⟨h0, h1, _, hzero⟩
    exact zero_re_eq_half hGRH χq hχq h0 h1 hzero
  have hw_eq : ∀ ρ ∈ Z, w ρ =
      Real.sqrt y * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖) := by
    intro ρ hρ
    have hyz := norm_cpow_of_re_eq_half hy_pos (hre_Z ρ hρ)
    dsimp [w]; rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, hyz]; ring
  let w0 : ℂ → ℝ := fun ρ => (analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
  have hw1 : ∀ ρ ∈ Z, |ρ.im| ≤ 2 →
      w0 ρ ≤ (1 + δ ^ 2 / 32) * (2 * (analyticOrderNatAt χq.LFunction ρ : ℝ)) := by
    intro ρ hρ _
    have hre := hre_Z ρ hρ
    have hm := (mellinKernel_bound_half hδ0 hδ12 hre).1
    have hnorm := half_le_norm_of_re_eq_half hre
    have hinv : 1 / ‖ρ‖ ≤ 2 := by rw [div_le_iff₀ (by linarith only [hnorm])]; linarith only [hnorm]
    dsimp [w0]
    calc (analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
        = ‖mellinKernel δ ρ‖ * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * (1 / ‖ρ‖)) := by ring
      _ ≤ (1 + δ ^ 2 / 32) * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * 2) := by gcongr
      _ = (1 + δ ^ 2 / 32) * (2 * (analyticOrderNatAt χq.LFunction ρ : ℝ)) := by ring
  have hw2 : ∀ ρ ∈ Z, 2 < |ρ.im| → |ρ.im| ≤ U →
      w0 ρ ≤ (1 + δ ^ 2 / 32) * ((analyticOrderNatAt χq.LFunction ρ : ℝ) / |ρ.im|) := by
    intro ρ hρ h2 _
    have hre := hre_Z ρ hρ
    have hm := (mellinKernel_bound_half hδ0 hδ12 hre).1
    have hnorm : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
    have hinv : 1 / ‖ρ‖ ≤ 1 / |ρ.im| := one_div_le_one_div_of_le (by linarith only [h2]) hnorm
    dsimp [w0]
    calc (analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
        = ‖mellinKernel δ ρ‖ * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * (1 / ‖ρ‖)) := by ring
      _ ≤ (1 + δ ^ 2 / 32) * ((analyticOrderNatAt χq.LFunction ρ : ℝ) * (1 / |ρ.im|)) := by gcongr
      _ = (1 + δ ^ 2 / 32) * ((analyticOrderNatAt χq.LFunction ρ : ℝ) / |ρ.im|) := by ring
  have hw3 : ∀ ρ ∈ Z, U < |ρ.im| → |ρ.im| ≤ T →
      w0 ρ ≤ (1 + δ ^ 2 / 8) * (U ^ 2 * (analyticOrderNatAt χq.LFunction ρ : ℝ) / |ρ.im| ^ 3) := by
    intro ρ hρ hU' _
    have hre := hre_Z ρ hρ
    have him : 0 < |ρ.im| := by linarith only [hU', hU36]
    have hm := (mellinKernel_bound_half hδ0 hδ12 hre).2 him
    have hnorm : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
    have hUeq : 4 / δ ^ 2 = U ^ 2 := by dsimp [U]; ring
    have h_ub : 4 * (1 + δ ^ 2 / 8) / (δ ^ 2 * ‖ρ‖ ^ 2) ≤ (1 + δ ^ 2 / 8) * U ^ 2 / |ρ.im| ^ 2 := by
      have h1 : 4 * (1 + δ ^ 2 / 8) / (δ ^ 2 * ‖ρ‖ ^ 2) = (1 + δ ^ 2 / 8) * U ^ 2 / ‖ρ‖ ^ 2 := by rw [← hUeq]; ring
      rw [h1]; gcongr
    have hm' : ‖mellinKernel δ ρ‖ ≤ (1 + δ ^ 2 / 8) * U ^ 2 / |ρ.im| ^ 2 := hm.trans h_ub
    have hinv : 1 / ‖ρ‖ ≤ 1 / |ρ.im| := one_div_le_one_div_of_le him hnorm
    dsimp [w0]
    calc (analyticOrderNatAt χq.LFunction ρ : ℝ) * ‖mellinKernel δ ρ‖ / ‖ρ‖
        = ‖mellinKernel δ ρ‖ * (1 / ‖ρ‖) * (analyticOrderNatAt χq.LFunction ρ : ℝ) := by ring
      _ ≤ ((1 + δ ^ 2 / 8) * U ^ 2 / |ρ.im| ^ 2) * (1 / |ρ.im|) * (analyticOrderNatAt χq.LFunction ρ : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hm' hinv (by positivity) (by positivity)) (Nat.cast_nonneg _)
      _ = (1 + δ ^ 2 / 8) * (U ^ 2 * (analyticOrderNatAt χq.LFunction ρ : ℝ) / |ρ.im| ^ 3) := by ring
  have hCmCt : 1 + δ ^ 2 / 32 ≤ 1 + δ ^ 2 / 8 := by linarith only [sq_nonneg δ]
  have hzsum := zero_sum_weight_bound hq2 le_rfl χq hχq (U := U) (T := T)
    (Cm := 1 + δ ^ 2 / 32) (Ct := 1 + δ ^ 2 / 8) (by linarith only [hU36]) hUT (by positivity) hCmCt Z hZ_mem w0 hw1 hw2 hw3
  have hztail_qm := primitiveCharacter_zero_tail (by omega : 1 ≤ qmaxNat d) hqm_le_d hx hd_lt hδ0 hδ_lo
  have hnq_le : nUpper q T ≤ nUpper (qmaxNat d) T := by
    unfold nUpper
    have hq0' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hqmR' : (q : ℝ) ≤ (qmaxNat d : ℝ) := by exact_mod_cast hqm
    have hTpos : 0 < T := by positivity
    have h1 : Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) ≤
        Real.log ((qmaxNat d : ℝ) * T / (2 * Real.pi * Real.exp 1)) :=
      Real.log_le_log (by positivity) (by gcongr)
    have h2 : Real.log ((q : ℝ) * T) ≤ Real.log ((qmaxNat d : ℝ) * T) :=
      Real.log_le_log (by positivity) (by gcongr)
    gcongr
  have hztail : U ^ 2 * nUpper q T / T ^ 3 ≤ 0.002 :=
    (show U ^ 2 * nUpper q T / T ^ 3 ≤ U ^ 2 * nUpper (qmaxNat d) T / T ^ 3 by gcongr).trans hztail_qm
  have h12_nn : 0 ≤ zeroSumPart12 q U := zeroSumPart12_nonneg hq2 hU36
  have hzb := zeroSum_bound_10000 hq2 hU10k
  have hzs_ub : (1 + δ ^ 2 / 32) * zeroSumPart12 q U +
      (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q T / T ^ 3) ≤
      (1 + δ ^ 2 / 8) * ((1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) -
        0.4257 * Real.log U + 1.9119 * Real.log (q : ℝ) + 11.049) := by
    have h1 : (1 + δ ^ 2 / 32) * zeroSumPart12 q U ≤ (1 + δ ^ 2 / 8) * zeroSumPart12 q U :=
      mul_le_mul_of_nonneg_right hCmCt h12_nn
    have h2 : (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q T / T ^ 3) ≤
        (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + 0.002) := by
      gcongr
    calc (1 + δ ^ 2 / 32) * zeroSumPart12 q U + (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q T / T ^ 3)
        ≤ (1 + δ ^ 2 / 8) * (zeroSumPart12 q U + zeroSumPart3 q U + 0.002) := by linarith only [h1, h2]
      _ ≤ (1 + δ ^ 2 / 8) * ((1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) -
            0.4257 * Real.log U + 1.9119 * Real.log (q : ℝ) + 11.049) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith only [hzb]
  have hzero_le : ‖∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖ ≤
      Real.sqrt y * (1 + δ ^ 2 / 8) *
        ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (q : ℝ) * Real.log (2 / δ)) -
          0.4257 * Real.log (2 / δ) + 1.9119 * Real.log (q : ℝ) + 11.049) := by
    calc ‖∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖
        ≤ ∑ z ∈ Z, w z := norm_sum_le _ _
      _ = Real.sqrt y * ∑ z ∈ Z, w0 z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ρ hρ => hw_eq ρ hρ
      _ ≤ Real.sqrt y * ((1 + δ ^ 2 / 32) * zeroSumPart12 q U +
            (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q T / T ^ 3)) :=
          mul_le_mul_of_nonneg_left hzsum (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt y * ((1 + δ ^ 2 / 8) * ((1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) -
            0.4257 * Real.log U + 1.9119 * Real.log (q : ℝ) + 11.049)) :=
          mul_le_mul_of_nonneg_left hzs_ub (Real.sqrt_nonneg _)
      _ = _ := by ring
  let S_prim := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
    ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q)
  let Zs := ∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z
  calc ‖S_prim‖
      = ‖(S_prim + Zs) - Zs‖ := by congr 1; ring
    _ ≤ ‖S_prim + Zs‖ + ‖Zs‖ := norm_sub_le _ _
    _ ≤ (0.002 + ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.01 + 5 * (Real.log x + 2 * δ))) +
          Real.sqrt y * (1 + δ ^ 2 / 8) *
            ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (q : ℝ) * Real.log (2 / δ)) -
              0.4257 * Real.log (2 / δ) + 1.9119 * Real.log (q : ℝ) + 11.049) := by
        have h2 : ‖S_prim + Zs‖ ≤ 0.002 + ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) +
            0.01 + 5 * (Real.log x + 2 * δ)) := by
          linarith only [hZ_bnd, hgm_tail, hlow_ub, hlog_y_ub]
        linarith only [h2, hzero_le]
    _ = _ := by ring

private lemma nonprincipal_smooth_bound_10000 (hGRH : GRHHyp) {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    (χ : DirichletCharacter ℂ d) (hχ1 : χ ≠ 1) {x y δ : ℝ}
    (hx : 340000 ≤ x) (hd_lt : (d : ℝ) < Real.sqrt x)
    (hδ_lo : 2 / Real.sqrt x ≤ δ) (hδ18 : δ ≤ 1 / 18) (hU10k : 10000 ≤ 2 / δ)
    (hy_lo : x * Real.exp (-δ) ≤ y) (hy_hi : y ≤ x * Real.exp δ) :
    ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ ≤
      Real.sqrt y * (1 + δ ^ 2 / 8) *
        (((1 / Real.pi) * Real.log (2 / δ) + 1.9119) * Real.log (χ.conductor : ℝ) +
          ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2) - 0.4257 * Real.log (2 / δ) + 11.049)) +
      ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
        5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)) := by
  have hx0 : 0 < x := by linarith
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have hexp_neg : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
  have hy2 : 2 ≤ y := by
    have : 17 / 18 ≤ Real.exp (-δ) := by linarith
    nlinarith
  set q := χ.conductor
  have hq2 : 2 ≤ q := two_le_conductor_of_ne_one χ hχ1
  have : NeZero q := ⟨by omega⟩
  have hqm : q ≤ qmaxNat d := conductor_le_qmaxNat hd χ
  have hqm2 : 2 ≤ qmaxNat d := hq2.trans hqm
  have hqm_le_d : qmaxNat d ≤ d := by
    unfold qmaxNat
    split_ifs <;> omega
  let χq := χ.primitiveCharacter
  have hχq : χq.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hagree : ∀ n : ℕ, Nat.Coprime n d → χ (n : ZMod d) = χq (n : ZMod q) := fun n hn => by
    dsimp [χq]; simpa using (χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime).symm
  have heuler := smoothed_euler_loss χ χq hagree hy2 hδ0
  have heuler_ub : (d.primeFactors.card : ℝ) * Real.log (Real.exp δ * y) ≤
      (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ) := by
    have hcard := card_primeFactors_le_log_div_log2 d (by omega)
    have hlog_y : Real.log (Real.exp δ * y) ≤ Real.log x + 2 * δ := by
      have hle : Real.exp δ * y ≤ x * Real.exp (2 * δ) := by
        calc Real.exp δ * y ≤ Real.exp δ * (x * Real.exp δ) := mul_le_mul_of_nonneg_left hy_hi (Real.exp_pos _).le
          _ = x * (Real.exp δ * Real.exp δ) := by ring
          _ = x * Real.exp (2 * δ) := by rw [← Real.exp_add, two_mul]
      calc Real.log (Real.exp δ * y) ≤ Real.log (x * Real.exp (2 * δ)) := Real.log_le_log (by positivity) hle
        _ = Real.log x + 2 * δ := by rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hlog_nn : 0 ≤ Real.log (Real.exp δ * y) := Real.log_nonneg (by
      have : 1 ≤ Real.exp δ := Real.one_le_exp hδ0.le
      nlinarith)
    exact mul_le_mul hcard hlog_y hlog_nn (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d)))
      (Real.log_pos (by norm_num)).le)
  have hprim := primitiveCharacter_smooth_bound_10000 hGRH hq2 hqm hqm2 hqm_le_d χq hχq hx hd_lt hδ_lo hδ18 hU10k hy_lo hy_hi
  let S_χ := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)
  let S_prim := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q)
  have htri : ‖S_χ‖ ≤ ‖S_χ - S_prim‖ + ‖S_prim‖ := by
    calc ‖S_χ‖ = ‖(S_χ - S_prim) + S_prim‖ := by ring_nf
      _ ≤ ‖S_χ - S_prim‖ + ‖S_prim‖ := norm_add_le _ _
  have h1 : ‖S_χ - S_prim‖ ≤ (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ) := heuler.trans heuler_ub
  have hring :
      (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (q : ℝ) * Real.log (2 / δ)) -
        0.4257 * Real.log (2 / δ) + 1.9119 * Real.log (q : ℝ) + 11.049 =
      ((1 / Real.pi) * Real.log (2 / δ) + 1.9119) * Real.log (q : ℝ) +
        ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2) - 0.4257 * Real.log (2 / δ) + 11.049) := by ring
  rw [hring] at hprim
  linarith only [htri, h1, hprim]

private lemma sum_log_conductor_two_div {d m1 m2 : ℕ} [NeZero d] (hd : 3 ≤ d)
    (hm1 : m1 ∣ d) (hm2 : m2 ∣ d) (hm1_pos : 1 ≤ m1) (hm2_pos : 1 ≤ m2)
    (hm2_le : m2 ≤ qmaxNat d) :
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
      Real.log (χ.conductor : ℝ) ≤
      ((m1.totient : ℝ) - 1) * Real.log (m1 : ℝ) +
      ((m2.totient : ℝ) - ((m1.gcd m2).totient : ℝ)) * Real.log (m2 : ℝ) +
      ((d.totient : ℝ) - (m1.totient : ℝ) - (m2.totient : ℝ) + ((m1.gcd m2).totient : ℝ)) *
        Real.log (qmaxNat d : ℝ) := by
  classical
  have : NeZero m1 := ⟨by omega⟩
  have : NeZero m2 := ⟨by omega⟩
  set g := m1.gcd m2
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left m2 (by omega)
  have : NeZero g := ⟨by omega⟩
  have hg_dvd : g ∣ d := (Nat.gcd_dvd_left m1 m2).trans hm1
  let U : Finset (DirichletCharacter ℂ d) := Finset.univ.filter (fun χ => χ ≠ 1)
  let S1 : Finset (DirichletCharacter ℂ d) := Finset.univ.image (DirichletCharacter.changeLevel hm1)
  let S2 : Finset (DirichletCharacter ℂ d) := Finset.univ.image (DirichletCharacter.changeLevel hm2)
  let Sg : Finset (DirichletCharacter ℂ d) := Finset.univ.image (DirichletCharacter.changeLevel hg_dvd)
  have hcard_S1 : S1.card = m1.totient := by
    rw [Finset.card_image_of_injective _ (DirichletCharacter.changeLevel_injective hm1),
      Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hcard_S2 : S2.card = m2.totient := by
    rw [Finset.card_image_of_injective _ (DirichletCharacter.changeLevel_injective hm2),
      Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hcard_Sg : Sg.card = g.totient := by
    rw [Finset.card_image_of_injective _ (DirichletCharacter.changeLevel_injective hg_dvd),
      Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hcard_U : U.card + 1 = d.totient := by
    have hc1 := Finset.card_filter_add_card_filter_not (fun χ : DirichletCharacter ℂ d => χ ≠ 1) (s := Finset.univ)
    have heq1 : (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => ¬ χ ≠ 1)) = {1} := by ext χ; simp
    rw [heq1, Finset.card_singleton] at hc1
    have hcard_univ : (Finset.univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    change U.card + 1 = (Finset.univ : Finset (DirichletCharacter ℂ d)).card at hc1
    omega
  have h1_S1 : (1 : DirichletCharacter ℂ d) ∈ S1 :=
    Finset.mem_image.mpr ⟨1, Finset.mem_univ _, DirichletCharacter.changeLevel_one hm1⟩
  have hcond_S1 : ∀ χ ∈ S1, χ.conductor ∣ m1 := by
    intro χ hχ
    obtain ⟨ψ, _, rfl⟩ := Finset.mem_image.mp hχ
    rw [ψ.conductor_changeLevel hm1]
    exact DirichletCharacter.conductor_dvd_level ψ
  have hcond_S2 : ∀ χ ∈ S2, χ.conductor ∣ m2 := by
    intro χ hχ
    obtain ⟨ψ, _, rfl⟩ := Finset.mem_image.mp hχ
    rw [ψ.conductor_changeLevel hm2]
    exact DirichletCharacter.conductor_dvd_level ψ
  have hinter_sub : S1 ∩ S2 ⊆ Sg := by
    intro χ hχ
    rw [Finset.mem_inter] at hχ
    have hdvd_g : χ.conductor ∣ g := Nat.dvd_gcd (hcond_S1 χ hχ.1) (hcond_S2 χ hχ.2)
    have hmem : g ∈ χ.conductorSet := (DirichletCharacter.mem_conductorSet_iff_conductor_dvd χ hg_dvd).mpr hdvd_g
    obtain ⟨_, ψ, hψ⟩ := hmem
    exact Finset.mem_image.mpr ⟨ψ, Finset.mem_univ _, hψ.symm⟩
  let A : Finset (DirichletCharacter ℂ d) := S1.erase 1
  let B : Finset (DirichletCharacter ℂ d) := S2 \ S1
  let C : Finset (DirichletCharacter ℂ d) := U \ (A ∪ B)
  have hA_sub : A ⊆ U := by
    intro χ hχ
    simp only [U, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hχ ⊢
    exact hχ.1
  have hB_sub : B ⊆ U := by
    intro χ hχ
    simp only [U, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at hχ ⊢
    intro h1
    exact hχ.2 (h1 ▸ h1_S1)
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro χ hA hB
    exact (Finset.mem_sdiff.mp hB).2 (Finset.mem_erase.mp hA).2
  have hABC_disj : Disjoint (A ∪ B) C := disjoint_sdiff_self_right
  have hU_eq : U = A ∪ B ∪ C := by
    have hsub : A ∪ B ⊆ U := Finset.union_subset hA_sub hB_sub
    exact (Finset.union_sdiff_of_subset hsub).symm
  have hsum_split : ∑ χ ∈ U, Real.log (χ.conductor : ℝ) =
      (∑ χ ∈ A, Real.log (χ.conductor : ℝ)) +
      (∑ χ ∈ B, Real.log (χ.conductor : ℝ)) +
      (∑ χ ∈ C, Real.log (χ.conductor : ℝ)) := by
    nth_rw 1 [hU_eq]
    rw [Finset.sum_union hABC_disj, Finset.sum_union hAB_disj]
  have hsum_A : ∑ χ ∈ A, Real.log (χ.conductor : ℝ) ≤ (A.card : ℝ) * Real.log (m1 : ℝ) := by
    calc ∑ χ ∈ A, Real.log (χ.conductor : ℝ)
        ≤ ∑ _χ ∈ A, Real.log (m1 : ℝ) := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          have hpos : (0 : ℝ) < (χ.conductor : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
          have hle : (χ.conductor : ℝ) ≤ (m1 : ℝ) := by
            exact_mod_cast Nat.le_of_dvd (by omega) (hcond_S1 χ (Finset.mem_erase.mp hχ).2)
          exact Real.log_le_log hpos hle
      _ = (A.card : ℝ) * Real.log (m1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_B : ∑ χ ∈ B, Real.log (χ.conductor : ℝ) ≤ (B.card : ℝ) * Real.log (m2 : ℝ) := by
    calc ∑ χ ∈ B, Real.log (χ.conductor : ℝ)
        ≤ ∑ _χ ∈ B, Real.log (m2 : ℝ) := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          have hpos : (0 : ℝ) < (χ.conductor : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
          have hle : (χ.conductor : ℝ) ≤ (m2 : ℝ) := by
            exact_mod_cast Nat.le_of_dvd (by omega) (hcond_S2 χ (Finset.mem_sdiff.mp hχ).1)
          exact Real.log_le_log hpos hle
      _ = (B.card : ℝ) * Real.log (m2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_C : ∑ χ ∈ C, Real.log (χ.conductor : ℝ) ≤ (C.card : ℝ) * Real.log (qmaxNat d : ℝ) := by
    calc ∑ χ ∈ C, Real.log (χ.conductor : ℝ)
        ≤ ∑ _χ ∈ C, Real.log (qmaxNat d : ℝ) := by
          refine Finset.sum_le_sum fun χ _ => ?_
          have hpos : (0 : ℝ) < (χ.conductor : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
          have hle : (χ.conductor : ℝ) ≤ (qmaxNat d : ℝ) := by exact_mod_cast conductor_le_qmaxNat hd χ
          exact Real.log_le_log hpos hle
      _ = (C.card : ℝ) * Real.log (qmaxNat d : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_A : A.card + 1 = m1.totient := by
    rw [← hcard_S1]; exact Finset.card_erase_add_one h1_S1
  have hcard_B_ge : m2.totient ≤ B.card + g.totient := by
    have h1 : B.card + (S2 ∩ S1).card = S2.card := Finset.card_sdiff_add_card_inter S2 S1
    have h2 : (S2 ∩ S1).card ≤ Sg.card := by
      rw [Finset.inter_comm]; exact Finset.card_le_card hinter_sub
    omega
  have hcard_U_eq : U.card = A.card + B.card + C.card := by
    nth_rw 1 [hU_eq]
    rw [Finset.card_union_of_disjoint hABC_disj, Finset.card_union_of_disjoint hAB_disj]
  have hA_R : (A.card : ℝ) = (m1.totient : ℝ) - 1 := by
    have h : ((A.card + 1 : ℕ) : ℝ) = (m1.totient : ℝ) := by exact_mod_cast hcard_A
    push_cast at h; linarith
  have hBC_R : (B.card : ℝ) + (C.card : ℝ) = (d.totient : ℝ) - (m1.totient : ℝ) := by
    have h : ((A.card + B.card + C.card + 1 : ℕ) : ℝ) = (d.totient : ℝ) := by
      exact_mod_cast (show A.card + B.card + C.card + 1 = d.totient by omega)
    push_cast at h; linarith
  have hB_ge_R : (m2.totient : ℝ) - (g.totient : ℝ) ≤ (B.card : ℝ) := by
    have h : (m2.totient : ℝ) ≤ ((B.card + g.totient : ℕ) : ℝ) := by exact_mod_cast hcard_B_ge
    push_cast at h; linarith
  have hΔ_nn : 0 ≤ Real.log (qmaxNat d : ℝ) - Real.log (m2 : ℝ) := by
    have hm20 : (0 : ℝ) < (m2 : ℝ) := by exact_mod_cast hm2_pos
    have hle : (m2 : ℝ) ≤ (qmaxNat d : ℝ) := by exact_mod_cast hm2_le
    linarith [Real.log_le_log hm20 hle]
  have hB_swap : ((m2.totient : ℝ) - (g.totient : ℝ)) * (Real.log (qmaxNat d : ℝ) - Real.log (m2 : ℝ)) ≤
      (B.card : ℝ) * (Real.log (qmaxNat d : ℝ) - Real.log (m2 : ℝ)) :=
    mul_le_mul_of_nonneg_right hB_ge_R hΔ_nn
  have hBC_comb : (B.card : ℝ) * Real.log (m2 : ℝ) + (C.card : ℝ) * Real.log (qmaxNat d : ℝ) ≤
      ((m2.totient : ℝ) - (g.totient : ℝ)) * Real.log (m2 : ℝ) +
      ((d.totient : ℝ) - (m1.totient : ℝ) - (m2.totient : ℝ) + (g.totient : ℝ)) * Real.log (qmaxNat d : ℝ) := by
    have hC_eq : (C.card : ℝ) = (d.totient : ℝ) - (m1.totient : ℝ) - (B.card : ℝ) := by linarith
    rw [hC_eq]
    nlinarith only [hB_swap]
  have hA_eq : (A.card : ℝ) * Real.log (m1 : ℝ) = ((m1.totient : ℝ) - 1) * Real.log (m1 : ℝ) := by
    rw [hA_R]
  linarith only [hsum_split, hsum_A, hsum_B, hsum_C, hA_eq, hBC_comb]

private lemma psiAP_lower_of_avg_cond (hGRH : GRHHyp) {d a : ℕ} (hd : 3 ≤ d) (ha : Nat.Coprime a d)
    {x c D_hi : ℝ} (hx : 1000000000000 ≤ x) (hd_lt : (d : ℝ) < Real.sqrt x)
    (hc_lo : 2 ≤ c) (hc_hi : c ≤ 110) (hD_nn : 0 ≤ D_hi)
    (hD_avg : ∀ [NeZero d],
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
        Real.log (χ.conductor : ℝ) ≤ ((d.totient : ℝ) - 1) * D_hi) :
    let δ : ℝ := c / Real.sqrt x
    let p123 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + D_hi * Real.log (2 / δ)) -
      0.4257 * Real.log (2 / δ) + 1.9119 * D_hi + 11.049
    let extra : ℝ := (3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
      5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)
    let φ : ℝ := (d.totient : ℝ)
    let err_lo : ℝ := ((φ - 1) / φ) * ((1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt x) +
      (1 / φ) * (Real.log x) ^ 2 / (8 * Real.pi) +
      (1 / φ) * (Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x +
      c / φ
    x / φ - psiAP x d a ≤ Real.sqrt x * err_lo := by
  have : NeZero d := ⟨by omega⟩
  intro δ p123 extra φ err_lo
  have hx340 : 340000 ≤ x := by linarith only [hx]
  have hx0 : 0 < x := by linarith only [hx]
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsx_ge : (1000000 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hφ2 : (2 : ℝ) ≤ φ := by dsimp [φ]; exact_mod_cast totient_ge_two_of_three_le hd
  have hφpos : 0 < φ := by linarith only [hφ2]
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_lo : 2 / Real.sqrt x ≤ δ := by dsimp [δ]; gcongr
  have hδ_ub : δ ≤ 110 / 1000000 := by
    dsimp [δ]
    calc c / Real.sqrt x ≤ 110 / Real.sqrt x := by gcongr
      _ ≤ 110 / 1000000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_ge
  have hδ18 : δ ≤ 1 / 18 := hδ_ub.trans (by norm_num)
  have hU10k : 10000 ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; linarith only [hδ_ub]
  have hsw_lo := (smoothPhi_ap_sandwich (by linarith only [hx] : 2 ≤ x) hδ0 d a).1
  obtain ⟨y, hy_def⟩ : ∃ y : ℝ, y = x * Real.exp (-δ) := ⟨_, rfl⟩
  have hy_pos : 0 < y := by rw [hy_def]; positivity
  have hyl : x * Real.exp (-δ) ≤ y := hy_def.symm.le
  have hyh : y ≤ x * Real.exp δ := by rw [hy_def]; gcongr; linarith only [hδ0]
  have hsy_sq : Real.sqrt y = Real.sqrt x * Real.exp (-δ / 2) := by
    rw [hy_def, Real.sqrt_mul hx0.le]
    congr 1
    refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
    rw [← Real.exp_add]; ring_nf
  have hsy_le : Real.sqrt y ≤ Real.sqrt x := by
    rw [hsy_sq]
    exact mul_le_of_le_one_right hsx_pos.le (Real.exp_le_one_iff.mpr (by linarith only [hδ0]))
  have hcards : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)).card : ℝ) = φ - 1 := by
    classical
    have hc1 := Finset.card_filter_add_card_filter_not (fun χ : DirichletCharacter ℂ d => χ ≠ 1) (s := Finset.univ)
    have heq1 : (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => ¬ χ ≠ 1)) = {1} := by ext χ; simp
    rw [heq1, Finset.card_singleton] at hc1
    have hcard_univ : (Finset.univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    have hsub : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)).card : ℕ) + 1 = d.totient := by omega
    have hsubR : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)).card : ℝ) + 1 = φ := by
      dsimp [φ]; exact_mod_cast hsub
    linarith only [hsubR]
  let S_ap := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
    if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) else (0 : ℝ)
  let S_princ := (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
    ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
      (1 : DirichletCharacter ℂ d) (n : ZMod d)).re
  have horth := smooth_orthogonality (d := d) ha y δ
  have hS_ap_re : (φ * S_ap : ℝ) = ((d.totient : ℂ) *
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        if Nat.ModEq d n a then
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ)
        else 0)).re := by
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun n _ => ?_; split_ifs <;> simp
  have hsplit_char :
      ∑ χ : DirichletCharacter ℂ d, χ (a : ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d) =
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
          (1 : DirichletCharacter ℂ d) (n : ZMod d)) +
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), χ (a : ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d) := by
    classical
    have ha1 : (1 : DirichletCharacter ℂ d) (a : ZMod d)⁻¹ = 1 := by
      have hu : IsUnit (a : ZMod d)⁻¹ := by
        obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a d).mpr ha
        rw [← hu, ZMod.inv_coe_unit]; exact (u⁻¹).isUnit
      exact MulChar.one_apply hu
    have h1 := Finset.add_sum_erase Finset.univ (fun χ : DirichletCharacter ℂ d => χ (a : ZMod d)⁻¹ *
      ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d))
      (Finset.mem_univ 1)
    have heq_f : Finset.univ.erase (1 : DirichletCharacter ℂ d) =
        Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1) := by ext χ; simp
    rw [← h1, ha1, one_mul, heq_f]
  have hdiff_eq : S_princ - φ * S_ap =
      -(∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), χ (a : ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)).re := by
    rw [hS_ap_re, horth, hsplit_char, Complex.add_re]; dsimp [S_princ]; ring
  have hlogU_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by linarith only [hU10k])
  have hcoeff_nn : 0 ≤ Real.sqrt y * (1 + δ ^ 2 / 8) * ((1 / Real.pi) * Real.log (2 / δ) + 1.9119) := by
    positivity
  let K0 : ℝ := Real.sqrt y * (1 + δ ^ 2 / 8) *
    ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2) - 0.4257 * Real.log (2 / δ) + 11.049) + extra
  let K1 : ℝ := Real.sqrt y * (1 + δ ^ 2 / 8) * ((1 / Real.pi) * Real.log (2 / δ) + 1.9119)
  have ho : S_princ - φ * S_ap ≤ (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) := by
    rw [hdiff_eq]
    calc -(∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), χ (a : ZMod d)⁻¹ *
          ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
            ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)).re
        ≤ |(∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), χ (a : ZMod d)⁻¹ *
            ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
              ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)).re| :=
          neg_le_abs _
      _ ≤ ‖∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), χ (a : ZMod d)⁻¹ *
            ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
              ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
            ‖χ (a : ZMod d)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
              ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
            (K1 * Real.log (χ.conductor : ℝ) + K0) := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          have hχ1 : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
          rw [norm_mul]
          have h1 : ‖χ (a : ZMod d)⁻¹‖ *
              ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
                ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ ≤
              ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
                ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ :=
            mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one (a : ZMod d)⁻¹)
          have h2 := nonprincipal_smooth_bound_10000 hGRH hd χ hχ1 hx340 hd_lt hδ_lo hδ18 hU10k hyl hyh
          exact h1.trans (h2.trans_eq (by dsimp [K0, K1]; ring))
      _ = K1 * (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
            Real.log (χ.conductor : ℝ)) + (φ - 1) * K0 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcards]
      _ ≤ K1 * ((φ - 1) * D_hi) + (φ - 1) * K0 :=
          (add_le_add (mul_le_mul_of_nonneg_left hD_avg hcoeff_nn) le_rfl)
      _ = (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) := by
          dsimp [K0, K1, p123]; ring
  have hp123_nn : 0 ≤ p123 := by
    dsimp [p123]
    have hpi4 : Real.pi ≤ 4 := Real.pi_lt_d4.le.trans (by norm_num)
    have hinv4 : (1 / 4 : ℝ) ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos hpi4
    have hquad : (Real.log (2 / δ)) ^ 2 / 8 ≤
        (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + D_hi * Real.log (2 / δ)) := by
      have h1 : (Real.log (2 / δ)) ^ 2 / 2 ≤ (Real.log (2 / δ)) ^ 2 / 2 + D_hi * Real.log (2 / δ) := by
        linarith only [mul_nonneg hD_nn hlogU_nn]
      calc (Real.log (2 / δ)) ^ 2 / 8 = (1 / 4 : ℝ) * ((Real.log (2 / δ)) ^ 2 / 2) := by ring
        _ ≤ (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + D_hi * Real.log (2 / δ)) :=
            mul_le_mul hinv4 h1 (by positivity) (by positivity)
    have hsq : 0 ≤ (Real.log (2 / δ) - 1.7028) ^ 2 := sq_nonneg _
    nlinarith only [hquad, hsq, hD_nn]
  have hnonp_le : Real.sqrt y * (1 + δ ^ 2 / 8) * p123 ≤ Real.sqrt x * (1 + δ ^ 2 / 8) * p123 := by
    have hfac_nn : 0 ≤ (1 + δ ^ 2 / 8) * p123 := mul_nonneg (by positivity) hp123_nn
    calc Real.sqrt y * (1 + δ ^ 2 / 8) * p123 = Real.sqrt y * ((1 + δ ^ 2 / 8) * p123) := by ring
      _ ≤ Real.sqrt x * ((1 + δ ^ 2 / 8) * p123) := mul_le_mul_of_nonneg_right hsy_le hfac_nn
      _ = Real.sqrt x * (1 + δ ^ 2 / 8) * p123 := by ring
  have hylo : 73.2 ≤ y * Real.exp (-δ) := by
    have heq : y * Real.exp (-δ) = x * Real.exp (-2 * δ) := by
      rw [hy_def, mul_assoc, ← Real.exp_add]; ring_nf
    have h1 : 1 - 2 * δ ≤ Real.exp (-2 * δ) := by linarith only [Real.add_one_le_exp (-2 * δ)]
    rw [heq]; nlinarith only [h1, hδ0, hδ18, hx]
  have hprinc := (smooth_principal_avg_bounds hGRH hd hylo hδ0).1
  have hyexp_x : y * Real.exp δ = x := by
    rw [hy_def, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hlog_ey : Real.log (Real.exp δ * y) = Real.log x := by rw [mul_comm, hyexp_x]
  conv at hprinc => lhs; rw [hyexp_x, hlog_ey]
  have hsinh1 : 1 ≤ ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 := by
    have heq : (Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ =
        (Real.exp (δ / 2) - Real.exp (-(δ / 2))) / (2 * (δ / 2)) := by ring
    rw [heq]; exact sinh_div_sq_ge_one (by positivity)
  have hmain_lo : y ≤ y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 :=
    le_mul_of_one_le_right hy_pos.le hsinh1
  have hx_sub_y : x - y ≤ Real.sqrt x * c := by
    have h1 : 1 - Real.exp (-δ) ≤ δ := one_sub_exp_neg_le_of_nonneg
    calc x - y = x * (1 - Real.exp (-δ)) := by rw [hy_def]; ring
      _ ≤ x * δ := mul_le_mul_of_nonneg_left h1 hx0.le
      _ = (Real.sqrt x * Real.sqrt x) * (c / Real.sqrt x) := by rw [Real.mul_self_sqrt hx0.le]
      _ = Real.sqrt x * c := by field_simp [hsx_pos.ne']
  have hcard_le : (d.primeFactors.card : ℝ) * Real.log x ≤ (Real.log (d : ℝ) / Real.log 2) * Real.log x :=
    mul_le_mul_of_nonneg_right (card_primeFactors_le_log_div_log2 d (by omega))
      (Real.log_nonneg (by linarith only [hx]))
  have hsw' : S_ap ≤ psiAP x d a := by
    simpa only [S_ap, ← hy_def] using hsw_lo
  have hnonp_mul : (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) ≤
      (φ - 1) * (Real.sqrt x * (1 + δ ^ 2 / 8) * p123 + extra) :=
    mul_le_mul_of_nonneg_left (by linarith only [hnonp_le]) (by linarith only [hφ2])
  have h1 : x - φ * psiAP x d a ≤
      Real.sqrt x * c +
      Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) +
      (Real.log (d : ℝ) / Real.log 2) * Real.log x +
      (φ - 1) * (Real.sqrt x * (1 + δ ^ 2 / 8) * p123 + extra) := by
    have hmul_phi := mul_le_mul_of_nonneg_left hsw' hφpos.le
    linarith only [hmul_phi, ho, hnonp_mul, hprinc, hmain_lo, hx_sub_y, hcard_le]
  have halg : Real.sqrt x * err_lo * φ =
      (φ - 1) * (Real.sqrt x * (1 + δ ^ 2 / 8) * p123 + extra) +
      Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) +
      (Real.log (d : ℝ) / Real.log 2) * Real.log x +
      Real.sqrt x * c := by
    dsimp [err_lo]; field_simp [hφpos.ne', hsx_pos.ne']
  have hsub_eq : x / φ - psiAP x d a = (x - φ * psiAP x d a) / φ := by
    field_simp [hφpos.ne']
  rw [hsub_eq, div_le_iff₀ hφpos]
  linarith only [h1, halg]

private lemma log_1e12_bounds :
    (27.631 : ℝ) ≤ Real.log (1000000000000 : ℝ) ∧
      Real.log (1000000000000 : ℝ) ≤ (27.6311 : ℝ) := by
  have heq : Real.log (1000000000000 : ℝ) = 3 * Real.log (10000 : ℝ) := by
    rw [show (1000000000000 : ℝ) = (10000 : ℝ) ^ 3 by norm_num, Real.log_pow]
    norm_num
  rw [heq]
  obtain ⟨hlo, hhi⟩ := logLo_le_log_le_logHi (by norm_num : 1 ≤ 10000)
  have h1 : (27631000 : ℕ) ≤ 3 * logLo 10000 := by decide
  have h2 : 3 * logHi 10000 ≤ (27631100 : ℕ) := by decide
  have h1R : (27631000 : ℝ) ≤ 3 * (logLo 10000 : ℝ) := by exact_mod_cast h1
  have h2R : 3 * (logHi 10000 : ℝ) ≤ (27631100 : ℝ) := by exact_mod_cast h2
  exact ⟨by linarith, by linarith⟩

private lemma quad_mul_log_le_sqrt_div_840 {x A2 A1 A0 : ℝ}
    (hx : 1000000000000 ≤ x) (hA2_nn : 0 ≤ A2) (hA1_le : A1 ≤ 0)
    (hC0_nn : 0 ≤ A2 * (27.6311 : ℝ) ^ 2 + A1 * (27.631 : ℝ) + A0)
    (hC1_nn : 0 ≤ 2 * A2 * (27.6311 : ℝ) + A1)
    (hb0 : (A2 * (27.6311 : ℝ) ^ 2 + A1 * (27.631 : ℝ) + A0) * (27.6311 : ℝ) ≤ 1000000 / 840)
    (hb1 : (A2 * (27.6311 : ℝ) ^ 2 + A1 * (27.631 : ℝ) + A0) +
      (2 * A2 * (27.6311 : ℝ) + A1) * (27.6311 : ℝ) ≤ 1000000 / 1680)
    (hb2 : (2 * A2 * (27.6311 : ℝ) + A1) + A2 * (27.6311 : ℝ) ≤ 1000000 / 6720)
    (hb3 : A2 ≤ 1000000 / 40320) :
    Real.sqrt x * (A2 * (Real.log x) ^ 2 + A1 * Real.log x + A0) ≤ x / (840 * Real.log x) := by
  have hx0 : 0 < x := by linarith only [hx]
  have hsx0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  set L0 := Real.log (1000000000000 : ℝ)
  obtain ⟨hL0_lo, hL0_hi⟩ := log_1e12_bounds
  have hL0_pos : 0 < L0 := by linarith only [hL0_lo]
  set L := Real.log x
  have hL_ge : L0 ≤ L := Real.log_le_log (by norm_num) hx
  have hL_pos : 0 < L := lt_of_lt_of_le hL0_pos hL_ge
  set t := L - L0
  have ht_nn : 0 ≤ t := sub_nonneg.mpr hL_ge
  set C0 := A2 * L0 ^ 2 + A1 * L0 + A0
  set C1 := 2 * A2 * L0 + A1
  set C0_hi := A2 * (27.6311 : ℝ) ^ 2 + A1 * (27.631 : ℝ) + A0
  set C1_hi := 2 * A2 * (27.6311 : ℝ) + A1
  have hC0_le : C0 ≤ C0_hi := by
    have hsq : L0 ^ 2 ≤ (27.6311 : ℝ) ^ 2 := by nlinarith only [hL0_lo, hL0_hi]
    have h1 : A2 * L0 ^ 2 ≤ A2 * (27.6311 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq hA2_nn
    have h2 : A1 * L0 ≤ A1 * (27.631 : ℝ) := by nlinarith only [hA1_le, hL0_lo]
    dsimp [C0, C0_hi]; linarith only [h1, h2]
  have hC1_le : C1 ≤ C1_hi := by
    have h1 : 2 * A2 * L0 ≤ 2 * A2 * (27.6311 : ℝ) := by nlinarith only [hA2_nn, hL0_hi]
    dsimp [C1, C1_hi]; linarith only [h1]
  have hterm0 : C0 * L0 ≤ 1000000 / 840 := by
    calc C0 * L0 ≤ C0_hi * L0 := mul_le_mul_of_nonneg_right hC0_le hL0_pos.le
      _ ≤ C0_hi * 27.6311 := mul_le_mul_of_nonneg_left hL0_hi hC0_nn
      _ ≤ 1000000 / 840 := hb0
  have hterm1 : C0 + C1 * L0 ≤ 1000000 / 1680 := by
    have h1 : C1 * L0 ≤ C1_hi * 27.6311 := by
      calc C1 * L0 ≤ C1_hi * L0 := mul_le_mul_of_nonneg_right hC1_le hL0_pos.le
        _ ≤ C1_hi * 27.6311 := mul_le_mul_of_nonneg_left hL0_hi hC1_nn
    linarith only [hC0_le, h1, hb1]
  have hterm2 : C1 + A2 * L0 ≤ 1000000 / 6720 := by
    have h1 : A2 * L0 ≤ A2 * 27.6311 := mul_le_mul_of_nonneg_left hL0_hi hA2_nn
    linarith only [hC1_le, h1, hb2]
  have hexp_t : 1 + t / 2 + t ^ 2 / 8 + t ^ 3 / 48 ≤ Real.exp (t / 2) := by
    have h := Real.sum_le_exp_of_nonneg (show 0 ≤ t / 2 by linarith only [ht_nn]) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_succ,
      Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, div_one] at h
    linarith only [h]
  have hexp_eq : Real.exp (t / 2) = Real.sqrt x / 1000000 := by
    have ht_eq : t = Real.log (x / 1000000000000) := by
      dsimp [t, L, L0]
      rw [Real.log_div hx0.ne' (by norm_num)]
    rw [ht_eq]
    have hpos_div : 0 < x / 1000000000000 := by positivity
    have hsqrt_div : Real.sqrt (x / 1000000000000) = Real.exp (Real.log (x / 1000000000000) / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos_div]
      congr 1; ring
    rw [← hsqrt_div, Real.sqrt_div hx0.le]
    have hsq12 : Real.sqrt (1000000000000 : ℝ) = 1000000 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
    rw [hsq12]
  have hpoly : (A2 * L ^ 2 + A1 * L + A0) * L =
      C0 * L0 + (C0 + C1 * L0) * t + (C1 + A2 * L0) * t ^ 2 + A2 * t ^ 3 := by
    have hL_eq : L = L0 + t := by dsimp [t]; ring
    rw [hL_eq]; dsimp [C0, C1]; ring
  have hmain : (A2 * L ^ 2 + A1 * L + A0) * L ≤ Real.sqrt x / 840 := by
    have h1 : (C0 + C1 * L0) * t ≤ (1000000 / 1680) * t := mul_le_mul_of_nonneg_right hterm1 ht_nn
    have h2 : (C1 + A2 * L0) * t ^ 2 ≤ (1000000 / 6720) * t ^ 2 :=
      mul_le_mul_of_nonneg_right hterm2 (sq_nonneg t)
    have h3 : A2 * t ^ 3 ≤ (1000000 / 40320) * t ^ 3 :=
      mul_le_mul_of_nonneg_right hb3 (pow_nonneg ht_nn 3)
    have h4 : (1000000 / 840 : ℝ) * (1 + t / 2 + t ^ 2 / 8 + t ^ 3 / 48) ≤
        (1000000 / 840 : ℝ) * Real.exp (t / 2) :=
      mul_le_mul_of_nonneg_left hexp_t (by norm_num)
    rw [hexp_eq] at h4
    linarith only [hpoly, hterm0, h1, h2, h3, h4]
  rw [le_div_iff₀ (by positivity : 0 < 840 * L)]
  calc Real.sqrt x * (A2 * L ^ 2 + A1 * L + A0) * (840 * L)
      = 840 * Real.sqrt x * ((A2 * L ^ 2 + A1 * L + A0) * L) := by ring
    _ ≤ 840 * Real.sqrt x * (Real.sqrt x / 840) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = Real.sqrt x * Real.sqrt x := by ring
    _ = x := Real.mul_self_sqrt hx0.le

private noncomputable def modA2 (ph : ℕ) : ℝ :=
  let φ : ℝ := (ph : ℝ)
  ((φ - 1) / φ) * 1.000001 * (1 / (8 * 3.1415)) +
    (1 / φ) * (1 / (8 * 3.1415))

private noncomputable def modA1 (ph D_num bl_num : ℕ) : ℝ :=
  let D_hi : ℝ := (D_num : ℝ) / 10000
  let b_lo : ℝ := (bl_num : ℝ) / 10000
  let φ : ℝ := (ph : ℝ)
  ((φ - 1) / φ) * 1.000001 *
    (D_hi / (2 * 3.1415) - b_lo / (2 * 3.1416) - 0.4257 / 2)

private noncomputable def modA0 (ph c_nat D_num bl_num bh_num : ℕ) : ℝ :=
  let D_hi : ℝ := (D_num : ℝ) / 10000
  let b_lo : ℝ := (bl_num : ℝ) / 10000
  let b_hi : ℝ := (bh_num : ℝ) / 10000
  let c : ℝ := (c_nat : ℝ)
  let φ : ℝ := (ph : ℝ)
  ((φ - 1) / φ) * (1.000001 *
      (b_hi ^ 2 / (2 * 3.1415) - D_hi * b_lo / 3.1416 +
        0.4257 * b_hi + 1.9119 * D_hi + 11.049) + 0.0004) +
    (1 / φ) * 0.0002 + c / φ

private lemma avg_log_conductor_of_two_div {d : ℕ} (hd3 : 3 ≤ d) (hd30 : d ≤ 30)
    (m1 m2 ph pm1 pm2 pg qm D_num : ℕ)
    (hm1 : m1 ∣ d) (hm2 : m2 ∣ d)
    (hm1_pos : 1 ≤ m1) (hm2_pos : 1 ≤ m2) (hm2_le : m2 ≤ qm)
    (hph : fastPhi d = ph) (hpm1 : fastPhi m1 = pm1) (hpm2 : fastPhi m2 = pm2)
    (hpg : fastPhi (m1.gcd m2) = pg) (hqm : qmaxNat d = qm)
    (hD_nat : (pm1 - 1) * logHi m1 + (pm2 - pg) * logHi m2 +
        (ph - pm1 - (pm2 - pg)) * logHi qm ≤ (ph - 1) * (D_num * 100))
    (hpg_le : pg ≤ pm2) (hpm_le : pm1 + (pm2 - pg) ≤ ph) :
    ∀ [NeZero d],
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
        Real.log (χ.conductor : ℝ) ≤ ((d.totient : ℝ) - 1) * ((D_num : ℝ) / 10000) := by
  intro _
  have hdtot : d.totient = ph := by rw [← fastPhi_eq_totient (by omega) (by omega), hph]
  have hm1_lt : m1 < 2400 := by have := Nat.le_of_dvd (by omega) hm1; omega
  have hm2_lt : m2 < 2400 := by have := Nat.le_of_dvd (by omega) hm2; omega
  have hg_pos : 1 ≤ m1.gcd m2 := Nat.gcd_pos_of_pos_left m2 (by omega)
  have hg_lt : m1.gcd m2 < 2400 := by have hgle : m1.gcd m2 ≤ m1 := Nat.gcd_le_left m2 (by omega); omega
  have hm1_tot : m1.totient = pm1 := by rw [← fastPhi_eq_totient hm1_pos hm1_lt, hpm1]
  have hm2_tot : m2.totient = pm2 := by rw [← fastPhi_eq_totient hm2_pos hm2_lt, hpm2]
  have hg_tot : (m1.gcd m2).totient = pg := by rw [← fastPhi_eq_totient hg_pos hg_lt, hpg]
  have hpm1_ge1 : 1 ≤ pm1 := by rw [← hm1_tot]; exact Nat.totient_pos.mpr (by omega)
  have hph_ge2 : 2 ≤ ph := by rw [← hdtot]; exact totient_ge_two_of_three_le hd3
  have hqm_pos : 1 ≤ qm := by omega
  have h2div := sum_log_conductor_two_div (d := d) hd3 hm1 hm2 hm1_pos hm2_pos (hqm.symm ▸ hm2_le)
  rw [hdtot, hm1_tot, hm2_tot, hg_tot, hqm] at h2div
  have hlm1 := (logLo_le_log_le_logHi hm1_pos).2
  have hlm2 := (logLo_le_log_le_logHi hm2_pos).2
  have hlqm := (logLo_le_log_le_logHi hqm_pos).2
  have hc1_nn : 0 ≤ (pm1 : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (pm1 : ℝ) := by exact_mod_cast hpm1_ge1
    linarith
  have hc2_nn : 0 ≤ (pm2 : ℝ) - (pg : ℝ) := by
    have : (pg : ℝ) ≤ (pm2 : ℝ) := by exact_mod_cast hpg_le
    linarith
  have hc3_nn : 0 ≤ (ph : ℝ) - (pm1 : ℝ) - (pm2 : ℝ) + (pg : ℝ) := by
    have h1 : ((pm1 + (pm2 - pg) : ℕ) : ℝ) ≤ (ph : ℝ) := by exact_mod_cast hpm_le
    rw [Nat.cast_add, Nat.cast_sub hpg_le] at h1
    linarith
  have hsub_eq : ((ph - pm1 - (pm2 - pg) : ℕ) : ℝ) = (ph : ℝ) - (pm1 : ℝ) - (pm2 : ℝ) + (pg : ℝ) := by
    have hle1 : pm1 ≤ ph := by omega
    have hle2 : pm2 - pg ≤ ph - pm1 := by omega
    rw [Nat.cast_sub hle2, Nat.cast_sub hle1, Nat.cast_sub hpg_le]
    ring
  have hnat2 : (((pm1 - 1) * logHi m1 + (pm2 - pg) * logHi m2 + (ph - pm1 - (pm2 - pg)) * logHi qm : ℕ) : ℝ) =
      ((pm1 : ℝ) - 1) * (logHi m1 : ℝ) +
      ((pm2 : ℝ) - (pg : ℝ)) * (logHi m2 : ℝ) +
      ((ph : ℝ) - (pm1 : ℝ) - (pm2 : ℝ) + (pg : ℝ)) * (logHi qm : ℝ) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub hpm1_ge1, Nat.cast_sub hpg_le, hsub_eq]
    simp
  have hnat3 : (((ph - 1) * (D_num * 100) : ℕ) : ℝ) = ((ph : ℝ) - 1) * ((D_num : ℝ) * 100) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ph)]
    simp
  have hle_R : ((pm1 : ℝ) - 1) * (logHi m1 : ℝ) +
      ((pm2 : ℝ) - (pg : ℝ)) * (logHi m2 : ℝ) +
      ((ph : ℝ) - (pm1 : ℝ) - (pm2 : ℝ) + (pg : ℝ)) * (logHi qm : ℝ) ≤
      ((ph : ℝ) - 1) * ((D_num : ℝ) * 100) := by
    have h0 : (((pm1 - 1) * logHi m1 + (pm2 - pg) * logHi m2 + (ph - pm1 - (pm2 - pg)) * logHi qm : ℕ) : ℝ) ≤
        (((ph - 1) * (D_num * 100) : ℕ) : ℝ) := by exact_mod_cast hD_nat
    linarith only [h0, hnat2, hnat3]
  have hstep1 : ((pm1 : ℝ) - 1) * Real.log (m1 : ℝ) ≤ ((pm1 : ℝ) - 1) * ((logHi m1 : ℝ) / 1000000) :=
    mul_le_mul_of_nonneg_left hlm1 hc1_nn
  have hstep2 : ((pm2 : ℝ) - (pg : ℝ)) * Real.log (m2 : ℝ) ≤ ((pm2 : ℝ) - (pg : ℝ)) * ((logHi m2 : ℝ) / 1000000) :=
    mul_le_mul_of_nonneg_left hlm2 hc2_nn
  have hstep3 : ((ph : ℝ) - (pm1 : ℝ) - (pm2 : ℝ) + (pg : ℝ)) * Real.log (qm : ℝ) ≤
      ((ph : ℝ) - (pm1 : ℝ) - (pm2 : ℝ) + (pg : ℝ)) * ((logHi qm : ℝ) / 1000000) :=
    mul_le_mul_of_nonneg_left hlqm hc3_nn
  rw [hdtot]
  linarith only [h2div, hstep1, hstep2, hstep3, hle_R]

private lemma errLo_le_quad {d : ℕ} (hd3 : 3 ≤ d) (hd30 : d ≤ 30)
    {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x)
    (c_nat ph D_num bl_num bh_num : ℕ)
    (hph_ge2 : 2 ≤ ph) (hc_lo : 2 ≤ c_nat) (hc_hi : c_nat ≤ 110)
    (hbl_nat : bl_num * 100 + 693148 ≤ logLo c_nat)
    (hbh_nat : logHi c_nat ≤ bh_num * 100 + 693147) :
    let D_hi : ℝ := (D_num : ℝ) / 10000
    let c : ℝ := (c_nat : ℝ)
    let φ : ℝ := (ph : ℝ)
    let δ : ℝ := c / Real.sqrt x
    let p123 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + D_hi * Real.log (2 / δ)) -
      0.4257 * Real.log (2 / δ) + 1.9119 * D_hi + 11.049
    let extra : ℝ := (3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
      5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)
    ((φ - 1) / φ) * ((1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt x) +
      (1 / φ) * (Real.log x) ^ 2 / (8 * Real.pi) +
      (1 / φ) * (Real.log (d : ℝ) / Real.log 2) * Real.log x / Real.sqrt x +
      c / φ ≤
      modA2 ph * (Real.log x) ^ 2 + modA1 ph D_num bl_num * Real.log x +
        modA0 ph c_nat D_num bl_num bh_num := by
  intro D_hi c φ δ p123 extra
  let b_lo : ℝ := (bl_num : ℝ) / 10000
  let b_hi : ℝ := (bh_num : ℝ) / 10000
  let δ0 : ℝ := c / 1000000
  let M1 : ℝ := 1.000001
  let p2 : ℝ := 1 / (8 * 3.1415)
  let p1 : ℝ := D_hi / (2 * 3.1415) - b_lo / (2 * 3.1416) - 0.4257 / 2
  let p0 : ℝ := b_hi ^ 2 / (2 * 3.1415) - D_hi * b_lo / 3.1416 +
    0.4257 * b_hi + 1.9119 * D_hi + 11.049
  set L : ℝ := Real.log x
  have hx0 : 0 < x := by linarith only [hx]
  have hsx0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsx_ge : (1000000 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hc_loR : (2 : ℝ) ≤ c := by dsimp [c]; exact_mod_cast hc_lo
  have hc_hiR : c ≤ (110 : ℝ) := by dsimp [c]; exact_mod_cast hc_hi
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_le_δ0 : δ ≤ δ0 := by
    dsimp [δ, δ0]; exact div_le_div_of_nonneg_left (by linarith only [hc_loR]) (by norm_num) hsx_ge
  have hδ0_le : δ0 ≤ 110 / 1000000 := by dsimp [δ0]; linarith only [hc_hiR]
  have hL_ge : (27.631 : ℝ) ≤ L := log_1e12_bounds.1.trans (Real.log_le_log (by norm_num) hx)
  have hβ_lo : b_lo ≤ Real.log (c / 2) := by
    have h1 := (logLo_le_log_le_logHi (by omega : 1 ≤ c_nat)).1
    have h2 : Real.log 2 ≤ 0.693148 := by linarith [Real.log_two_lt_d9]
    have h3 : ((bl_num : ℝ) * 100 + 693148) ≤ (logLo c_nat : ℝ) := by exact_mod_cast hbl_nat
    have hdiv : Real.log (c / 2) = Real.log (c_nat : ℝ) - Real.log 2 :=
      Real.log_div (by positivity) (by norm_num)
    rw [hdiv]; dsimp [b_lo]; linarith only [h1, h2, h3]
  have hβ_hi : Real.log (c / 2) ≤ b_hi := by
    have h1 := (logLo_le_log_le_logHi (by omega : 1 ≤ c_nat)).2
    have h2 : 0.693147 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h3 : (logHi c_nat : ℝ) ≤ (bh_num : ℝ) * 100 + 693147 := by exact_mod_cast hbh_nat
    have hdiv : Real.log (c / 2) = Real.log (c_nat : ℝ) - Real.log 2 :=
      Real.log_div (by positivity) (by norm_num)
    rw [hdiv]; dsimp [b_hi]; linarith only [h1, h2, h3]
  have hD_nn : 0 ≤ D_hi := by dsimp [D_hi]; positivity
  have hb_lo_nn : 0 ≤ b_lo := by dsimp [b_lo]; positivity
  have hβ_nn : 0 ≤ Real.log (c / 2) := hb_lo_nn.trans hβ_lo
  have hlogU_eq : Real.log (2 / δ) = L / 2 - Real.log (c / 2) :=
    part2_p123_bound_eq (by linarith only [hc_loR]) hx0
  have hU10k : 10000 ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; linarith only [hδ_le_δ0, hδ0_le]
  have hlogU_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by linarith only [hU10k])
  have hp123_nn : 0 ≤ p123 := by
    dsimp [p123]
    have hpi4 : Real.pi ≤ 4 := Real.pi_lt_d4.le.trans (by norm_num)
    have hinv4 : (1 / 4 : ℝ) ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos hpi4
    have hquad : (Real.log (2 / δ)) ^ 2 / 8 ≤
        (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + D_hi * Real.log (2 / δ)) := by
      have h1 : (Real.log (2 / δ)) ^ 2 / 2 ≤ (Real.log (2 / δ)) ^ 2 / 2 + D_hi * Real.log (2 / δ) := by
        linarith only [mul_nonneg hD_nn hlogU_nn]
      calc (Real.log (2 / δ)) ^ 2 / 8 = (1 / 4 : ℝ) * ((Real.log (2 / δ)) ^ 2 / 2) := by ring
        _ ≤ (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + D_hi * Real.log (2 / δ)) :=
            mul_le_mul hinv4 h1 (by positivity) (by positivity)
    have hsq : 0 ≤ (Real.log (2 / δ) - 1.7028) ^ 2 := sq_nonneg _
    nlinarith only [hquad, hsq, hD_nn]
  have hinv_pi_hi : 1 / Real.pi ≤ 1 / 3.1415 := one_div_le_one_div_of_le (by norm_num) Real.pi_gt_d4.le
  have hinv_pi_lo : 1 / 3.1416 ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos Real.pi_lt_d4.le
  have hp123_le : p123 ≤ p2 * L ^ 2 + p1 * L + p0 := by
    set β := Real.log (c / 2)
    have hexp : p123 =
        (1 / Real.pi) * (L ^ 2 / 8) +
        (1 / Real.pi) * (D_hi * L / 2) -
        (1 / Real.pi) * (β * L / 2) -
        (0.4257 / 2) * L +
        (1 / Real.pi) * (β ^ 2 / 2) -
        (1 / Real.pi) * (D_hi * β) +
        0.4257 * β + 1.9119 * D_hi + 11.049 := by
      dsimp [p123]; rw [hlogU_eq]; ring
    have ht1 : (1 / Real.pi) * (L ^ 2 / 8) ≤ (1 / 3.1415) * (L ^ 2 / 8) :=
      mul_le_mul_of_nonneg_right hinv_pi_hi (by positivity)
    have ht2 : (1 / Real.pi) * (D_hi * L / 2) ≤ (1 / 3.1415) * (D_hi * L / 2) :=
      mul_le_mul_of_nonneg_right hinv_pi_hi (by positivity)
    have ht3 : (1 / 3.1416) * (b_lo * L / 2) ≤ (1 / Real.pi) * (β * L / 2) := by
      have h1 : b_lo * L / 2 ≤ β * L / 2 := by nlinarith only [hβ_lo, hL_ge]
      exact mul_le_mul hinv_pi_lo h1 (by positivity) (by positivity)
    have ht4 : (1 / Real.pi) * (β ^ 2 / 2) ≤ (1 / 3.1415) * (b_hi ^ 2 / 2) := by
      have h1 : β ^ 2 / 2 ≤ b_hi ^ 2 / 2 := by
        have hsq : β ^ 2 ≤ b_hi ^ 2 := pow_le_pow_left₀ hβ_nn hβ_hi 2
        linarith only [hsq]
      exact mul_le_mul hinv_pi_hi h1 (by positivity) (by norm_num)
    have ht5 : (1 / 3.1416) * (D_hi * b_lo) ≤ (1 / Real.pi) * (D_hi * β) := by
      have h1 : D_hi * b_lo ≤ D_hi * β := mul_le_mul_of_nonneg_left hβ_lo hD_nn
      exact mul_le_mul hinv_pi_lo h1 (by positivity) (by positivity)
    have hrhs : p2 * L ^ 2 + p1 * L + p0 =
        (1 / 3.1415) * (L ^ 2 / 8) +
        (1 / 3.1415) * (D_hi * L / 2) -
        (1 / 3.1416) * (b_lo * L / 2) -
        (0.4257 / 2) * L +
        (1 / 3.1415) * (b_hi ^ 2 / 2) -
        (1 / 3.1416) * (D_hi * b_lo) +
        0.4257 * b_hi + 1.9119 * D_hi + 11.049 := by
      dsimp [p2, p1, p0]; ring
    rw [hexp, hrhs]
    linarith only [ht1, ht2, ht3, ht4, ht5, hβ_hi]
  have hM1_le : 1 + δ ^ 2 / 8 ≤ M1 := by
    dsimp [M1]; nlinarith only [hδ0, hδ_le_δ0, hδ0_le]
  have hM1_nn : 0 ≤ M1 := by dsimp [M1]; norm_num
  have hlog32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, Real.log_pow]; norm_num
  have hlog_d : Real.log (d : ℝ) ≤ 5 * Real.log 2 := by
    rw [← hlog32]
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast (by omega : d ≤ 32))
  have hdiv_d : Real.log (d : ℝ) / Real.log 2 ≤ 5 := by
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]; exact hlog_d
  have hL_anti : L / Real.sqrt x ≤ 27.6311 / 1000000 := by
    have h1 := log_pow_div_sqrt_anti 1 (by norm_num) (by norm_num : (340000 : ℝ) ≤ 1000000000000) hx
    simp only [pow_one] at h1
    have hsq12 : Real.sqrt (1000000000000 : ℝ) = 1000000 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
    rw [hsq12] at h1
    linarith only [h1, log_1e12_bounds.2]
  have hextra_le : extra / Real.sqrt x ≤ 0.0004 := by
    have hqm_pos : 1 ≤ qmaxNat d := by unfold qmaxNat; split_ifs <;> omega
    have hqm_le32 : qmaxNat d ≤ 32 := by unfold qmaxNat; split_ifs <;> omega
    have hlog_qm : Real.log (qmaxNat d : ℝ) ≤ 5 * 0.693148 := by
      have h1 : Real.log (qmaxNat d : ℝ) ≤ Real.log (32 : ℝ) :=
        Real.log_le_log (by exact_mod_cast hqm_pos) (by exact_mod_cast hqm_le32)
      linarith only [h1, hlog32, Real.log_two_lt_d9]
    have hL2δ_nn : 0 ≤ L + 2 * δ := by linarith only [hL_ge, hδ0]
    have hnum_le : extra ≤ 32 + 10 * L := by
      have hmul := mul_le_mul_of_nonneg_right hdiv_d hL2δ_nn
      dsimp [extra]; linarith only [hlog_qm, hmul, hδ_le_δ0, hδ0_le]
    have h32_div : 32 / Real.sqrt x ≤ 32 / 1000000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_ge
    calc extra / Real.sqrt x
        ≤ (32 + 10 * L) / Real.sqrt x := div_le_div_of_nonneg_right hnum_le hsx0.le
      _ = 32 / Real.sqrt x + 10 * (L / Real.sqrt x) := by ring
      _ ≤ 32 / 1000000 + 10 * (27.6311 / 1000000) := by linarith only [h32_div, hL_anti]
      _ ≤ 0.0004 := by norm_num
  have hprinc_le : L ^ 2 / (8 * Real.pi) ≤ (1 / (8 * 3.1415)) * L ^ 2 := by
    calc L ^ 2 / (8 * Real.pi) = (1 / Real.pi) * (L ^ 2 / 8) := by ring
      _ ≤ (1 / 3.1415) * (L ^ 2 / 8) := mul_le_mul_of_nonneg_right hinv_pi_hi (by positivity)
      _ = (1 / (8 * 3.1415)) * L ^ 2 := by ring
  have hprinc_euler : (Real.log (d : ℝ) / Real.log 2) * L / Real.sqrt x ≤ 0.0002 := by
    have hdiv_d_nn : 0 ≤ Real.log (d : ℝ) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))) (Real.log_pos (by norm_num)).le
    have hLdiv_nn : 0 ≤ L / Real.sqrt x := div_nonneg (by linarith only [hL_ge]) hsx0.le
    calc (Real.log (d : ℝ) / Real.log 2) * L / Real.sqrt x
        = (Real.log (d : ℝ) / Real.log 2) * (L / Real.sqrt x) := by ring
      _ ≤ 5 * (27.6311 / 1000000) := mul_le_mul hdiv_d hL_anti hLdiv_nn (by norm_num)
      _ ≤ 0.0002 := by norm_num
  have hφ_pos : 0 < φ := by dsimp [φ]; exact_mod_cast (by omega : 0 < ph)
  have hφ_sub_nn : 0 ≤ (φ - 1) / φ := by
    have hφ2 : (2 : ℝ) ≤ φ := by dsimp [φ]; exact_mod_cast hph_ge2
    exact div_nonneg (by linarith only [hφ2]) hφ_pos.le
  have hchar_le : (1 + δ ^ 2 / 8) * p123 ≤ M1 * (p2 * L ^ 2 + p1 * L + p0) :=
    (mul_le_mul_of_nonneg_right hM1_le hp123_nn).trans (mul_le_mul_of_nonneg_left hp123_le hM1_nn)
  have h1 : ((φ - 1) / φ) * ((1 + δ ^ 2 / 8) * p123 + extra / Real.sqrt x) ≤
      ((φ - 1) / φ) * (M1 * (p2 * L ^ 2 + p1 * L + p0) + 0.0004) :=
    mul_le_mul_of_nonneg_left (by linarith only [hchar_le, hextra_le]) hφ_sub_nn
  have h2 : (1 / φ) * L ^ 2 / (8 * Real.pi) ≤ (1 / φ) * ((1 / (8 * 3.1415)) * L ^ 2) := by
    have heq : (1 / φ) * L ^ 2 / (8 * Real.pi) = (1 / φ) * (L ^ 2 / (8 * Real.pi)) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hprinc_le (by positivity)
  have h3 : (1 / φ) * (Real.log (d : ℝ) / Real.log 2) * L / Real.sqrt x ≤ (1 / φ) * 0.0002 := by
    have heq : (1 / φ) * (Real.log (d : ℝ) / Real.log 2) * L / Real.sqrt x =
        (1 / φ) * ((Real.log (d : ℝ) / Real.log 2) * L / Real.sqrt x) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hprinc_euler (by positivity)
  have halg :
      ((φ - 1) / φ) * (M1 * (p2 * L ^ 2 + p1 * L + p0) + 0.0004) +
      (1 / φ) * ((1 / (8 * 3.1415)) * L ^ 2) +
      (1 / φ) * 0.0002 + c / φ =
      modA2 ph * L ^ 2 + modA1 ph D_num bl_num * L + modA0 ph c_nat D_num bl_num bh_num := by
    dsimp only [modA2, modA1, modA0, M1, p2, p1, p0, D_hi, b_lo, b_hi, c, φ]
    ring
  linarith only [h1, h2, h3, halg]

private lemma check_single_modulus_lower (hGRH : GRHHyp) {d a : ℕ}
    (hd3 : 3 ≤ d) (hd30 : d ≤ 30) (ha : Nat.Coprime a d)
    {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x)
    (m1 m2 c_nat ph pm1 pm2 pg qm D_num bl_num bh_num : ℕ)
    (hm1 : m1 ∣ d) (hm2 : m2 ∣ d)
    (hm1_pos : 1 ≤ m1) (hm2_pos : 1 ≤ m2) (hm2_le : m2 ≤ qm)
    (hc_lo : 2 ≤ c_nat) (hc_hi : c_nat ≤ 110)
    (hph : fastPhi d = ph) (hpm1 : fastPhi m1 = pm1) (hpm2 : fastPhi m2 = pm2)
    (hpg : fastPhi (m1.gcd m2) = pg) (hqm : qmaxNat d = qm)
    (hD_nat : (pm1 - 1) * logHi m1 + (pm2 - pg) * logHi m2 +
        (ph - pm1 - (pm2 - pg)) * logHi qm ≤ (ph - 1) * (D_num * 100))
    (hpg_le : pg ≤ pm2) (hpm_le : pm1 + (pm2 - pg) ≤ ph)
    (hbl_nat : bl_num * 100 + 693148 ≤ logLo c_nat)
    (hbh_nat : logHi c_nat ≤ bh_num * 100 + 693147)
    (hnum :
      modA1 ph D_num bl_num ≤ 0 ∧
      0 ≤ modA2 ph * (27.6311 : ℝ) ^ 2 + modA1 ph D_num bl_num * (27.631 : ℝ) +
        modA0 ph c_nat D_num bl_num bh_num ∧
      0 ≤ 2 * modA2 ph * (27.6311 : ℝ) + modA1 ph D_num bl_num ∧
      (modA2 ph * (27.6311 : ℝ) ^ 2 + modA1 ph D_num bl_num * (27.631 : ℝ) +
        modA0 ph c_nat D_num bl_num bh_num) * (27.6311 : ℝ) ≤ 1000000 / 840 ∧
      (modA2 ph * (27.6311 : ℝ) ^ 2 + modA1 ph D_num bl_num * (27.631 : ℝ) +
        modA0 ph c_nat D_num bl_num bh_num) +
        (2 * modA2 ph * (27.6311 : ℝ) + modA1 ph D_num bl_num) * (27.6311 : ℝ) ≤ 1000000 / 1680 ∧
      (2 * modA2 ph * (27.6311 : ℝ) + modA1 ph D_num bl_num) +
        modA2 ph * (27.6311 : ℝ) ≤ 1000000 / 6720 ∧
      modA2 ph ≤ 1000000 / 40320) :
    -(x / ((840 : ℝ) * Real.log x)) ≤ psiAP x d a - x / (d.totient : ℝ) := by
  have hdtot : d.totient = ph := by rw [← fastPhi_eq_totient (by omega) (by omega), hph]
  have hph_ge2 : 2 ≤ ph := by rw [← hdtot]; exact totient_ge_two_of_three_le hd3
  have hD_avg : ∀ [NeZero d],
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
        Real.log (χ.conductor : ℝ) ≤ ((d.totient : ℝ) - 1) * ((D_num : ℝ) / 10000) := by
    intro _
    exact avg_log_conductor_of_two_div hd3 hd30 m1 m2 ph pm1 pm2 pg qm D_num
      hm1 hm2 hm1_pos hm2_pos hm2_le hph hpm1 hpm2 hpg hqm hD_nat hpg_le hpm_le
  have hsx_ge : (1000000 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hd_lt : (d : ℝ) < Real.sqrt x := by
    have : (d : ℝ) ≤ 30 := by exact_mod_cast hd30
    linarith only [this, hsx_ge]
  have hc_loR : (2 : ℝ) ≤ (c_nat : ℝ) := by exact_mod_cast hc_lo
  have hc_hiR : (c_nat : ℝ) ≤ (110 : ℝ) := by exact_mod_cast hc_hi
  have hD_nn : (0 : ℝ) ≤ (D_num : ℝ) / 10000 := by positivity
  have hlo := psiAP_lower_of_avg_cond hGRH hd3 ha hx hd_lt hc_loR hc_hiR hD_nn hD_avg
  dsimp only at hlo
  rw [hdtot] at hlo ⊢
  have herr := errLo_le_quad hd3 hd30 hx c_nat ph D_num bl_num bh_num hph_ge2 hc_lo hc_hi hbl_nat hbh_nat
  dsimp only at herr
  have hA2_nn : 0 ≤ modA2 ph := by
    unfold modA2
    have hφ2 : (2 : ℝ) ≤ (ph : ℝ) := by exact_mod_cast hph_ge2
    have hsub : 0 ≤ ((ph : ℝ) - 1) / (ph : ℝ) := div_nonneg (by linarith only [hφ2]) (by linarith only [hφ2])
    positivity
  obtain ⟨hA1_le, hC0_nn, hC1_nn, hb0, hb1, hb2, hb3⟩ := hnum
  have hquad := quad_mul_log_le_sqrt_div_840 hx hA2_nn hA1_le hC0_nn hC1_nn hb0 hb1 hb2 hb3
  have hfin : x / (ph : ℝ) - psiAP x d a ≤ x / ((840 : ℝ) * Real.log x) :=
    hlo.trans ((mul_le_mul_of_nonneg_left herr (Real.sqrt_nonneg x)).trans hquad)
  linarith only [hfin]

private lemma mod_3 (hGRH : GRHHyp) {a : ℕ} (ha : Nat.Coprime a 3) {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x) :
    -(x / ((840 : ℝ) * Real.log x)) ≤ psiAP x 3 a - x / ((3 : ℕ).totient : ℝ) :=
  check_single_modulus_lower hGRH (by decide) (by decide) ha hx 1 1 4 2 1 1 1 3 10987 6931 6932
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by dsimp only [modA2, modA1, modA0]; norm_num)

private lemma mod_4 (hGRH : GRHHyp) {a : ℕ} (ha : Nat.Coprime a 4) {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x) :
    -(x / ((840 : ℝ) * Real.log x)) ≤ psiAP x 4 a - x / ((4 : ℕ).totient : ℝ) :=
  check_single_modulus_lower hGRH (by decide) (by decide) ha hx 1 1 4 2 1 1 1 4 13863 6931 6932
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by dsimp only [modA2, modA1, modA0]; norm_num)

private lemma mod_5 (hGRH : GRHHyp) {a : ℕ} (ha : Nat.Coprime a 5) {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x) :
    -(x / ((840 : ℝ) * Real.log x)) ≤ psiAP x 5 a - x / ((5 : ℕ).totient : ℝ) :=
  check_single_modulus_lower hGRH (by decide) (by decide) ha hx 1 1 12 4 1 1 1 5 16095 17917 17918
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by dsimp only [modA2, modA1, modA0]; norm_num)

private lemma mod_6 (hGRH : GRHHyp) {a : ℕ} (ha : Nat.Coprime a 6) {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x) :
    -(x / ((840 : ℝ) * Real.log x)) ≤ psiAP x 6 a - x / ((6 : ℕ).totient : ℝ) :=
  check_single_modulus_lower hGRH (by decide) (by decide) ha hx 1 1 4 2 1 1 1 3 10987 6931 6932
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by dsimp only [modA2, modA1, modA0]; norm_num)

private lemma mod_7 (hGRH : GRHHyp) {a : ℕ} (ha : Nat.Coprime a 7) {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x) :
    -(x / ((840 : ℝ) * Real.log x)) ≤ psiAP x 7 a - x / ((7 : ℕ).totient : ℝ) :=
  check_single_modulus_lower hGRH (by decide) (by decide) ha hx 1 1 19 6 1 1 1 7 19460 22512 22513
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by dsimp only [modA2, modA1, modA0]; norm_num)

private lemma mod_8 (hGRH : GRHHyp) {a : ℕ} (ha : Nat.Coprime a 8) {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x) :
    -(x / ((840 : ℝ) * Real.log x)) ≤ psiAP x 8 a - x / ((8 : ℕ).totient : ℝ) :=
  check_single_modulus_lower hGRH (by decide) (by decide) ha hx 1 4 12 4 1 2 1 8 18484 17917 17918
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by dsimp only [modA2, modA1, modA0]; norm_num)

private lemma mod_9 (hGRH : GRHHyp) {a : ℕ} (ha : Nat.Coprime a 9) {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x) :
    -(x / ((840 : ℝ) * Real.log x)) ≤ psiAP x 9 a - x / ((9 : ℕ).totient : ℝ) :=
  check_single_modulus_lower hGRH (by decide) (by decide) ha hx 1 3 19 6 1 2 1 9 19776 22512 22513
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by dsimp only [modA2, modA1, modA0]; norm_num)

private lemma mod_10 (hGRH : GRHHyp) {a : ℕ} (ha : Nat.Coprime a 10) {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x) :
    -(x / ((840 : ℝ) * Real.log x)) ≤ psiAP x 10 a - x / ((10 : ℕ).totient : ℝ) :=
  check_single_modulus_lower hGRH (by decide) (by decide) ha hx 1 1 12 4 1 1 1 5 16095 17917 17918
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by dsimp only [modA2, modA1, modA0]; norm_num)

private lemma mod_11 (hGRH : GRHHyp) {a : ℕ} (ha : Nat.Coprime a 11) {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x) :
    -(x / ((840 : ℝ) * Real.log x)) ≤ psiAP x 11 a - x / ((11 : ℕ).totient : ℝ) :=
  check_single_modulus_lower hGRH (by decide) (by decide) ha hx 1 1 34 10 1 1 1 11 23980 28332 28333
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by dsimp only [modA2, modA1, modA0]; norm_num)

private lemma mod_12 (hGRH : GRHHyp) {a : ℕ} (ha : Nat.Coprime a 12) {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x) :
    -(x / ((840 : ℝ) * Real.log x)) ≤ psiAP x 12 a - x / ((12 : ℕ).totient : ℝ) :=
  check_single_modulus_lower hGRH (by decide) (by decide) ha hx 3 4 12 4 2 2 1 12 16567 17917 17918
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by dsimp only [modA2, modA1, modA0]; norm_num)

private lemma mod_13 (hGRH : GRHHyp) {a : ℕ} (ha : Nat.Coprime a 13) {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x) :
    -(x / ((840 : ℝ) * Real.log x)) ≤ psiAP x 13 a - x / ((13 : ℕ).totient : ℝ) :=
  check_single_modulus_lower hGRH (by decide) (by decide) ha hx 1 1 42 12 1 1 1 13 25650 30445 30446
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by dsimp only [modA2, modA1, modA0]; norm_num)

private lemma mod_14 (hGRH : GRHHyp) {a : ℕ} (ha : Nat.Coprime a 14) {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x) :
    -(x / ((840 : ℝ) * Real.log x)) ≤ psiAP x 14 a - x / ((14 : ℕ).totient : ℝ) :=
  check_single_modulus_lower hGRH (by decide) (by decide) ha hx 1 1 19 6 1 1 1 7 19460 22512 22513
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by dsimp only [modA2, modA1, modA0]; norm_num)

private lemma mod_15 (hGRH : GRHHyp) {a : ℕ} (ha : Nat.Coprime a 15) {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x) :
    -(x / ((840 : ℝ) * Real.log x)) ≤ psiAP x 15 a - x / ((15 : ℕ).totient : ℝ) :=
  check_single_modulus_lower hGRH (by decide) (by decide) ha hx 3 5 26 8 2 4 1 15 20074 25649 25650
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by dsimp only [modA2, modA1, modA0]; norm_num)

private lemma mod_16 (hGRH : GRHHyp) {a : ℕ} (ha : Nat.Coprime a 16) {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x) :
    -(x / ((840 : ℝ) * Real.log x)) ≤ psiAP x 16 a - x / ((16 : ℕ).totient : ℝ) :=
  check_single_modulus_lower hGRH (by decide) (by decide) ha hx 4 8 27 8 2 4 2 16 23766 26026 26027
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by dsimp only [modA2, modA1, modA0]; norm_num)

private lemma mod_17 (hGRH : GRHHyp) {a : ℕ} (ha : Nat.Coprime a 17) {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x) :
    -(x / ((840 : ℝ) * Real.log x)) ≤ psiAP x 17 a - x / ((17 : ℕ).totient : ℝ) :=
  check_single_modulus_lower hGRH (by decide) (by decide) ha hx 1 1 57 16 1 1 1 17 28333 33498 33500
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by dsimp only [modA2, modA1, modA0]; norm_num)

private lemma mod_18 (hGRH : GRHHyp) {a : ℕ} (ha : Nat.Coprime a 18) {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x) :
    -(x / ((840 : ℝ) * Real.log x)) ≤ psiAP x 18 a - x / ((18 : ℕ).totient : ℝ) :=
  check_single_modulus_lower hGRH (by decide) (by decide) ha hx 1 3 19 6 1 2 1 9 19776 22512 22513
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by dsimp only [modA2, modA1, modA0]; norm_num)

private lemma mod_19 (hGRH : GRHHyp) {a : ℕ} (ha : Nat.Coprime a 19) {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x) :
    -(x / ((840 : ℝ) * Real.log x)) ≤ psiAP x 19 a - x / ((19 : ℕ).totient : ℝ) :=
  check_single_modulus_lower hGRH (by decide) (by decide) ha hx 1 1 65 18 1 1 1 19 29445 34812 34813
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by dsimp only [modA2, modA1, modA0]; norm_num)

private lemma mod_20 (hGRH : GRHHyp) {a : ℕ} (ha : Nat.Coprime a 20) {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x) :
    -(x / ((840 : ℝ) * Real.log x)) ≤ psiAP x 20 a - x / ((20 : ℕ).totient : ℝ) :=
  check_single_modulus_lower hGRH (by decide) (by decide) ha hx 4 5 27 8 2 4 1 20 21717 26026 26027
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by dsimp only [modA2, modA1, modA0]; norm_num)

private lemma mod_21 (hGRH : GRHHyp) {a : ℕ} (ha : Nat.Coprime a 21) {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x) :
    -(x / ((840 : ℝ) * Real.log x)) ≤ psiAP x 21 a - x / ((21 : ℕ).totient : ℝ) :=
  check_single_modulus_lower hGRH (by decide) (by decide) ha hx 3 7 41 12 2 6 1 21 23683 30204 30205
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by dsimp only [modA2, modA1, modA0]; norm_num)

private lemma mod_22 (hGRH : GRHHyp) {a : ℕ} (ha : Nat.Coprime a 22) {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x) :
    -(x / ((840 : ℝ) * Real.log x)) ≤ psiAP x 22 a - x / ((22 : ℕ).totient : ℝ) :=
  check_single_modulus_lower hGRH (by decide) (by decide) ha hx 1 1 34 10 1 1 1 11 23980 28332 28333
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by dsimp only [modA2, modA1, modA0]; norm_num)

private lemma mod_23 (hGRH : GRHHyp) {a : ℕ} (ha : Nat.Coprime a 23) {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x) :
    -(x / ((840 : ℝ) * Real.log x)) ≤ psiAP x 23 a - x / ((23 : ℕ).totient : ℝ) :=
  check_single_modulus_lower hGRH (by decide) (by decide) ha hx 1 1 80 22 1 1 1 23 31355 36888 36889
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by dsimp only [modA2, modA1, modA0]; norm_num)

private lemma mod_24 (hGRH : GRHHyp) {a : ℕ} (ha : Nat.Coprime a 24) {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x) :
    -(x / ((840 : ℝ) * Real.log x)) ≤ psiAP x 24 a - x / ((24 : ℕ).totient : ℝ) :=
  check_single_modulus_lower hGRH (by decide) (by decide) ha hx 3 8 27 8 2 4 1 24 24102 26026 26027
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by dsimp only [modA2, modA1, modA0]; norm_num)

private lemma mod_25 (hGRH : GRHHyp) {a : ℕ} (ha : Nat.Coprime a 25) {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x) :
    -(x / ((840 : ℝ) * Real.log x)) ≤ psiAP x 25 a - x / ((25 : ℕ).totient : ℝ) :=
  check_single_modulus_lower hGRH (by decide) (by decide) ha hx 1 5 72 20 1 4 1 25 29648 35835 35836
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by dsimp only [modA2, modA1, modA0]; norm_num)

private lemma mod_26 (hGRH : GRHHyp) {a : ℕ} (ha : Nat.Coprime a 26) {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x) :
    -(x / ((840 : ℝ) * Real.log x)) ≤ psiAP x 26 a - x / ((26 : ℕ).totient : ℝ) :=
  check_single_modulus_lower hGRH (by decide) (by decide) ha hx 1 1 42 12 1 1 1 13 25650 30445 30446
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by dsimp only [modA2, modA1, modA0]; norm_num)

private lemma mod_27 (hGRH : GRHHyp) {a : ℕ} (ha : Nat.Coprime a 27) {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x) :
    -(x / ((840 : ℝ) * Real.log x)) ≤ psiAP x 27 a - x / ((27 : ℕ).totient : ℝ) :=
  check_single_modulus_lower hGRH (by decide) (by decide) ha hx 3 9 64 18 2 6 2 27 29081 34657 34658
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by dsimp only [modA2, modA1, modA0]; norm_num)

private lemma mod_28 (hGRH : GRHHyp) {a : ℕ} (ha : Nat.Coprime a 28) {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x) :
    -(x / ((840 : ℝ) * Real.log x)) ≤ psiAP x 28 a - x / ((28 : ℕ).totient : ℝ) :=
  check_single_modulus_lower hGRH (by decide) (by decide) ha hx 4 7 42 12 2 6 1 28 25252 30445 30446
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by dsimp only [modA2, modA1, modA0]; norm_num)

private lemma mod_29 (hGRH : GRHHyp) {a : ℕ} (ha : Nat.Coprime a 29) {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x) :
    -(x / ((840 : ℝ) * Real.log x)) ≤ psiAP x 29 a - x / ((29 : ℕ).totient : ℝ) :=
  check_single_modulus_lower hGRH (by decide) (by decide) ha hx 1 1 102 28 1 1 1 29 33674 39318 39319
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by dsimp only [modA2, modA1, modA0]; norm_num)

private lemma mod_30 (hGRH : GRHHyp) {a : ℕ} (ha : Nat.Coprime a 30) {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x) :
    -(x / ((840 : ℝ) * Real.log x)) ≤ psiAP x 30 a - x / ((30 : ℕ).totient : ℝ) :=
  check_single_modulus_lower hGRH (by decide) (by decide) ha hx 3 5 26 8 2 4 1 15 20074 25649 25650
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by dsimp only [modA2, modA1, modA0]; norm_num)

private lemma main_bound_lo (hGRH : GRHHyp) (d a : ℕ)
    (hd3 : 3 ≤ d) (hd16 : d ≤ 16) (ha : a.Coprime d) {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x) :
    -(x / ((840 : ℝ) * Real.log x)) ≤ psiAP x d a - x / (d.totient : ℝ) := by
  interval_cases d
  · exact mod_3 hGRH ha hx
  · exact mod_4 hGRH ha hx
  · exact mod_5 hGRH ha hx
  · exact mod_6 hGRH ha hx
  · exact mod_7 hGRH ha hx
  · exact mod_8 hGRH ha hx
  · exact mod_9 hGRH ha hx
  · exact mod_10 hGRH ha hx
  · exact mod_11 hGRH ha hx
  · exact mod_12 hGRH ha hx
  · exact mod_13 hGRH ha hx
  · exact mod_14 hGRH ha hx
  · exact mod_15 hGRH ha hx
  · exact mod_16 hGRH ha hx

private lemma main_bound_hi (hGRH : GRHHyp) (d a : ℕ)
    (hd17 : 17 ≤ d) (hd30 : d ≤ 30) (ha : a.Coprime d) {x : ℝ} (hx : (1000000000000 : ℝ) ≤ x) :
    -(x / ((840 : ℝ) * Real.log x)) ≤ psiAP x d a - x / (d.totient : ℝ) := by
  interval_cases d
  · exact mod_17 hGRH ha hx
  · exact mod_18 hGRH ha hx
  · exact mod_19 hGRH ha hx
  · exact mod_20 hGRH ha hx
  · exact mod_21 hGRH ha hx
  · exact mod_22 hGRH ha hx
  · exact mod_23 hGRH ha hx
  · exact mod_24 hGRH ha hx
  · exact mod_25 hGRH ha hx
  · exact mod_26 hGRH ha hx
  · exact mod_27 hGRH ha hx
  · exact mod_28 hGRH ha hx
  · exact mod_29 hGRH ha hx
  · exact mod_30 hGRH ha hx

private lemma main_bound (hGRH : GRHHyp) (d a N : ℕ)
    (hd3 : 3 ≤ d) (hd30 : d ≤ 30) (ha : a.Coprime d) (hN : 1000000000000 ≤ N) :
    -((N : ℝ) / ((840 : ℝ) * Real.log (N : ℝ))) ≤
      (∑ n ∈ (Finset.range (N + 1)).filter (fun n => n % d = a % d),
        ArithmeticFunction.vonMangoldt n) - (N : ℝ) / (d.totient : ℝ) := by
  rw [sum_range_mod_eq_psiAP]
  have hx : (1000000000000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  by_cases h16 : d ≤ 16
  · exact main_bound_lo hGRH d a hd3 h16 ha hx
  · exact main_bound_hi hGRH d a (by omega) hd30 ha hx

end Draftda667fd7Aux

private theorem draft_da667fd7
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) :
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 →
      (1000000000000 : ℕ) ≤ x3 →
      -(↑x3 / ((840 : ℝ) * Real.log ↑x3)) ≤
        ∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient := by
  intro x1 x2 x3 h3 _ h30 _ hcop hN
  exact Draftda667fd7Aux.main_bound hGRH x1 x2 x3 h3 h30 hcop hN

theorem Conjectures.Cuts.Taskda667fd712ba58ef7afb08f7 :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (1000000000000 : ℕ) ≤ x3 → -(↑x3 / ((840 : ℝ) * Real.log ↑x3)) ≤ ∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient) :=
  draft_da667fd7 LFunction_ne_zero_of_half_lt_re
