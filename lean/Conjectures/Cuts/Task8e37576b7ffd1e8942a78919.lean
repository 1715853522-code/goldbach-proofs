import Mathlib
import Main
import Conjectures.Goldbach.GmUnsmoothPsiAp

noncomputable section

namespace Conjectures.Cuts.Task8e37576bAux

open Real Complex Finset ArithmeticFunction
open Conjectures.Goldbach.GmUnsmoothPsiApAux

private lemma sum_range_modEq_eq_psiAP (n d a : ℕ) :
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.ModEq d k a),
      ArithmeticFunction.vonMangoldt k) = psiAP (n : ℝ) d a := by
  unfold psiAP
  rw [Nat.floor_natCast]
  have hsub : (Finset.Icc 1 n).filter (fun k => Nat.ModEq d k a) ⊆
      (Finset.range (n + 1)).filter (fun k => Nat.ModEq d k a) := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hmem, hmod⟩
    rcases Finset.mem_Icc.mp hmem with ⟨_, hle⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hmod⟩
  symm
  refine Finset.sum_subset hsub ?_
  intro k hk hnot
  rcases Finset.mem_filter.mp hk with ⟨hmem, hmod⟩
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hne
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hle⟩, hmod⟩)
  subst hk0
  simp

private lemma log_pow_div_sqrt_antitone {k : ℕ} (hk : 1 ≤ k) {a b : ℝ}
    (ha : 0 < a) (hloga : 2 * (k : ℝ) ≤ Real.log a) (hab : a ≤ b) :
    (Real.log b) ^ k / Real.sqrt b ≤ (Real.log a) ^ k / Real.sqrt a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hrewrite : ∀ {x : ℝ}, 0 < x →
      (Real.log x) ^ k / Real.sqrt x = (Real.log x) ^ k * Real.exp (-(Real.log x) / 2) := by
    intro x hx
    have hsq : Real.sqrt x = Real.exp (Real.log x / 2) := by
      refine (Real.sqrt_eq_iff_mul_self_eq hx.le (Real.exp_pos _).le).mpr ?_
      rw [← Real.exp_add]
      have hhalf : Real.log x / 2 + Real.log x / 2 = Real.log x := by ring
      rw [hhalf, Real.exp_log hx]
    rw [hsq, div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    ring
  rw [hrewrite ha, hrewrite hb]
  let f : ℝ → ℝ := fun u => u ^ k * Real.exp (-u / 2)
  have hderiv : ∀ u : ℝ,
      HasDerivAt f (((k : ℝ) - u / 2) * u ^ (k - 1) * Real.exp (-u / 2)) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ => t ^ k) ((k : ℝ) * u ^ (k - 1)) u := hasDerivAt_pow k u
    have h2 : HasDerivAt (fun t : ℝ => -t / 2) (-1 / 2 : ℝ) u := by
      simpa using ((hasDerivAt_id u).neg.div_const (2 : ℝ))
    have h3 : HasDerivAt (fun t : ℝ => Real.exp (-t / 2)) (Real.exp (-u / 2) * (-1 / 2)) u :=
      h2.exp
    have h4 := h1.mul h3
    convert h4 using 1
    cases k with
    | zero => omega
    | succ m =>
      simp only [Nat.succ_sub_one, pow_succ]
      ring
  have hanti : AntitoneOn f (Set.Ici (2 * (k : ℝ))) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
    · exact (Differentiable.continuous fun u => (hderiv u).differentiableAt).continuousOn
    · exact fun u _ => (hderiv u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici, Set.mem_Ioi] at hu
      have hu0 : 0 ≤ u := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith only [hu, hk0]
      rw [(hderiv u).deriv]
      have hfac : (k : ℝ) - u / 2 ≤ 0 := by linarith only [hu]
      have hpow : 0 ≤ u ^ (k - 1) := pow_nonneg hu0 _
      have hexp : 0 ≤ Real.exp (-u / 2) := (Real.exp_pos _).le
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hfac hpow) hexp
  have hlog_le : Real.log a ≤ Real.log b := Real.log_le_log ha hab
  exact hanti hloga (hloga.trans hlog_le) hlog_le

private lemma logLo_32e12_ge : 28794163 ≤ logLo 3200000000000 := by decide +kernel
private lemma logHi_32e12_le : logHi 3200000000000 ≤ 28794209 := by decide +kernel
private lemma logHi_30_le : logHi 30 ≤ 3401204 := by decide +kernel

private lemma tail_bound_of_grh (hGRH : GRHHyp) {d a n : ℕ}
    (hd3 : 3 ≤ d) (hd30 : d ≤ 30) (ha : Nat.Coprime a d) (hn : 3200000000000 ≤ n) :
    psiAP (n : ℝ) d a - (n : ℝ) / (d.totient : ℝ) ≤ (n : ℝ) / ((840 : ℝ) * Real.log (n : ℝ)) := by
  set x : ℝ := (n : ℝ)
  set x0 : ℝ := (3200000000000 : ℝ)
  have hx0_le : x0 ≤ x := by dsimp [x0, x]; exact_mod_cast hn
  have hx0_pos : 0 < x0 := by positivity
  have hx_pos : 0 < x := lt_of_lt_of_le hx0_pos hx0_le
  have hx100 : (100 : ℝ) ≤ x := by linarith only [hx0_le]
  have hgm := (abs_le.mp (Conjectures.Goldbach.GmUnsmoothPsiAp hGRH x d a hx100 hd3 ha)).2
  have hlogx0_bounds := logLo_le_log_le_logHi (n := 3200000000000) (by norm_num)
  have hlogx0_lo : (28.79 : ℝ) ≤ Real.log x0 := by
    have h1 : (28794163 : ℝ) ≤ (logLo 3200000000000 : ℝ) := by exact_mod_cast logLo_32e12_ge
    have h2 : (logLo 3200000000000 : ℝ) / 1000000 ≤ Real.log x0 := by simpa [x0] using hlogx0_bounds.1
    linarith only [h1, h2]
  have hlogx0_hi : Real.log x0 ≤ (28.80 : ℝ) := by
    have h1 : (logHi 3200000000000 : ℝ) ≤ 28794209 := by exact_mod_cast logHi_32e12_le
    have h2 : Real.log x0 ≤ (logHi 3200000000000 : ℝ) / 1000000 := by simpa [x0] using hlogx0_bounds.2
    linarith only [h1, h2]
  have hlogx_pos : 0 < Real.log x := by
    have := Real.log_le_log hx0_pos hx0_le
    linarith only [this, hlogx0_lo]
  have hlogd_hi : Real.log (d : ℝ) ≤ (3.402 : ℝ) := by
    have h1 : Real.log (d : ℝ) ≤ Real.log (30 : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast hd30)
    have h2 := (logLo_le_log_le_logHi (n := 30) (by norm_num)).2
    have h3 : (logHi 30 : ℝ) ≤ 3401204 := by exact_mod_cast logHi_30_le
    linarith only [h1, h2, h3]
  have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hsqx0 : (1788854 : ℝ) ≤ Real.sqrt x0 := Real.le_sqrt_of_sq_le (by norm_num [x0])
  have hsqx0_pos : 0 < Real.sqrt x0 := by linarith only [hsqx0]
  have hanti1 : Real.log x / Real.sqrt x ≤ Real.log x0 / Real.sqrt x0 := by
    simpa only [pow_one] using
      log_pow_div_sqrt_antitone (k := 1) le_rfl hx0_pos (by push_cast; linarith only [hlogx0_lo]) hx0_le
  have hanti2 : (Real.log x) ^ 2 / Real.sqrt x ≤ (Real.log x0) ^ 2 / Real.sqrt x0 :=
    log_pow_div_sqrt_antitone (k := 2) (by norm_num) hx0_pos (by push_cast; linarith only [hlogx0_lo]) hx0_le
  have hanti3 : (Real.log x) ^ 3 / Real.sqrt x ≤ (Real.log x0) ^ 3 / Real.sqrt x0 :=
    log_pow_div_sqrt_antitone (k := 3) (by norm_num) hx0_pos (by push_cast; linarith only [hlogx0_lo]) hx0_le
  have hpi_lo : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
  have hq1 : Real.log x0 / Real.sqrt x0 ≤ 28.80 / 1788854 := by
    calc Real.log x0 / Real.sqrt x0 ≤ 28.80 / Real.sqrt x0 := by gcongr
      _ ≤ 28.80 / 1788854 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqx0
  have hq2 : (Real.log x0) ^ 2 / Real.sqrt x0 ≤ 28.80 ^ 2 / 1788854 := by
    have hsq_le : (Real.log x0) ^ 2 ≤ 28.80 ^ 2 := by nlinarith only [hlogx0_lo, hlogx0_hi]
    calc (Real.log x0) ^ 2 / Real.sqrt x0 ≤ 28.80 ^ 2 / Real.sqrt x0 := by gcongr
      _ ≤ 28.80 ^ 2 / 1788854 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqx0
  have hq3 : (Real.log x0) ^ 3 / Real.sqrt x0 ≤ 28.80 ^ 3 / 1788854 := by
    have hcb_le : (Real.log x0) ^ 3 ≤ 28.80 ^ 3 :=
      pow_le_pow_left₀ (by linarith only [hlogx0_lo]) hlogx0_hi 3
    calc (Real.log x0) ^ 3 / Real.sqrt x0 ≤ 28.80 ^ 3 / Real.sqrt x0 := by gcongr
      _ ≤ 28.80 ^ 3 / 1788854 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqx0
  have ht1 : (Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi) ≤ (28.80 ^ 3 / 1788854) / (8 * 3.1415) := by
    calc (Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi)
        ≤ (28.80 ^ 3 / 1788854) / (8 * Real.pi) :=
          div_le_div_of_nonneg_right (hanti3.trans hq3) (by positivity)
      _ ≤ (28.80 ^ 3 / 1788854) / (8 * 3.1415) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hpi_lo])
  have ht2 : Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi) ≤
      3.402 * (28.80 ^ 2 / 1788854) / (2 * 3.1415) := by
    have hnum : Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) ≤ 3.402 * (28.80 ^ 2 / 1788854) :=
      mul_le_mul hlogd_hi (hanti2.trans hq2) (by positivity) (by norm_num)
    calc Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi)
        ≤ (3.402 * (28.80 ^ 2 / 1788854)) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (3.402 * (28.80 ^ 2 / 1788854)) / (2 * 3.1415) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hpi_lo])
  have ht3 : (3 / 4 : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) ≤ (3 / 4 : ℝ) * (28.80 ^ 2 / 1788854) :=
    mul_le_mul_of_nonneg_left (hanti2.trans hq2) (by norm_num)
  have ht4 : (1 / 2 : ℝ) * Real.log (d : ℝ) * (Real.log x / Real.sqrt x) ≤
      (1 / 2 : ℝ) * 3.402 * (28.80 / 1788854) := by
    have h1 : (1 / 2 : ℝ) * Real.log (d : ℝ) ≤ (1 / 2 : ℝ) * 3.402 := by linarith only [hlogd_hi]
    exact mul_le_mul h1 (hanti1.trans hq1) (by positivity) (by norm_num)
  have hratio : 840 * ((Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi) +
      Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi) +
      (3 / 4 : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) +
      (1 / 2 : ℝ) * Real.log (d : ℝ) * (Real.log x / Real.sqrt x)) ≤ 1 := by
    linarith only [ht1, ht2, ht3, ht4]
  have hsqx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hden_pos : 0 < (840 : ℝ) * Real.log x := by positivity
  have hgm_le : Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
      Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
      (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) ≤ x / ((840 : ℝ) * Real.log x) := by
    rw [le_div_iff₀ hden_pos]
    have hlhs : Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
        Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
        (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) * ((840 : ℝ) * Real.log x) =
        x * (840 * ((Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi) +
          Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi) +
          (3 / 4 : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) +
          (1 / 2 : ℝ) * Real.log (d : ℝ) * (Real.log x / Real.sqrt x))) := by
      have hsq2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
      field_simp [hsqx_pos.ne', Real.pi_ne_zero]
      nlinarith only [hsq2]
    rw [hlhs]
    nlinarith only [hratio, hx_pos]
  exact hgm.trans hgm_le

private lemma zeroSum_bound_10000 {q : ℕ} (hq2 : 2 ≤ q) {U : ℝ} (hU : 10000 ≤ U) :
    zeroSumPart12 q U + zeroSumPart3 q U ≤
      (1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) -
        0.425 * Real.log U + 1.913 * Real.log (q : ℝ) + 11.050 := by
  have hpi_lo : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
  have hpi_hi : Real.pi ≤ (3.1416 : ℝ) := Real.pi_lt_d4.le
  have hinv_pi_lo : 1 / (3.1416 : ℝ) ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos hpi_hi
  have hinv_pi_hi : 1 / Real.pi ≤ 1 / (3.1415 : ℝ) := one_div_le_one_div_of_le (by norm_num) hpi_lo
  have hl2_lo : (0.693147 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 ≤ (0.693148 : ℝ) := by linarith [Real.log_two_lt_d9]
  obtain ⟨hK_lo, hK_hi⟩ := log_two_pi_e_bounds
  set K := Real.log (2 * Real.pi * Real.exp 1)
  have hU_pos : 0 < U := by linarith only [hU]
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hDq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hlogU_nn : 0 ≤ Real.log U := Real.log_nonneg (by linarith only [hU])
  have hdiv_10000 : ∀ a : ℝ, 0 ≤ a → a / U ≤ a / 10000 := fun a ha =>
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
    have ha : 0 ≤ 0.35 * Real.log (q : ℝ) + 6.5 + 0.35 / 3 := by linarith only [hDq_nn]
    have hb : 0 ≤ 0.35 * Real.log U := by linarith only [hlogU_nn]
    calc (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 * (Real.log U + 1 / 3)) / U
        = (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 / 3) / U + (0.35 * Real.log U) / U := by ring
      _ ≤ (0.35 * Real.log (q : ℝ) + 6.5 + 0.35 / 3) / 10000 + (0.35 * Real.log U) / 10000 :=
          (add_le_add (hdiv_10000 _ ha) (hdiv_10000 _ hb))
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
  have hlinU : (1 / Real.pi) * (-(K - 1.5) * Real.log U) + (0.35 / 10000) * Real.log U ≤ -0.425 * Real.log U := by
    have hK15 : 1.3377 ≤ K - 1.5 := by change 2.8377 ≤ K at hK_lo; linarith only [hK_lo]
    have h1 : (1.3377 : ℝ) / 3.1416 ≤ (K - 1.5) / Real.pi := by
      calc (1.3377 : ℝ) / 3.1416 ≤ (K - 1.5) / 3.1416 := by gcongr
        _ ≤ (K - 1.5) / Real.pi := div_le_div_of_nonneg_left (by linarith only [hK15]) Real.pi_pos hpi_hi
    have h2 : (1 / Real.pi) * (-(K - 1.5)) + 0.35 / 10000 ≤ -0.425 := by
      have : (K - 1.5) / Real.pi = (1 / Real.pi) * (K - 1.5) := by ring
      linarith only [h1, this]
    calc (1 / Real.pi) * (-(K - 1.5) * Real.log U) + (0.35 / 10000) * Real.log U
        = ((1 / Real.pi) * (-(K - 1.5)) + 0.35 / 10000) * Real.log U := by ring
      _ ≤ -0.425 * Real.log U := mul_le_mul_of_nonneg_right h2 hlogU_nn
  have hlinD : (1 / Real.pi) * ((4.5 - Real.log 2) * Real.log (q : ℝ)) +
      (1.5 * 0.35 + 0.35 / 2 + 0.35 / 10000) * Real.log (q : ℝ) ≤ 1.913 * Real.log (q : ℝ) := by
    have hnum : 4.5 - Real.log 2 ≤ 4.5 - 0.693147 := by linarith only [hl2_lo]
    have h1 : (1 / Real.pi) * (4.5 - Real.log 2) ≤ (4.5 - 0.693147) / 3.1415 := by
      calc (1 / Real.pi) * (4.5 - Real.log 2) ≤ (1 / Real.pi) * (4.5 - 0.693147) :=
            mul_le_mul_of_nonneg_left hnum (by positivity)
        _ ≤ (1 / 3.1415) * (4.5 - 0.693147) := mul_le_mul_of_nonneg_right hinv_pi_hi (by norm_num)
        _ = (4.5 - 0.693147) / 3.1415 := by ring
    have h2 : (1 / Real.pi) * (4.5 - Real.log 2) + (1.5 * 0.35 + 0.35 / 2 + 0.35 / 10000) ≤ 1.913 := by
      linarith only [h1]
    calc (1 / Real.pi) * ((4.5 - Real.log 2) * Real.log (q : ℝ)) +
          (1.5 * 0.35 + 0.35 / 2 + 0.35 / 10000) * Real.log (q : ℝ)
        = ((1 / Real.pi) * (4.5 - Real.log 2) + (1.5 * 0.35 + 0.35 / 2 + 0.35 / 10000)) * Real.log (q : ℝ) := by ring
      _ ≤ 1.913 * Real.log (q : ℝ) := mul_le_mul_of_nonneg_right h2 hDq_nn
  have hconst_bnd :
      (1 / Real.pi) * (3 * (Real.log 2 - K) + K * Real.log 2 - (Real.log 2) ^ 2 / 2 + 1.5 * (0.5 - K)) +
      (1.5 * (0.35 * Real.log 2 + 6.5) + 6.5 / 2 + 0.35 * (1 + Real.log 2) / 2 + (6.5 + 0.35 / 3) / 10000) ≤ 11.050 := by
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

private lemma nonprincipal_smooth_bound_q (hGRH : GRHHyp) {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    (χ : DirichletCharacter ℂ d) (hχ1 : χ ≠ 1) {x y δ : ℝ}
    (hx : 340000 ≤ x) (hd_lt : (d : ℝ) < Real.sqrt x)
    (hδ_lo : 2 / Real.sqrt x ≤ δ) (hδ18 : δ ≤ 1 / 18) (hU10000 : 10000 ≤ 2 / δ)
    (hy_lo : x * Real.exp (-δ) ≤ y) (hy_hi : y ≤ x * Real.exp δ) :
    ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ ≤
      Real.sqrt y * (1 + δ ^ 2 / 8) *
        ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (χ.conductor : ℝ) * Real.log (2 / δ)) -
          0.425 * Real.log (2 / δ) + 1.913 * Real.log (χ.conductor : ℝ) + 11.052) +
      ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
        5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)) := by
  have hx0 : 0 < x := by linarith only [hx]
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have hδ12 : δ ≤ 1 / 2 := hδ18.trans (by norm_num)
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_lo
  have hexp_neg : 1 - δ ≤ Real.exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
  have hy2 : 2 ≤ y := by
    have : 17 / 18 ≤ Real.exp (-δ) := by linarith only [hexp_neg, hδ18]
    nlinarith only [this, hy_lo, hx]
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
      nlinarith only [this, hy2])
    exact mul_le_mul hcard hlog_y hlog_nn (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d)))
      (Real.log_pos (by norm_num)).le)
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
    have him : 0 < |ρ.im| := by linarith only [hU', hU10000]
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
    (Cm := 1 + δ ^ 2 / 32) (Ct := 1 + δ ^ 2 / 8) (by linarith only [hU10000]) hUT (by positivity) hCmCt Z hZ_mem w0 hw1 hw2 hw3
  have hztail_qm := primitiveCharacter_zero_tail (by omega : 1 ≤ qmaxNat d) hqm_le_d hx hd_lt hδ0 hδ_lo
  have hztail_q : U ^ 2 * nUpper q T / T ^ 3 ≤ 0.002 := by
    have hq0' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hqmR' : (q : ℝ) ≤ (qmaxNat d : ℝ) := by exact_mod_cast hqm
    have hTpos : 0 < T := by positivity
    have hqt : nUpper q T ≤ nUpper (qmaxNat d) T := by
      unfold nUpper
      have h1 : Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) ≤
          Real.log ((qmaxNat d : ℝ) * T / (2 * Real.pi * Real.exp 1)) :=
        Real.log_le_log (by positivity) (by gcongr)
      have h2 : Real.log ((q : ℝ) * T) ≤ Real.log ((qmaxNat d : ℝ) * T) :=
        Real.log_le_log (by positivity) (by gcongr)
      gcongr
    have hle : U ^ 2 * nUpper q T / T ^ 3 ≤ U ^ 2 * nUpper (qmaxNat d) T / T ^ 3 := by gcongr
    exact hle.trans hztail_qm
  have h12_nn : 0 ≤ zeroSumPart12 q U := zeroSumPart12_nonneg hq2 (by linarith only [hU10000])
  have hzb := zeroSum_bound_10000 hq2 hU10000
  have hzs_ub : (1 + δ ^ 2 / 32) * zeroSumPart12 q U + (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q T / T ^ 3) ≤
      (1 + δ ^ 2 / 8) * ((1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) -
        0.425 * Real.log U + 1.913 * Real.log (q : ℝ) + 11.052) := by
    have h12_le : (1 + δ ^ 2 / 32) * zeroSumPart12 q U ≤ (1 + δ ^ 2 / 8) * zeroSumPart12 q U :=
      mul_le_mul_of_nonneg_right hCmCt h12_nn
    have h3_le : (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q T / T ^ 3) ≤
        (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + 0.002) := by gcongr
    calc (1 + δ ^ 2 / 32) * zeroSumPart12 q U + (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q T / T ^ 3)
        ≤ (1 + δ ^ 2 / 8) * (zeroSumPart12 q U + zeroSumPart3 q U + 0.002) := by linarith only [h12_le, h3_le]
      _ ≤ (1 + δ ^ 2 / 8) * ((1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) -
            0.425 * Real.log U + 1.913 * Real.log (q : ℝ) + 11.052) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith only [hzb]
  have hzero_le : ‖∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖ ≤
      Real.sqrt y * (1 + δ ^ 2 / 8) *
        ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (q : ℝ) * Real.log (2 / δ)) -
          0.425 * Real.log (2 / δ) + 1.913 * Real.log (q : ℝ) + 11.052) := by
    calc ‖∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖
        ≤ ∑ z ∈ Z, w z := norm_sum_le _ _
      _ = Real.sqrt y * ∑ z ∈ Z, w0 z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ρ hρ => hw_eq ρ hρ
      _ ≤ Real.sqrt y * ((1 + δ ^ 2 / 32) * zeroSumPart12 q U +
            (1 + δ ^ 2 / 8) * (zeroSumPart3 q U + U ^ 2 * nUpper q T / T ^ 3)) :=
          mul_le_mul_of_nonneg_left hzsum (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt y * ((1 + δ ^ 2 / 8) * ((1 / Real.pi) * ((Real.log U) ^ 2 / 2 + Real.log (q : ℝ) * Real.log U) -
            0.425 * Real.log U + 1.913 * Real.log (q : ℝ) + 11.052)) :=
          mul_le_mul_of_nonneg_left hzs_ub (Real.sqrt_nonneg _)
      _ = _ := by ring
  let S_χ := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)
  let S_prim := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q)
  let Zs := ∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z
  have hprim : ‖S_prim‖ ≤
      Real.sqrt y * (1 + δ ^ 2 / 8) *
        ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (q : ℝ) * Real.log (2 / δ)) -
          0.425 * Real.log (2 / δ) + 1.913 * Real.log (q : ℝ) + 11.052) +
      ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 + 5 * (Real.log x + 2 * δ)) := by
    have h2 : ‖S_prim + Zs‖ ≤
        0.002 + ((3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.01 + 5 * (Real.log x + 2 * δ)) := by
      linarith only [hZ_bnd, hgm_tail, hlow_ub, hlog_y_ub]
    have htri : ‖S_prim‖ ≤ ‖S_prim + Zs‖ + ‖Zs‖ := by
      calc ‖S_prim‖ = ‖(S_prim + Zs) - Zs‖ := by congr 1; ring
        _ ≤ ‖S_prim + Zs‖ + ‖Zs‖ := norm_sub_le _ _
    linarith only [htri, h2, hzero_le]
  have htri2 : ‖S_χ‖ ≤ ‖S_χ - S_prim‖ + ‖S_prim‖ := by
    calc ‖S_χ‖ = ‖(S_χ - S_prim) + S_prim‖ := by ring_nf
      _ ≤ ‖S_χ - S_prim‖ + ‖S_prim‖ := norm_add_le _ _
  have h1 : ‖S_χ - S_prim‖ ≤ (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ) := heuler.trans heuler_ub
  linarith only [htri2, h1, hprim]

private def qmaxNat1 (m : ℕ) : ℕ := if m ≤ 2 then 1 else qmaxNat m

private lemma card_nonprincipal (m : ℕ) [NeZero m] :
    (Finset.univ.filter (fun χ : DirichletCharacter ℂ m => χ ≠ 1)).card = m.totient - 1 := by
  classical
  have hc1 := Finset.card_filter_add_card_filter_not (fun χ : DirichletCharacter ℂ m => χ ≠ 1) (s := Finset.univ)
  have heq1 : (Finset.univ.filter (fun χ : DirichletCharacter ℂ m => ¬ χ ≠ 1)) = {1} := by ext χ; simp
  rw [heq1, Finset.card_singleton] at hc1
  have hcard_univ : (Finset.univ : Finset (DirichletCharacter ℂ m)).card = m.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hpos : 1 ≤ m.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  omega

private lemma conductor_le_qmaxNat1_of_ne_one {m : ℕ} [NeZero m]
    (ψ : DirichletCharacter ℂ m) (hψ : ψ ≠ 1) :
    ψ.conductor ≤ qmaxNat1 m := by
  by_cases hm : m ≤ 2
  · have hm_tot : m.totient = 1 := by
      have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
      have : m = 1 ∨ m = 2 := by omega
      rcases this with rfl | rfl <;> decide
    have hcard := card_nonprincipal m
    rw [hm_tot] at hcard
    have hmem : ψ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ m => χ ≠ 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ ψ, hψ⟩
    have hpos : 0 < (Finset.univ.filter (fun χ : DirichletCharacter ℂ m => χ ≠ 1)).card :=
      Finset.card_pos.mpr ⟨ψ, hmem⟩
    omega
  · unfold qmaxNat1
    simp [hm]
    exact conductor_le_qmaxNat (by omega) ψ

private lemma sum_log_cond_le_of_two_divisors {d m₁ m₂ : ℕ} [NeZero d]
    (hd : 3 ≤ d) (hm₁_pos : 1 ≤ m₁) (hm₂_pos : 1 ≤ m₂)
    (hm₁ : m₁ ∣ d) (hm₂ : m₂ ∣ d) (hcop : Nat.Coprime m₁ m₂) :
    (m₁.totient - 1) + (m₂.totient - 1) ≤ d.totient - 1 ∧
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), Real.log (χ.conductor : ℝ) ≤
      ((m₁.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m₁ : ℝ) +
      ((m₂.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m₂ : ℝ) +
      ((d.totient - 1 - (m₁.totient - 1) - (m₂.totient - 1) : ℕ) : ℝ) * Real.log (qmaxNat d : ℝ) := by
  classical
  have : NeZero m₁ := ⟨by omega⟩
  have : NeZero m₂ := ⟨by omega⟩
  let S := Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)
  let S₁ := Finset.univ.filter (fun ψ : DirichletCharacter ℂ m₁ => ψ ≠ 1)
  let S₂ := Finset.univ.filter (fun ψ : DirichletCharacter ℂ m₂ => ψ ≠ 1)
  let A₁ := S₁.image (DirichletCharacter.changeLevel hm₁)
  let A₂ := S₂.image (DirichletCharacter.changeLevel hm₂)
  have hA₁_sub : A₁ ⊆ S := by
    intro χ hχ
    rcases Finset.mem_image.mp hχ with ⟨ψ, hψ, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro heq
    exact (Finset.mem_filter.mp hψ).2 ((DirichletCharacter.changeLevel_eq_one_iff hm₁).mp heq)
  have hA₂_sub : A₂ ⊆ S := by
    intro χ hχ
    rcases Finset.mem_image.mp hχ with ⟨ψ, hψ, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro heq
    exact (Finset.mem_filter.mp hψ).2 ((DirichletCharacter.changeLevel_eq_one_iff hm₂).mp heq)
  have hdisj : Disjoint A₁ A₂ := by
    refine Finset.disjoint_left.mpr fun χ hχ₁ hχ₂ => ?_
    rcases Finset.mem_image.mp hχ₁ with ⟨ψ₁, hψ₁, h1⟩
    rcases Finset.mem_image.mp hχ₂ with ⟨ψ₂, _, h2⟩
    have hdvd₁ : χ.conductor ∣ m₁ := by
      rw [← h1, ψ₁.conductor_changeLevel hm₁]
      exact ψ₁.conductor_dvd_level
    have hdvd₂ : χ.conductor ∣ m₂ := by
      rw [← h2, ψ₂.conductor_changeLevel hm₂]
      exact ψ₂.conductor_dvd_level
    have hdvd_gcd : χ.conductor ∣ Nat.gcd m₁ m₂ := Nat.dvd_gcd hdvd₁ hdvd₂
    rw [hcop.gcd_eq_one] at hdvd_gcd
    have hc1 : χ.conductor = 1 := Nat.dvd_one.mp hdvd_gcd
    have hχ1 : χ = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hc1
    exact (Finset.mem_filter.mp (hA₁_sub hχ₁)).2 hχ1
  have hcard_S : S.card = d.totient - 1 := card_nonprincipal d
  have hcard_A₁ : A₁.card = m₁.totient - 1 := by
    rw [Finset.card_image_of_injective _ (DirichletCharacter.changeLevel_injective hm₁)]
    exact card_nonprincipal m₁
  have hcard_A₂ : A₂.card = m₂.totient - 1 := by
    rw [Finset.card_image_of_injective _ (DirichletCharacter.changeLevel_injective hm₂)]
    exact card_nonprincipal m₂
  have hunion_sub : A₁ ∪ A₂ ⊆ S := Finset.union_subset hA₁_sub hA₂_sub
  have hcard_union : (A₁ ∪ A₂).card = (m₁.totient - 1) + (m₂.totient - 1) := by
    rw [Finset.card_union_of_disjoint hdisj, hcard_A₁, hcard_A₂]
  have hle_card : (m₁.totient - 1) + (m₂.totient - 1) ≤ d.totient - 1 := by
    rw [← hcard_union, ← hcard_S]
    exact Finset.card_le_card hunion_sub
  have hcard_sdiff : (S \ (A₁ ∪ A₂)).card = d.totient - 1 - (m₁.totient - 1) - (m₂.totient - 1) := by
    have hsum := Finset.card_sdiff_add_card_eq_card hunion_sub
    omega
  have hsum_A₁ : ∑ χ ∈ A₁, Real.log (χ.conductor : ℝ) ≤
      ((m₁.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m₁ : ℝ) := by
    calc ∑ χ ∈ A₁, Real.log (χ.conductor : ℝ)
        ≤ ∑ _χ ∈ A₁, Real.log (qmaxNat1 m₁ : ℝ) := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          rcases Finset.mem_image.mp hχ with ⟨ψ, hψ, rfl⟩
          rw [ψ.conductor_changeLevel hm₁]
          have hqpos : (0 : ℝ) < (ψ.conductor : ℝ) :=
            by exact_mod_cast Nat.pos_of_ne_zero ψ.conductor_ne_zero
          have hqle : (ψ.conductor : ℝ) ≤ (qmaxNat1 m₁ : ℝ) := by
            exact_mod_cast conductor_le_qmaxNat1_of_ne_one ψ (Finset.mem_filter.mp hψ).2
          exact Real.log_le_log hqpos hqle
      _ = ((m₁.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m₁ : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_A₁]
  have hsum_A₂ : ∑ χ ∈ A₂, Real.log (χ.conductor : ℝ) ≤
      ((m₂.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m₂ : ℝ) := by
    calc ∑ χ ∈ A₂, Real.log (χ.conductor : ℝ)
        ≤ ∑ _χ ∈ A₂, Real.log (qmaxNat1 m₂ : ℝ) := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          rcases Finset.mem_image.mp hχ with ⟨ψ, hψ, rfl⟩
          rw [ψ.conductor_changeLevel hm₂]
          have hqpos : (0 : ℝ) < (ψ.conductor : ℝ) :=
            by exact_mod_cast Nat.pos_of_ne_zero ψ.conductor_ne_zero
          have hqle : (ψ.conductor : ℝ) ≤ (qmaxNat1 m₂ : ℝ) := by
            exact_mod_cast conductor_le_qmaxNat1_of_ne_one ψ (Finset.mem_filter.mp hψ).2
          exact Real.log_le_log hqpos hqle
      _ = ((m₂.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m₂ : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_A₂]
  have hsum_rem : ∑ χ ∈ S \ (A₁ ∪ A₂), Real.log (χ.conductor : ℝ) ≤
      ((d.totient - 1 - (m₁.totient - 1) - (m₂.totient - 1) : ℕ) : ℝ) * Real.log (qmaxNat d : ℝ) := by
    calc ∑ χ ∈ S \ (A₁ ∪ A₂), Real.log (χ.conductor : ℝ)
        ≤ ∑ _χ ∈ S \ (A₁ ∪ A₂), Real.log (qmaxNat d : ℝ) := by
          refine Finset.sum_le_sum fun χ _ => ?_
          have hqpos : (0 : ℝ) < (χ.conductor : ℝ) :=
            by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
          have hqle : (χ.conductor : ℝ) ≤ (qmaxNat d : ℝ) := by
            exact_mod_cast conductor_le_qmaxNat hd χ
          exact Real.log_le_log hqpos hqle
      _ = ((d.totient - 1 - (m₁.totient - 1) - (m₂.totient - 1) : ℕ) : ℝ) * Real.log (qmaxNat d : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_sdiff]
  have hsplit : ∑ χ ∈ S, Real.log (χ.conductor : ℝ) =
      (∑ χ ∈ A₁, Real.log (χ.conductor : ℝ)) + (∑ χ ∈ A₂, Real.log (χ.conductor : ℝ)) +
      (∑ χ ∈ S \ (A₁ ∪ A₂), Real.log (χ.conductor : ℝ)) := by
    rw [← Finset.sum_union hdisj, add_comm, Finset.sum_sdiff hunion_sub]
  refine ⟨hle_card, ?_⟩
  linarith only [hsplit, hsum_A₁, hsum_A₂, hsum_rem]

private lemma part2_norm_error_hi_gen (hGRH : GRHHyp) {d a m₁ m₂ : ℕ}
    (hd : 3 ≤ d) (hd30 : d ≤ 30) (ha : Nat.Coprime a d)
    (hm₁_pos : 1 ≤ m₁) (hm₂_pos : 1 ≤ m₂) (hm₁ : m₁ ∣ d) (hm₂ : m₂ ∣ d) (hcop : Nat.Coprime m₁ m₂)
    {x : ℝ} (hx : 1000000000000 ≤ x) :
    let φ : ℝ := (d.totient : ℝ)
    let c : ℝ := 4 * φ
    let δ : ℝ := c / Real.sqrt x
    let avgL : ℝ :=
      (((m₁.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m₁ : ℝ) +
       ((m₂.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m₂ : ℝ) +
       ((d.totient - 1 - (m₁.totient - 1) - (m₂.totient - 1) : ℕ) : ℝ) * Real.log (qmaxNat d : ℝ)) /
      (φ - 1)
    let p123 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + avgL * Real.log (2 / δ)) -
      0.425 * Real.log (2 / δ) + 1.913 * avgL + 11.052
    let extra : ℝ := (3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
      5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)
    let err_hi : ℝ := ((φ - 1) / φ) * ((1 + 0.55 * δ) * p123 + extra / Real.sqrt x) +
      (1 / φ) * (1 + 1.1 * δ) * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) +
      (c / φ) * (1 + 1.2 * δ)
    psiAP x d a ≤ x / φ + Real.sqrt x * err_hi := by
  have : NeZero d := ⟨by omega⟩
  intro φ c δ avgL p123 extra err_hi
  have hx340 : (340000 : ℝ) ≤ x := by linarith only [hx]
  have hx0 : 0 < x := by linarith only [hx]
  have hsx_ge : (1000000 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hsx_pos : 0 < Real.sqrt x := by linarith only [hsx_ge]
  have hφ2 : (2 : ℝ) ≤ φ := by dsimp [φ]; exact_mod_cast totient_ge_two_of_three_le hd
  have hφ_le30 : φ ≤ 30 := by
    dsimp [φ]
    have h1 : d.totient ≤ d := Nat.totient_le d
    exact_mod_cast (h1.trans hd30)
  have hφpos : 0 < φ := by linarith only [hφ2]
  have hφm1_pos : 0 < φ - 1 := by linarith only [hφ2]
  have hc_ge8 : (8 : ℝ) ≤ c := by dsimp [c]; linarith only [hφ2]
  have hc_le120 : c ≤ 120 := by dsimp [c]; linarith only [hφ_le30]
  have hd_lt : (d : ℝ) < Real.sqrt x := by
    have hd30R : (d : ℝ) ≤ 30 := by exact_mod_cast hd30
    linarith only [hd30R, hsx_ge]
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_lo : 2 / Real.sqrt x ≤ δ := by dsimp [δ]; gcongr; linarith only [hc_ge8]
  have hδ18 : δ ≤ 1 / 18 := by
    dsimp [δ]
    rw [div_le_iff₀ hsx_pos]
    linarith only [hc_le120, hsx_ge]
  have hU10000 : 10000 ≤ 2 / δ := by
    rw [le_div_iff₀ hδ0]
    have h1 : δ ≤ 120 / 1000000 := by
      dsimp [δ]
      calc c / Real.sqrt x ≤ 120 / Real.sqrt x := by gcongr
        _ ≤ 120 / 1000000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_ge
    linarith only [h1]
  have hsw_hi := (smoothPhi_ap_sandwich (by linarith only [hx] : 2 ≤ x) hδ0 d a).2
  obtain ⟨y, hy_def⟩ : ∃ y : ℝ, y = x * Real.exp δ := ⟨_, rfl⟩
  have hy_pos : 0 < y := by rw [hy_def]; positivity
  have hyl : x * Real.exp (-δ) ≤ y := by rw [hy_def]; gcongr; linarith only [hδ0]
  have hyh : y ≤ x * Real.exp δ := hy_def.le
  have hsy_sq : Real.sqrt y = Real.sqrt x * Real.exp (δ / 2) := by
    rw [hy_def, Real.sqrt_mul hx0.le]
    congr 1
    refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
    rw [← Real.exp_add]; ring_nf
  have hcards : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)).card : ℝ) = φ - 1 := by
    have h1 := card_nonprincipal d
    have h2 : 1 ≤ d.totient := by have := totient_ge_two_of_three_le hd; omega
    have h3 : ((d.totient - 1 : ℕ) : ℝ) = φ - 1 := by dsimp [φ]; rw [Nat.cast_sub h2]; simp
    rw [h1, h3]
  have horth := smooth_orthogonality (d := d) ha y δ
  let S_ap := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) else (0 : ℝ)
  let S_princ := (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) *
        (1 : DirichletCharacter ℂ d) (n : ZMod d)).re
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
  have hdiff_eq : |φ * S_ap - S_princ| =
      |(∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), χ (a : ZMod d)⁻¹ *
        ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)).re| := by
    rw [hS_ap_re, horth, hsplit_char, Complex.add_re]; congr 1; dsimp [S_princ]; ring
  have hsum_cond := (sum_log_cond_le_of_two_divisors hd hm₁_pos hm₂_pos hm₁ hm₂ hcop).2
  have hlogU_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by linarith only [hU10000])
  have hcoeff_nn : 0 ≤ Real.sqrt y * (1 + δ ^ 2 / 8) * ((1 / Real.pi) * Real.log (2 / δ) + 1.913) := by
    have : 0 ≤ (1 / Real.pi) * Real.log (2 / δ) + 1.913 := by positivity
    positivity
  have ho_raw : |φ * S_ap - S_princ| ≤ (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) := by
    rw [hdiff_eq]
    let S := Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)
    let C0 : ℝ := Real.sqrt y * (1 + δ ^ 2 / 8) *
        ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2) - 0.425 * Real.log (2 / δ) + 11.052) + extra
    let C1 : ℝ := Real.sqrt y * (1 + δ ^ 2 / 8) * ((1 / Real.pi) * Real.log (2 / δ) + 1.913)
    have hbound_S :
        ∑ χ ∈ S, ‖χ (a : ZMod d)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
            ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)‖ ≤
        ∑ χ ∈ S, (C0 + C1 * Real.log (χ.conductor : ℝ)) := by
      refine Finset.sum_le_sum fun χ hχ => ?_
      have hχ1 : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
      rw [norm_mul]
      have h1 := mul_le_of_le_one_left
        (norm_nonneg (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)))
        (χ.norm_le_one (a : ZMod d)⁻¹)
      have h2 := nonprincipal_smooth_bound_q hGRH hd χ hχ1 hx340 hd_lt hδ_lo hδ18 hU10000 hyl hyh
      have h3 : Real.sqrt y * (1 + δ ^ 2 / 8) *
          ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + Real.log (χ.conductor : ℝ) * Real.log (2 / δ)) -
            0.425 * Real.log (2 / δ) + 1.913 * Real.log (χ.conductor : ℝ) + 11.052) + extra =
          C0 + C1 * Real.log (χ.conductor : ℝ) := by
        dsimp [C0, C1, extra]; ring
      exact (h1.trans h2).trans h3.le
    have hsum_eval :
        ∑ χ ∈ S, (C0 + C1 * Real.log (χ.conductor : ℝ)) ≤
        (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcards, ← Finset.mul_sum]
      have hmul : C1 * (∑ χ ∈ S, Real.log (χ.conductor : ℝ)) ≤ C1 * ((φ - 1) * avgL) := by
        have havg : (φ - 1) * avgL =
            ((m₁.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m₁ : ℝ) +
            ((m₂.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m₂ : ℝ) +
            ((d.totient - 1 - (m₁.totient - 1) - (m₂.totient - 1) : ℕ) : ℝ) * Real.log (qmaxNat d : ℝ) := by
          dsimp [avgL]; field_simp [hφm1_pos.ne']
        rw [havg]
        exact mul_le_mul_of_nonneg_left hsum_cond hcoeff_nn
      have halg : (φ - 1) * C0 + C1 * ((φ - 1) * avgL) =
          (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) := by
        dsimp [C0, C1, p123]; ring
      linarith only [hmul, halg]
    have hnorm_sum := norm_sum_le S (fun χ => χ (a : ZMod d)⁻¹ *
      ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d))
    exact (Complex.abs_re_le_norm _).trans (hnorm_sum.trans (hbound_S.trans hsum_eval))
  have ho := (abs_le.mp ho_raw).2
  have hylo : 73.2 ≤ y * Real.exp (-δ) := by
    have : y * Real.exp (-δ) = x := by rw [hy_def, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith only [this, hx]
  have hprinc := (smooth_principal_avg_bounds hGRH hd hylo hδ0).2
  have hyexp_x : y * Real.exp δ = x * Real.exp (2 * δ) := by rw [hy_def, mul_assoc, ← Real.exp_add, two_mul]
  have hsqrt_x2 : Real.sqrt (x * Real.exp (2 * δ)) = Real.sqrt x * Real.exp δ := by
    rw [Real.sqrt_mul hx0.le]
    congr 1
    refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
    rw [← Real.exp_add]; ring_nf
  have hlog_x2 : Real.log (x * Real.exp (2 * δ)) = Real.log x + 2 * δ := by
    rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
  conv at hprinc => rhs; rw [hyexp_x, hsqrt_x2, hlog_x2]
  have hsinh2 : ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 ≤ 1 + δ ^ 2 / 8 := by
    have heq : (Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ =
        (Real.exp (δ / 2) - Real.exp (-(δ / 2))) / (2 * (δ / 2)) := by ring
    rw [heq]
    have hs := sinh_div_sq_le (by positivity : 0 < δ / 2) (by linarith only [hδ18])
    linarith only [hs]
  have hexp_11 : Real.exp δ ≤ 1 + 1.1 * δ := by
    have he1 : Real.exp δ - 1 ≤ δ + δ ^ 2 := exp_sub_one_le_of_nonneg_le_half hδ0.le (by linarith only [hδ18])
    have hsq : δ ^ 2 ≤ 0.1 * δ := by nlinarith only [hδ0, hδ18]
    linarith only [he1, hsq]
  have hexp_half_55 : Real.exp (δ / 2) * (1 + δ ^ 2 / 8) ≤ 1 + 0.55 * δ := by
    have he1 : Real.exp (δ / 2) - 1 ≤ δ / 2 + (δ / 2) ^ 2 :=
      exp_sub_one_le_of_nonneg_le_half (by positivity) (by linarith only [hδ18])
    have hprod : Real.exp (δ / 2) * (1 + δ ^ 2 / 8) ≤ (1 + δ / 2 + (δ / 2) ^ 2) * (1 + δ ^ 2 / 8) :=
      mul_le_mul (by linarith only [he1]) le_rfl (by positivity) (by positivity)
    have hexp_alg : (1 + δ / 2 + (δ / 2) ^ 2) * (1 + δ ^ 2 / 8) =
        1 + δ / 2 + (3 / 8 : ℝ) * δ ^ 2 + (1 / 16 : ℝ) * δ ^ 3 + (1 / 32 : ℝ) * δ ^ 4 := by ring
    have hsq1 : δ ^ 2 ≤ 1 / 324 := by nlinarith only [hδ0, hδ18]
    have hsq : δ ^ 2 ≤ (1 / 18 : ℝ) * δ := by nlinarith only [hδ0, hδ18]
    have hcb1 : δ ^ 3 ≤ 1 / 5832 := by nlinarith only [hsq1, hδ0, hδ18]
    have hcb : δ ^ 3 ≤ (1 / 324 : ℝ) * δ := by nlinarith only [hsq1, hδ0]
    have hq4 : δ ^ 4 ≤ (1 / 5832 : ℝ) * δ := by nlinarith only [hcb1, hδ0]
    rw [hexp_alg] at hprod
    linarith only [hprod, hsq, hcb, hq4, hδ0]
  have hexp_12 : Real.exp δ * (1 + δ ^ 2 / 8) - 1 ≤ δ * (1 + 1.2 * δ) := by
    have he1 : Real.exp δ - 1 ≤ δ + δ ^ 2 := exp_sub_one_le_of_nonneg_le_half hδ0.le (by linarith only [hδ18])
    have h18_sq : δ ^ 2 ≤ 1 / 324 := by nlinarith only [hδ0, hδ18]
    have hprod : Real.exp δ * (1 + δ ^ 2 / 8) ≤ (1 + δ + δ ^ 2) * (1 + δ ^ 2 / 8) :=
      mul_le_mul (by linarith only [he1]) le_rfl (by positivity) (by positivity)
    have hexp_ring : (1 + δ + δ ^ 2) * (1 + δ ^ 2 / 8) - 1 =
        δ + (9 / 8 : ℝ) * δ ^ 2 + (δ ^ 2 * (δ + δ ^ 2)) / 8 := by ring
    have hdeg : δ ^ 2 * (δ + δ ^ 2) ≤ δ ^ 2 * (1 / 18 + 1 / 324) :=
      mul_le_mul_of_nonneg_left (by linarith only [hδ18, h18_sq]) (sq_nonneg δ)
    linarith only [hprod, hexp_ring, hdeg, sq_nonneg δ]
  have hsh_hi : y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 - x ≤ Real.sqrt x * c * (1 + 1.2 * δ) := by
    calc y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 - x
        ≤ y * (1 + δ ^ 2 / 8) - x := by gcongr
      _ = x * (Real.exp δ * (1 + δ ^ 2 / 8) - 1) := by rw [hy_def]; ring
      _ ≤ x * (δ * (1 + 1.2 * δ)) := mul_le_mul_of_nonneg_left hexp_12 hx0.le
      _ = (Real.sqrt x * Real.sqrt x) * (c / Real.sqrt x * (1 + 1.2 * δ)) := by rw [Real.mul_self_sqrt hx0.le]
      _ = Real.sqrt x * c * (1 + 1.2 * δ) := by field_simp [hsx_pos.ne']
  have hsw' : psiAP x d a ≤ S_ap := by simpa only [← hy_def] using hsw_hi
  have hp123_nn : 0 ≤ p123 := by
    have havg_nn : 0 ≤ avgL := by
      dsimp [avgL]
      apply div_nonneg _ hφm1_pos.le
      have hqm1 : 1 ≤ qmaxNat1 m₁ := by
        unfold qmaxNat1 qmaxNat; split_ifs <;> omega
      have hqm2 : 1 ≤ qmaxNat1 m₂ := by
        unfold qmaxNat1 qmaxNat; split_ifs <;> omega
      have hqmd : 1 ≤ qmaxNat d := by unfold qmaxNat; split_ifs <;> omega
      have hl1 : 0 ≤ Real.log (qmaxNat1 m₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hqm1)
      have hl2 : 0 ≤ Real.log (qmaxNat1 m₂ : ℝ) := Real.log_nonneg (by exact_mod_cast hqm2)
      have hld : 0 ≤ Real.log (qmaxNat d : ℝ) := Real.log_nonneg (by exact_mod_cast hqmd)
      positivity
    have hpi_hi : Real.pi ≤ 4 := by linarith only [Real.pi_lt_d4]
    have h1 : (1 / 4 : ℝ) ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos hpi_hi
    have hquad : 0 ≤ (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2) - 0.425 * Real.log (2 / δ) + 11.052 := by
      have hlu2 : (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2) ≥ (1 / 4 : ℝ) * ((Real.log (2 / δ)) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      nlinarith only [hlu2, sq_nonneg (Real.log (2 / δ) - 1.7)]
    have havg_t : 0 ≤ (1 / Real.pi) * (avgL * Real.log (2 / δ)) + 1.913 * avgL := by positivity
    dsimp [p123]; linarith only [hquad, havg_t]
  have h1 : φ * psiAP x d a - x ≤
      Real.sqrt x * c * (1 + 1.2 * δ) +
      Real.sqrt x * (1 + 1.1 * δ) * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) +
      (φ - 1) * (Real.sqrt x * (1 + 0.55 * δ) * p123 + extra) := by
    have hmul_sy : Real.sqrt y * (1 + δ ^ 2 / 8) * p123 ≤ Real.sqrt x * (1 + 0.55 * δ) * p123 := by
      rw [hsy_sq]
      calc Real.sqrt x * Real.exp (δ / 2) * (1 + δ ^ 2 / 8) * p123
          = Real.sqrt x * (Real.exp (δ / 2) * (1 + δ ^ 2 / 8)) * p123 := by ring
        _ ≤ Real.sqrt x * (1 + 0.55 * δ) * p123 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_half_55 hsx_pos.le) hp123_nn
    have hprinc_ub : Real.sqrt x * Real.exp δ * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) ≤
        Real.sqrt x * (1 + 1.1 * δ) * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) := by
      gcongr
    have hmul_phi := mul_le_mul_of_nonneg_left hsw' hφpos.le
    have ho_le : (φ - 1) * (Real.sqrt y * (1 + δ ^ 2 / 8) * p123 + extra) ≤
        (φ - 1) * (Real.sqrt x * (1 + 0.55 * δ) * p123 + extra) := by
      gcongr
    linarith only [hmul_phi, ho, ho_le, hprinc, hprinc_ub, hsh_hi]
  have halg : Real.sqrt x * (φ * err_hi) =
      (φ - 1) * (Real.sqrt x * (1 + 0.55 * δ) * p123 + extra) +
      Real.sqrt x * (1 + 1.1 * δ) * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) +
      Real.sqrt x * c * (1 + 1.2 * δ) := by
    dsimp [err_hi]; field_simp [hφpos.ne', hsx_pos.ne']
  have hdiv_eq : x / φ + Real.sqrt x * err_hi = (x + φ * (Real.sqrt x * err_hi)) / φ := by
    field_simp [hφpos.ne']
  rw [hdiv_eq]
  refine (le_div_iff₀' hφpos).mpr ?_
  calc φ * psiAP x d a = (φ * psiAP x d a - x) + x := by ring
    _ ≤ Real.sqrt x * (φ * err_hi) + x := add_le_add (by linarith only [h1, halg]) le_rfl
    _ = x + φ * (Real.sqrt x * err_hi) := by ring

private def phi30 (n : ℕ) : ℕ :=
  match n with
  | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 4 | 6 => 2 | 7 => 6 | 8 => 4
  | 9 => 6 | 10 => 4 | 11 => 10 | 12 => 4 | 13 => 12 | 14 => 6 | 15 => 8
  | 16 => 8 | 17 => 16 | 18 => 6 | 19 => 18 | 20 => 8 | 21 => 12 | 22 => 10
  | 23 => 22 | 24 => 8 | 25 => 20 | 26 => 12 | 27 => 18 | 28 => 12 | 29 => 28
  | 30 => 8 | _ => 0

private lemma phi30_eq_totient {n : ℕ} (h1 : 1 ≤ n) (h30 : n ≤ 30) : phi30 n = n.totient := by
  interval_cases n <;> decide

private def divPair (d : ℕ) : ℕ × ℕ :=
  match d with
  | 8 => (4, 1) | 9 => (3, 1) | 12 => (3, 4) | 15 => (5, 3)
  | 16 => (8, 1) | 18 => (3, 1) | 20 => (5, 4) | 21 => (7, 3)
  | 24 => (8, 3) | 25 => (5, 1) | 27 => (9, 1) | 28 => (7, 4)
  | 30 => (5, 3) | _ => (1, 1)

private def checkMod (sqA lB d : ℕ) : Bool :=
  let ph := phi30 d
  let p := divPair d
  let m1 := p.1
  let m2 := p.2
  let ph1 := phi30 m1
  let ph2 := phi30 m2
  if decide (3 ≤ d ∧ d ≤ 30 ∧ 2 ≤ ph ∧ 1 ≤ m1 ∧ m1 ≤ 30 ∧ 1 ≤ m2 ∧ m2 ≤ 30 ∧
      m1 ∣ d ∧ m2 ∣ d ∧ Nat.Coprime m1 m2 ∧ (ph1 - 1) + (ph2 - 1) ≤ ph - 1 ∧
      0 < sqA ∧ 0 < lB) then
    let c : ℚ := (4 * ph : ℕ)
    let phQ : ℚ := (ph : ℕ)
    let sqAQ : ℚ := (sqA : ℕ)
    let lBQ : ℚ := ((lB : ℕ) : ℚ) / 1000000
    let piLo : ℚ := 3141592 / 1000000
    let l2Lo : ℚ := 693147 / 1000000
    let c1 : ℚ := (ph1 - 1 : ℕ)
    let c2 : ℚ := (ph2 - 1 : ℕ)
    let crem : ℚ := (ph - 1 - (ph1 - 1) - (ph2 - 1) : ℕ)
    let avgL : ℚ :=
      (c1 * (((logHi (qmaxNat1 m1) : ℕ) : ℚ) / 1000000) +
       c2 * (((logHi (qmaxNat1 m2) : ℕ) : ℚ) / 1000000) +
       crem * (((logHi (qmaxNat d) : ℕ) : ℚ) / 1000000)) / (phQ - 1)
    let dHi : ℚ := c / sqAQ
    let LUHi : ℚ := lBQ / 2 - l2Lo - (((logLo ph : ℕ) : ℚ) / 1000000)
    let p123Hi : ℚ := (1 / piLo) * (LUHi * LUHi / 2 + avgL * LUHi) -
        (425 / 1000 : ℚ) * LUHi + (1913 / 1000 : ℚ) * avgL + (11052 / 1000 : ℚ)
    let extraHi : ℚ := (3 / 2 : ℚ) * ((262 / 100 : ℚ) * (((logHi (qmaxNat d) : ℕ) : ℚ) / 1000000) +
        (1178 / 100 : ℚ)) + (12 / 1000 : ℚ) +
        (5 + (((logHi d : ℕ) : ℚ) / 1000000) / l2Lo) * (lBQ + 2 * dHi)
    let errHi : ℚ := ((phQ - 1) / phQ) * ((1 + (55 / 100 : ℚ) * dHi) * p123Hi + extraHi / sqAQ) +
        (1 / phQ) * (1 + (11 / 10 : ℚ) * dHi) * (lBQ + 2 * dHi) ^ 2 / (8 * piLo) +
        (c / phQ) * (1 + (12 / 10 : ℚ) * dHi)
    let rhsLo : ℚ := sqAQ / (840 * lBQ)
    decide (9 ≤ LUHi ∧ errHi ≤ rhsLo)
  else false

private def checkSlab (sqA lB : ℕ) : Bool :=
  (List.range 28).all (fun i => checkMod sqA lB (i + 3))

private lemma checkSlab_mem {sqA lB d : ℕ} (h : checkSlab sqA lB = true) (hd3 : 3 ≤ d) (hd30 : d ≤ 30) :
    checkMod sqA lB d = true := by
  have hall := List.all_eq_true.mp h
  have hmem : d - 3 ∈ List.range 28 := List.mem_range.mpr (by omega)
  have := hall (d - 3) hmem
  rwa [show d - 3 + 3 = d by omega] at this

private lemma logLo_10000_ge : 9000000 ≤ logLo 10000 := by decide +kernel

private lemma checkMod_sound (hGRH : GRHHyp) {sqA lB B d a : ℕ}
    (hchk : checkMod sqA lB d = true) (ha : Nat.Coprime a d)
    {x : ℝ} (hx12 : 1000000000000 ≤ x)
    (hsqA : (sqA : ℝ) ≤ Real.sqrt x) (hxB : x ≤ (B : ℝ)) (hB1 : 1 ≤ B)
    (hlB : logHi B ≤ lB) :
    psiAP x d a - x / (d.totient : ℝ) ≤ x / ((840 : ℝ) * Real.log x) := by
  unfold checkMod at hchk
  dsimp only at hchk
  split_ifs at hchk with hcond
  rcases decide_eq_true_eq.mp hcond with
    ⟨hd3, hd30, hph2_n, hm1_1, hm1_30, hm2_1, hm2_30, hm1_dvd, hm2_dvd, hcop, _, hsqA_pos_n, hlB_pos_n⟩
  rcases decide_eq_true_eq.mp hchk with ⟨hLU9_q, herr_q⟩
  set m1 := (divPair d).1
  set m2 := (divPair d).2
  have hph_eq : phi30 d = d.totient := phi30_eq_totient (by omega) hd30
  have hph1_eq : phi30 m1 = m1.totient := phi30_eq_totient hm1_1 hm1_30
  have hph2_eq : phi30 m2 = m2.totient := phi30_eq_totient hm2_1 hm2_30
  have hmain := part2_norm_error_hi_gen hGRH hd3 hd30 ha hm1_1 hm2_1 hm1_dvd hm2_dvd hcop hx12
  dsimp only at hmain
  set φ : ℝ := (d.totient : ℝ)
  set c : ℝ := 4 * φ
  set δ : ℝ := c / Real.sqrt x
  set avgL : ℝ :=
    (((m1.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m1 : ℝ) +
     ((m2.totient - 1 : ℕ) : ℝ) * Real.log (qmaxNat1 m2 : ℝ) +
     ((d.totient - 1 - (m1.totient - 1) - (m2.totient - 1) : ℕ) : ℝ) * Real.log (qmaxNat d : ℝ)) /
    (φ - 1)
  set p123 : ℝ := (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2 + avgL * Real.log (2 / δ)) -
    0.425 * Real.log (2 / δ) + 1.913 * avgL + 11.052
  set extra : ℝ := (3 / 2 : ℝ) * (2.62 * Real.log (qmaxNat d : ℝ) + 11.78) + 0.012 +
    5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ)
  set err_hi : ℝ := ((φ - 1) / φ) * ((1 + 0.55 * δ) * p123 + extra / Real.sqrt x) +
    (1 / φ) * (1 + 1.1 * δ) * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) +
    (c / φ) * (1 + 1.2 * δ)
  have hx0 : 0 < x := by linarith only [hx12]
  have hsx_ge : (1000000 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx12])
  have hsx_pos : 0 < Real.sqrt x := by linarith only [hsx_ge]
  have hsqA_pos : (0 : ℝ) < (sqA : ℝ) := by exact_mod_cast hsqA_pos_n
  have hlB_pos : (0 : ℝ) < (lB : ℝ) / 1000000 := by
    have : (0 : ℝ) < (lB : ℝ) := by exact_mod_cast hlB_pos_n
    positivity
  have hφ2 : (2 : ℝ) ≤ φ := by dsimp [φ]; rw [← hph_eq]; exact_mod_cast hph2_n
  have hφpos : 0 < φ := by linarith only [hφ2]
  have hφm1_pos : 0 < φ - 1 := by linarith only [hφ2]
  have hc_pos : 0 < c := by dsimp [c]; linarith only [hφ2]
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hpi_lo : (3.141592 : ℝ) ≤ Real.pi := Real.pi_gt_d6.le
  have hpi_hi : Real.pi ≤ (4 : ℝ) := by linarith only [Real.pi_lt_d4]
  have hinv_pi_le : 1 / Real.pi ≤ 1 / (3.141592 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) hpi_lo
  have hl2_lo : (0.693147 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx12])
  have hlogx_le : Real.log x ≤ (lB : ℝ) / 1000000 := by
    have h1 : Real.log x ≤ Real.log (B : ℝ) := Real.log_le_log hx0 hxB
    have h2 := (logLo_le_log_le_logHi hB1).2
    have h3 : (logHi B : ℝ) ≤ (lB : ℝ) := by exact_mod_cast hlB
    linarith only [h1, h2, h3]
  have hδ_le : δ ≤ c / (sqA : ℝ) := by
    dsimp [δ]
    exact div_le_div_of_nonneg_left hc_pos.le hsqA_pos hsqA
  have hqm1_ge1 : 1 ≤ qmaxNat1 m1 := by unfold qmaxNat1 qmaxNat; split_ifs <;> omega
  have hqm2_ge1 : 1 ≤ qmaxNat1 m2 := by unfold qmaxNat1 qmaxNat; split_ifs <;> omega
  have hqmd_ge1 : 1 ≤ qmaxNat d := by unfold qmaxNat; split_ifs <;> omega
  set avgLHi : ℝ :=
    (((m1.totient - 1 : ℕ) : ℝ) * ((logHi (qmaxNat1 m1) : ℝ) / 1000000) +
     ((m2.totient - 1 : ℕ) : ℝ) * ((logHi (qmaxNat1 m2) : ℝ) / 1000000) +
     ((d.totient - 1 - (m1.totient - 1) - (m2.totient - 1) : ℕ) : ℝ) *
       ((logHi (qmaxNat d) : ℝ) / 1000000)) / (φ - 1)
  have havgL_nn : 0 ≤ avgL := by
    dsimp [avgL]
    apply div_nonneg _ hφm1_pos.le
    have hl1 : 0 ≤ Real.log (qmaxNat1 m1 : ℝ) := Real.log_nonneg (by exact_mod_cast hqm1_ge1)
    have hl2 : 0 ≤ Real.log (qmaxNat1 m2 : ℝ) := Real.log_nonneg (by exact_mod_cast hqm2_ge1)
    have hld : 0 ≤ Real.log (qmaxNat d : ℝ) := Real.log_nonneg (by exact_mod_cast hqmd_ge1)
    positivity
  have havgL_le : avgL ≤ avgLHi := by
    dsimp [avgL, avgLHi]
    apply div_le_div_of_nonneg_right _ hφm1_pos.le
    have h1 := (logLo_le_log_le_logHi hqm1_ge1).2
    have h2 := (logLo_le_log_le_logHi hqm2_ge1).2
    have h3 := (logLo_le_log_le_logHi hqmd_ge1).2
    gcongr
  have havgLHi_nn : 0 ≤ avgLHi := havgL_nn.trans havgL_le
  set lBR : ℝ := (lB : ℝ) / 1000000
  set dHiR : ℝ := c / (sqA : ℝ)
  set LUHiR : ℝ := lBR / 2 - 0.693147 - (logLo d.totient : ℝ) / 1000000
  have hLU_eq : Real.log (2 / δ) = Real.log x / 2 - Real.log 2 - Real.log φ := by
    have h2d : 2 / δ = Real.sqrt x / (2 * φ) := by
      dsimp [δ, c]; field_simp [hsx_pos.ne', hφpos.ne']; ring
    rw [h2d, Real.log_div hsx_pos.ne' (by positivity), Real.log_sqrt hx0.le,
      Real.log_mul (by norm_num) hφpos.ne']
    ring
  have hLU_le : Real.log (2 / δ) ≤ LUHiR := by
    rw [hLU_eq]
    have hlogφ_ge : (logLo d.totient : ℝ) / 1000000 ≤ Real.log φ := by
      dsimp [φ]; exact (logLo_le_log_le_logHi (by rw [← hph_eq]; omega)).1
    dsimp [LUHiR]
    linarith only [hlogx_le, hl2_lo, hlogφ_ge]
  have hLU_ge9 : (9 : ℝ) ≤ Real.log (2 / δ) := by
    have hU10000 : (10000 : ℝ) ≤ 2 / δ := by
      have hφ_le30 : φ ≤ 30 := by dsimp [φ]; exact_mod_cast (Nat.totient_le d).trans hd30
      have hc_le120 : c ≤ 120 := by dsimp [c]; linarith only [hφ_le30]
      have h1 : δ ≤ 120 / 1000000 := by
        dsimp [δ]
        calc c / Real.sqrt x ≤ 120 / Real.sqrt x := by gcongr
          _ ≤ 120 / 1000000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_ge
      rw [le_div_iff₀ hδ0]; linarith only [h1]
    have h1 := (logLo_le_log_le_logHi (n := 10000) (by norm_num)).1
    have h2 : (9000000 : ℝ) ≤ (logLo 10000 : ℝ) := by exact_mod_cast logLo_10000_ge
    have h3 : Real.log (10000 : ℝ) ≤ Real.log (2 / δ) := Real.log_le_log (by norm_num) hU10000
    linarith only [h1, h2, h3]
  set p123HiR : ℝ := (1 / 3.141592) * (LUHiR * LUHiR / 2 + avgLHi * LUHiR) -
      0.425 * LUHiR + 1.913 * avgLHi + 11.052
  have hp123_le : p123 ≤ p123HiR := by
    have hdiff_LU : (1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2) - 0.425 * Real.log (2 / δ) ≤
        (1 / Real.pi) * (LUHiR * LUHiR / 2) - 0.425 * LUHiR := by
      have hsub : ((1 / Real.pi) * (LUHiR * LUHiR / 2) - 0.425 * LUHiR) -
          ((1 / Real.pi) * ((Real.log (2 / δ)) ^ 2 / 2) - 0.425 * Real.log (2 / δ)) =
          (LUHiR - Real.log (2 / δ)) * ((1 / Real.pi) * ((Real.log (2 / δ) + LUHiR) / 2) - 0.425) := by ring
      have hfac1 : 0 ≤ LUHiR - Real.log (2 / δ) := by linarith only [hLU_le]
      have hpi_inv : (1 / 4 : ℝ) ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos hpi_hi
      have hsum18 : (18 : ℝ) ≤ Real.log (2 / δ) + LUHiR := by linarith only [hLU_ge9, hLU_le]
      have hfac2 : 0 ≤ (1 / Real.pi) * ((Real.log (2 / δ) + LUHiR) / 2) - 0.425 := by
        have : (1 / 4 : ℝ) * (18 / 2) ≤ (1 / Real.pi) * ((Real.log (2 / δ) + LUHiR) / 2) :=
          mul_le_mul hpi_inv (by linarith only [hsum18]) (by norm_num) (by positivity)
        linarith only [this]
      have := mul_nonneg hfac1 hfac2
      linarith only [this, hsub]
    have hprod_le : avgL * Real.log (2 / δ) ≤ avgLHi * LUHiR :=
      mul_le_mul havgL_le hLU_le (by linarith only [hLU_ge9]) havgLHi_nn
    have hquad_nn : 0 ≤ LUHiR * LUHiR / 2 + avgLHi * LUHiR := by
      have : 0 ≤ LUHiR := by linarith only [hLU_ge9, hLU_le]
      positivity
    have hpi_step : (1 / Real.pi) * (LUHiR * LUHiR / 2 + avgLHi * LUHiR) ≤
        (1 / 3.141592) * (LUHiR * LUHiR / 2 + avgLHi * LUHiR) :=
      mul_le_mul_of_nonneg_right hinv_pi_le hquad_nn
    have hprod_pi : (1 / Real.pi) * (avgL * Real.log (2 / δ)) ≤ (1 / Real.pi) * (avgLHi * LUHiR) :=
      mul_le_mul_of_nonneg_left hprod_le (by positivity)
    dsimp [p123, p123HiR]
    linarith only [hdiff_LU, hprod_pi, hpi_step, havgL_le]
  have hp123Hi_nn : 0 ≤ p123HiR := by
    have h1 : (0 : ℝ) ≤ LUHiR := by linarith only [hLU_ge9, hLU_le]
    have h2 : (1 / 3.141592 : ℝ) * (LUHiR * LUHiR / 2) - 0.425 * LUHiR + 11.052 ≥ 0 := by
      nlinarith only [sq_nonneg (LUHiR - 1.4)]
    have h3 : 0 ≤ (1 / 3.141592 : ℝ) * (avgLHi * LUHiR) + 1.913 * avgLHi := by positivity
    dsimp [p123HiR]; linarith only [h2, h3]
  set extraHiR : ℝ := (3 / 2 : ℝ) * (2.62 * ((logHi (qmaxNat d) : ℝ) / 1000000) + 11.78) + 0.012 +
      (5 + ((logHi d : ℝ) / 1000000) / 0.693147) * (lBR + 2 * dHiR)
  have hextra_le : extra ≤ extraHiR := by
    have h1 := (logLo_le_log_le_logHi hqmd_ge1).2
    have h2 := (logLo_le_log_le_logHi (by omega : 1 ≤ d)).2
    have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
    have hdiv_l2 : Real.log (d : ℝ) / Real.log 2 ≤ ((logHi d : ℝ) / 1000000) / 0.693147 := by
      calc Real.log (d : ℝ) / Real.log 2 ≤ ((logHi d : ℝ) / 1000000) / Real.log 2 := by gcongr
        _ ≤ ((logHi d : ℝ) / 1000000) / 0.693147 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hl2_lo
    have harg_le : Real.log x + 2 * δ ≤ lBR + 2 * dHiR := by linarith only [hlogx_le, hδ_le]
    have harg_nn : 0 ≤ Real.log x + 2 * δ := by positivity
    have hprod : (5 + Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ) ≤
        (5 + ((logHi d : ℝ) / 1000000) / 0.693147) * (lBR + 2 * dHiR) :=
      mul_le_mul (by linarith only [hdiv_l2]) harg_le harg_nn (by positivity)
    have hdist : 5 * (Real.log x + 2 * δ) + (Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ) =
        (5 + Real.log (d : ℝ) / Real.log 2) * (Real.log x + 2 * δ) := by ring
    dsimp [extra, extraHiR]
    linarith only [h1, hprod, hdist]
  have hextraHi_nn : 0 ≤ extraHiR := by
    dsimp [extraHiR, lBR, dHiR]; positivity
  set errHiR : ℝ := ((φ - 1) / φ) * ((1 + 0.55 * dHiR) * p123HiR + extraHiR / (sqA : ℝ)) +
      (1 / φ) * (1 + 1.1 * dHiR) * (lBR + 2 * dHiR) ^ 2 / (8 * 3.141592) +
      (c / φ) * (1 + 1.2 * dHiR)
  have herr_le : err_hi ≤ errHiR := by
    have ht1a : (1 + 0.55 * δ) * p123 ≤ (1 + 0.55 * dHiR) * p123HiR := by
      have h1 : 1 + 0.55 * δ ≤ 1 + 0.55 * dHiR := by linarith only [hδ_le]
      have h2 : (1 + 0.55 * δ) * p123 ≤ (1 + 0.55 * δ) * p123HiR :=
        mul_le_mul_of_nonneg_left hp123_le (by positivity)
      have h3 : (1 + 0.55 * δ) * p123HiR ≤ (1 + 0.55 * dHiR) * p123HiR :=
        mul_le_mul_of_nonneg_right h1 hp123Hi_nn
      linarith only [h2, h3]
    have ht1b : extra / Real.sqrt x ≤ extraHiR / (sqA : ℝ) := by
      calc extra / Real.sqrt x ≤ extraHiR / Real.sqrt x := by gcongr
        _ ≤ extraHiR / (sqA : ℝ) := div_le_div_of_nonneg_left hextraHi_nn hsqA_pos hsqA
    have ht1 : ((φ - 1) / φ) * ((1 + 0.55 * δ) * p123 + extra / Real.sqrt x) ≤
        ((φ - 1) / φ) * ((1 + 0.55 * dHiR) * p123HiR + extraHiR / (sqA : ℝ)) := by
      apply mul_le_mul_of_nonneg_left (by linarith only [ht1a, ht1b]) (by positivity)
    have ht2 : (1 / φ) * (1 + 1.1 * δ) * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi) ≤
        (1 / φ) * (1 + 1.1 * dHiR) * (lBR + 2 * dHiR) ^ 2 / (8 * 3.141592) := by
      have hsq : (Real.log x + 2 * δ) ^ 2 ≤ (lBR + 2 * dHiR) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hlogx_le, hδ_le]) 2
      have hnum : (1 / φ) * (1 + 1.1 * δ) * (Real.log x + 2 * δ) ^ 2 ≤
          (1 / φ) * (1 + 1.1 * dHiR) * (lBR + 2 * dHiR) ^ 2 := by
        have h1 : (1 / φ) * (1 + 1.1 * δ) ≤ (1 / φ) * (1 + 1.1 * dHiR) := by gcongr
        exact mul_le_mul h1 hsq (by positivity) (by positivity)
      calc (1 / φ) * (1 + 1.1 * δ) * (Real.log x + 2 * δ) ^ 2 / (8 * Real.pi)
          ≤ ((1 / φ) * (1 + 1.1 * dHiR) * (lBR + 2 * dHiR) ^ 2) / (8 * Real.pi) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ ((1 / φ) * (1 + 1.1 * dHiR) * (lBR + 2 * dHiR) ^ 2) / (8 * 3.141592) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hpi_lo])
    have ht3 : (c / φ) * (1 + 1.2 * δ) ≤ (c / φ) * (1 + 1.2 * dHiR) := by gcongr
    dsimp [err_hi, errHiR]
    linarith only [ht1, ht2, ht3]
  have herr_qR : errHiR ≤ (sqA : ℝ) / ((840 : ℝ) * lBR) := by
    have hcast : ((_ : ℚ) : ℝ) ≤ ((_ : ℚ) : ℝ) := Rat.cast_le.mpr herr_q
    rw [hph_eq, hph1_eq, hph2_eq] at hcast
    push_cast at hcast
    convert hcast using 1
    dsimp [errHiR, p123HiR, extraHiR, LUHiR, avgLHi, dHiR, lBR, c, φ]; ring
  have hrhs_le : (sqA : ℝ) / ((840 : ℝ) * lBR) ≤ Real.sqrt x / ((840 : ℝ) * Real.log x) := by
    calc (sqA : ℝ) / ((840 : ℝ) * lBR)
        ≤ Real.sqrt x / ((840 : ℝ) * lBR) := div_le_div_of_nonneg_right hsqA (by positivity)
      _ ≤ Real.sqrt x / ((840 : ℝ) * Real.log x) :=
        div_le_div_of_nonneg_left hsx_pos.le (by positivity) (by linarith only [hlogx_le])
  have hmul : Real.sqrt x * err_hi ≤ x / ((840 : ℝ) * Real.log x) := by
    calc Real.sqrt x * err_hi
        ≤ Real.sqrt x * (Real.sqrt x / ((840 : ℝ) * Real.log x)) :=
          mul_le_mul_of_nonneg_left (herr_le.trans (herr_qR.trans hrhs_le)) hsx_pos.le
      _ = (Real.sqrt x * Real.sqrt x) / ((840 : ℝ) * Real.log x) := by ring
      _ = x / ((840 : ℝ) * Real.log x) := by rw [Real.mul_self_sqrt hx0.le]
  linarith only [hmain, hmul]

private lemma logHi_s0 : logHi 1010000000000 ≤ 27641006 := by decide +kernel
private lemma logHi_s1 : logHi 1040000000000 ≤ 27670277 := by decide +kernel
private lemma logHi_s2 : logHi 1120000000000 ≤ 27744387 := by decide +kernel
private lemma logHi_s3 : logHi 1350000000000 ≤ 27931162 := by decide +kernel
private lemma logHi_s4 : logHi 2000000000000 ≤ 28324202 := by decide +kernel
private lemma logHi_s5 : logHi 3200000000000 ≤ 28794209 := by decide +kernel

private lemma slab0_ok : checkSlab 1000000 27641006 = true := by decide +kernel
private lemma slab1_ok : checkSlab 1004987 27670277 = true := by decide +kernel
private lemma slab2_ok : checkSlab 1019803 27744387 = true := by decide +kernel
private lemma slab3_ok : checkSlab 1058300 27931162 = true := by decide +kernel
private lemma slab4_ok : checkSlab 1161895 28324202 = true := by decide +kernel
private lemma slab5_ok : checkSlab 1414213 28794209 = true := by decide +kernel

private lemma main_from_grh (hGRH : GRHHyp) :
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) →
      x2 < x1 → x2.Coprime x1 → (1000000000000 : ℕ) ≤ x3 →
      ∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3) := by
  intro d a n hd3 _ hd30 _ ha hn12
  have hsum : (∑ x10 ∈ Finset.range (n + (1 : ℕ)) with x10 % d = a % d,
      ArithmeticFunction.vonMangoldt x10) = psiAP (n : ℝ) d a :=
    sum_range_modEq_eq_psiAP n d a
  rw [hsum]
  by_cases htail : 3200000000000 ≤ n
  · exact tail_bound_of_grh hGRH hd3 hd30 ha htail
  · have hx12 : (1000000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn12
    by_cases h0 : n ≤ 1010000000000
    · exact checkMod_sound hGRH (checkSlab_mem slab0_ok hd3 hd30) ha hx12
        (Real.le_sqrt_of_sq_le (by push_cast; linarith only [hx12])) (by exact_mod_cast h0) (by norm_num) logHi_s0
    · by_cases h1 : n ≤ 1040000000000
      · have hlo : (1010000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1010000000000 ≤ n)
        exact checkMod_sound hGRH (checkSlab_mem slab1_ok hd3 hd30) ha hx12
          (Real.le_sqrt_of_sq_le (by push_cast; linarith only [hlo])) (by exact_mod_cast h1) (by norm_num) logHi_s1
      · by_cases h2 : n ≤ 1120000000000
        · have hlo : (1040000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1040000000000 ≤ n)
          exact checkMod_sound hGRH (checkSlab_mem slab2_ok hd3 hd30) ha hx12
            (Real.le_sqrt_of_sq_le (by push_cast; linarith only [hlo])) (by exact_mod_cast h2) (by norm_num) logHi_s2
        · by_cases h3 : n ≤ 1350000000000
          · have hlo : (1120000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1120000000000 ≤ n)
            exact checkMod_sound hGRH (checkSlab_mem slab3_ok hd3 hd30) ha hx12
              (Real.le_sqrt_of_sq_le (by push_cast; linarith only [hlo])) (by exact_mod_cast h3) (by norm_num) logHi_s3
          · by_cases h4 : n ≤ 2000000000000
            · have hlo : (1350000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1350000000000 ≤ n)
              exact checkMod_sound hGRH (checkSlab_mem slab4_ok hd3 hd30) ha hx12
                (Real.le_sqrt_of_sq_le (by push_cast; linarith only [hlo])) (by exact_mod_cast h4) (by norm_num) logHi_s4
            · have hlo : (2000000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2000000000000 ≤ n)
              have hhi : n ≤ 3200000000000 := by omega
              exact checkMod_sound hGRH (checkSlab_mem slab5_ok hd3 hd30) ha hx12
                (Real.le_sqrt_of_sq_le (by push_cast; linarith only [hlo])) (by exact_mod_cast hhi) (by norm_num) logHi_s5

end Conjectures.Cuts.Task8e37576bAux

theorem Conjectures.Cuts.Task8e37576b7ffd1e8942a78919 : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → x2 < x1 → x2.Coprime x1 → (1000000000000 : ℕ) ≤ x3 → ∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) :=
  Conjectures.Cuts.Task8e37576bAux.main_from_grh
    (fun N _ χ s hre hne => LFunction_ne_zero_of_half_lt_re N χ s hre hne)
