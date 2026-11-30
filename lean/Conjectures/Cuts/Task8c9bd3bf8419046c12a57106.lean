import Main
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.ZetaTruncatedExplicitPsi
import Conjectures.Goldbach.ZetaZeroCountExplicit
import Conjectures.Cuts.Task6a8e353356cd9be8910d6a57

open Finset Real MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace MertensIbp8c9bd3bf

noncomputable section

theorem zeta_ne_zero_half_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht3 : t ≤ 3) :
    riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = 1 / 2 := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hs_pos : 0 < s.re := by linarith
  have hs_ne1 : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [s] at this
  have hs1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
  have hnorm_s_sq : ‖s‖ ^ 2 = 1 / 4 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hs_re, hs_im]
    ring
  have hnorm_sm1_sq : ‖s - 1‖ ^ 2 = 1 / 4 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [s]
    ring
  have hnorm_sp1_sq : ‖s + 1‖ ^ 2 = 9 / 4 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [s]
    ring
  intro hzeta
  change riemannZeta s = 0 at hzeta
  by_cases ht25 : t ≤ 5 / 2
  · have hrem :=
      Conjectures.Goldbach.ZetaZeroCountExplicitAux.TernaryGoldbach.RSBounds.BacklundZetaBoundary.zeta_second_order_remainder_explicit_of_pos
        hs_pos hs_ne1 (N := 1) le_rfl
    have hs_ne0 : -s ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp [s] at this
    simp only [hzeta, Finset.range_one, Finset.sum_singleton, Nat.cast_zero,
      Complex.zero_cpow hs_ne0, Nat.cast_one, Complex.one_cpow, Real.one_rpow,
      hs_re, mul_one] at hrem
    have hrem' : ‖(1 : ℂ) / 2 + 1 / (s - 1) + s / 12‖ ≤ ‖s * (s + 1)‖ / 18 := by
      have heq : (0 : ℂ) - 0 - 1 / 2 - 1 / (s - 1) - s / 12 =
          -((1 : ℂ) / 2 + 1 / (s - 1) + s / 12) := by ring
      rw [heq, norm_neg] at hrem
      refine hrem.trans_eq ?_
      norm_num
    have hmul : ‖18 * (s - 1) * ((1 : ℂ) / 2 + 1 / (s - 1) + s / 12)‖ ≤
        ‖s * (s + 1)‖ * ‖s - 1‖ := by
      rw [norm_mul, norm_mul, show ‖(18 : ℂ)‖ = (18 : ℝ) by norm_num]
      have := mul_le_mul_of_nonneg_left hrem' (by positivity : (0 : ℝ) ≤ 18 * ‖s - 1‖)
      linarith only [this]
    have alg : 18 * (s - 1) * ((1 : ℂ) / 2 + 1 / (s - 1) + s / 12) =
        9 * (s - 1) + 18 + (3 / 2 : ℂ) * (s * (s - 1)) := by
      field_simp [hs1_ne]
      ring
    rw [alg] at hmul
    let w : ℂ := 9 * (s - 1) + 18 + (3 / 2 : ℂ) * (s * (s - 1))
    have hw_re : w.re = 105 / 8 - 3 / 2 * t ^ 2 := by
      simp [w, s]
      ring
    have hw_im : w.im = 9 * t := by
      simp [w, s]
      ring
    have hw_sq : ‖w‖ ^ 2 = (105 / 8 - 3 / 2 * t ^ 2) ^ 2 + (9 * t) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hw_re, hw_im]
      ring
    have hrhs_sq : (‖s * (s + 1)‖ * ‖s - 1‖) ^ 2 =
        (1 / 4 + t ^ 2) * (9 / 4 + t ^ 2) * (1 / 4 + t ^ 2) := by
      rw [norm_mul, mul_pow, mul_pow, hnorm_s_sq, hnorm_sp1_sq, hnorm_sm1_sq]
    have hsq_le : ‖w‖ ^ 2 ≤ (‖s * (s + 1)‖ * ‖s - 1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hmul 2
    rw [hw_sq, hrhs_sq] at hsq_le
    have hu0 : 0 ≤ t ^ 2 := sq_nonneg t
    have hu1 : t ^ 2 ≤ 25 / 4 := by nlinarith only [ht0, ht25]
    nlinarith only [hsq_le, hu0, hu1, sq_nonneg (t ^ 2), sq_nonneg (25 / 4 - t ^ 2)]
  · have ht25' : 5 / 2 < t := lt_of_not_ge ht25
    have hrem :=
      Conjectures.Goldbach.ZetaZeroCountExplicitAux.TernaryGoldbach.RSBounds.BacklundZetaBoundary.zeta_second_order_remainder_explicit_of_pos
        hs_pos hs_ne1 (N := 2) (by norm_num)
    have hs_ne0 : -s ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp [s] at this
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hrem
    simp only [hzeta, Nat.cast_zero, Complex.zero_cpow hs_ne0, zero_add,
      Nat.cast_one, Complex.one_cpow, Nat.cast_ofNat, hs_re] at hrem
    have h2s_norm : ‖(2 : ℂ) ^ s‖ = (2 : ℝ) ^ (1 / 2 : ℝ) := by
      have := Complex.norm_natCast_cpow_of_pos (by norm_num : 0 < 2) s
      simpa [hs_re] using this
    let R : ℂ := -((1 : ℂ) + (2 : ℂ) ^ (-s) / 2 + (2 : ℂ) ^ (1 - s) / (s - 1) +
        s * (2 : ℂ) ^ (-s - 1) / 12)
    have hR_eq : (0 : ℂ) - 1 - (2 : ℂ) ^ (-s) / 2 - (2 : ℂ) ^ (1 - s) / (s - 1) -
        s * (2 : ℂ) ^ (-s - 1) / 12 = R := by dsimp [R]; ring
    rw [hR_eq] at hrem
    have hmul := mul_le_mul_of_nonneg_left hrem (norm_nonneg ((2 : ℂ) ^ s))
    rw [← norm_mul, h2s_norm] at hmul
    have h2ne : (2 : ℂ) ≠ 0 := by norm_num
    have cp1 : (2 : ℂ) ^ s * (2 : ℂ) ^ (-s) = 1 := by
      rw [← Complex.cpow_add _ _ h2ne, add_neg_cancel, Complex.cpow_zero]
    have cp2 : (2 : ℂ) ^ s * (2 : ℂ) ^ (1 - s) = 2 := by
      rw [← Complex.cpow_add _ _ h2ne, show s + (1 - s) = 1 by ring, Complex.cpow_one]
    have cp3 : (2 : ℂ) ^ s * (2 : ℂ) ^ (-s - 1) = 1 / 2 := by
      rw [← Complex.cpow_add _ _ h2ne, show s + (-s - 1) = -1 by ring,
        Complex.cpow_neg_one, one_div]
    let Z : ℂ := (2 : ℂ) ^ s + 1 / 2 + 2 / (s - 1) + s / 24
    have hZR : (2 : ℂ) ^ s * R = -Z := by
      dsimp [R, Z]
      calc (2 : ℂ) ^ s * -((1 : ℂ) + (2 : ℂ) ^ (-s) / 2 + (2 : ℂ) ^ (1 - s) / (s - 1) +
            s * (2 : ℂ) ^ (-s - 1) / 12)
          = -((2 : ℂ) ^ s + ((2 : ℂ) ^ s * (2 : ℂ) ^ (-s)) / 2 +
              ((2 : ℂ) ^ s * (2 : ℂ) ^ (1 - s)) / (s - 1) +
              s * ((2 : ℂ) ^ s * (2 : ℂ) ^ (-s - 1)) / 12) := by ring
        _ = -Z := by rw [cp1, cp2, cp3]; dsimp [Z]; ring
    rw [hZR, norm_neg] at hmul
    have hrhs_eq : (2 : ℝ) ^ (1 / 2 : ℝ) *
        (‖s * (s + 1)‖ / (12 * (1 / 2 + 1)) * (2 : ℝ) ^ (-(1 / 2 : ℝ) - 1)) =
        ‖s * (s + 1)‖ / 36 := by
      have hp : (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ) - 1) = 1 / 2 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          show (1 / 2 : ℝ) + (-(1 / 2 : ℝ) - 1) = -1 by ring, Real.rpow_neg_one]
        norm_num
      calc (2 : ℝ) ^ (1 / 2 : ℝ) *
            (‖s * (s + 1)‖ / (12 * (1 / 2 + 1)) * (2 : ℝ) ^ (-(1 / 2 : ℝ) - 1))
          = ‖s * (s + 1)‖ / 18 * ((2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ) - 1)) := by ring
        _ = ‖s * (s + 1)‖ / 36 := by rw [hp]; ring
    rw [hrhs_eq] at hmul
    have h2s_im : ((2 : ℂ) ^ s).im = Real.sqrt 2 * Real.sin (t * Real.log 2) := by
      rw [Complex.cpow_def_of_ne_zero h2ne, ← Complex.ofReal_ofNat,
        ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
      have he : Complex.ofReal (Real.log 2) * s =
          ((1 / 2 * Real.log 2 : ℝ) : ℂ) + ((t * Real.log 2 : ℝ) : ℂ) * Complex.I := by
        simp [s]
        ring
      rw [he, Complex.exp_add_mul_I]
      simp only [Complex.mul_im, Complex.exp_ofReal_re, Complex.exp_ofReal_im,
        Complex.add_re, Complex.add_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
        Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.mul_re, Complex.I_re,
        Complex.I_im, mul_one, mul_zero, add_zero, zero_mul]
      have hexp : Real.exp (1 / 2 * Real.log 2) = Real.sqrt 2 := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring_nf
      rw [hexp]
      ring
    have hdiv_im : (2 / (s - 1)).im = -(2 * t) / (1 / 4 + t ^ 2) := by
      have hsub : s - 1 = ((-(1 / 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I := by simp [s]; ring
      rw [hsub, Complex.div_im]
      simp only [Complex.im_ofNat, Complex.re_ofNat, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.normSq_apply]
      ring
    have hZ_im : Z.im = Real.sqrt 2 * Real.sin (t * Real.log 2) -
        2 * t / (1 / 4 + t ^ 2) + t / 24 := by
      simp only [Z, Complex.add_im, h2s_im, hdiv_im]
      have h1 : ((1 : ℂ) / 2).im = 0 := by norm_num
      have h2 : (s / 24).im = t / 24 := by simp [s]
      rw [h1, h2]
      ring
    have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hth_lo : Real.pi / 2 ≤ t * Real.log 2 := by
      have hpi := Real.pi_lt_d6
      have hl2 := Real.log_two_gt_d9
      nlinarith only [hpi, hl2, ht25']
    have hth_hi : t * Real.log 2 ≤ 2 * Real.pi / 3 := by
      have hpi := Real.pi_gt_d4
      have hl2 := Real.log_two_lt_d9
      nlinarith only [hpi, hl2, ht3, hl2_pos]
    have hsin_ge : Real.sqrt 3 / 2 ≤ Real.sin (t * Real.log 2) := by
      have hpi_pos := Real.pi_pos
      have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
        (x := Real.pi / 3) (y := Real.pi - t * Real.log 2)
        (by linarith only [hpi_pos]) (by linarith only [hth_lo]) (by linarith only [hth_hi])
      rw [Real.sin_pi_sub, Real.sin_pi_div_three] at hmono
      exact hmono
    have hprod_ge : (6 / 5 : ℝ) ≤ Real.sqrt 2 * Real.sin (t * Real.log 2) := by
      have hsq6 : (12 / 5 : ℝ) ≤ Real.sqrt 2 * Real.sqrt 3 := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        rw [show (12 / 5 : ℝ) = Real.sqrt ((12 / 5) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hm := mul_le_mul_of_nonneg_left hsin_ge (Real.sqrt_nonneg 2)
      linarith only [hsq6, hm]
    have hfrac_le : 2 * t / (1 / 4 + t ^ 2) ≤ 4 / 5 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [ht25', sq_nonneg (t - 5 / 2)]
    have hZ_im_ge : (1 / 2 : ℝ) ≤ Z.im := by
      linarith only [hZ_im, hprod_ge, hfrac_le, ht25']
    have hZ_norm_ge : (1 / 2 : ℝ) ≤ ‖Z‖ :=
      hZ_im_ge.trans ((le_abs_self _).trans (Complex.abs_im_le_norm Z))
    have hssp1_le : ‖s * (s + 1)‖ ≤ 21 / 2 := by
      have hsq : ‖s * (s + 1)‖ ^ 2 ≤ (21 / 2 : ℝ) ^ 2 := by
        rw [norm_mul, mul_pow, hnorm_s_sq, hnorm_sp1_sq]
        have ht2 : t ^ 2 ≤ 9 := by nlinarith only [ht0, ht3]
        nlinarith only [ht2, sq_nonneg t]
      nlinarith only [hsq, norm_nonneg (s * (s + 1))]
    linarith only [hmul, hZ_norm_ge, hssp1_le]

theorem zeta_ne_zero_half_le_three {s : ℂ} (hre : s.re = 1 / 2) (him : |s.im| ≤ 3) :
    riemannZeta s ≠ 0 := by
  rcases le_total 0 s.im with hpos | hneg
  · have h3 : s.im ≤ 3 := (abs_le.mp him).2
    have hs_eq : s = (1 / 2 : ℂ) + (s.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre]
    rw [hs_eq]
    exact zeta_ne_zero_half_nonneg hpos h3
  · have hlo : -3 ≤ s.im := (abs_le.mp him).1
    have h3 : -s.im ≤ 3 := by linarith only [hlo]
    have hcs_eq : conj s = (1 / 2 : ℂ) + ((-s.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre]
    intro hz
    have hcz : riemannZeta (conj s) = 0 := by rw [riemannZeta_conj, hz, map_zero]
    rw [hcs_eq] at hcz
    exact zeta_ne_zero_half_nonneg (by linarith only [hneg]) h3 hcz

theorem analyticOrderNatAt_riemannZeta_conj {ρ : ℂ} (hρ : ρ ≠ 1) :
    analyticOrderNatAt riemannZeta (conj ρ) = analyticOrderNatAt riemannZeta ρ := by
  have hana_ne1 : ∀ z : ℂ, z ≠ 1 → AnalyticAt ℂ riemannZeta z := fun z hz =>
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun w hw => differentiableAt_riemannZeta hw)
  have ha : AnalyticAt ℂ riemannZeta ρ := hana_ne1 ρ hρ
  have hρc : conj ρ ≠ 1 := fun h => hρ (by simpa using congrArg conj h)
  have hac : AnalyticAt ℂ riemannZeta (conj ρ) := hana_ne1 (conj ρ) hρc
  have hcon : IsPreconnected {z : ℂ | z ≠ 1} :=
    ((isConnected_compl_singleton_of_one_lt_rank
      (Complex.rank_real_complex ▸ by norm_num : 1 < Module.rank ℝ ℂ) 1).isPreconnected)
  have hntop : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
    intro htop
    have heq := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun z hz => hana_ne1 z hz) hcon hρ (analyticOrderAt_eq_top.mp htop) (by norm_num : (2 : ℂ) ≠ 1)
    exact riemannZeta_ne_zero_of_one_lt_re (by norm_num) heq
  have hntop_c : analyticOrderAt riemannZeta (conj ρ) ≠ ⊤ := by
    intro htop
    have heq := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun z hz => hana_ne1 z hz) hcon hρc (analyticOrderAt_eq_top.mp htop) (by norm_num : (2 : ℂ) ≠ 1)
    exact riemannZeta_ne_zero_of_one_lt_re (by norm_num) heq
  set n := analyticOrderNatAt riemannZeta ρ
  obtain ⟨g, hga, hgne, hfg⟩ := ha.analyticOrderAt_ne_top.mp hntop
  let g₁ : ℂ → ℂ := fun w => conj (g (conj w))
  have hg1a : AnalyticAt ℂ g₁ (conj ρ) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt, Metric.eventually_nhds_iff_ball] at hga
    obtain ⟨r, hr, hdiff⟩ := hga
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (conj ρ) hr) fun w hw => ?_
    have hcw : conj w ∈ Metric.ball ρ r := by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.norm_conj]
      simpa [map_sub, Complex.conj_conj] using hw
    have hd := (hdiff (conj w) hcw).hasDerivAt
    simpa only [g₁, Function.comp_def, Complex.conj_conj] using hd.conj_conj.differentiableAt
  have hg1ne : g₁ (conj ρ) ≠ 0 := by
    dsimp [g₁]
    rw [Complex.conj_conj]
    exact (map_ne_zero _).mpr hgne
  have hfg1 : ∀ᶠ w in 𝓝 (conj ρ), riemannZeta w = (w - conj ρ) ^ n • g₁ w := by
    have ht : Filter.Tendsto conj (𝓝 (conj ρ)) (𝓝 ρ) := by
      simpa [Complex.conj_conj] using (Complex.continuous_conj.continuousAt (x := conj ρ)).tendsto
    filter_upwards [ht.eventually hfg] with w hw
    have hconj := congrArg conj hw
    rw [← riemannZeta_conj, Complex.conj_conj] at hconj
    rw [hconj]
    simp only [smul_eq_mul, map_mul, map_pow, map_sub, Complex.conj_conj, g₁]
    rfl
  exact ((hac.analyticOrderNatAt_eq_iff hntop_c).mpr ⟨g₁, hg1a, hg1ne, hfg1⟩)

theorem pos_zero_count_dyadic (k : ℕ) :
    ∃ Zp : Finset ℂ,
      (∀ s : ℂ, s ∈ Zp ↔ 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧
        s.im ≤ (3 : ℝ) * (2 : ℝ) ^ (k + 1) ∧ riemannZeta s = 0) ∧
      ((∑ ρ ∈ Zp, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) ≤
        (81 / 100 : ℝ) * (k : ℝ) * (2 : ℝ) ^ k + (63 / 10 : ℝ) := by
  let T : ℝ := (3 : ℝ) * (2 : ℝ) ^ (k + 1)
  have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hT6 : (6 : ℝ) ≤ T := by
    dsimp [T]
    rw [pow_succ]
    linarith only [h2k]
  obtain ⟨Zp, hZp, hbd⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit T (by linarith only [hT6])
  refine ⟨Zp, hZp, ?_⟩
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have he1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2pie : (6 : ℝ) ≤ 2 * Real.pi * Real.exp 1 := by nlinarith only [hpi, he1]
  have hratio : T / (2 * Real.pi * Real.exp 1) ≤ (2 : ℝ) ^ k := by
    rw [div_le_iff₀ (by positivity)]
    dsimp [T]
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right h2pie (show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity)]
  have hlog1 : Real.log (T / (2 * Real.pi * Real.exp 1)) ≤ (k : ℝ) * Real.log 2 := by
    calc Real.log (T / (2 * Real.pi * Real.exp 1))
        ≤ Real.log ((2 : ℝ) ^ k) := Real.log_le_log (by positivity) hratio
      _ = (k : ℝ) * Real.log 2 := Real.log_pow 2 k
  have hT_le : T ≤ (2 : ℝ) ^ (k + 3) := by
    dsimp [T]
    rw [pow_succ, pow_add]
    norm_num
    linarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
  have hlogT : Real.log T ≤ ((k : ℝ) + 3) * Real.log 2 := by
    calc Real.log T ≤ Real.log ((2 : ℝ) ^ (k + 3)) := Real.log_le_log (by positivity) hT_le
      _ = ((k + 3 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (k + 3)
      _ = ((k : ℝ) + 3) * Real.log 2 := by push_cast; ring
  have hl2 : Real.log 2 < 0.693148 := by linarith [Real.log_two_lt_d9]
  have hkn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hmain_le : (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) ≤
      (67 / 100 : ℝ) * (k : ℝ) * (2 : ℝ) ^ k := by
    rcases Nat.eq_zero_or_pos k with rfl | _hkpos
    · simp only [Nat.cast_zero, zero_mul, mul_zero] at hlog1 ⊢
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog1
    · have h1 : (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) ≤
          (T / (2 * Real.pi)) * ((k : ℝ) * Real.log 2) :=
        mul_le_mul_of_nonneg_left hlog1 (by positivity)
      have h2 : T / (2 * Real.pi) ≤ (96 / 100 : ℝ) * (2 : ℝ) ^ k := by
        rw [div_le_iff₀ (by positivity)]
        dsimp [T]
        rw [pow_succ]
        nlinarith only [hpi, h2k]
      have hkl2_le : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * 0.693148 :=
        mul_le_mul_of_nonneg_left hl2.le hkn
      have h3 : (T / (2 * Real.pi)) * ((k : ℝ) * Real.log 2) ≤
          ((96 / 100 : ℝ) * (2 : ℝ) ^ k) * ((k : ℝ) * 0.693148) :=
        mul_le_mul h2 hkl2_le (by positivity) (by positivity)
      have h4 : ((96 / 100 : ℝ) * (2 : ℝ) ^ k) * ((k : ℝ) * 0.693148) ≤
          (67 / 100 : ℝ) * (k : ℝ) * (2 : ℝ) ^ k := by
        nlinarith only [mul_nonneg hkn (show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity)]
      exact h1.trans (h3.trans h4)
  have herr_le : 7 / 8 + 0.2 * Real.log T + 5 ≤ (14 / 100 : ℝ) * (k : ℝ) * (2 : ℝ) ^ k + 63 / 10 := by
    have hlk : (k : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ k := le_mul_of_one_le_right hkn h2k
    have hlT2 : Real.log T ≤ ((k : ℝ) + 3) * 0.693148 := by nlinarith only [hlogT, hl2, hkn]
    linarith only [hlk, hlT2, hkn]
  have habs := (abs_le.mp hbd).2
  linarith only [habs, hmain_le, herr_le]

theorem two_pow_ge_sq_add_one : ∀ n : ℕ, 10 ≤ n → (n + 1) ^ 2 ≤ 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m _hm ih =>
    have h1 : 2 * m + 3 ≤ (m + 1) ^ 2 := by nlinarith
    calc (m + 1 + 1) ^ 2 = (m + 1) ^ 2 + (2 * m + 3) := by ring
      _ ≤ (m + 1) ^ 2 + (m + 1) ^ 2 := Nat.add_le_add_left h1 _
      _ = 2 * (m + 1) ^ 2 := by ring
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ']

def rieszError (x : ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x - (n : ℝ)) * ArithmeticFunction.vonMangoldt n) - x ^ 2 / 2

theorem abs_rieszError_le {x : ℝ} (hx : (10 : ℝ) ^ 12 ≤ x) :
    |rieszError x| ≤ (5 / 2 : ℝ) * x * Real.sqrt x := by
  have hx10 : (10 : ℝ) ≤ x := le_trans (by norm_num) hx
  have hxpos : 0 < x := by linarith only [hx10]
  have hx2 : 2 ≤ x := by linarith only [hx10]
  have hT3 : 3 ≤ x ^ 2 := by nlinarith only [hx10]
  obtain ⟨Z, hZ, htrunc⟩ := Conjectures.Goldbach.ZetaTruncatedExplicitPsi x (x ^ 2) hx2 hT3
  let S_zero : ℂ := ∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
      (x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))
  have hdiff : ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x - (n : ℝ)) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) -
      (((x ^ 2 / 2 : ℝ) : ℂ) - S_zero) = ((rieszError x : ℝ) : ℂ) + S_zero := by
    dsimp [rieszError, S_zero]
    push_cast
    ring
  rw [hdiff] at htrunc
  have htri : |rieszError x| ≤ ‖S_zero‖ + (2 * x ^ 2 * (Real.log (x ^ 2) + 5) / x ^ 2 + 4 * x) := by
    have h1 : ‖((rieszError x : ℝ) : ℂ)‖ ≤ ‖((rieszError x : ℝ) : ℂ) + S_zero‖ + ‖S_zero‖ := by
      simpa using norm_sub_le (((rieszError x : ℝ) : ℂ) + S_zero) S_zero
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    linarith only [h1, htrunc]
  have hrho_prop : ∀ ρ ∈ Z, ρ.re = 1 / 2 ∧ 3 < |ρ.im| ∧
      ‖(x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))‖ ≤ x * Real.sqrt x / |ρ.im| ^ 2 := by
    intro ρ hρ
    obtain ⟨hre0, hre1, _himT, hz⟩ := (hZ ρ).mp hρ
    have htriv : ¬∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, rfl⟩
      have hre_neg : (-2 * ((n : ℂ) + 1)).re ≤ -2 := by simp
      linarith only [hre0, hre_neg]
    have hne1 : ρ ≠ 1 := by
      intro h1
      rw [h1] at hre1
      norm_num at hre1
    have hre : ρ.re = 1 / 2 := riemannHypothesis ρ hz htriv hne1
    have him3 : 3 < |ρ.im| := by
      by_contra hle
      exact zeta_ne_zero_half_le_three hre (not_lt.mp hle) hz
    refine ⟨hre, him3, ?_⟩
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
    have hexp_re : (ρ + 1).re = 3 / 2 := by simp [hre]; norm_num
    rw [hexp_re]
    have hx32 : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add hxpos, Real.rpow_one]
    rw [hx32]
    have hden_pos : 0 < |ρ.im| ^ 2 := by positivity
    have hden_le : |ρ.im| ^ 2 ≤ ‖ρ * (ρ + 1)‖ := by
      have hsq : (|ρ.im| ^ 2) ^ 2 ≤ ‖ρ * (ρ + 1)‖ ^ 2 := by
        rw [sq_abs, norm_mul, mul_pow, Complex.sq_norm, Complex.sq_norm,
          Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, hre, add_zero]
        nlinarith [sq_nonneg ρ.im]
      nlinarith [norm_nonneg (ρ * (ρ + 1)), hden_pos]
    exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  have hS_le : ‖S_zero‖ ≤ (x * Real.sqrt x) *
      ∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / |ρ.im| ^ 2 := by
    calc ‖S_zero‖
        ≤ ∑ ρ ∈ Z, ‖((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) * (x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) * (x * Real.sqrt x / |ρ.im| ^ 2) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          rw [mul_div_assoc, norm_mul, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (hrho_prop ρ hρ).2.2 (Nat.cast_nonneg _)
      _ = (x * Real.sqrt x) * ∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / |ρ.im| ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          ring
  let K : ℕ := ⌊x⌋₊
  have hK10 : 10 ≤ K := (Nat.le_floor_iff hxpos.le).mpr (by exact_mod_cast hx10)
  have hK_cov : x ^ 2 ≤ (3 : ℝ) * (2 : ℝ) ^ K := by
    have hlt1 : x < (K : ℝ) + 1 := Nat.lt_floor_add_one x
    have hsq1 : x ^ 2 ≤ ((K : ℝ) + 1) ^ 2 := by nlinarith only [hxpos, hlt1]
    have hpow_nat : (K + 1) ^ 2 ≤ 2 ^ K := two_pow_ge_sq_add_one K hK10
    have hpow : ((K : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ K := by exact_mod_cast hpow_nat
    have h2K0 : (0 : ℝ) ≤ (2 : ℝ) ^ K := by positivity
    linarith only [hsq1, hpow, h2K0]
  let B : ℕ → Finset ℂ := fun k =>
    Z.filter (fun ρ => (3 : ℝ) * (2 : ℝ) ^ k < |ρ.im| ∧ |ρ.im| ≤ (3 : ℝ) * (2 : ℝ) ^ (k + 1))
  have hcover : Z ⊆ (Finset.range K).biUnion B := by
    intro ρ hρ
    have him3 : 3 < |ρ.im| := (hrho_prop ρ hρ).2.1
    have himT : |ρ.im| ≤ x ^ 2 := ((hZ ρ).mp hρ).2.2.1
    let idxSet := (Finset.range K).filter (fun k => (3 : ℝ) * (2 : ℝ) ^ k < |ρ.im|)
    have h0mem : 0 ∈ idxSet := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by simpa using him3⟩
    let k := idxSet.max' ⟨0, h0mem⟩
    have hk_mem : k ∈ idxSet := Finset.max'_mem idxSet ⟨0, h0mem⟩
    obtain ⟨hk_lt, hk_lo⟩ := Finset.mem_filter.mp hk_mem
    rw [Finset.mem_range] at hk_lt
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt, Finset.mem_filter.mpr ⟨hρ, hk_lo, ?_⟩⟩
    by_cases hk1 : k + 1 < K
    · by_contra hgt
      have hk1_mem : k + 1 ∈ idxSet :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1, not_le.mp hgt⟩
      have hle_max := Finset.le_max' idxSet (k + 1) hk1_mem
      omega
    · have hk1_eq : k + 1 = K := by omega
      rw [hk1_eq]
      exact himT.trans hK_cov
  have hdisj_B : ((Finset.range K : Set ℕ)).PairwiseDisjoint B := by
    intro i _ j _ hij
    change Disjoint (B i) (B j)
    rw [Finset.disjoint_left]
    intro ρ hi hj
    obtain ⟨_, hlo_i, hhi_i⟩ := Finset.mem_filter.mp hi
    obtain ⟨_, hlo_j, hhi_j⟩ := Finset.mem_filter.mp hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hp : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
      linarith only [hhi_i, hlo_j, hp]
    · have hp : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt)
      linarith only [hhi_j, hlo_i, hp]
  have hB_bound : ∀ k : ℕ,
      (∑ ρ ∈ B k, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / |ρ.im| ^ 2) ≤
        2 * ((81 / 100 : ℝ) * (k : ℝ) * (2 : ℝ) ^ k + 63 / 10) / (9 * (4 : ℝ) ^ k) := by
    intro k
    obtain ⟨Zp, hZp, hZp_cnt⟩ := pos_zero_count_dyadic k
    have hden_le : ∀ ρ ∈ B k,
        ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / |ρ.im| ^ 2 ≤
          ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / (9 * (4 : ℝ) ^ k) := by
      intro ρ hρ
      obtain ⟨_, hlo, _⟩ := Finset.mem_filter.mp hρ
      have hsq : 9 * (4 : ℝ) ^ k ≤ |ρ.im| ^ 2 := by
        have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
        rw [h4]
        have hpos : 0 < (3 : ℝ) * (2 : ℝ) ^ k := by positivity
        nlinarith only [hlo, hpos, sq_nonneg (|ρ.im| - 3 * (2 : ℝ) ^ k)]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hsq
    have hsplit : ∑ ρ ∈ B k, analyticOrderNatAt riemannZeta ρ ≤
        2 * ∑ ρ ∈ Zp, analyticOrderNatAt riemannZeta ρ := by
      let Bp := (B k).filter (fun ρ => 0 < ρ.im)
      let Bn := (B k).filter (fun ρ => ¬ 0 < ρ.im)
      have hunion : B k = Bp ∪ Bn := (Finset.filter_union_filter_not_eq (fun ρ => 0 < ρ.im) (B k)).symm
      have hdisj : Disjoint Bp Bn :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
      rw [hunion, Finset.sum_union hdisj, two_mul]
      refine Nat.add_le_add ?_ ?_
      · refine Finset.sum_le_sum_of_subset fun ρ hρ => ?_
        obtain ⟨hBk, hpos⟩ := Finset.mem_filter.mp hρ
        obtain ⟨hZmem, _, hhi⟩ := Finset.mem_filter.mp hBk
        obtain ⟨hr0, hr1, _, hz⟩ := (hZ ρ).mp hZmem
        exact (hZp ρ).mpr ⟨hr0, hr1, hpos, le_trans (le_abs_self _) hhi, hz⟩
      · have hinj : Set.InjOn conj (Bn : Set ℂ) := fun a _ b _ h => (starRingEnd ℂ).injective h
        have hsub : Bn.image conj ⊆ Zp := by
          intro w hw
          obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hw
          obtain ⟨hBk, hnpos⟩ := Finset.mem_filter.mp hρ
          obtain ⟨hZmem, hlo, hhi⟩ := Finset.mem_filter.mp hBk
          obtain ⟨hr0, hr1, _, hz⟩ := (hZ ρ).mp hZmem
          have him_neg : ρ.im < 0 := by
            have hne0 : ρ.im ≠ 0 := by
              intro h0; rw [h0, abs_zero] at hlo; linarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
            exact lt_of_le_of_ne (not_lt.mp hnpos) hne0
          refine (hZp (conj ρ)).mpr ⟨by simpa using hr0, by simpa using hr1,
            by simpa using neg_pos.mpr him_neg, ?_, by rw [riemannZeta_conj, hz, map_zero]⟩
          have : -ρ.im ≤ |ρ.im| := neg_le_abs ρ.im
          simpa using this.trans hhi
        calc ∑ ρ ∈ Bn, analyticOrderNatAt riemannZeta ρ
            = ∑ ρ ∈ Bn, analyticOrderNatAt riemannZeta (conj ρ) := by
                refine Finset.sum_congr rfl fun ρ hρ => ?_
                obtain ⟨hBk, _⟩ := Finset.mem_filter.mp hρ
                obtain ⟨hZmem, _, _⟩ := Finset.mem_filter.mp hBk
                have hr1 := ((hZ ρ).mp hZmem).2.1
                have hne1 : ρ ≠ 1 := fun h => by rw [h] at hr1; norm_num at hr1
                exact (analyticOrderNatAt_riemannZeta_conj hne1).symm
          _ = ∑ w ∈ Bn.image conj, analyticOrderNatAt riemannZeta w :=
                (Finset.sum_image hinj).symm
          _ ≤ ∑ w ∈ Zp, analyticOrderNatAt riemannZeta w :=
                Finset.sum_le_sum_of_subset hsub
    have hsplit_r : ((∑ ρ ∈ B k, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) ≤
        2 * ((∑ ρ ∈ Zp, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) := by exact_mod_cast hsplit
    calc (∑ ρ ∈ B k, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / |ρ.im| ^ 2)
        ≤ ∑ ρ ∈ B k, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / (9 * (4 : ℝ) ^ k) :=
          Finset.sum_le_sum hden_le
      _ = ((∑ ρ ∈ B k, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / (9 * (4 : ℝ) ^ k) := by
          rw [← Finset.sum_div]; push_cast; rfl
      _ ≤ (2 * ((81 / 100 : ℝ) * (k : ℝ) * (2 : ℝ) ^ k + 63 / 10)) / (9 * (4 : ℝ) ^ k) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          linarith only [hsplit_r, hZp_cnt]
  let F : ℕ → ℝ := fun k =>
    (9 / 50 : ℝ) * (((k : ℝ) + 1) * 2 / (2 : ℝ) ^ k) + (28 / 15 : ℝ) / (4 : ℝ) ^ k
  have htele : ∀ k : ℕ,
      2 * ((81 / 100 : ℝ) * (k : ℝ) * (2 : ℝ) ^ k + 63 / 10) / (9 * (4 : ℝ) ^ k) =
        F k - F (k + 1) := by
    intro k
    dsimp [F]
    have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    rw [pow_succ, pow_succ, h4]
    have h2ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    push_cast
    field_simp [h2ne]
    ring
  have hsum_Z : (∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / |ρ.im| ^ 2) ≤ 167 / 75 := by
    calc (∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / |ρ.im| ^ 2)
        ≤ ∑ ρ ∈ (Finset.range K).biUnion B, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / |ρ.im| ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
      _ = ∑ k ∈ Finset.range K, ∑ ρ ∈ B k, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) / |ρ.im| ^ 2 :=
          Finset.sum_biUnion hdisj_B
      _ ≤ ∑ k ∈ Finset.range K, (F k - F (k + 1)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← htele k]
          exact hB_bound k
      _ = F 0 - F K := Finset.sum_range_sub' F K
      _ ≤ F 0 := by
          have hFK : 0 ≤ F K := by dsimp [F]; positivity
          linarith only [hFK]
      _ = 167 / 75 := by dsimp [F]; norm_num
  have hxsx0 : 0 ≤ x * Real.sqrt x := by positivity
  have htail_rem : 2 * x ^ 2 * (Real.log (x ^ 2) + 5) / x ^ 2 + 4 * x ≤
      (1 / 20 : ℝ) * (x * Real.sqrt x) := by
    have hx2_ne : x ^ 2 ≠ 0 := pow_ne_zero 2 hxpos.ne'
    have hsimp : 2 * x ^ 2 * (Real.log (x ^ 2) + 5) / x ^ 2 = 4 * Real.log x + 10 := by
      field_simp [hx2_ne]
      rw [Real.log_pow]
      push_cast
      ring
    rw [hsimp]
    have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by
      have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hxpos)
      rw [Real.log_sqrt hxpos.le] at hs
      linarith only [hs]
    have hsx_ge : (1000000 : ℝ) ≤ Real.sqrt x := by
      rw [show (1000000 : ℝ) = Real.sqrt (1000000 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (le_trans (by norm_num) hx)
    have hx1000 : (1000 : ℝ) ≤ x := le_trans (by norm_num) hx
    have h1 : 8 * Real.sqrt x ≤ (8 / 1000 : ℝ) * (x * Real.sqrt x) := by
      nlinarith only [hx1000, Real.sqrt_nonneg x]
    have h2 : x * 1000000 ≤ x * Real.sqrt x := mul_le_mul_of_nonneg_left hsx_ge hxpos.le
    linarith only [hx1000, hlog_le, hsx_ge, h1, h2]
  have hS_tot : ‖S_zero‖ ≤ (167 / 75 : ℝ) * (x * Real.sqrt x) := by
    have hm := mul_le_mul_of_nonneg_left hsum_Z hxsx0
    linarith only [hS_le, hm]
  linarith only [htri, htail_rem, hS_tot, hxsx0]

theorem psi_sub_theta_le_sqrt {t : ℝ} (ht : (10 : ℝ) ^ 12 ≤ t) :
    0 ≤ Chebyshev.psi t - Chebyshev.theta t ∧
      Chebyshev.psi t - Chebyshev.theta t ≤ (7 / 2 : ℝ) * Real.sqrt t := by
  have ht2 : (2 : ℝ) ≤ t := le_trans (by norm_num) ht
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht2
  obtain ⟨h0, hub⟩ := Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound ht2
  refine ⟨h0, ?_⟩
  let u : ℝ := t ^ (1 / 24 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos htpos _
  have hu24 : u ^ (24 : ℕ) = t := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul htpos.le]
    norm_num
  have hu3 : 3 ≤ u := by
    by_contra hlt
    have hpow : u ^ (24 : ℕ) < (3 : ℝ) ^ (24 : ℕ) :=
      pow_lt_pow_left₀ (not_le.mp hlt) hu_pos.le (by norm_num)
    rw [hu24] at hpow
    have h3_lt : (3 : ℝ) ^ (24 : ℕ) < (10 : ℝ) ^ 12 := by norm_num
    linarith only [ht, hpow, h3_lt]
  have ht13 : t ^ (1 / 3 : ℝ) = u ^ (8 : ℕ) := by
    rw [← hu24, ← Real.rpow_natCast u 24, ← Real.rpow_natCast u 8, ← Real.rpow_mul hu_pos.le]
    norm_num
  have htsq : Real.sqrt t = u ^ (12 : ℕ) := by
    rw [Real.sqrt_eq_rpow, ← hu24, ← Real.rpow_natCast u 24, ← Real.rpow_natCast u 12,
      ← Real.rpow_mul hu_pos.le]
    norm_num
  have hlogt : Real.log t ≤ 24 * u := by
    rw [← hu24, Real.log_pow]
    have hlu := Real.log_le_sub_one_of_pos hu_pos
    push_cast
    linarith only [hlu]
  have hterm2 : 2 * t ^ (1 / 3 : ℝ) * Real.log t ≤ 2 * Real.sqrt t := by
    rw [ht13, htsq]
    have h1 : 2 * u ^ (8 : ℕ) * Real.log t ≤ 2 * u ^ (8 : ℕ) * (24 * u) :=
      mul_le_mul_of_nonneg_left hlogt (by positivity)
    have hu3_cube : (27 : ℝ) ≤ u ^ (3 : ℕ) := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hu3 3
      norm_num at this
      exact this
    have hu9_0 : 0 ≤ u ^ (9 : ℕ) := by positivity
    have h2 : 48 * u ^ (9 : ℕ) ≤ 2 * u ^ (3 : ℕ) * u ^ (9 : ℕ) := by
      nlinarith only [hu3_cube, hu9_0]
    calc 2 * u ^ (8 : ℕ) * Real.log t ≤ 2 * u ^ (8 : ℕ) * (24 * u) := h1
      _ = 48 * u ^ (9 : ℕ) := by ring
      _ ≤ 2 * u ^ (3 : ℕ) * u ^ (9 : ℕ) := h2
      _ = 2 * u ^ (12 : ℕ) := by ring
  have hlog4 : Real.log 4 ≤ 3 / 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have hterm1 : Real.log 4 * Real.sqrt t ≤ (3 / 2 : ℝ) * Real.sqrt t :=
    mul_le_mul_of_nonneg_right hlog4 (Real.sqrt_nonneg t)
  linarith only [hub, hterm1, hterm2]

def dg (t : ℝ) : ℝ :=
  -(2 * (Real.log t) ^ 2 + 3 * Real.log t + 2) / (t ^ 3 * (Real.log t) ^ 3)

theorem g_hasDerivAt {t : ℝ} (ht : 2 ≤ t) : HasDerivAt GoldbachMertensSum.g (dg t) t := by
  have ht0 : t ≠ 0 := by linarith
  have hL0 : Real.log t ≠ 0 := (Real.log_pos (by linarith : 1 < t)).ne'
  have hnum : HasDerivAt (fun x : ℝ => Real.log x + 1) (t⁻¹) t :=
    (Real.hasDerivAt_log ht0).add_const 1
  have hden : HasDerivAt (fun x : ℝ => x ^ 2 * (Real.log x) ^ 2)
      ((2 : ℕ) * t ^ (2 - 1) * (Real.log t) ^ 2 + t ^ 2 * ((2 : ℕ) * Real.log t ^ (2 - 1) * t⁻¹)) t :=
    (hasDerivAt_pow 2 t).fun_mul ((Real.hasDerivAt_log ht0).pow 2)
  have hq := hnum.fun_div hden (mul_ne_zero (pow_ne_zero 2 ht0) (pow_ne_zero 2 hL0))
  unfold GoldbachMertensSum.g dg
  convert hq using 1
  push_cast
  field_simp [ht0, hL0]
  ring

theorem dg_nonpos {t : ℝ} (ht : 2 ≤ t) : dg t ≤ 0 := by
  have htpos : 0 < t := by linarith
  have hLpos : 0 < Real.log t := Real.log_pos (by linarith)
  unfold dg
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)

theorem dg_continuousOn {a b : ℝ} (ha : 2 ≤ a) : ContinuousOn dg (Set.Icc a b) := by
  intro t ht
  have ht1 : 1 < t := by linarith [ht.1]
  have ht0 : t ≠ 0 := by linarith
  have hL0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
  have hden : t ^ 3 * (Real.log t) ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 ht0) (pow_ne_zero 3 hL0)
  unfold dg
  exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))

theorem rieszError_continuousOn {a b : ℝ} (ha : 0 ≤ a) :
    ContinuousOn rieszError (Set.Icc a b) := by
  let F : ℝ → ℝ := fun t =>
    (∑ n ∈ Finset.Icc 1 ⌊b⌋₊, max 0 (t - (n : ℝ)) * ArithmeticFunction.vonMangoldt n) - t ^ 2 / 2
  have hcont : Continuous F := by fun_prop
  refine hcont.continuousOn.congr fun t ht => ?_
  have ht0 : 0 ≤ t := ha.trans ht.1
  dsimp [rieszError, F]
  congr 1
  have hsub : Finset.Icc 1 ⌊t⌋₊ ⊆ Finset.Icc 1 ⌊b⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.floor_mono ht.2)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hnt : (n : ℝ) ≤ t := (Nat.le_floor_iff ht0).mp (Finset.mem_Icc.mp hn).2
    rw [max_eq_right (by linarith only [hnt])]
  · intro n hn hnot
    have hgt : ¬ (n : ℝ) ≤ t := by
      intro hle
      exact hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, (Nat.le_floor_iff ht0).mpr hle⟩)
    rw [max_eq_left (by linarith only [not_le.mp hgt]), zero_mul]

theorem rieszError_hasDerivAt_off_nat {t : ℝ} (ht0 : 0 < t)
    (ht_nat : t ∉ Set.range (Nat.cast : ℕ → ℝ)) :
    HasDerivAt rieszError (Chebyshev.psi t - t) t := by
  let k : ℕ := ⌊t⌋₊
  have hkt_le : (k : ℝ) ≤ t := Nat.floor_le ht0.le
  have hkt_ne : (k : ℝ) ≠ t := fun h => ht_nat ⟨k, h⟩
  have hkt_lt : (k : ℝ) < t := lt_of_le_of_ne hkt_le hkt_ne
  have htk1_lt : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
  let P : ℝ → ℝ := fun u =>
    (∑ n ∈ Finset.Icc 1 k, (u - (n : ℝ)) * ArithmeticFunction.vonMangoldt n) - u ^ 2 / 2
  have hev : rieszError =ᶠ[𝓝 t] P := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hkt_lt, htk1_lt⟩] with u hu
    have hu0 : 0 ≤ u := by linarith [hu.1, Nat.cast_nonneg (α := ℝ) k]
    have hfl : ⌊u⌋₊ = k := (Nat.floor_eq_iff hu0).mpr ⟨hu.1.le, hu.2⟩
    dsimp [rieszError, P]
    rw [hfl]
  have hd_sum : HasDerivAt
      (fun u : ℝ => ∑ n ∈ Finset.Icc 1 k, (u - (n : ℝ)) * ArithmeticFunction.vonMangoldt n)
      (∑ n ∈ Finset.Icc 1 k, 1 * ArithmeticFunction.vonMangoldt n) t :=
    HasDerivAt.fun_sum fun n _ => ((hasDerivAt_id t).sub_const (n : ℝ)).mul_const _
  have hd_sq : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
    convert (hasDerivAt_pow 2 t).div_const 2 using 1
    ring
  have hdP : HasDerivAt P (Chebyshev.psi t - t) t := by
    convert hd_sum.sub hd_sq using 1
    simp only [one_mul, k]
    rw [Conjectures.Goldbach.ExplicitPsiSubTheta_aux.psi_sum_eq_chebyshev]
  exact hdP.congr_of_eventuallyEq hev

theorem psi_mul_g_integrable {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => Chebyshev.psi t * GoldbachMertensSum.g t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hg : IntegrableOn GoldbachMertensSum.g (Set.Icc a b) :=
    (GoldbachMertensSum.g_continuousOn ha).integrableOn_Icc
  have h := integrableOn_mul_sum_Icc (m := 0) (fun n : ℕ => ArithmeticFunction.vonMangoldt n)
    (show 0 ≤ a by linarith) hg
  refine h.congr_fun (fun t _ => ?_) measurableSet_Icc
  have heq : (∑ n ∈ Finset.Icc 0 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) = Chebyshev.psi t := by
    have h0 : Finset.Icc 0 ⌊t⌋₊ = insert 0 (Finset.Icc 1 ⌊t⌋₊) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h0, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add,
      Conjectures.Goldbach.ExplicitPsiSubTheta_aux.psi_sum_eq_chebyshev]
  dsimp only
  rw [heq, mul_comm]

theorem sqrt_g_integral_le {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, Real.sqrt t * GoldbachMertensSum.g t) ≤
      2 * (1 / Real.log a + 1 / (Real.log a) ^ 2) / Real.sqrt a := by
  have hapos : 0 < a := by linarith only [ha]
  have hbpos : 0 < b := hapos.trans_le hab
  have hLapos : 0 < Real.log a := Real.log_pos (by linarith only [ha])
  let g := GoldbachMertensSum.g
  let C_L : ℝ := 1 / Real.log a + 1 / (Real.log a) ^ 2
  have hCL0 : 0 ≤ C_L := by dsimp [C_L]; positivity
  let Q : ℝ → ℝ := fun t => -2 * C_L * t ^ (-(1 / 2 : ℝ))
  let Q' : ℝ → ℝ := fun t => C_L * t ^ (-(3 / 2 : ℝ))
  have hQ_deriv : ∀ t ∈ Set.uIcc a b, HasDerivAt Q (Q' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have htpos : 0 < t := hapos.trans_le ht.1
    dsimp [Q, Q']
    convert (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl htpos.ne')).const_mul (-2 * C_L) using 1
    ring_nf
  have hint_sqg : IntervalIntegrable (fun t => Real.sqrt t * g t) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (Real.continuous_sqrt.continuousOn.mul (GoldbachMertensSum.g_continuousOn ha))
  have hint_Q' : IntervalIntegrable Q' volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro t ht
    have htpos : 0 < t := hapos.trans_le ht.1
    dsimp [Q']
    exact (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl htpos.ne'))).continuousWithinAt
  have hQ_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hQ_deriv hint_Q'
  have hsqg_le_Q' : ∀ t ∈ Set.Icc a b, Real.sqrt t * g t ≤ Q' t := by
    intro t ht
    have htpos : 0 < t := hapos.trans_le ht.1
    have hL_ge : Real.log a ≤ Real.log t := Real.log_le_log hapos ht.1
    have hLt_pos : 0 < Real.log t := hLapos.trans_le hL_ge
    have hfrac_le : (Real.log t + 1) / (Real.log t) ^ 2 ≤ C_L := by
      have heq : (Real.log t + 1) / (Real.log t) ^ 2 = 1 / Real.log t + 1 / (Real.log t) ^ 2 := by
        field_simp [hLt_pos.ne']
      rw [heq]
      dsimp [C_L]
      exact add_le_add (one_div_le_one_div_of_le hLapos hL_ge)
        (one_div_le_one_div_of_le (sq_pos_of_pos hLapos) (pow_le_pow_left₀ hLapos.le hL_ge 2))
    have ht32_eq : Real.sqrt t / t ^ 2 = t ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast t 2, ← Real.rpow_sub htpos]
      norm_num
    calc Real.sqrt t * g t
        = ((Real.log t + 1) / (Real.log t) ^ 2) * (Real.sqrt t / t ^ 2) := by
            dsimp [g, GoldbachMertensSum.g]; ring
      _ ≤ C_L * (Real.sqrt t / t ^ 2) := mul_le_mul_of_nonneg_right hfrac_le (by positivity)
      _ = Q' t := by rw [ht32_eq]
  have hm := intervalIntegral.integral_mono_on hab hint_sqg hint_Q' hsqg_le_Q'
  rw [hQ_ftc] at hm
  dsimp [Q] at hm
  have ha_inv : a ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt a := by
    rw [Real.rpow_neg hapos.le, ← Real.sqrt_eq_rpow, one_div]
  have hqa_eq : -2 * C_L * a ^ (-(1 / 2 : ℝ)) = -(2 * C_L / Real.sqrt a) := by
    rw [ha_inv]
    ring
  have hqb0 : 0 ≤ 2 * C_L * b ^ (-(1 / 2 : ℝ)) := by
    have := Real.rpow_nonneg hbpos.le (-(1 / 2 : ℝ))
    positivity
  set Isqg := ∫ t in a..b, Real.sqrt t * g t
  linarith only [hm, hqa_eq, hqb0]

theorem ibp_psi_integral_bound {a b : ℝ} (ha : (10 : ℝ) ^ 12 ≤ a) (hab : a ≤ b) :
    |∫ t in a..b, (Chebyshev.psi t - t) * GoldbachMertensSum.g t| ≤
      (25 / 2 : ℝ) * (1 / Real.log a + 1 / (Real.log a) ^ 2) / Real.sqrt a := by
  have ha2 : 2 ≤ a := le_trans (by norm_num) ha
  have hapos : 0 < a := by linarith only [ha2]
  have hbpos : 0 < b := hapos.trans_le hab
  have hLapos : 0 < Real.log a := Real.log_pos (by linarith only [ha2])
  let g := GoldbachMertensSum.g
  let H : ℝ → ℝ := fun t => rieszError t * g t
  let H' : ℝ → ℝ := fun t => (Chebyshev.psi t - t) * g t + rieszError t * dg t
  have hH_cont : ContinuousOn H (Set.Icc a b) :=
    (rieszError_continuousOn hapos.le).mul (GoldbachMertensSum.g_continuousOn ha2)
  have hH_deriv : ∀ t ∈ Set.Ioo a b \ Set.range (Nat.cast : ℕ → ℝ), HasDerivAt H (H' t) t := by
    intro t ⟨htI, htnat⟩
    have ht2 : 2 ≤ t := ha2.trans htI.1.le
    exact (rieszError_hasDerivAt_off_nat (by linarith) htnat).mul (g_hasDerivAt ht2)
  have hint_psi : IntervalIntegrable (fun t => (Chebyshev.psi t - t) * g t) volume a b := by
    have h1 := psi_mul_g_integrable ha2 hab
    have h2 : IntervalIntegrable (fun t => t * g t) volume a b :=
      GoldbachMertensSmooth.baseline_integrable ha2 hab
    simpa only [sub_mul] using h1.sub h2
  have hint_rdg : IntervalIntegrable (fun t => rieszError t * dg t) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      ((rieszError_continuousOn hapos.le).mul (dg_continuousOn ha2))
  have hftc := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le H H' hab
    (Set.countable_range _) hH_cont hH_deriv (hint_psi.add hint_rdg)
  rw [intervalIntegral.integral_add hint_psi hint_rdg] at hftc
  let P : ℝ → ℝ := fun t => -(t ^ (3 / 2 : ℝ) * g t)
  let P' : ℝ → ℝ := fun t => (t * Real.sqrt t) * (-dg t) - (3 / 2 : ℝ) * (Real.sqrt t * g t)
  have hP_deriv : ∀ t ∈ Set.uIcc a b, HasDerivAt P (P' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht2 : 2 ≤ t := ha2.trans ht.1
    have htpos : 0 < t := by linarith only [ht2]
    have hd1 : HasDerivAt (fun x : ℝ => x ^ (3 / 2 : ℝ)) ((3 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) t := by
      convert Real.hasDerivAt_rpow_const (p := 3 / 2) (Or.inl htpos.ne') using 1
      norm_num
    have hd := (hd1.mul (g_hasDerivAt ht2)).neg
    dsimp [P, P']
    convert hd using 1
    have h32 : t ^ (3 / 2 : ℝ) = t * Real.sqrt t := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add htpos, Real.rpow_one]
    have h12 : t ^ (1 / 2 : ℝ) = Real.sqrt t := (Real.sqrt_eq_rpow t).symm
    rw [h32, h12]
    ring
  have hint_tdg : IntervalIntegrable (fun t => (t * Real.sqrt t) * (-dg t)) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      ((continuousOn_id.mul Real.continuous_sqrt.continuousOn).mul (dg_continuousOn ha2).neg)
  have hint_sqg : IntervalIntegrable (fun t => Real.sqrt t * g t) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (Real.continuous_sqrt.continuousOn.mul (GoldbachMertensSum.g_continuousOn ha2))
  have hP_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hP_deriv
    (hint_tdg.sub (hint_sqg.const_mul (3 / 2)))
  rw [intervalIntegral.integral_sub hint_tdg (hint_sqg.const_mul (3 / 2)),
    intervalIntegral.integral_const_mul] at hP_ftc
  have hrdg_le : |∫ t in a..b, rieszError t * dg t| ≤
      (5 / 2 : ℝ) * ∫ t in a..b, (t * Real.sqrt t) * (-dg t) := by
    rw [← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le hab _ (hint_tdg.const_mul (5 / 2))
    refine Filter.Eventually.of_forall fun t ht => ?_
    have ht12 : (10 : ℝ) ^ 12 ≤ t := ha.trans ht.1.le
    have ht2 : 2 ≤ t := ha2.trans ht.1.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos (dg_nonpos ht2)]
    have hr := abs_rieszError_le ht12
    have hdg0 : 0 ≤ -dg t := neg_nonneg.mpr (dg_nonpos ht2)
    have hm := mul_le_mul_of_nonneg_right hr hdg0
    linarith only [hm]
  have ha32 : a ^ (3 / 2 : ℝ) = a * Real.sqrt a := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hapos, Real.rpow_one]
  have hb32 : b ^ (3 / 2 : ℝ) = b * Real.sqrt b := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hbpos, Real.rpow_one]
  have hga0 : 0 ≤ g a := by dsimp [g, GoldbachMertensSum.g]; positivity
  have hgb0 : 0 ≤ g b := by
    have hLb : 0 < Real.log b := Real.log_pos (by linarith only [ha2, hab])
    dsimp [g, GoldbachMertensSum.g]; positivity
  have hHa : |H a| ≤ (5 / 2 : ℝ) * a * Real.sqrt a * g a := by
    dsimp [H]
    rw [abs_mul, abs_of_nonneg hga0]
    exact mul_le_mul_of_nonneg_right (abs_rieszError_le ha) hga0
  have hHb : |H b| ≤ (5 / 2 : ℝ) * b * Real.sqrt b * g b := by
    dsimp [H]
    rw [abs_mul, abs_of_nonneg hgb0]
    exact mul_le_mul_of_nonneg_right (abs_rieszError_le (ha.trans hab)) hgb0
  let C_L : ℝ := 1 / Real.log a + 1 / (Real.log a) ^ 2
  have hint_sqg_le : (∫ t in a..b, Real.sqrt t * g t) ≤ 2 * C_L / Real.sqrt a :=
    sqrt_g_integral_le ha2 hab
  have ha_g_eq : a * Real.sqrt a * g a = C_L / Real.sqrt a := by
    dsimp [g, GoldbachMertensSum.g, C_L]
    have hsa_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr hapos
    have hss : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt hapos.le
    field_simp [hapos.ne', hsa_pos.ne', hLapos.ne']
    nlinarith only [hss]
  have hP_val : P b - P a = a * Real.sqrt a * g a - b * Real.sqrt b * g b := by
    dsimp [P]
    rw [ha32, hb32]
    ring
  rw [hP_val] at hP_ftc
  generalize (∫ t in a..b, (Chebyshev.psi t - t) * g t) = Ipsi at hftc ⊢
  generalize (∫ t in a..b, rieszError t * dg t) = Irdg at hftc hrdg_le
  generalize (∫ t in a..b, (t * Real.sqrt t) * (-dg t)) = Itdg at hP_ftc hrdg_le
  generalize (∫ t in a..b, Real.sqrt t * g t) = Isqg at hP_ftc hint_sqg_le
  generalize H a = Ha at hftc hHa
  generalize H b = Hb at hftc hHb
  have hibp_eq : Ipsi = Hb - Ha - Irdg := by linarith only [hftc]
  have htri_all : |Ipsi| ≤ |Hb| + |Ha| + |Irdg| := by
    rw [hibp_eq]
    calc |Hb - Ha - Irdg| ≤ |Hb - Ha| + |Irdg| := abs_sub _ _
      _ ≤ |Hb| + |Ha| + |Irdg| := add_le_add (abs_sub Hb Ha) le_rfl
  have hsqg2 : Isqg ≤ 2 * (C_L / Real.sqrt a) := by
    refine hint_sqg_le.trans_eq (by ring)
  have htarget_eq : (25 / 2 : ℝ) * C_L / Real.sqrt a = (25 / 2 : ℝ) * (C_L / Real.sqrt a) := by ring
  change |Ipsi| ≤ (25 / 2 : ℝ) * C_L / Real.sqrt a
  rw [htarget_eq]
  linarith only [htri_all, hHa, hHb, hrdg_le, hP_ftc, hsqg2, ha_g_eq]

theorem theta_eq_chebyshev (t : ℝ) :
    GoldbachMertensSum.theta t = Chebyshev.theta t := by
  unfold GoldbachMertensSum.theta Chebyshev.theta
  have heq : Finset.Icc 1 ⌊t⌋₊ = Finset.Ioc 0 ⌊t⌋₊ := by
    ext p; simp [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
  rw [heq]

theorem theta_endpoint_tendsto_zero :
    Tendsto (fun b : ℝ => (Chebyshev.theta b - b) * GoldbachMertensSum.w b) atTop (𝓝 0) := by
  have hlog_inv : Tendsto (fun b : ℝ => (2 : ℝ) / Real.log b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  refine squeeze_zero_norm' ?_ hlog_inv
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with b hb
  have hbpos : 0 < b := by linarith only [hb]
  have hLb_pos : 0 < Real.log b := Real.log_pos (by linarith only [hb])
  have hth0 : 0 ≤ Chebyshev.theta b := Chebyshev.theta_nonneg b
  have hth_ub : Chebyshev.theta b ≤ 2 * b := by
    have h1 := Chebyshev.theta_le_log4_mul_x hbpos.le
    have hl4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    nlinarith only [h1, hl4, hbpos]
  have habs : |Chebyshev.theta b - b| ≤ 2 * b := by
    rw [abs_le]
    constructor <;> linarith only [hth0, hth_ub, hbpos]
  have hw0 : 0 ≤ GoldbachMertensSum.w b := by unfold GoldbachMertensSum.w; positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
  calc |Chebyshev.theta b - b| * GoldbachMertensSum.w b
      ≤ (2 * b) * GoldbachMertensSum.w b := mul_le_mul_of_nonneg_right habs hw0
    _ = 2 / Real.log b := by
        unfold GoldbachMertensSum.w
        field_simp [hbpos.ne', hLb_pos.ne']

theorem primeSum_upper_ibp {a : ℝ} (ha : (10 : ℝ) ^ 14 ≤ a) :
    ExplicitReciprocalTail.primeSum a ≤
      Real.log (Real.log a) + ExplicitReciprocalTail.mertensConstant +
        ((Real.log a) ^ 2 / (8 * Real.pi)) / (Real.sqrt a * Real.log a) +
        (39 / 2 : ℝ) * (1 / Real.log a + 1 / (Real.log a) ^ 2) / Real.sqrt a := by
  have ha12 : (10 : ℝ) ^ 12 ≤ a := le_trans (by norm_num) ha
  have ha2 : (2 : ℝ) ≤ a := le_trans (by norm_num) ha
  have hapos : 0 < a := by linarith only [ha2]
  have hLapos : 0 < Real.log a := Real.log_pos (by linarith only [ha2])
  have hlim_E : Tendsto GoldbachMertensSource.E₂p atTop (𝓝 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp GoldbachMertensSource.E₂p.bound'
  have hlim_diff : Tendsto
      (fun b : ℝ => GoldbachMertensSource.E₂p a - GoldbachMertensSource.E₂p b +
        (Chebyshev.theta b - b) * GoldbachMertensSum.w b)
      atTop (𝓝 (GoldbachMertensSource.E₂p a)) := by
    have h1 := (tendsto_const_nhds (x := GoldbachMertensSource.E₂p a)).sub hlim_E
    rw [sub_zero] at h1
    have h2 := h1.add theta_endpoint_tendsto_zero
    rw [add_zero] at h2
    exact h2
  let B_rhs : ℝ :=
    ((Real.log a) ^ 2 / (8 * Real.pi)) / (Real.sqrt a * Real.log a) +
      (39 / 2 : ℝ) * (1 / Real.log a + 1 / (Real.log a) ^ 2) / Real.sqrt a
  have hE_le : GoldbachMertensSource.E₂p a ≤ B_rhs := by
    refine le_of_tendsto hlim_diff ?_
    filter_upwards [eventually_ge_atTop a] with b hab
    have habel := GoldbachMertensSum.abel_reciprocal_sum ha2 hab
    have hbase := GoldbachMertensSmooth.baseline ha2 hab
    have hsum_eq : (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
        ExplicitReciprocalTail.primeSum b - ExplicitReciprocalTail.primeSum a := by
      unfold ExplicitReciprocalTail.primeSum
      have eq : (Finset.Ioc 0 ⌊b⌋₊).filter Nat.Prime =
          (Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime ∪ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
        rw [← Finset.filter_union, Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono hab)]
      have hdis := (Finset.Ioc_disjoint_Ioc_of_le (le_refl ⌊a⌋₊)).mono
        (Finset.filter_subset Nat.Prime (Finset.Ioc 0 ⌊a⌋₊))
        (Finset.filter_subset Nat.Prime (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊))
      rw [eq, Finset.sum_union hdis]
      ring
    have hid_E : GoldbachMertensSource.E₂p b - GoldbachMertensSource.E₂p a =
        (ExplicitReciprocalTail.primeSum b - ExplicitReciprocalTail.primeSum a) -
          (Real.log (Real.log b) - Real.log (Real.log a)) := by
      unfold GoldbachMertensSource.E₂p ExplicitReciprocalTail.primeSum
      ring
    rw [hsum_eq, theta_eq_chebyshev a, theta_eq_chebyshev b] at habel
    simp_rw [theta_eq_chebyshev] at habel
    change b * GoldbachMertensSum.w b - a * GoldbachMertensSum.w a +
        (∫ t in a..b, t * GoldbachMertensSum.g t) =
      Real.log (Real.log b) - Real.log (Real.log a) at hbase
    have hth_int := GoldbachMertensSum.theta_mul_g_integrable ha2 hab
    have hth_int' : IntervalIntegrable (fun t => Chebyshev.theta t * GoldbachMertensSum.g t) volume a b := by
      simpa only [theta_eq_chebyshev] using hth_int
    have hpsi_int := psi_mul_g_integrable ha2 hab
    have hid_int : IntervalIntegrable (fun t => t * GoldbachMertensSum.g t) volume a b :=
      GoldbachMertensSmooth.baseline_integrable ha2 hab
    have hsplit_int : (∫ t in a..b, Chebyshev.theta t * GoldbachMertensSum.g t) -
        (∫ t in a..b, t * GoldbachMertensSum.g t) =
        (∫ t in a..b, (Chebyshev.theta t - Chebyshev.psi t) * GoldbachMertensSum.g t) +
          (∫ t in a..b, (Chebyshev.psi t - t) * GoldbachMertensSum.g t) := by
      rw [← intervalIntegral.integral_sub hth_int' hid_int,
        ← intervalIntegral.integral_add (by simpa only [sub_mul] using hth_int'.sub hpsi_int)
          (by simpa only [sub_mul] using hpsi_int.sub hid_int)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      ring
    have hwb_sub : (Chebyshev.theta b - b) * GoldbachMertensSum.w b =
        Chebyshev.theta b * GoldbachMertensSum.w b - b * GoldbachMertensSum.w b := sub_mul _ _ _
    have hwa_sub : (Chebyshev.theta a - a) * GoldbachMertensSum.w a =
        Chebyshev.theta a * GoldbachMertensSum.w a - a * GoldbachMertensSum.w a := sub_mul _ _ _
    have halg : GoldbachMertensSource.E₂p a - GoldbachMertensSource.E₂p b +
        (Chebyshev.theta b - b) * GoldbachMertensSum.w b =
        (Chebyshev.theta a - a) * GoldbachMertensSum.w a -
          (∫ t in a..b, (Chebyshev.theta t - Chebyshev.psi t) * GoldbachMertensSum.g t) -
          (∫ t in a..b, (Chebyshev.psi t - t) * GoldbachMertensSum.g t) := by
      linarith only [hid_E, habel, hbase, hsplit_int, hwb_sub, hwa_sub]
    rw [halg]
    -- 1. Endpoint at a: (theta a - a) * w a <= ((log a)^2 / (8 * pi)) / (sqrt a * log a)
    have ha3 : 30000 ≤ a := le_trans (by norm_num) ha
    have hsch_a := (abs_lt.mp (SchoenfeldRH.schoenfeld_large_of_RH riemannHypothesis a ha3)).2
    have hth_le_psi_a := Chebyshev.theta_le_psi a
    have hwa_pos : 0 ≤ GoldbachMertensSum.w a := by unfold GoldbachMertensSum.w; positivity
    have hend_a : (Chebyshev.theta a - a) * GoldbachMertensSum.w a ≤
        ((Real.log a) ^ 2 / (8 * Real.pi)) / (Real.sqrt a * Real.log a) := by
      have h1 : (Chebyshev.theta a - a) * GoldbachMertensSum.w a ≤
          (Real.sqrt a * (Real.log a) ^ 2 / (8 * Real.pi)) * GoldbachMertensSum.w a :=
        mul_le_mul_of_nonneg_right (by linarith only [hsch_a, hth_le_psi_a]) hwa_pos
      refine h1.trans_eq ?_
      unfold GoldbachMertensSum.w
      have hsa_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr hapos
      have hss : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt hapos.le
      field_simp [hapos.ne', hsa_pos.ne', hLapos.ne']
      nlinarith only [hss]
    -- 2. -(∫ (theta - psi) * g) = ∫ (psi - theta) * g <= 7 * C_L / sqrt a
    have hpt_int_le : -(∫ t in a..b, (Chebyshev.theta t - Chebyshev.psi t) * GoldbachMertensSum.g t) ≤
        7 * (1 / Real.log a + 1 / (Real.log a) ^ 2) / Real.sqrt a := by
      have hneg_eq : -(∫ t in a..b, (Chebyshev.theta t - Chebyshev.psi t) * GoldbachMertensSum.g t) =
          ∫ t in a..b, (Chebyshev.psi t - Chebyshev.theta t) * GoldbachMertensSum.g t := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t _ => ?_
        ring
      rw [hneg_eq]
      have hint1 : IntervalIntegrable (fun t => (Chebyshev.psi t - Chebyshev.theta t) * GoldbachMertensSum.g t)
          volume a b := by
        simpa only [sub_mul] using hpsi_int.sub hth_int'
      have hint2 : IntervalIntegrable (fun t => (7 / 2 : ℝ) * (Real.sqrt t * GoldbachMertensSum.g t))
          volume a b :=
        (ContinuousOn.intervalIntegrable_of_Icc hab
          (Real.continuous_sqrt.continuousOn.mul (GoldbachMertensSum.g_continuousOn ha2))).const_mul (7 / 2)
      have hmono := intervalIntegral.integral_mono_on hab hint1 hint2 fun t ht => by
        have ht12 : (10 : ℝ) ^ 12 ≤ t := ha12.trans ht.1
        have hgt0 : 0 ≤ GoldbachMertensSum.g t := by
          have : 0 < Real.log t := Real.log_pos (by linarith only [ha2, ht.1])
          have : 0 < t := by linarith only [ha2, ht.1]
          unfold GoldbachMertensSum.g; positivity
        have hpt := (psi_sub_theta_le_sqrt ht12).2
        calc (Chebyshev.psi t - Chebyshev.theta t) * GoldbachMertensSum.g t
            ≤ ((7 / 2 : ℝ) * Real.sqrt t) * GoldbachMertensSum.g t :=
              mul_le_mul_of_nonneg_right hpt hgt0
          _ = (7 / 2 : ℝ) * (Real.sqrt t * GoldbachMertensSum.g t) := by ring
      rw [intervalIntegral.integral_const_mul] at hmono
      have hsqg := sqrt_g_integral_le ha2 hab
      generalize (∫ t in a..b, (Chebyshev.psi t - Chebyshev.theta t) * GoldbachMertensSum.g t) = J1 at hmono ⊢
      generalize (∫ t in a..b, Real.sqrt t * GoldbachMertensSum.g t) = J2 at hmono hsqg
      have h7 : (7 / 2 : ℝ) * (2 * (1 / Real.log a + 1 / (Real.log a) ^ 2) / Real.sqrt a) =
          7 * (1 / Real.log a + 1 / (Real.log a) ^ 2) / Real.sqrt a := by ring
      linarith only [hmono, hsqg, h7]
    -- 3. -(∫ (psi - t) * g) <= |∫ (psi - t) * g| <= (25 / 2) * C_L / sqrt a
    have hibp := ibp_psi_integral_bound ha12 hab
    have hibp_neg : -(∫ t in a..b, (Chebyshev.psi t - t) * GoldbachMertensSum.g t) ≤
        (25 / 2 : ℝ) * (1 / Real.log a + 1 / (Real.log a) ^ 2) / Real.sqrt a :=
      (neg_le_abs _).trans hibp
    dsimp [B_rhs]
    generalize (∫ t in a..b, (Chebyshev.theta t - Chebyshev.psi t) * GoldbachMertensSum.g t) = K1 at hpt_int_le ⊢
    generalize (∫ t in a..b, (Chebyshev.psi t - t) * GoldbachMertensSum.g t) = K2 at hibp_neg ⊢
    have h39 : (39 / 2 : ℝ) * (1 / Real.log a + 1 / (Real.log a) ^ 2) / Real.sqrt a =
        7 * (1 / Real.log a + 1 / (Real.log a) ^ 2) / Real.sqrt a +
          (25 / 2 : ℝ) * (1 / Real.log a + 1 / (Real.log a) ^ 2) / Real.sqrt a := by ring
    linarith only [hend_a, hpt_int_le, hibp_neg, h39]
  unfold GoldbachMertensSource.E₂p at hE_le
  unfold ExplicitReciprocalTail.primeSum
  rw [ExplicitReciprocalTail.constant_eq]
  dsimp [B_rhs] at hE_le
  linarith only [hE_le]

end
end MertensIbp8c9bd3bf

theorem Conjectures.Cuts.Task8c9bd3bf8419046c12a57106 :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1);
    ∀ (x2 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (15 : ℕ) → (10 : ℝ) ^ (14 : ℕ) ≤ x2 →
      ∑ x6 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6 ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2 := by
  dsimp only
  intro x _h12 h15 h14
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) h14
  have hstrict := (ExplicitReciprocalTail.strict_endpoints x hxpos).1
  have hub := MertensIbp8c9bd3bf.primeSum_upper_ibp h14
  -- Numerical closure on [10^14, 10^15]: sqrt x >= 10^7, 31 <= log x <= 34.66
  have hsx : (10000000 : ℝ) ≤ Real.sqrt x := by
    rw [show (10000000 : ℝ) = Real.sqrt (10000000 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (le_trans (by norm_num) h14)
  have hL_lo : (31 : ℝ) ≤ Real.log x := by
    have h2_46 : (2 : ℝ) ^ (46 : ℕ) ≤ x := le_trans (by norm_num) h14
    have h1 := Real.log_le_log (by positivity) h2_46
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith [Real.log_two_gt_d9]
  have hL_hi : Real.log x ≤ 34.66 := by
    have h2_50 : x ≤ (2 : ℝ) ^ (50 : ℕ) := le_trans h15 (by norm_num)
    have h1 := Real.log_le_log hxpos h2_50
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith [Real.log_two_lt_d9]
  have hL_pos : 0 < Real.log x := by linarith only [hL_lo]
  have hsx_pos : 0 < Real.sqrt x := by linarith only [hsx]
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have herr_num : ((Real.log x) ^ 2 / (8 * Real.pi)) / (Real.sqrt x * Real.log x) +
      (39 / 2 : ℝ) * (1 / Real.log x + 1 / (Real.log x) ^ 2) / Real.sqrt x ≤
        6836e-9 / Real.log x := by
    have heq : ((Real.log x) ^ 2 / (8 * Real.pi)) / (Real.sqrt x * Real.log x) +
        (39 / 2 : ℝ) * (1 / Real.log x + 1 / (Real.log x) ^ 2) / Real.sqrt x =
        ((Real.log x) ^ 2 / (8 * Real.pi) + (39 / 2 : ℝ) * (1 + 1 / Real.log x)) /
          (Real.sqrt x * Real.log x) := by
      field_simp [hsx_pos.ne', hL_pos.ne']
    rw [heq, div_le_div_iff₀ (by positivity) hL_pos]
    have hinv31 : 1 / Real.log x ≤ 1 / 31 := one_div_le_one_div_of_le (by norm_num) hL_lo
    have hL2 : (Real.log x) ^ 2 ≤ 34.66 ^ 2 := pow_le_pow_left₀ hL_pos.le hL_hi 2
    have hdiv_pi : (Real.log x) ^ 2 / (8 * Real.pi) ≤ 34.66 ^ 2 / (8 * 3.1415) := by
      calc (Real.log x) ^ 2 / (8 * Real.pi)
          ≤ 34.66 ^ 2 / (8 * Real.pi) := div_le_div_of_nonneg_right hL2 (by positivity)
        _ ≤ 34.66 ^ 2 / (8 * 3.1415) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hpi])
    have hnum68 : (Real.log x) ^ 2 / (8 * Real.pi) + (39 / 2 : ℝ) * (1 + 1 / Real.log x) ≤
        6836e-9 * 10000000 := by
      linarith only [hdiv_pi, hinv31]
    have hm1 : ((Real.log x) ^ 2 / (8 * Real.pi) + (39 / 2 : ℝ) * (1 + 1 / Real.log x)) * Real.log x ≤
        (6836e-9 * 10000000) * Real.log x :=
      mul_le_mul_of_nonneg_right hnum68 hL_pos.le
    have hm2 : (6836e-9 * 10000000) * Real.log x ≤ 6836e-9 * (Real.sqrt x * Real.log x) := by
      nlinarith only [hsx, hL_pos]
    linarith only [hm1, hm2]
  change ExplicitReciprocalTail.strictSum x ≤
    Real.log (Real.log x) + ExplicitReciprocalTail.mertensConstant + 6836e-9 / Real.log x
  linarith only [hstrict, hub, herr_num]
