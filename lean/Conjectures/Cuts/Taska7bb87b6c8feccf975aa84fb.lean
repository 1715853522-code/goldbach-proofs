import Mathlib.NumberTheory.Chebyshev
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Cuts.Taskef49875a7ee0c65bd7013275
import Conjectures.Goldbach.MertensAbelBridge

namespace Conjectures.Cuts.Taska7bb87b6_aux

open Real Finset Chebyshev MertensHighPsi GoldbachMertensSource WeightedSecondAbel

private lemma rh_zero_re (hRH : RiemannHypothesis) {z : ℂ}
    (h0 : 0 < z.re) (h1 : z.re < 1) (hz : riemannZeta z = 0) : z.re = 1 / 2 := by
  apply hRH z hz
  · rintro ⟨n, rfl⟩
    have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · rintro rfl
    norm_num at h1

private theorem rh_integrated_psi (hRH : RiemannHypothesis) {y : ℝ}
    (hy : 0 < y) (hyL : 99 ≤ log y) :
    |MertensHighPsi.integratedPsi y - y^2 / 2| ≤ (y^2 / sqrt y) * (log y + 19) := by
  let hsmall := MertensWeightedSecant.zero_height_four
  let hEF := Conjectures.Goldbach.ZetaTruncatedExplicitPsi
  have hmass (Z : Finset ℂ)
      (hZ : ∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0 ∧ 3 < |z.im|) :
      ∑ z ∈ Z, (analyticOrderNatAt riemannZeta z : ℝ) / |z.im|^2 ≤ 5 :=
    (MertensDyadic.tail_mass 3 (le_refl _) Z hZ).trans (by
      linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)])
  classical
  let T := sqrt y
  have hy2 : 2 ≤ y := by linarith [log_le_sub_one_of_pos hy]
  have hy9 : 9 ≤ y := by linarith [log_le_sub_one_of_pos hy]
  have hT : 3 ≤ T := by
    dsimp [T]
    rw [show (3 : ℝ) = sqrt 9 by norm_num]
    exact sqrt_le_sqrt hy9
  have ht : 0 < T := by linarith
  have hlogT : log T = log y / 2 := log_sqrt hy.le
  obtain ⟨Z, hZ, hE⟩ := hEF y T hy2 hT
  let term := fun z : ℂ => (analyticOrderNatAt riemannZeta z : ℂ) *
    (y : ℂ)^(z + 1) / (z * (z + 1))
  have hmem {z : ℂ} (hz : z ∈ Z) := (hZ z).mp hz
  have hm := hmass Z (fun z hz => by
    obtain ⟨za, zb, _, zz⟩ := hmem hz
    exact ⟨za, zb, zz, by linarith [hsmall z ⟨za, zb, zz⟩]⟩)
  have hterm (z : ℂ) (hz : z ∈ Z) :
      ‖term z‖ ≤ (y^2 / T) * ((analyticOrderNatAt riemannZeta z : ℝ) / |z.im|^2) := by
    obtain ⟨za, zb, _, zz⟩ := hmem hz
    have hzi : 0 < |z.im| := by linarith [hsmall z ⟨za, zb, zz⟩]
    have hzre : z.re = 1 / 2 := rh_zero_re hRH za zb zz
    have hypow : y^(z.re + 1) = y^2 / T := by
      rw [hzre]
      have h1 : (1 / 2 : ℝ) + 1 = 2 - (1 / 2 : ℝ) := by norm_num
      rw [h1, rpow_sub hy, rpow_two, ← sqrt_eq_rpow]
    have hden : |z.im|^2 ≤ ‖z‖ * ‖z + 1‖ := by
      rw [pow_two]
      exact mul_le_mul (Complex.abs_im_le_norm z)
        (by simpa using Complex.abs_im_le_norm (z + 1)) hzi.le (norm_nonneg _)
    dsimp only [term]
    rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.add_re, Complex.one_re, hypow]
    calc _ ≤ ((analyticOrderNatAt riemannZeta z : ℝ) * (y^2 / T)) / |z.im|^2 :=
           div_le_div₀ (by positivity) le_rfl (by positivity) hden
         _ = _ := by ring
  have hS : ‖∑ z ∈ Z, term z‖ ≤ (y^2 / T) * 5 := by
    calc _ ≤ ∑ z ∈ Z, ‖term z‖ := norm_sum_le _ _
         _ ≤ ∑ z ∈ Z, (y^2 / T) * ((analyticOrderNatAt riemannZeta z : ℝ) / |z.im|^2) :=
           Finset.sum_le_sum hterm
         _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hm (by positivity)
  let A : ℝ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (y - (n : ℝ)) * ArithmeticFunction.vonMangoldt n
  let B : ℝ := y^2 / 2
  let C : ℂ := ∑ z ∈ Z, term z
  change ‖(A : ℂ) - ((B : ℂ) - C)‖ ≤ _ at hE
  change ‖C‖ ≤ _ at hS
  have htriangle : |A - B| ≤ 2 * y^2 * (log T + 5) / T + 4 * y + (y^2 / T) * 5 := by
    calc |A - B| = ‖(A : ℂ) - (B : ℂ)‖ := by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
         _ = ‖((A : ℂ) - ((B : ℂ) - C)) - C‖ := by congr 1; abel
         _ ≤ _ := (norm_sub_le ..).trans (add_le_add hE hS)
  apply htriangle.trans
  rw [hlogT]
  have hyT : T ≤ y := by
    dsimp [T]
    have h1 : 1 ≤ y := by linarith
    exact (sqrt_le_iff).mpr ⟨hy.le, by nlinarith⟩
  have hyy : y ≤ y^2 / T := (le_div_iff₀ ht).2 (by nlinarith [mul_le_mul_of_nonneg_left hyT hy.le])
  calc 2 * y^2 * (log y / 2 + 5) / T + 4 * y + (y^2 / T) * 5
      ≤ 2 * y^2 * (log y / 2 + 5) / T + 4 * (y^2 / T) + (y^2 / T) * 5 := by gcongr
    _ = (y^2 / T) * (log y + 19) := by ring

private lemma taylor4_le_exp {u : ℝ} (hu : 0 ≤ u) :
    1 + u + u^2 / 2 + u^3 / 6 + u^4 / 24 ≤ exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

private lemma rh_integrated_psi_eps99 (hRH : RiemannHypothesis) {y : ℝ}
    (hy : 0 < y) (hyL : 99 ≤ log y) :
    |MertensHighPsi.integratedPsi y - y^2 / 2| ≤ (2e-19 : ℝ) * y^2 := by
  apply (rh_integrated_psi hRH hy hyL).trans
  let u := log y / 100
  have hu : 0.99 ≤ u := by dsimp [u]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hexp_u : (2.68 : ℝ) ≤ exp u := by
    have ht := taylor4_le_exp hu0
    have hpoly : (2.68 : ℝ) ≤ 1 + u + u^2 / 2 + u^3 / 6 + u^4 / 24 := by
      have h2 : (0.99 : ℝ)^2 ≤ u^2 := pow_le_pow_left₀ (by norm_num) hu 2
      have h3 : (0.99 : ℝ)^3 ≤ u^3 := pow_le_pow_left₀ (by norm_num) hu 3
      have h4 : (0.99 : ℝ)^4 ≤ u^4 := pow_le_pow_left₀ (by norm_num) hu 4
      norm_num at h2 h3 h4
      linarith
    exact hpoly.trans ht
  have hexp_u_ge : u ≤ exp u := by linarith [add_one_le_exp u]
  have hsqrt_eq : sqrt y = (exp u)^50 := by
    rw [← exp_nat_mul, show (50 : ℕ) * u = log y / 2 by dsimp [u]; ring, exp_half, exp_log hy]
  have hsqrt_ge : (2.68 : ℝ)^49 * u ≤ sqrt y := by
    rw [hsqrt_eq, pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hexp_u 49) hexp_u_ge hu0 (pow_nonneg (exp_pos u).le 49)
  have hnum : log y + 19 ≤ (2e-19 : ℝ) * sqrt y := by
    have hlin : log y + 19 ≤ 120 * u := by dsimp [u]; linarith
    have hpow : (120 : ℝ) ≤ (2e-19 : ℝ) * (2.68 : ℝ)^49 := by norm_num
    calc log y + 19 ≤ 120 * u := hlin
      _ ≤ ((2e-19 : ℝ) * (2.68 : ℝ)^49) * u := mul_le_mul_of_nonneg_right hpow hu0
      _ = (2e-19 : ℝ) * ((2.68 : ℝ)^49 * u) := by ring
      _ ≤ (2e-19 : ℝ) * sqrt y := mul_le_mul_of_nonneg_left hsqrt_ge (by norm_num)
  have hs0 : 0 < sqrt y := sqrt_pos.mpr hy
  calc (y^2 / sqrt y) * (log y + 19)
      = y^2 * ((log y + 19) / sqrt y) := by ring
    _ ≤ y^2 * (2e-19 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg y)
        exact (div_le_iff₀ hs0).mpr (by linarith)
    _ = (2e-19 : ℝ) * y^2 := by ring

private lemma rh_integrated_psi_eps149 (hRH : RiemannHypothesis) {y : ℝ}
    (hy : 0 < y) (hyL : 149 ≤ log y) :
    |MertensHighPsi.integratedPsi y - y^2 / 2| ≤ (1e-29 : ℝ) * y^2 := by
  apply (rh_integrated_psi hRH hy (by linarith)).trans
  let u := log y / 100
  have hu : 1.49 ≤ u := by dsimp [u]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hexp_u : (4.35 : ℝ) ≤ exp u := by
    have ht := taylor4_le_exp hu0
    have h2 : (1.49 : ℝ)^2 ≤ u^2 := pow_le_pow_left₀ (by norm_num) hu 2
    have h3 : (1.49 : ℝ)^3 ≤ u^3 := pow_le_pow_left₀ (by norm_num) hu 3
    have h4 : (1.49 : ℝ)^4 ≤ u^4 := pow_le_pow_left₀ (by norm_num) hu 4
    norm_num at h2 h3 h4
    linarith
  have hexp_u_ge : u ≤ exp u := by linarith [add_one_le_exp u]
  have hsqrt_eq : sqrt y = (exp u)^50 := by
    rw [← exp_nat_mul, show (50 : ℕ) * u = log y / 2 by dsimp [u]; ring, exp_half, exp_log hy]
  have hsqrt_ge : (4.35 : ℝ)^49 * u ≤ sqrt y := by
    rw [hsqrt_eq, pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hexp_u 49) hexp_u_ge hu0 (pow_nonneg (exp_pos u).le 49)
  have hnum : log y + 19 ≤ (1e-29 : ℝ) * sqrt y := by
    have hlin : log y + 19 ≤ 120 * u := by dsimp [u]; linarith
    have hpow : (120 : ℝ) ≤ (1e-29 : ℝ) * (4.35 : ℝ)^49 := by norm_num
    calc log y + 19 ≤ 120 * u := hlin
      _ ≤ ((1e-29 : ℝ) * (4.35 : ℝ)^49) * u := mul_le_mul_of_nonneg_right hpow hu0
      _ = (1e-29 : ℝ) * ((4.35 : ℝ)^49 * u) := by ring
      _ ≤ (1e-29 : ℝ) * sqrt y := mul_le_mul_of_nonneg_left hsqrt_ge (by norm_num)
  have hs0 : 0 < sqrt y := sqrt_pos.mpr hy
  calc (y^2 / sqrt y) * (log y + 19)
      = y^2 * ((log y + 19) / sqrt y) := by ring
    _ ≤ y^2 * (1e-29 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg y)
        exact (div_le_iff₀ hs0).mpr (by linarith)
    _ = (1e-29 : ℝ) * y^2 := by ring

private lemma rh_integrated_psi_div_pow5 (hRH : RiemannHypothesis) {y : ℝ}
    (hy : 0 < y) (hyL : 2999 ≤ log y) :
    |MertensHighPsi.integratedPsi y - y^2 / 2| ≤ y^2 / (log y)^5 := by
  apply (rh_integrated_psi hRH hy (by linarith)).trans
  let L := log y
  have hL : 2999 ≤ L := hyL
  have hL0 : 0 < L := by linarith
  have hs0 : 0 < sqrt y := sqrt_pos.mpr hy
  have hpow9 : (L / 2)^9 / (Nat.factorial 9 : ℝ) ≤ sqrt y := by
    rw [show sqrt y = exp (L / 2) by rw [exp_half, exp_log hy]]
    exact Real.pow_div_factorial_le_exp (L / 2) (by linarith) 9
  have hfac : (Nat.factorial 9 : ℝ) = 362880 := by norm_num
  have hL3 : (3.72e8 : ℝ) ≤ L^3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2999) hL 3
    norm_num at h
    linarith
  have hmain : (L + 19) * L^5 ≤ sqrt y := by
    have h1 : (L + 19) * L^5 ≤ 2 * L^6 := by
      have h19 : L + 19 ≤ 2 * L := by linarith
      nlinarith [mul_le_mul_of_nonneg_right h19 (pow_nonneg hL0.le 5)]
    have h2 : 2 * L^6 ≤ (L / 2)^9 / 362880 := by
      have h9 : (L / 2)^9 / 362880 = L^9 / 185794560 := by ring
      rw [h9]
      rw [le_div_iff₀ (by norm_num)]
      have hmul := mul_le_mul_of_nonneg_right hL3 (pow_nonneg hL0.le 6)
      have h9eq : L^3 * L^6 = L^9 := by ring
      nlinarith
    linarith [h1, h2, hfac ▸ hpow9]
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hs0 (pow_pos hL0 5)]
  calc y^2 * (L + 19) * L^5 = y^2 * ((L + 19) * L^5) := by ring
    _ ≤ y^2 * sqrt y := mul_le_mul_of_nonneg_left hmain (sq_nonneg y)

private theorem psi_abs_of_integrated_eps {N ε δ : ℝ}
    (_hN : 10 ≤ N) (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hA : ∀ y : ℝ, 0 < y → N - 1 ≤ log y →
      |MertensHighPsi.integratedPsi y - y^2 / 2| ≤ ε * y^2)
    {t : ℝ} (ht : 0 < t) (htL : N ≤ log t) :
    |Chebyshev.psi t - t| ≤ (δ / 2 + 4 * ε / δ) * t := by
  let h := δ * t
  have hh : 0 < h := mul_pos hδ0 ht
  have hle : h ≤ t / 2 := by dsimp [h]; nlinarith
  have hposmh : 0 < t - h := by linarith
  have hposph : 0 < t + h := by linarith
  have hl2 : log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlgm : N - 1 ≤ log (t - h) := by
    have hlog := log_le_log (by positivity : 0 < t / 2) (by linarith : t / 2 ≤ t - h)
    rw [log_div ht.ne' (by norm_num)] at hlog
    linarith only [hl2, hlog, htL]
  have hlgp : N - 1 ≤ log (t + h) := by
    have hlog := log_le_log ht (by linarith : t ≤ t + h)
    linarith only [hlog, htL]
  have et := abs_le.mp (hA t ht (by linarith))
  have em := abs_le.mp (hA (t - h) hposmh hlgm)
  have ep := abs_le.mp (hA (t + h) hposph hlgp)
  have hsq_m : (t - h)^2 ≤ t^2 := pow_le_pow_left₀ hposmh.le (by linarith) 2
  have hsq_p : (t + h)^2 ≤ 3 * t^2 := by nlinarith
  obtain ⟨_, shi_m⟩ := MertensHighPsi.secant_bounds (u := t - h) (v := t) hposmh.le (by linarith)
  obtain ⟨slo_p, _⟩ := MertensHighPsi.secant_bounds (u := t) (v := t + h) ht.le (by linarith)
  have hdiff_m : t * h - h^2 / 2 - 2 * ε * t^2 ≤ integratedPsi t - integratedPsi (t - h) := by
    have hid : integratedPsi t - integratedPsi (t - h) =
        t * h - h^2 / 2 + (integratedPsi t - t^2 / 2) -
          (integratedPsi (t - h) - (t - h)^2 / 2) := by ring
    rw [hid]
    nlinarith [et.1, em.2, mul_le_mul_of_nonneg_left hsq_m hε]
  have hdiff_p : integratedPsi (t + h) - integratedPsi t ≤ t * h + h^2 / 2 + 4 * ε * t^2 := by
    have hid : integratedPsi (t + h) - integratedPsi t =
        t * h + h^2 / 2 + (integratedPsi (t + h) - (t + h)^2 / 2) -
          (integratedPsi t - t^2 / 2) := by ring
    rw [hid]
    nlinarith [ep.2, et.1, mul_le_mul_of_nonneg_left hsq_p hε]
  have hlow : t - Chebyshev.psi t ≤ (δ / 2 + 4 * ε / δ) * t := by
    have hpsi : (t * h - h^2 / 2 - 2 * ε * t^2) / h ≤ Chebyshev.psi t := by
      rw [div_le_iff₀ hh]
      have h1 : integratedPsi t - integratedPsi (t - h) ≤ Chebyshev.psi t * h := by
        convert shi_m using 1; ring
      linarith
    have hcalc : t - (t * h - h^2 / 2 - 2 * ε * t^2) / h = (δ / 2 + 2 * ε / δ) * t := by
      dsimp [h]; field_simp [hδ0.ne', ht.ne']; ring
    have h24 : 2 * ε / δ ≤ 4 * ε / δ := div_le_div_of_nonneg_right (by linarith) hδ0.le
    nlinarith [mul_le_mul_of_nonneg_right h24 ht.le]
  have hhigh : Chebyshev.psi t - t ≤ (δ / 2 + 4 * ε / δ) * t := by
    have hpsi : Chebyshev.psi t ≤ (t * h + h^2 / 2 + 4 * ε * t^2) / h := by
      rw [le_div_iff₀ hh]
      have h1 : Chebyshev.psi t * h ≤ integratedPsi (t + h) - integratedPsi t := by
        convert slo_p using 1; ring
      linarith
    have hcalc : (t * h + h^2 / 2 + 4 * ε * t^2) / h - t = (δ / 2 + 4 * ε / δ) * t := by
      dsimp [h]; field_simp [hδ0.ne', ht.ne']; ring
    linarith
  exact abs_le.mpr ⟨by linarith, hhigh⟩

private theorem psi_deficit_far {N C : ℝ} (hN : 50000 ≤ N)
    (hcoef : 300 / N ≤ C)
    (hA : ∀ y : ℝ, 0 < y → N - 1 ≤ log y →
      |MertensHighPsi.integratedPsi y - y^2 / 2| ≤ y^2 / (log y)^5)
    {x : ℝ} (hx : 0 < x) (hNL : N ≤ log x) :
    x - Chebyshev.psi x ≤ (0.005 + C) * x / (log x)^2 := by
  let L := log x
  let h := x / (100 * L^2)
  change N ≤ L at hNL
  have hL : 50000 ≤ L := hN.trans hNL
  have hL0 : 0 < L := by linarith
  have hh : 0 < h := div_pos hx (by positivity)
  have hid : h * (100 * L^2) = x := div_mul_cancel₀ x (by positivity)
  have h2 : (2 : ℝ) ≤ 100 * L^2 := by nlinarith only [hL, sq_nonneg (L - 2)]
  have hle : h ≤ x / 2 := by nlinarith only [hid, mul_le_mul_of_nonneg_left h2 hh.le]
  have hposmh : 0 < x - h := by linarith
  have hl2 : log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlg : L - 1 ≤ log (x - h) := by
    have hlog := log_le_log (by positivity : 0 < x / 2) (by linarith : x / 2 ≤ x - h)
    rw [log_div hx.ne' (by norm_num)] at hlog
    change log x - 1 ≤ log (x - h)
    linarith only [hl2, hlog]
  have hyl : N - 1 ≤ log (x - h) := by linarith only [hNL, hlg]
  have ex := abs_le.mp (hA x hx (by linarith))
  have hden : 0 < (log (x - h))^5 := pow_pos (by linarith only [hyl, hN] : 0 < log (x - h)) 5
  have hden5 : L^5 / 2 ≤ (log (x - h))^5 := by
    have hlow : (0.99 : ℝ) * L ≤ L - 1 := by linarith only [hL]
    have hnum : (1 / 2 : ℝ) ≤ (0.99 : ℝ)^5 := by norm_num
    calc L^5 / 2 = (1 / 2 : ℝ) * L^5 := by ring
      _ ≤ (0.99 : ℝ)^5 * L^5 := mul_le_mul_of_nonneg_right hnum (pow_nonneg hL0.le 5)
      _ = ((0.99 : ℝ) * L)^5 := (mul_pow _ _ 5).symm
      _ ≤ (L - 1)^5 := pow_le_pow_left₀ (by positivity) hlow 5
      _ ≤ (log (x - h))^5 := pow_le_pow_left₀ (by linarith only [hL] : 0 ≤ L - 1) hlg 5
  have em : |integratedPsi (x - h) - (x - h)^2 / 2| ≤ 2 * x^2 / L^5 := by
    apply (hA (x - h) hposmh hyl).trans
    have hsq : (x - h)^2 ≤ x^2 := pow_le_pow_left₀ hposmh.le (by linarith) 2
    calc (x - h)^2 / (log (x - h))^5 ≤ x^2 / (log (x - h))^5 :=
          div_le_div_of_nonneg_right hsq hden.le
      _ ≤ 2 * x^2 / L^5 := by
          rw [div_le_div_iff₀ hden (pow_pos hL0 5)]
          nlinarith only [mul_le_mul_of_nonneg_left hden5 (pow_nonneg hx.le 2)]
  obtain ⟨_, shi⟩ := MertensHighPsi.secant_bounds (u := x - h) (v := x) hposmh.le (by linarith)
  have mlu := (abs_le.mp em).2
  have dl : x * h - h^2 / 2 - 3 * x^2 / L^5 ≤ integratedPsi x - integratedPsi (x - h) := by
    have hid2 : integratedPsi x - integratedPsi (x - h) =
        x * h - h^2 / 2 + (integratedPsi x - x^2 / 2) -
          (integratedPsi (x - h) - (x - h)^2 / 2) := by ring
    have h3 : 3 * x^2 / L^5 = x^2 / L^5 + 2 * x^2 / L^5 := by ring
    change -(x^2 / L^5) ≤ _ ∧ _ ≤ _ at ex
    rw [hid2]; linarith only [ex.1, mlu, h3]
  have psi_ge : (integratedPsi x - integratedPsi (x - h)) / h ≤ Chebyshev.psi x :=
    (div_le_iff₀ hh).mpr (by convert shi using 1; ring)
  have dg := div_le_div_of_nonneg_right dl hh.le
  have def_le : x - Chebyshev.psi x ≤ h / 2 + 3 * x^2 / (h * L^5) := by
    calc x - Chebyshev.psi x ≤ x - (integratedPsi x - integratedPsi (x - h)) / h :=
          sub_le_sub_left psi_ge x
      _ ≤ x - (x * h - h^2 / 2 - 3 * x^2 / L^5) / h := sub_le_sub_left dg x
      _ = h / 2 + 3 * x^2 / (h * L^5) := by field_simp [hL0.ne', hh.ne']; ring
  have hhalf : h / 2 = (0.005 : ℝ) * x / L^2 := by dsimp [h]; field_simp [hL0.ne']; ring
  have hcub3 : 3 * x^2 / (h * L^5) = (300 : ℝ) * x / L^3 := by
    dsimp [h]; field_simp [hL0.ne', hx.ne']; ring
  have h300 : (300 : ℝ) * x / L^3 ≤ C * x / L^2 := by
    have hcoef' : (300 : ℝ) / L ≤ C :=
      (div_le_div_of_nonneg_left (by norm_num) (by linarith only [hN]) hNL).trans hcoef
    calc (300 : ℝ) * x / L^3 = (300 / L) * (x / L^2) := by field_simp [hL0.ne']
      _ ≤ C * (x / L^2) := mul_le_mul_of_nonneg_right hcoef' (div_nonneg hx.le (sq_nonneg L))
      _ = C * x / L^2 := by ring
  have htot : (0.005 : ℝ) * x / L^2 + C * x / L^2 = (0.005 + C) * x / L^2 := by
    rw [← add_div]; ring
  linarith only [def_le, hhalf, hcub3, h300, htot]

private theorem primeLowerOfWeightedBound {x B : ℝ} (h : -B ≤ E₂Λ x) :
    log (log x) + ExplicitReciprocalTail.mertensConstant - B ≤
      ExplicitReciprocalTail.primeSum x := by
  have hpos (n : ℕ) : 0 ≤ M_eq_f n := by
    unfold M_eq_f
    by_cases hn : n.Prime
    · simp [hn]
    · simp only [hn, not_false_eq_true, ite_true]
      exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))
  have hcmp := M_eq_f.HasSum.summable.sum_le_tsum (Ioc 0 ⌊x⌋₊) (fun n _ => hpos n)
  rw [M_eq_f.HasSum.tsum_eq] at hcmp
  have hE : -B ≤ E₂p x := by linarith only [h, hcmp, E₂Λ_sub_E₂p_eq x]
  rw [ExplicitReciprocalTail.constant_eq]
  unfold ExplicitReciprocalTail.primeSum
  rw [GoldbachMertensSource.sum_prime_div_eq]
  linarith only [hE]

private theorem axlerLowerFromIntegrated {x C : ℝ} (hx : 0 < x)
    (hL : 3000 ≤ log x) (hC : (0.011 : ℝ) + 2 / log x^2 + 2.002 / (4 * log x) ≤ C)
    (hA : ∀ t ≥ x, |Q t| ≤ t^2 / log t ^ 5)
    (hpsi : x - Chebyshev.psi x ≤ (0.011 : ℝ) * x / log x ^ 2) :
    log (log x) + ExplicitReciprocalTail.mertensConstant - C / log x ^ 3 ≤
      ExplicitReciprocalTail.primeSum x := by
  let L := log x
  change 3000 ≤ L at hL
  change (0.011 : ℝ) + 2 / L^2 + 2.002 / (4 * L) ≤ C at hC
  have hp : 0 < L := by linarith
  have hQ (t : ℝ) (ht : x ≤ t) : |Q t| ≤ 1 * t^2 / log t ^ 4 := by
    have hlt : L ≤ log t := log_le_log hx ht
    have hlog : 1 ≤ log t := by linarith
    have h5 : log t ^ 4 ≤ log t ^ 5 := by
      rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hlog
    calc |Q t| ≤ t^2 / log t ^ 5 := hA t ht
      _ ≤ 1 * t^2 / log t ^ 4 := by
          rw [one_mul]; exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) h5
  have hab := lower_fourth hx hL (by norm_num : (0 : ℝ) ≤ 1) hQ
  have hr : -(0.011 : ℝ) / L^3 ≤ r x * GoldbachMertensSum.w x := by
    have hpsi' : -(0.011 : ℝ) * x / L^2 ≤ r x := by
      change -(0.011 : ℝ) * x / (log x)^2 ≤ Chebyshev.psi x - x
      simpa only [neg_sub, neg_div, neg_mul] using neg_le_neg hpsi
    calc _ = (-(0.011 : ℝ) * x / L^2) * GoldbachMertensSum.w x := by
           change _ = _ * (1 / (x * L)); field_simp [hx.ne', hp.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hpsi' (by change 0 ≤ 1 / (x * L); positivity)
  have hqk : -(2 : ℝ) / L^5 ≤ Q x * K x := by
    have hz : -(x^2 / L^4) ≤ Q x := by simpa only [one_mul] using (abs_le.mp (hQ x le_rfl)).1
    calc _ ≤ -(x^2 / L^4) * K x := by
           change _ ≤ -(x^2 / L^4) * ((L + 1) / (x^2 * L^2))
           have hL1 : 1 ≤ L := by linarith
           field_simp [hx.ne', hp.ne']; linarith only [hL1]
      _ ≤ _ := mul_le_mul_of_nonneg_right hz (by change 0 ≤ (L + 1) / (x^2 * L^2); positivity)
  have hbudget : (0.011 : ℝ) / L^3 + 2 / L^5 + 2.002 / (4 * L^4) ≤ C / L^3 := by
    have hs := div_le_div_of_nonneg_right hC (pow_nonneg hp.le 3)
    convert hs using 1; field_simp [hp.ne']
  apply primeLowerOfWeightedBound
  change r x * GoldbachMertensSum.w x + Q x * K x - 1 * 2.002 / (4 * L^4) ≤ E₂Λ x at hab
  simp only [one_mul, neg_div] at hab hr hqk
  linarith only [hab, hr, hqk, hbudget]

private theorem rh_lower_from_3000 (hRH : RiemannHypothesis) {x : ℝ}
    (hx : 0 < x) (hL : 3000 ≤ log x) :
    log (log x) + ExplicitReciprocalTail.mertensConstant - 0.02 / log x ^ 3 ≤
      ExplicitReciprocalTail.primeSum x := by
  have hC : (0.011 : ℝ) + 2 / log x^2 + 2.002 / (4 * log x) ≤ 0.02 := by
    have h1 : 2 / log x^2 ≤ (2 : ℝ) / 3000^2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (pow_le_pow_left₀ (by norm_num) hL 2)
    have h2 : 2.002 / (4 * log x) ≤ (2.002 : ℝ) / (4 * 3000) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  apply axlerLowerFromIntegrated hx hL hC
  · intro t ht
    exact rh_integrated_psi_div_pow5 hRH (hx.trans_le ht) (by linarith [log_le_log hx ht])
  · by_cases h50 : 50000 ≤ log x
    · have h := psi_deficit_far (N := 50000) (C := 0.006) le_rfl (by norm_num)
        (fun y hy hlog => rh_integrated_psi_div_pow5 hRH hy (by linarith)) hx h50
      norm_num at h ⊢; exact h
    · have hlt : log x ≤ 50000 := le_of_lt (lt_of_not_ge h50)
      have hpsi := psi_abs_of_integrated_eps (N := 150) (ε := 1e-29) (δ := 1e-14)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun y hy hlog => rh_integrated_psi_eps149 hRH hy (by linarith)) hx (by linarith)
      have h1 : x - Chebyshev.psi x ≤ (9e-15 : ℝ) * x := by
        have := (abs_le.mp hpsi).1; linarith
      have h2 : (9e-15 : ℝ) ≤ 0.011 / log x^2 := by
        rw [le_div_iff₀ (pow_pos (by linarith) 2)]
        have hsq : log x^2 ≤ 50000^2 := pow_le_pow_left₀ (by linarith) hlt 2
        nlinarith
      calc x - Chebyshev.psi x ≤ (9e-15 : ℝ) * x := h1
        _ ≤ (0.011 / log x^2) * x := mul_le_mul_of_nonneg_right h2 hx.le
        _ = 0.011 * x / log x^2 := by ring

private lemma axler_linearErrorIntegral {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    ∫ t in x..y, (1 : ℝ) * t * (Real.log t + 1) / (t^2 * (Real.log t)^2) =
      (Real.log (Real.log y) - 1 / Real.log y) - (Real.log (Real.log x) - 1 / Real.log x) := by
  let F : ℝ → ℝ := fun t => Real.log (Real.log t) - 1 / Real.log t
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hd : ∀ t ∈ Set.uIcc x y,
      HasDerivAt F ((1 : ℝ) * t * (Real.log t + 1) / (t^2 * (Real.log t)^2)) t := by
    intro t ht
    have hxt : x ≤ t := (Set.uIcc_of_le hxy ▸ ht).1
    have ht0 : 0 < t := by linarith
    have hlt : 0 < Real.log t := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) (by linarith))
    have h1 : HasDerivAt (fun y => Real.log (Real.log y)) (t⁻¹ / Real.log t) t :=
      (Real.hasDerivAt_log ht0.ne').log hlt.ne'
    have h2 : HasDerivAt (fun y => (Real.log y)⁻¹) (-t⁻¹ / (Real.log t)^2) t :=
      (Real.hasDerivAt_log ht0.ne').inv hlt.ne'
    have h3 : HasDerivAt F ((t⁻¹ / Real.log t) - (-t⁻¹ / (Real.log t)^2)) t := by
      simpa only [F, one_div] using h1.fun_sub h2
    refine h3.congr_deriv ?_
    field_simp [ht0.ne', hlt.ne']
    ring
  have hc : ContinuousOn (fun t : ℝ => (1 : ℝ) * t * (Real.log t + 1) / (t^2 * (Real.log t)^2))
      (Set.uIcc x y) := by
    intro t ht
    have hxt : x ≤ t := (Set.uIcc_of_le hxy ▸ ht).1
    have ht0 : 0 < t := by linarith
    have hlt : 0 < Real.log t := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) (by linarith))
    have hnum : ContinuousAt (fun u : ℝ => (1 : ℝ) * u * (Real.log u + 1)) t :=
      (continuousAt_const.mul continuousAt_id).mul
        ((Real.continuousAt_log ht0.ne').add continuousAt_const)
    have hden : ContinuousAt (fun u : ℝ => u^2 * (Real.log u)^2) t :=
      (continuousAt_id.pow 2).mul ((Real.continuousAt_log ht0.ne').pow 2)
    exact (hnum.div hden (mul_ne_zero (pow_ne_zero 2 ht0.ne') (pow_ne_zero 2 hlt.ne'))).continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable

private lemma axler_primePowerBand {t : ℝ} (ht : 0 < t) (hL : 100 ≤ log t) (hU : log t ≤ 3000) :
    Chebyshev.psi t - Chebyshev.theta t ≤ (1e-15 : ℝ) * t := by
  have ht2 : 2 ≤ t := by linarith [log_le_sub_one_of_pos ht]
  have hd := (Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound ht2).2
  have hlog4 : log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hroot : t^(1 / 3 : ℝ) ≤ sqrt t := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hsqrt : (1e20 : ℝ) ≤ sqrt t := by
    have h50 : (50 : ℝ) ≤ log t / 2 := by linarith
    have hexp : exp 50 ≤ sqrt t := by
      rw [← exp_log ht, ← exp_half]; exact exp_le_exp.mpr h50
    have h1 : (2.7 : ℝ) ≤ exp 1 := by
      have ht1 := taylor4_le_exp (by norm_num : (0 : ℝ) ≤ 1)
      norm_num at ht1; linarith
    have hpow : (2.7 : ℝ)^50 ≤ exp 50 := by
      rw [show (50 : ℝ) = (50 : ℕ) * (1 : ℝ) by norm_num, exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) h1 50
    have hnum : (1e20 : ℝ) ≤ (2.7 : ℝ)^50 := by norm_num
    linarith
  have hhi : (6002 : ℝ) ≤ 1e-15 * 1e20 := by norm_num
  have hsq : sqrt t * sqrt t = t := mul_self_sqrt ht.le
  calc Chebyshev.psi t - Chebyshev.theta t
      ≤ log 4 * sqrt t + 2 * t^(1 / 3 : ℝ) * log t := hd
    _ ≤ 2 * sqrt t + 2 * sqrt t * 3000 := by
        have := mul_le_mul_of_nonneg_right hlog4 (sqrt_nonneg t)
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hroot (by norm_num : (0 : ℝ) ≤ 2)) (by linarith : 0 ≤ log t)
        have := mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ 2 * sqrt t)
        linarith
    _ = 6002 * sqrt t := by ring
    _ ≤ (1e-15 * 1e20) * sqrt t := mul_le_mul_of_nonneg_right hhi (sqrt_nonneg t)
    _ ≤ (1e-15 * sqrt t) * sqrt t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) (sqrt_nonneg t)
    _ = 1e-15 * t := by rw [mul_assoc, hsq]

private theorem splice_abel {x y c : ℝ} (hx2 : 2 ≤ x) (hxy : x ≤ y) (_hc : 0 ≤ c)
    (hE : ∀ t ∈ Set.Icc x y, |Chebyshev.theta t - t| ≤ c * t) :
    ExplicitReciprocalTail.primeSum y - ExplicitReciprocalTail.primeSum x -
      (log (log y) - log (log x)) ≤
      c * (2 / log x + (log (log y) - log (log x))) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hxL : 0 < log x := lt_of_lt_of_le hlog2 (log_le_log (by norm_num) hx2)
  have hyL : 0 < log y := lt_of_lt_of_le hxL (log_le_log hx0 hxy)
  have hab := Conjectures.Goldbach.MertensAbelBridge x y (fun t => c * t)
    hx2 hxy (continuous_const.mul continuous_id).continuousOn hE
  let A := (Ioc 0 ⌊x⌋₊).filter Nat.Prime
  let B := (Ioc 0 ⌊y⌋₊).filter Nat.Prime
  have hs : A ⊆ B := by
    intro p hp
    have hm := mem_filter.mp hp
    exact mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hm.1).1, (mem_Ioc.mp hm.1).2.trans (Nat.floor_mono hxy)⟩, hm.2⟩
  have hd : B \ A = (Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime := by
    ext p
    simp only [A, B, mem_sdiff, mem_filter, mem_Ioc]
    by_cases h : p.Prime
    · simp only [h, and_true]; omega
    · simp [h]
  have hsum := sum_sdiff (f := fun p : ℕ => (1 : ℝ) / p) hs
  rw [hd] at hsum
  change _ + ExplicitReciprocalTail.primeSum x = ExplicitReciprocalTail.primeSum y at hsum
  have hint : ∫ t in x..y, c * t * (log t + 1) / (t^2 * (log t)^2) =
      c * ((log (log y) - 1 / log y) - (log (log x) - 1 / log x)) := by
    have hfun : (fun t : ℝ => c * t * (log t + 1) / (t^2 * (log t)^2)) =
        (fun t : ℝ => c * ((1 : ℝ) * t * (log t + 1) / (t^2 * (log t)^2))) := by
      ext t; ring
    rw [hfun, intervalIntegral.integral_const_mul, axler_linearErrorIntegral hx2 hxy]
  have hend (t : ℝ) (ht0 : 0 < t) (htL : 0 < log t) :
      c * t / (t * log t) = c / log t := by field_simp [ht0.ne', htL.ne']
  rw [hend x hx0 hxL, hend y hy0 hyL, hint] at hab
  have hdiff := (abs_le.mp hab).2
  have hrewrite :
      c / log y + c / log x +
        c * ((log (log y) - 1 / log y) - (log (log x) - 1 / log x)) =
      c * (2 / log x + (log (log y) - log (log x))) := by ring
  rw [hrewrite] at hdiff
  linarith only [hdiff, hsum]

private theorem rh_axler_primeSum (hRH : RiemannHypothesis) {x : ℝ} (hx : exp 100 < x) :
    log (log x) + ExplicitReciprocalTail.mertensConstant -
      (1 / (20 * log x ^ 3) + 3 / (16 * log x ^ 4)) ≤
      ExplicitReciprocalTail.primeSum x := by
  have hx0 : 0 < x := (exp_pos 100).trans hx
  have hL : 100 ≤ log x := by
    simpa only [log_exp] using (log_le_log (exp_pos 100) hx.le)
  have hL0 : 0 < log x := by linarith
  have hnonneg : 0 ≤ (3 : ℝ) / (16 * log x ^ 4) := by positivity
  by_cases h3000 : 3000 ≤ log x
  · have h := rh_lower_from_3000 hRH hx0 h3000
    have hcmp : (0.02 : ℝ) / log x ^ 3 ≤ 1 / (20 * log x ^ 3) := by
      rw [show (1 : ℝ) / (20 * log x ^ 3) = (0.05 : ℝ) / log x ^ 3 by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hL0.le 3)
    linarith only [h, hcmp, hnonneg]
  have hlt3000 : log x ≤ 3000 := le_of_lt (lt_of_not_ge h3000)
  have hanchor3000 : log 3000 + ExplicitReciprocalTail.mertensConstant - (8e-13 : ℝ) ≤
      ExplicitReciprocalTail.primeSum (exp 3000) := by
    have h := rh_lower_from_3000 hRH (exp_pos 3000) (by rw [log_exp])
    rw [log_exp] at h
    have hnum : (0.02 : ℝ) / 3000^3 ≤ 8e-13 := by norm_num
    linarith only [h, hnum]
  have hE150 (t : ℝ) (ht : t ∈ Set.Icc (exp 150) (exp 3000)) :
      |Chebyshev.theta t - t| ≤ (1e-14 : ℝ) * t := by
    have ht0 : 0 < t := (exp_pos 150).trans_le ht.1
    have htL : 150 ≤ log t := by simpa only [log_exp] using log_le_log (exp_pos 150) ht.1
    have htU : log t ≤ 3000 := by simpa only [log_exp] using log_le_log ht0 ht.2
    have ha := abs_le.mp (psi_abs_of_integrated_eps (N := 150) (ε := 1e-29) (δ := 1e-14)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun y hy hlog => rh_integrated_psi_eps149 hRH hy (by linarith)) ht0 htL)
    have hb := axler_primePowerBand ht0 (by linarith) htU
    have ht2 : 2 ≤ t := by linarith [log_le_sub_one_of_pos ht0]
    have hc := (Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound ht2).1
    exact abs_le.mpr ⟨by linarith only [ha.1, hb, ht0], by linarith only [ha.2, hc, ht0]⟩
  by_cases h150 : 150 ≤ log x
  · have hx2 : 2 ≤ x := by linarith [log_le_sub_one_of_pos hx0]
    have hxy : x ≤ exp 3000 :=
      (log_le_log_iff hx0 (exp_pos 3000)).mp (by rw [log_exp]; exact hlt3000)
    have hx150 : exp 150 ≤ x :=
      (log_le_log_iff (exp_pos 150) hx0).mp (by rw [log_exp]; exact h150)
    have hs := splice_abel hx2 hxy (by norm_num : (0 : ℝ) ≤ 1e-14)
      (fun t ht => hE150 t ⟨hx150.trans ht.1, ht.2⟩)
    rw [log_exp] at hs
    have hlogdiv : log 3000 - log (log x) = log (3000 / log x) :=
      (log_div (by norm_num) hL0.ne').symm
    have hlogbd : log (3000 / log x) ≤ 20 := by
      have h1 := log_le_sub_one_of_pos (show 0 < 3000 / log x by positivity)
      have h2 : 3000 / log x ≤ 20 := (div_le_iff₀ hL0).mpr (by linarith)
      linarith
    have hinv : 2 / log x ≤ 2 / 150 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h150
    have herr : (8e-13 : ℝ) + 1e-14 * (2 / log x + (log 3000 - log (log x))) ≤
        1 / (20 * log x ^ 3) := by
      rw [hlogdiv]
      have h1 : (8e-13 : ℝ) + 1e-14 * (2 / log x + log (3000 / log x)) ≤ 1.5e-12 := by
        linarith only [hinv, hlogbd]
      have h2 : (1.5e-12 : ℝ) ≤ 1 / (20 * 3000^3) := by norm_num
      have h3 : (1 : ℝ) / (20 * 3000^3) ≤ 1 / (20 * log x ^ 3) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (by nlinarith [pow_le_pow_left₀ hL0.le hlt3000 3])
      linarith
    linarith only [hs, hanchor3000, herr, hnonneg]
  · have hlt150 : log x ≤ 150 := le_of_lt (lt_of_not_ge h150)
    have hanchor150 : log 150 + ExplicitReciprocalTail.mertensConstant - (1e-10 : ℝ) ≤
        ExplicitReciprocalTail.primeSum (exp 150) := by
      have h150_2 : 2 ≤ exp 150 := by linarith [log_le_sub_one_of_pos (exp_pos 150), log_exp 150]
      have hs := splice_abel h150_2 (exp_le_exp.mpr (by norm_num : (150 : ℝ) ≤ 3000))
        (by norm_num : (0 : ℝ) ≤ 1e-14) hE150
      rw [log_exp, log_exp] at hs
      have hlogbd : log 3000 - log 150 ≤ 20 := by
        rw [← log_div (by norm_num) (by norm_num)]
        linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3000 / 150)]
      linarith only [hs, hanchor3000, hlogbd]
    have hx2 : 2 ≤ x := by linarith [log_le_sub_one_of_pos hx0]
    have hxy : x ≤ exp 150 :=
      (log_le_log_iff hx0 (exp_pos 150)).mp (by rw [log_exp]; exact hlt150)
    have hE100 (t : ℝ) (ht : t ∈ Set.Icc x (exp 150)) :
        |Chebyshev.theta t - t| ≤ (1.5e-9 : ℝ) * t := by
      have ht0 : 0 < t := hx0.trans_le ht.1
      have htL : 100 ≤ log t := hL.trans (log_le_log hx0 ht.1)
      have htU : log t ≤ 3000 := by
        have h1 : log t ≤ 150 := by simpa only [log_exp] using log_le_log ht0 ht.2
        linarith
      have ha := abs_le.mp (psi_abs_of_integrated_eps (N := 100) (ε := 2e-19) (δ := 1e-9)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun y hy hlog => rh_integrated_psi_eps99 hRH hy (by linarith)) ht0 htL)
      have hb := axler_primePowerBand ht0 htL htU
      have ht2 : 2 ≤ t := by linarith [log_le_sub_one_of_pos ht0]
      have hc := (Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound ht2).1
      exact abs_le.mpr ⟨by linarith only [ha.1, hb, ht0], by linarith only [ha.2, hc, ht0]⟩
    have hs := splice_abel hx2 hxy (by norm_num : (0 : ℝ) ≤ 1.5e-9) hE100
    rw [log_exp] at hs
    have hlogbd : log 150 - log (log x) ≤ 0.5 := by
      rw [← log_div (by norm_num) hL0.ne']
      have h1 := log_le_sub_one_of_pos (show 0 < 150 / log x by positivity)
      have h2 : 150 / log x ≤ 1.5 := (div_le_iff₀ hL0).mpr (by linarith)
      linarith
    have hinv : 2 / log x ≤ 2 / 100 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
    have herr : (1e-10 : ℝ) + 1.5e-9 * (2 / log x + (log 150 - log (log x))) ≤
        1 / (20 * log x ^ 3) := by
      have h1 : (1e-10 : ℝ) + 1.5e-9 * (2 / log x + (log 150 - log (log x))) ≤ 1e-8 := by
        linarith only [hinv, hlogbd]
      have h2 : (1e-8 : ℝ) ≤ 1 / (20 * 150^3) := by norm_num
      have h3 : (1 : ℝ) / (20 * 150^3) ≤ 1 / (20 * log x ^ 3) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (by nlinarith [pow_le_pow_left₀ hL0.le hlt150 3])
      linarith
    linarith only [hs, hanchor150, herr, hnonneg]

theorem main_of_rh (hRH : RiemannHypothesis) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → Real.log (Real.log x2) + x1 - ((1 : ℝ) / ((20 : ℝ) * Real.log x2 ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * Real.log x2 ^ (4 : ℕ))) ≤ ∑ x4 ∈ Finset.range (⌊x2⌋₊ + (1 : ℕ)) with Nat.Prime x4, (1 : ℝ) / ↑x4) := by
  intro x1 x2 hx2
  have h := rh_axler_primeSum hRH hx2
  have hsum : ExplicitReciprocalTail.primeSum x2 =
      ∑ x4 ∈ (Finset.range (⌊x2⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (x4 : ℝ) := by
    unfold ExplicitReciprocalTail.primeSum
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨by omega, hp⟩
    · rintro ⟨hlt, hp⟩; exact ⟨⟨hp.pos, by omega⟩, hp⟩
  rw [hsum] at h
  exact h

end Conjectures.Cuts.Taska7bb87b6_aux

theorem Conjectures.Cuts.Taska7bb87b6c8feccf975aa84fb : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → Real.log (Real.log x2) + x1 - ((1 : ℝ) / ((20 : ℝ) * Real.log x2 ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * Real.log x2 ^ (4 : ℕ))) ≤ ∑ x4 ∈ Finset.range (⌊x2⌋₊ + (1 : ℕ)) with Nat.Prime x4, (1 : ℝ) / ↑x4) :=
  Conjectures.Cuts.Taska7bb87b6_aux.main_of_rh riemannHypothesis
