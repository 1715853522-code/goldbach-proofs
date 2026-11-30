import Mathlib
import Main
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.ThreeQuartersExceptionalDirichletWindows

namespace GoldbachLeftWindow
open Finset Filter GoldbachDensity GoldbachDensityTransfer

namespace Sampling
open Finset MeasureTheory Set Complex
open scoped BigOperators
noncomputable section

/- The complex sampling and coefficient-duality arguments are adapted from
ntzhouhao-code's Taske4a89a41289dbbcc1836f7ca. The underlying real sampling
inequality is GoldbachMovingWindows.sample_series. -/
def poly (N : ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (N+1), a k * GoldbachMovingWindows.wave k t

theorem poly_cont (N : ℕ) (a : ℕ → ℂ) : Continuous (poly N a) := by
  unfold poly GoldbachMovingWindows.wave
  fun_prop

theorem poly_decompose (N : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    poly N a t = GoldbachMovingWindows.series N (fun k => (a k).re) t +
      Complex.I * GoldbachMovingWindows.series N (fun k => (a k).im) t := by
  unfold poly GoldbachMovingWindows.series
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  calc
    _ = ((a k).re + (a k).im * Complex.I) * GoldbachMovingWindows.wave k t := by
      rw [Complex.re_add_im]
    _ = _ := by ring

theorem poly_norm_sq_le (N : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ‖poly N a t‖ ^ 2 ≤
      2 * (‖GoldbachMovingWindows.series N (fun k => (a k).re) t‖ ^ 2 +
        ‖GoldbachMovingWindows.series N (fun k => (a k).im) t‖ ^ 2) := by
  rw [poly_decompose]
  have h := norm_add_le (GoldbachMovingWindows.series N (fun k => (a k).re) t)
    (Complex.I * GoldbachMovingWindows.series N (fun k => (a k).im) t)
  rw [norm_mul, Complex.norm_I, one_mul] at h
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖GoldbachMovingWindows.series N (fun k => (a k).re) t‖ -
    ‖GoldbachMovingWindows.series N (fun k => (a k).im) t‖)]

theorem sample_poly {N : ℕ} (hN : 0 < N) (a : ℕ → ℂ) (t : ℕ → ℝ)
    (ht : ∀ j < N, t j ∈ Icc ((j : ℝ)/N) (((j : ℝ)+1)/N)) :
    (∑ j ∈ range N, ‖poly N a (t j)‖ ^ 2) ≤
      2 * (1+4*Real.pi) * (N : ℝ) * ∑ k ∈ range (N+1), ‖a k‖ ^ 2 := by
  have hr := GoldbachMovingWindows.sample_series hN (fun k => (a k).re) t ht
  have hi := GoldbachMovingWindows.sample_series hN (fun k => (a k).im) t ht
  have hsum := Finset.sum_le_sum (s := range N) (fun j _ => poly_norm_sq_le N a (t j))
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have hnorm : (∑ k ∈ range (N+1), (a k).re ^ 2) +
      (∑ k ∈ range (N+1), (a k).im ^ 2) =
      ∑ k ∈ range (N+1), ‖a k‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simpa only [Complex.normSq_apply, pow_two] using (Complex.sq_norm (a k)).symm
  calc
    _ ≤ 2 * ((∑ j ∈ range N,
        ‖GoldbachMovingWindows.series N (fun k => (a k).re) (t j)‖ ^ 2) +
      (∑ j ∈ range N,
        ‖GoldbachMovingWindows.series N (fun k => (a k).im) (t j)‖ ^ 2)) := hsum
    _ ≤ 2 * ((1+4*Real.pi) * (N : ℝ) *
      (∑ k ∈ range (N+1), (a k).re ^ 2) +
      (1+4*Real.pi) * (N : ℝ) *
      (∑ k ∈ range (N+1), (a k).im ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add hr hi) (by norm_num)
    _ = _ := by rw [← mul_add, hnorm]; ring

/-- A nonnegative weight with mass at most E in every mesh cell acts on a
degree-N polynomial with norm at most an explicit constant times N E. -/
theorem weighted_poly_energy {N : ℕ} (hN : 0 < N) (a : ℕ → ℂ)
    (w : ℝ → ℝ) (E : ℝ) (hw : ∀ t, 0 ≤ w t) (hE : 0 ≤ E)
    (hwi : ∀ l r : ℝ, IntervalIntegrable w volume l r)
    (hloc : ∀ j < N, (∫ t in ((j : ℝ)/N)..(((j : ℝ)+1)/N), w t) ≤ E) :
    (∫ t in (0 : ℝ)..1, w t * ‖poly N a t‖ ^ 2) ≤
      E * (2 * (1+4*Real.pi) * (N : ℝ) * ∑ k ∈ range (N+1), ‖a k‖ ^ 2) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hp := (poly_cont N a).norm.pow 2
  have hmax (j : ℕ) : ∃ t ∈ Icc ((j : ℝ)/N) (((j : ℝ)+1)/N),
      ∀ u ∈ Icc ((j : ℝ)/N) (((j : ℝ)+1)/N),
        ‖poly N a u‖ ^ 2 ≤ ‖poly N a t‖ ^ 2 := by
    have hab : (j : ℝ)/N ≤ ((j : ℝ)+1)/N :=
      div_le_div_of_nonneg_right (by linarith) hNr.le
    obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr hab) hp.continuousOn
    exact ⟨t, ht, isMaxOn_iff.mp hm⟩
  choose t ht hbest using hmax
  have hi (l r : ℝ) : IntervalIntegrable (fun u => w u * ‖poly N a u‖ ^ 2)
      volume l r := (hwi l r).mul_continuousOn hp.continuousOn
  have hcell (j : ℕ) (hj : j ∈ range N) :
      (∫ u in ((j : ℝ)/N)..(((j : ℝ)+1)/N), w u * ‖poly N a u‖ ^ 2) ≤
      E * ‖poly N a (t j)‖ ^ 2 := by
    calc
      _ ≤ ∫ u in ((j : ℝ)/N)..(((j : ℝ)+1)/N), w u * ‖poly N a (t j)‖ ^ 2 := by
        apply intervalIntegral.integral_mono_on
          (div_le_div_of_nonneg_right (by linarith) hNr.le)
          (hi _ _) ((hwi _ _).mul_const _)
        intro u hu
        exact mul_le_mul_of_nonneg_left (hbest j u hu) (hw u)
      _ = (∫ u in ((j : ℝ)/N)..(((j : ℝ)+1)/N), w u) *
          ‖poly N a (t j)‖ ^ 2 := intervalIntegral.integral_mul_const _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (hloc j (mem_range.mp hj)) (sq_nonneg _)
  have hsplit : (∫ u in (0 : ℝ)..1, w u * ‖poly N a u‖ ^ 2) =
      ∑ j ∈ range N, ∫ u in ((j : ℝ)/N)..(((j : ℝ)+1)/N),
        w u * ‖poly N a u‖ ^ 2 := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j : ℕ => (j : ℝ)/N) (n := N) (fun _ _ => hi _ _)
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div,
      div_self hNr.ne'] using h.symm
  rw [hsplit]
  refine (Finset.sum_le_sum hcell).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sample_poly hN a t (fun j _ => ht j)) hE

def coeff (f : ℝ → ℂ) (k : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..1, f t * (starRingEnd ℂ) (GoldbachMovingWindows.wave k t)

theorem coefficient_duality (N : ℕ) (f : ℝ → ℂ)
    (hf : IntervalIntegrable f volume 0 1) :
    (∫ t in (0 : ℝ)..1, f t * (starRingEnd ℂ) (poly N (coeff f) t)) =
      ((∑ k ∈ range (N+1), ‖coeff f k‖ ^ 2 : ℝ) : ℂ) := by
  have hw (k : ℕ) : Continuous (GoldbachMovingWindows.wave k) := by
    unfold GoldbachMovingWindows.wave
    fun_prop
  have hint (k : ℕ) : IntervalIntegrable
      (fun t => f t * (starRingEnd ℂ) (GoldbachMovingWindows.wave k t)) volume 0 1 :=
    hf.mul_continuousOn (Complex.continuous_conj.comp (hw k)).continuousOn
  have hpoint (t : ℝ) : f t * (starRingEnd ℂ) (poly N (coeff f) t) =
      ∑ k ∈ range (N+1), (starRingEnd ℂ) (coeff f k) *
        (f t * (starRingEnd ℂ) (GoldbachMovingWindows.wave k t)) := by
    simp only [poly, map_sum, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum
    (fun k _ => (hint k).const_mul ((starRingEnd ℂ) (coeff f k))), Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [intervalIntegral.integral_const_mul]
  change (starRingEnd ℂ) (coeff f k) * coeff f k = _
  rw [mul_comm, Complex.mul_conj']
  norm_cast

theorem wave_norm (n : ℕ) (t : ℝ) : ‖GoldbachMovingWindows.wave n t‖ = 1 := by
  rw [GoldbachMovingWindows.wave_eq, Complex.norm_exp]
  simp

theorem wave_add (m n : ℕ) (t : ℝ) : GoldbachMovingWindows.wave (m+n) t =
    GoldbachMovingWindows.wave m t * GoldbachMovingWindows.wave n t := by
  unfold GoldbachMovingWindows.wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end
end Sampling

/-- The proposition in the lease receipt. -/
def FrozenTarget : Prop := (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) < (↑x7 : ℝ) → (↑{x11 ∈ Finset.Icc (x6 - x7) (x6 - x7 / (2 : ℕ)) | (4 : ℕ) ≤ x11 ∧ Even x11 ∧ ∀ x12 ∈ Finset.range (x11 + (1 : ℕ)), ¬(Nat.Prime x12 ∧ Nat.Prime (x11 - x12))}.card : ℝ) ≤ x4 * (↑x7 : ℝ) ^ ((1 : ℝ) - x3))

/-- Denominator cutoff for the damped major arcs. -/
noncomputable def cutoff (H : ℕ) : ℕ := ⌈(H : ℝ) ^ (1/4 : ℝ)⌉₊

noncomputable def damped (X n : ℕ) : ℂ :=
  ((Real.exp (-(n : ℝ) / X) * mangoldtConvolution n : ℝ) : ℂ)

noncomputable def model (X H n : ℕ) : ℂ := majorArcCoefficient X (cutoff H) n

def bad (I : Finset ℕ) : Finset ℕ := I.filter exceptional

theorem exceptional_iff (n : ℕ) :
    exceptional n ↔ 4 ≤ n ∧ Even n ∧
      ∀ p ∈ range (n+1), ¬ (p.Prime ∧ (n-p).Prime) := by
  simp only [exceptional, Nat.even_iff, card_eq_zero, filter_eq_empty_iff]

theorem bad_eq (I : Finset ℕ) :
    bad I = I.filter (fun n => 4 ≤ n ∧ Even n ∧
      ∀ p ∈ range (n+1), ¬ (p.Prime ∧ (n-p).Prime)) := by
  ext n
  simp only [bad, mem_filter, exceptional_iff]

private theorem sqrt_cutoff_ge {X H : ℕ} (h : (X : ℝ)^(7/120 : ℝ) ≤ (H : ℝ)) :
    (X : ℝ)^(7/960 : ℝ) ≤ Real.sqrt (cutoff H) := by
  rw [Real.sqrt_eq_rpow]
  have a := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg X) (7/120 : ℝ))
    h (by norm_num : (0 : ℝ) ≤ 1/4)
  have b := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ ((X : ℝ)^(7/120 : ℝ))^(1/4 : ℝ))
    (a.trans (Nat.le_ceil _)) (by norm_num : (0 : ℝ) ≤ 1/2)
  rwa [← Real.rpow_mul (Nat.cast_nonneg X), ← Real.rpow_mul (Nat.cast_nonneg X),
    show (7/120 : ℝ) * (1/4) * (1/2) = 7/960 by norm_num] at b

/-- The square root of the cutoff absorbs the Rankin loss in both truncation estimates. -/
private theorem small_tail (A a : ℝ) (ha : 0 < a) :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, (X : ℝ)^(7/120 : ℝ) ≤ (H : ℝ) →
      A * (X : ℝ)^(1/400 : ℝ) / Real.sqrt (cutoff H) ≤ a := by
  have ht := (tendsto_rpow_atTop (by norm_num : 0 < (7/960 : ℝ) - 1/400)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop (A/a), eventually_ge_atTop (1 : ℕ)] with X hB hX
  intro H hH
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hs := sqrt_cutoff_ge hH
  have hpos := (Real.rpow_pos_of_pos hx (7/960 : ℝ)).trans_le hs
  change A / a ≤ (X : ℝ) ^ ((7/960 : ℝ) - 1/400) at hB
  apply (div_le_iff₀ hpos).2
  calc
    _ ≤ ((X : ℝ)^((7/960 : ℝ) - 1/400) * a) * (X : ℝ)^(1/400 : ℝ) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp hB) (by positivity)
    _ = a * (X : ℝ)^(7/960 : ℝ) := by
      rw [mul_comm _ a, mul_assoc, ← Real.rpow_add hx]
      norm_num
    _ ≤ a * Real.sqrt (cutoff H) := mul_le_mul_of_nonneg_left hs ha.le

/-- Uniform even-index major-arc floor with the cutoff determined by the short window. -/
theorem model_floor :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, (X : ℝ)^(7/120 : ℝ) ≤ (H : ℝ) →
      ∀ n : ℕ, (X : ℝ)/2 ≤ n → n ≤ X → Even n →
        (Real.exp (-1) / 8) * X ≤ ‖model X H n‖ := by
  obtain ⟨A,hA,hEuler⟩ := truncated_singular_error (by norm_num : (0:ℝ) < 1/400)
  obtain ⟨B,hB,hArc⟩ := majorArcCoefficient_error (by norm_num : (0:ℝ) < 1/400)
  have hg := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 7/960)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [small_tail A (1/2) (by norm_num),
    small_tail B (Real.exp (-1)/16) (by positivity), hg.eventually_ge_atTop 2,
    eventually_ge_atTop (1 : ℕ)] with X hA' hB' hlarge hX
  intro H hH n hhalf hn heven
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hn0 : 0 < n := by exact_mod_cast (half_pos hx).trans_le hhalf
  have hnx : (n : ℝ) ≤ X := by exact_mod_cast hn
  have hs : (2 : ℝ) ≤ Real.sqrt (cutoff H) := hlarge.trans (sqrt_cutoff_ge hH)
  have hP : 2 ≤ cutoff H := by
    have hh := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (cutoff H))
    exact_mod_cast (show (2 : ℝ) ≤ cutoff H by nlinarith)
  have hp : 0 < cutoff H := by omega
  have hpR : (0 : ℝ) < cutoff H := by exact_mod_cast hp
  have mono := Real.rpow_le_rpow (Nat.cast_nonneg n) hnx (by norm_num : (0 : ℝ) ≤ 1/400)
  have ht (D : ℝ) (hD : 0 ≤ D) :
      D * (n : ℝ)^(1/400 : ℝ) / Real.sqrt (cutoff H) ≤
        D * (X : ℝ)^(1/400 : ℝ) / Real.sqrt (cutoff H) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left mono hD) (Real.sqrt_nonneg _)
  have hprod := singular_product_lower heven (cutoff H) hP
  have hOne : (1 : ℝ) ≤ (cutoff H : ℝ) / ((cutoff H : ℝ)-1) := by
    have h2 : (2 : ℝ) ≤ cutoff H := by exact_mod_cast hP
    apply (le_div_iff₀ (by linarith)).2
    linarith
  have hsing : 1/2 ≤ truncatedSingular n (cutoff H) := by
    have he := (abs_le.mp ((hEuler n (cutoff H) hn0 hp).trans
      ((ht A hA.le).trans (hA' H hH)))).2
    linarith [hOne.trans hprod]
  have hexp : Real.exp (-1) ≤ Real.exp (-(n : ℝ)/X) := by
    apply Real.exp_le_exp.mpr
    apply (le_div_iff₀ hx).2
    linarith
  have hmain : (Real.exp (-1)/4) * X ≤
      truncatedSingular n (cutoff H) * ((n : ℝ) * Real.exp (-(n : ℝ)/X)) := calc
    _ = (1/2 : ℝ) * (((X : ℝ)/2) * Real.exp (-1)) := by ring
    _ ≤ _ := mul_le_mul hsing (mul_le_mul hhalf hexp (Real.exp_pos _).le (by positivity))
      (by positivity) (by linarith)
  have hdiff := hArc (P := cutoff H) (n := n) hx hp hn0
  have hbound : ‖model X H n -
      ((truncatedSingular n (cutoff H) * ((n : ℝ)*Real.exp (-(n : ℝ)/X)) : ℝ) : ℂ)‖
      ≤ (Real.exp (-1)/8) * X := by
    apply hdiff.trans
    calc
      _ = (2*(X : ℝ)) * (B * (n : ℝ)^(1/400 : ℝ) / Real.sqrt (cutoff H)) := by ring
      _ ≤ (2*(X : ℝ)) * (Real.exp (-1)/16) :=
        mul_le_mul_of_nonneg_left ((ht B hB.le).trans (hB' H hH)) (by positivity)
      _ = _ := by ring
  have hnorm := norm_sub_norm_le
    (((truncatedSingular n (cutoff H) * ((n : ℝ)*Real.exp (-(n : ℝ)/X))) : ℝ) : ℂ)
    (model X H n)
  rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ((by positivity : 0 ≤ (Real.exp (-1)/4) * (X:ℝ)).trans hmain)] at hnorm
  linarith

/-- Proper prime powers contribute sublinearly at a genuine Goldbach exception. -/
theorem exceptional_gap :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, (X : ℝ)^(7/120 : ℝ) ≤ (H : ℝ) →
      ∀ n ∈ bad (Icc (X-H) X), 2*H ≤ X →
        (Real.exp (-1)/16) * X ≤ ‖damped X n - model X H n‖ := by
  obtain ⟨N,hN⟩ := exceptional_mangoldt_eventually (Real.exp (-1)/16) (by positivity)
  filter_upwards [model_floor, eventually_ge_atTop (2*N+2)] with X hfloor hX
  intro H hH n hn hshort
  obtain ⟨hi,hbad⟩ := mem_filter.mp hn
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  have hh : X ≤ 2*n := by omega
  have hr : (X : ℝ) ≤ 2*(n : ℝ) := by exact_mod_cast hh
  have hnorm := hfloor H hH n (by linarith) hu ((exceptional_iff n).mp hbad).2.1
  have hm := hN n (by omega) hbad
  have hnn : 0 ≤ mangoldtConvolution n :=
    sum_nonneg fun _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      ArithmeticFunction.vonMangoldt_nonneg
  have he := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr n.cast_nonneg) X.cast_nonneg)
  have hd : ‖damped X n‖ ≤ (Real.exp (-1)/16)*X := by
    rw [damped, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left hnn he).trans (hm.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) (by positivity)))
  have hdiff := norm_sub_norm_le (model X H n) (damped X n)
  rw [norm_sub_rev] at hdiff
  linarith

/-- Only the even Fourier modes in the specified moving interval enter the moment. -/
noncomputable def windowError (X H : ℕ) : ℝ :=
  ∑ n ∈ (Icc (X-H) X).filter Even, ‖damped X n - model X H n‖ ^ 2

theorem count_from_moment :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, (X : ℝ)^(7/120 : ℝ) ≤ (H : ℝ) → 2*H ≤ X →
      ((bad (Icc (X-H) X)).card : ℝ) * ((Real.exp (-1)/16) * X)^2 ≤ windowError X H := by
  filter_upwards [exceptional_gap] with X hx
  intro H hH hhalf
  have hsub : bad (Icc (X-H) X) ⊆ (Icc (X-H) X).filter Even := by
    intro n hn
    obtain ⟨hi,he⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hi, ((exceptional_iff n).mp he).2.1⟩
  calc
    _ = ∑ _n ∈ bad (Icc (X-H) X), ((Real.exp (-1)/16) * (X:ℝ))^2 := by simp
    _ ≤ ∑ n ∈ bad (Icc (X-H) X), ‖damped X n - model X H n‖ ^ 2 :=
      sum_le_sum fun n hn => pow_le_pow_left₀ (by positivity) (hx H hH n hn hhalf) 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _

/-- The boundary below which a localized circle-method moment is still needed. -/
noncomputable def boundary : ℝ := 3/5

/-- A sufficient localized second-moment estimate on the remaining polynomial windows. -/
def ShortMoment : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, ∀ H : ℕ,
    (X:ℝ)^(7/120 : ℝ) ≤ H → (H:ℝ) < (X:ℝ)^boundary →
    windowError X H ≤ A * (X:ℝ)^2 * (H:ℝ)^(7/8 : ℝ)

private theorem twice_le_of_short {X H : ℕ} (hX : 16 ≤ X)
    (hH : (H:ℝ) < (X:ℝ)^boundary) : 2*H ≤ X := by
  have hx : (16:ℝ) ≤ X := by exact_mod_cast hX
  have hpos : (0:ℝ) < X := by linarith
  have htwo : (2:ℝ) ≤ (X:ℝ)^(1/4:ℝ) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by norm_num) hpos.le (by norm_num)]
    norm_num
    exact hX
  have hs := hH.le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ X)
    (by norm_num [boundary] : boundary ≤ 3/4))
  have hfull := mul_le_mul htwo hs (Nat.cast_nonneg H) (by positivity)
  rw [← Real.rpow_add hpos, show (1/4+3/4:ℝ) = 1 by norm_num, Real.rpow_one] at hfull
  exact_mod_cast hfull

def ShortCount : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ H : ℕ,
    (X:ℝ)^(7/120 : ℝ) ≤ H → (H:ℝ) < (X:ℝ)^boundary →
    ((bad (Icc (X-H) X)).card : ℝ) ≤ K*(H:ℝ)^(7/8 : ℝ)

theorem short_count (h : ShortMoment) : ShortCount := by
  obtain ⟨A,hA,hm⟩ := h
  let g : ℝ := Real.exp (-1)/16
  have hg : 0 < g := by dsimp [g]; positivity
  refine ⟨A/g^2, div_pos hA (sq_pos_of_pos hg), ?_⟩
  filter_upwards [hm,count_from_moment,eventually_ge_atTop (16:ℕ)] with X hM hc hX
  intro H hscale hshort
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hcard := (hc H hscale (twice_le_of_short hX hshort)).trans (hM H hscale hshort)
  apply le_of_mul_le_mul_right (a := (g*(X:ℝ))^2) _ (sq_pos_of_pos (mul_pos hg hx))
  calc
    _ ≤ A * (X:ℝ)^2 * (H:ℝ)^(7/8 : ℝ) := hcard
    _ = (A/g^2 * (H:ℝ)^(7/8 : ℝ)) * (g*(X:ℝ))^2 := by field_simp [hg.ne']

theorem left_le_full (X H : ℕ) :
    (bad (Icc (X-H) (X-H/2))).card ≤ (bad (Icc (X-H) X)).card := by
  exact card_le_card (filter_subset_filter _ (Icc_subset_Icc_right (Nat.sub_le ..)))

open MeasureTheory AddCircle GoldbachDensityCircle

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

noncomputable def primeSeries (X : ℕ) : AddCircle (1:ℝ) → ℂ :=
  positiveFrequencySeries (mangoldtWeight X)

noncomputable def arcSeries (X H : ℕ) : AddCircle (1:ℝ) → ℂ :=
  arcModel X (cutoff H) (cutoff H) (majorProfile X)

private theorem primeSeries_memLp {X : ℕ} (hx : (1:ℝ) ≤ X) :
    MemLp (primeSeries X) 2 haarAddCircle :=
  (series_continuous (mangoldtWeight_summable hx)).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem arcSeries_memLp {X : ℕ} (hx : (0:ℝ) < X) (H : ℕ) :
    MemLp (arcSeries X H) 2 haarAddCircle :=
  arcModel_memLp _ _ _ _ (majorProfile_continuous hx) _

/-- The two coefficients in the counting inequality come from the same Fourier convention. -/
theorem residual_coefficient {X H : ℕ} (hx : (1:ℝ) ≤ X)
    (hsep : 2*(cutoff H:ℝ)*(cutoff H:ℝ) < X) (n : ℕ) :
    fourierCoeff (fun t => (primeSeries X t - arcSeries X H t) *
      (primeSeries X t + arcSeries X H t)) (n:ℤ) = damped X n - model X H n := by
  have hpos := zero_lt_one.trans_le hx
  have hi (W : AddCircle (1:ℝ) → ℂ) (hW : MemLp W 2 haarAddCircle) :
      Integrable (fun t => W t ^ 2) haarAddCircle := by
    simpa only [pow_two] using (memLp_one_iff_integrable.mp
      (hW.fun_mul hW : MemLp (fun t => W t * W t) 1 haarAddCircle))
  have hp : fourierCoeff (fun t => (primeSeries X t)^2) (n:ℤ) = damped X n :=
    mangoldt_series_coefficient hx n
  have hv : fourierCoeff (fun t => (arcSeries X H t)^2) (n:ℤ) = model X H n :=
    arcModel_coeff_eq_majorArcCoefficient _ _ hpos hsep (majorProfile_continuous hpos)
  rw [← hp, ← hv, show (fun t => (primeSeries X t - arcSeries X H t) *
    (primeSeries X t + arcSeries X H t)) = (fun t => (primeSeries X t)^2 -
      (arcSeries X H t)^2) by funext t; ring]
  simp only [fourierCoeff, smul_sub]
  exact integral_sub ((hi _ (primeSeries_memLp hx)).fourier_smul _)
    ((hi _ (arcSeries_memLp hpos H)).fourier_smul _)

private theorem cutoff_geometry :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, 1 ≤ H → H ≤ X →
      0 < cutoff H ∧ (cutoff H:ℝ) ≤ X ∧ 2*(cutoff H:ℝ)*(cutoff H:ℝ) < X := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop 4] with X hX
  intro H hH hle
  let u := (X:ℝ) ^ (1/4:ℝ)
  have hu : 4 ≤ u := hX
  have hu4 : u^4 = (X:ℝ) := by
    dsimp [u]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X)]
    norm_num
  have hpos : 0 < cutoff H := Nat.ceil_pos.mpr
    (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < H by omega)) _)
  have hp : (cutoff H:ℝ) ≤ 2*u := by
    have hle' := Real.rpow_le_rpow (Nat.cast_nonneg H) (Nat.cast_le.mpr hle)
      (by norm_num : (0:ℝ) ≤ 1/4)
    have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg H) (1/4:ℝ))
    change (cutoff H:ℝ) < (H:ℝ)^(1/4:ℝ)+1 at hceil
    change (H:ℝ)^(1/4:ℝ) ≤ u at hle'
    linarith
  have h2 : 8 < u^2 := by nlinarith [sq_nonneg (u-4)]
  have h4 := mul_lt_mul_of_pos_right h2 (show 0 < u^2 by positivity)
  have hp2 := pow_le_pow_left₀ (Nat.cast_nonneg (cutoff H)) hp 2
  have hsep : 2*(cutoff H:ℝ)*(cutoff H:ℝ) < X := by nlinarith only [h4,hp2,hu4]
  have hp1 : (1:ℝ) ≤ cutoff H := by exact_mod_cast hpos
  exact ⟨hpos, by nlinarith [sq_nonneg ((cutoff H:ℝ)-1)], hsep⟩

/-- A quantitative local analytic input on each frequency cell of length one over H. -/
def CellEstimate : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℕ in atTop, ∀ H : ℕ,
    (X:ℝ)^(7/120 : ℝ) ≤ H → (H:ℝ) < (X:ℝ)^boundary →
    ∀ j < H, (∫ t in ((j:ℝ)/H)..(((j:ℝ)+1)/H),
      ‖primeSeries X (t:AddCircle (1:ℝ)) - arcSeries X H (t:AddCircle (1:ℝ))‖^2)
      ≤ B * (X:ℝ) / (H:ℝ)^(3/16 : ℝ)

private theorem lift_integrable {E : Type*} [NormedAddCommGroup E]
    {f : AddCircle (1:ℝ) → E} (hf : Integrable f haarAddCircle) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => f (t : AddCircle (1:ℝ))) volume a b := by
  have hv : Integrable f volume := by
    simpa only [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] using hf
  have hunit : IntervalIntegrable (fun t : ℝ => f (t : AddCircle (1:ℝ))) volume 0 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
    simpa [Function.comp_def, IntegrableOn] using memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr hv).comp_measurePreserving (AddCircle.measurePreserving_mk (1:ℝ) 0))
  have hper : Function.Periodic (fun t : ℝ => f (t : AddCircle (1:ℝ))) 1 :=
    fun t => congrArg f (AddCircle.coe_add_period 1 t)
  exact hper.intervalIntegrable₀ one_ne_zero hunit a b

private theorem unit_integral (f : AddCircle (1:ℝ) → ℝ) :
    (∫ t in (0:ℝ)..1, f (t:AddCircle (1:ℝ))) = ∫ t, f t ∂haarAddCircle := by
  rw [AddCircle.integral_haarAddCircle]
  simpa using AddCircle.intervalIntegral_preimage (1:ℝ) 0 f

open Sampling in
private theorem real_coeff_eq (f : AddCircle (1:ℝ) → ℂ) (k : ℕ) :
    coeff (fun t : ℝ => f (t:AddCircle (1:ℝ))) k = fourierCoeff f (k:ℤ) := by
  rw [coeff, fourierCoeff_eq_intervalIntegral f (k:ℤ) 0]
  simp only [one_div_one, one_smul, zero_add]
  apply intervalIntegral.integral_congr
  intro t _
  have hw : @fourier (1:ℝ) (k:ℤ) (t:AddCircle (1:ℝ)) = GoldbachMovingWindows.wave k t := by
    rw [fourier_coe_apply, GoldbachMovingWindows.wave_eq]
    push_cast
    congr 1
    ring
  change f (t:AddCircle (1:ℝ)) * _ =
    (@fourier (1:ℝ) (-(k:ℤ)) (t:AddCircle (1:ℝ))) * f (t:AddCircle (1:ℝ))
  rw [fourier_neg, hw, mul_comm]

open Sampling in
/-- Local energy for the first factor and total energy for the second factor
control a block of Fourier coefficients of their product. -/
theorem product_window {H : ℕ} (hH : 0 < H) (y : ℕ) (r s : AddCircle (1:ℝ) → ℂ)
    (hr : MemLp r 2 haarAddCircle) (hs : MemLp s 2 haarAddCircle)
    (E : ℝ) (hE : 0 < E)
    (hloc : ∀ j < H, (∫ t in ((j:ℝ)/H)..(((j:ℝ)+1)/H),
      ‖r (t:AddCircle (1:ℝ))‖^2) ≤ E) :
    (∑ n ∈ Icc y (y+H), ‖fourierCoeff (fun t => r t*s t) (n:ℤ)‖^2) ≤
      (2*(1+4*Real.pi)*(H:ℝ)*E) * ∫ t, ‖s t‖^2 ∂haarAddCircle := by
  let F := fun t : AddCircle (1:ℝ) => r t * s t
  let f := fun t : ℝ => F (t:AddCircle (1:ℝ)) * (starRingEnd ℂ) (GoldbachMovingWindows.wave y t)
  let T := poly H (coeff f)
  let A := ∑ k ∈ range (H+1), ‖coeff f k‖^2
  let D := 2*(1+4*Real.pi)*(H:ℝ)*E
  have hD : 0 < D := by dsimp [D]; positivity
  have hA : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have hFi : Integrable F haarAddCircle :=
    memLp_one_iff_integrable.mp (hr.fun_mul hs : MemLp F 1 haarAddCircle)
  have hf : IntervalIntegrable f volume 0 1 := by
    have hw : Continuous (fun t : ℝ => (starRingEnd ℂ) (GoldbachMovingWindows.wave y t)) := by
      unfold GoldbachMovingWindows.wave
      fun_prop
    exact (lift_integrable hFi 0 1).mul_continuousOn hw.continuousOn
  have hfn (t : ℝ) : ‖f t‖ = ‖r (t:AddCircle (1:ℝ))‖*‖s (t:AddCircle (1:ℝ))‖ := by
    simp only [f, F, norm_mul, Complex.norm_conj, wave_norm, mul_one]
  have hT : Continuous T := poly_cont ..
  have hft := hf.norm.mul_continuousOn hT.norm.continuousOn
  have hrs := lift_integrable hr.norm.integrable_sq
  have hss := lift_integrable hs.norm.integrable_sq 0 1
  have hrt := (hrs 0 1).mul_continuousOn (hT.norm.pow 2).continuousOn
  have hfirst : A ≤ ∫ t in (0:ℝ)..1, ‖f t‖*‖T t‖ := by
    have hd := coefficient_duality H f hf
    calc
      _ = ‖((A:ℝ):ℂ)‖ := by simp [abs_of_nonneg hA]
      _ = ‖∫ t in (0:ℝ)..1, f t * (starRingEnd ℂ) (T t)‖ := by rw [hd]
      _ ≤ _ := by simpa only [norm_mul, Complex.norm_conj] using
          (intervalIntegral.norm_integral_le_integral_norm (μ := volume)
            (f := fun t => f t*(starRingEnd ℂ) (T t)) (by norm_num : (0:ℝ) ≤ 1))
  have hweighted : (∫ t in (0:ℝ)..1, ‖r (t:AddCircle (1:ℝ))‖^2 * ‖T t‖^2) ≤ D*A := by
    apply (weighted_poly_energy hH (coeff f) (fun t : ℝ => ‖r (t:AddCircle (1:ℝ))‖^2) E
      (fun _ => sq_nonneg _) hE.le hrs hloc).trans_eq
    dsimp [A,D]
    ring
  have hy := intervalIntegral.integral_mono (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
    (hft.const_mul (2*D)) ((hss.const_mul (D^2)).add hrt)
    (fun t => show 2*D*(‖f t‖*‖T t‖) ≤ D^2*‖s (t:AddCircle (1:ℝ))‖^2 +
      ‖r (t:AddCircle (1:ℝ))‖^2*‖T t‖^2 by
        rw [hfn]
        nlinarith only [sq_nonneg (D*‖s (t:AddCircle (1:ℝ))‖ -
          ‖r (t:AddCircle (1:ℝ))‖*‖T t‖)])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hss.const_mul (D^2)) hrt,
    intervalIntegral.integral_const_mul] at hy
  simp only [Pi.pow_apply] at hy
  have hfinal : A ≤ D * ∫ t in (0:ℝ)..1, ‖s (t:AddCircle (1:ℝ))‖^2 := by
    apply le_of_mul_le_mul_left (a := D) _ hD
    nlinarith only [mul_le_mul_of_nonneg_left hfirst (show 0 ≤ 2*D by positivity), hy, hweighted]
  have hcoef (k : ℕ) : coeff f k = fourierCoeff F ((y+k:ℕ):ℤ) := by
    rw [← real_coeff_eq]
    unfold coeff
    apply intervalIntegral.integral_congr
    intro t _
    simp only [f, wave_add, map_mul, mul_assoc]
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show y+H+1-y = H+1 by omega]
  change (∑ k ∈ range (H+1), ‖fourierCoeff F ((y+k:ℕ):ℤ)‖^2) ≤ _
  simp_rw [← hcoef]
  rw [← unit_integral (fun t => ‖s t‖^2)]
  exact hfinal

private theorem loss_absorbed {X H : ℕ} (hx : (1:ℝ) ≤ X)
    (h : (X:ℝ)^(7/120 : ℝ) ≤ H) : (X:ℝ)^(1/400 : ℝ) ≤ (H:ℝ)^(1/16 : ℝ) := by
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg X) (7/120 : ℝ))
    h (by norm_num : (0:ℝ) ≤ 1/16)
  rw [← Real.rpow_mul (Nat.cast_nonneg X)] at hpow
  exact (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)).trans hpow

theorem short_moment_of_cells (input : CellEstimate) : ShortMoment := by
  obtain ⟨B,hB,hcells⟩ := input
  obtain ⟨D,hD,hglobal⟩ := combined_arc_energy (by norm_num : (0:ℝ) < 1/400)
  let K := 2*(1+4*Real.pi)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K*B*D, by positivity, ?_⟩
  filter_upwards [hcells,cutoff_geometry,eventually_ge_atTop (16:ℕ)] with X hc hg hX
  intro H hscale hshort
  have hx : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hxp : (0:ℝ) < X := zero_lt_one.trans_le hx
  have hH1 := (Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 7/120)).trans hscale
  have hH : 0 < H := by exact_mod_cast (zero_lt_one.trans_le hH1)
  have hh : (0:ℝ) < H := by exact_mod_cast hH
  have hlen : H ≤ X := by have := twice_le_of_short hX hshort; omega
  obtain ⟨hP,hPX,hsep⟩ := hg H hH hlen
  have hF := primeSeries_memLp hx
  have hV := arcSeries_memLp hxp H
  have hbil := product_window hH (X-H) (fun t => primeSeries X t - arcSeries X H t)
    (fun t => primeSeries X t + arcSeries X H t) (hF.sub hV) (hF.add hV)
    (B*(X:ℝ)/(H:ℝ)^(3/16 : ℝ)) (by positivity) (hc H hscale hshort)
  rw [Nat.sub_add_cancel hlen] at hbil
  simp_rw [residual_coefficient hx hsep] at hbil
  have hmass := hglobal X (cutoff H) hx hP hPX hsep
  have hpow : (H:ℝ)/(H:ℝ)^(3/16 : ℝ) * (H:ℝ)^(1/16 : ℝ) = (H:ℝ)^(7/8 : ℝ) := by
    calc
      _ = (H:ℝ)^(1:ℝ) * (H:ℝ)^(-(3/16):ℝ) * (H:ℝ)^(1/16 : ℝ) := by
        rw [Real.rpow_one, Real.rpow_neg hh.le, div_eq_mul_inv]
      _ = _ := by rw [← Real.rpow_add hh, ← Real.rpow_add hh]; norm_num
  calc
    _ ≤ ∑ n ∈ Icc (X-H) X, ‖damped X n - model X H n‖^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := hbil
    _ ≤ (K*H*(B*X/(H:ℝ)^(3/16 : ℝ))) * (D*(X:ℝ)^(1+1/400 : ℝ)) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = (K*B*D*(X:ℝ)^2*((H:ℝ)/(H:ℝ)^(3/16 : ℝ))) * (X:ℝ)^(1/400 : ℝ) := by
      rw [Real.rpow_add hxp, Real.rpow_one]
      ring
    _ ≤ (K*B*D*(X:ℝ)^2*((H:ℝ)/(H:ℝ)^(3/16 : ℝ))) * (H:ℝ)^(1/16 : ℝ) :=
      mul_le_mul_of_nonneg_left (loss_absorbed hx hscale) (by positivity)
    _ = _ := by rw [mul_assoc _ ((H:ℝ)/(H:ℝ)^(3/16 : ℝ)), hpow]

private theorem log_power_cap (m : ℕ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ X : ℕ in atTop, (Real.log (X:ℝ))^m ≤ (X:ℝ)^s := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_rpow_atTop (m:ℝ) hs).bound zero_lt_one)
  filter_upwards [h] with X hx
  change ‖Real.log (X:ℝ)^(m:ℝ)‖ ≤ 1*‖(X:ℝ)^s‖ at hx
  simpa only [one_mul, Real.rpow_natCast, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg X) m),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) s)] using hx

noncomputable def laplaceParam (X t : ℝ) : ℂ :=
  ((X⁻¹ : ℝ) : ℂ) - 2*(Real.pi : ℂ)*(t : ℂ)*Complex.I

noncomputable def characterError {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (X t : ℝ) : ℂ :=
  smoothedTwist χ (laplaceParam X t) - (if χ = 1 then (laplaceParam X t)⁻¹ else 0)

private theorem laplace_re (X t : ℝ) : (laplaceParam X t).re = X⁻¹ := by
  simp [laplaceParam,Complex.mul_re,Complex.mul_im]

private theorem characterError_continuous {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X : ℝ} (hX : 1 ≤ X) : Continuous (characterError χ X) := by
  have hsum : Continuous (fun t : ℝ => ∑' n : ℕ, χ (n:ZMod q)*arcDampedWeight (laplaceParam X t) n) := by
    apply continuous_tsum (u := fun n => ‖mangoldtWeight X n‖) _ (mangoldtWeight_summable hX)
    · intro n t
      rw [norm_mul, show ‖arcDampedWeight (laplaceParam X t) n‖ = _ from norm_arcDampedWeight X t n]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
    · intro n
      dsimp [arcDampedWeight,laplaceParam]
      fun_prop
  have htw : Continuous (fun t => smoothedTwist χ (laplaceParam X t)) := by
    simpa only [smoothedTwist,arcDampedWeight,mul_assoc] using hsum
  apply htw.sub
  by_cases hc : χ = 1
  · simp only [hc, ite_true]
    have hp : Continuous (laplaceParam X) := by unfold laplaceParam; fun_prop
    apply Continuous.inv₀ hp
    intro t hz
    have hre := laplace_re X t
    rw [hz, Complex.zero_re] at hre
    exact (inv_pos.mpr (zero_lt_one.trans_le hX)).ne hre
  · simp [hc,continuous_const]

/-- The separated rational arcs supporting the model. -/
def rationalArcs (X H : ℕ) : Set (AddCircle (1:ℝ)) :=
  ⋃ i ∈ majorArcIndices (cutoff H),
    {t | |arcCoordinate i t| ≤ arcWidth X (cutoff H) i.1}

private theorem measurable_rationalArcs (X H : ℕ) : MeasurableSet (rationalArcs X H) :=
  MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    measurableSet_le (measurable_arcCoordinate i).abs measurable_const

noncomputable def majorPower (X H : ℕ) : AddCircle (1:ℝ) → ℝ :=
  (rationalArcs X H).indicator (fun t => ‖primeSeries X t - arcSeries X H t‖^2)

noncomputable def minorPower (X H : ℕ) : AddCircle (1:ℝ) → ℝ :=
  (rationalArcs X H)ᶜ.indicator (fun t => ‖primeSeries X t‖^2)

private theorem majorPower_integrable {X : ℕ} (hX : (1:ℝ) ≤ X) (H : ℕ) :
    Integrable (majorPower X H) haarAddCircle :=
  ((primeSeries_memLp hX).sub (arcSeries_memLp (zero_lt_one.trans_le hX) H)).norm.integrable_sq.indicator
    (measurable_rationalArcs X H)

private theorem minorPower_integrable {X : ℕ} (hX : (1:ℝ) ≤ X) (H : ℕ) :
    Integrable (minorPower X H) haarAddCircle :=
  (primeSeries_memLp hX).norm.integrable_sq.indicator (measurable_rationalArcs X H).compl

/-- The sum of the lengths of the reduced arcs is at most twice P squared over X. -/
theorem arc_mask_mass (X : ℝ) (P : ℕ) (hx : 0 < X) (hs : 2*(P:ℝ)*P < X) :
    (∫ t, ‖arcModel X P P (fun _ _ => 1) t‖^2 ∂haarAddCircle) ≤ 2*(P:ℝ)^2/X := by
  rw [arcModel_energy _ _ _ _ (fun _ => continuous_const) hx (Nat.cast_nonneg _) hs,
    sum_arcIndices]
  simp only [norm_one, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_neg_eq_add]
  calc
    _ ≤ ∑ _q ∈ Icc 1 P, 2*(P:ℝ)/X := by
      apply sum_le_sum
      intro q hq
      have hq0 : 0 < q := (mem_Icc.mp hq).1
      have hqr : (0:ℝ) < q := by exact_mod_cast hq0
      have hc : ((range q).filter (fun a => a.Coprime q)).card ≤ q := by
        simpa using card_filter_le (range q) (fun a => a.Coprime q)
      have hw : 0 ≤ arcWidth X P q := div_nonneg (Nat.cast_nonneg _) (mul_nonneg hqr.le hx.le)
      simp only [sum_const, nsmul_eq_mul]
      calc
        _ ≤ (q:ℝ)*(arcWidth X P q+arcWidth X P q) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (add_nonneg hw hw)
        _ = _ := by unfold arcWidth; field_simp; ring
    _ = _ := by simp [Nat.card_Icc, pow_two]; ring

private theorem major_scale {X H : ℕ} {C : ℝ} (hx : (1:ℝ) ≤ X) (hh : (1:ℝ) ≤ H)
    (hs : (H:ℝ) < (X:ℝ)^boundary) :
    (C*(X:ℝ)^(3/4+1/64:ℝ))^2 * (2*(cutoff H:ℝ)^2/X) ≤
      8*C^2*(X:ℝ)/(H:ℝ)^(3/16:ℝ) := by
  have hxp := zero_lt_one.trans_le hx
  have hhp := zero_lt_one.trans_le hh
  have hp : (cutoff H:ℝ) ≤ 2*(H:ℝ)^(1/4:ℝ) := by
    have h := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg H) (1/4:ℝ))
    change (cutoff H:ℝ) < (H:ℝ)^(1/4:ℝ)+1 at h
    linarith [Real.one_le_rpow hh (by norm_num : (0:ℝ) ≤ 1/4)]
  have hp2 : (cutoff H:ℝ)^2 ≤ 4*(H:ℝ)^(1/2:ℝ) := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hp 2).trans_eq
    rw [mul_pow, ← Real.rpow_mul_natCast hhp.le]
    norm_num
  have hm : ((X:ℝ)^(3/4+1/64:ℝ))^2 * ((H:ℝ)^(1/2:ℝ)*(H:ℝ)^(3/16:ℝ)) ≤ (X:ℝ)^2 := by
    rw [← Real.rpow_add hhp, ← Real.rpow_mul_natCast hxp.le]
    have hw := Real.rpow_le_rpow hhp.le hs.le (by norm_num : (0:ℝ) ≤ 1/2+3/16)
    apply (mul_le_mul_of_nonneg_left hw (by positivity)).trans
    rw [← Real.rpow_mul hxp.le, ← Real.rpow_add hxp, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num [boundary])
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hhp _)).2
  calc
    _ ≤ (C*(X:ℝ)^(3/4+1/64:ℝ))^2 * (2*(4*(H:ℝ)^(1/2:ℝ))/X) * (H:ℝ)^(3/16:ℝ) := by
      gcongr
    _ = (8*C^2/X)*(((X:ℝ)^(3/4+1/64:ℝ))^2 * ((H:ℝ)^(1/2:ℝ)*(H:ℝ)^(3/16:ℝ))) := by ring
    _ ≤ (8*C^2/X)*(X:ℝ)^2 := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by field_simp

/-- The total major-arc error already fits the required budget for every single cell. -/
theorem major_energy (hGRH : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℕ in atTop, ∀ H : ℕ,
      (X:ℝ)^(7/120:ℝ) ≤ H → (H:ℝ) < (X:ℝ)^boundary →
      (∫ t, majorPower X H t ∂haarAddCircle) ≤ B*(X:ℝ)/(H:ℝ)^(3/16:ℝ) := by
  obtain ⟨C,hC,hrat⟩ := rational_arc_error hGRH (by norm_num : (0:ℝ) < 1/64)
  refine ⟨8*C^2, by positivity, ?_⟩
  filter_upwards [cutoff_geometry, eventually_ge_atTop (256:ℕ)] with X hg hX
  intro H hscale hshort
  have hx : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hxp := zero_lt_one.trans_le hx
  have hh := (Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 7/120)).trans hscale
  have hratX : (256:ℝ) ≤ X := by exact_mod_cast hX
  have hlen := twice_le_of_short (by omega : 16 ≤ X) hshort
  let P := cutoff H
  obtain ⟨_,_,hs⟩ := hg H (by exact_mod_cast hh) (by omega)
  have hps : (P:ℝ) ≤ Real.sqrt X := (Real.le_sqrt (Nat.cast_nonneg _) hxp.le).2 (by
    change 2*(P:ℝ)*P < X at hs
    nlinarith [sq_nonneg (P:ℝ)])
  have hw (q : ℕ) (hq : 0 < q) : arcWidth X P q ≤ (2/Real.sqrt X)/q := by
    have hqr : (0:ℝ) < q := by exact_mod_cast hq
    rw [arcWidth, mul_comm (q:ℝ), ← div_div]
    apply div_le_div_of_nonneg_right _ hqr.le
    apply (div_le_div_iff₀ hxp (Real.sqrt_pos.2 hxp)).2
    nlinarith only [mul_le_mul_of_nonneg_right hps (Real.sqrt_nonneg (X:ℝ)),
      Real.sq_sqrt hxp.le,hxp]
  let mask := arcModel X P P (fun _ _ => 1)
  let S := C*(X:ℝ)^(3/4+1/64:ℝ)
  have hdom (t : AddCircle (1:ℝ)) : majorPower X H t ≤ S^2 * ‖mask t‖^2 := by
    by_cases ht : t ∈ rationalArcs X H
    · rw [majorPower, Set.indicator_of_mem ht]
      simp only [rationalArcs, Set.mem_iUnion, Set.mem_ofPred_eq] at ht
      obtain ⟨i,hi,hiw⟩ := ht
      obtain ⟨hq,hqP,_,ha⟩ := mem_majorArcIndices.mp hi
      have h := hrat X i (arcCoordinate i t) hratX hq ha
        ((Nat.cast_le.mpr hqP).trans hps) (hiw.trans (hw i.1 hq))
      rw [lift_arcCoordinate] at h
      rw [show arcSeries X H t = _ from arcModel_eq_of_mem _ hxp (Nat.cast_nonneg P) hs t hi hiw,
        show mask t = 1 from arcModel_eq_of_mem _ hxp (Nat.cast_nonneg P) hs t hi hiw,
        norm_one, one_pow, mul_one]
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    · rw [majorPower, Set.indicator_of_notMem ht]
      positivity
  have hint := (arcModel_memLp (X:ℝ) P P (fun _ _ => 1) (fun _ => continuous_const) 2).norm.integrable_sq
  have hi := integral_mono (majorPower_integrable hx H) (hint.const_mul (S^2)) hdom
  rw [integral_const_mul] at hi
  exact hi.trans ((mul_le_mul_of_nonneg_left (arc_mask_mass X P hxp hs) (sq_nonneg S)).trans
    (major_scale hx hh hshort))

/-- Local energy of the actual prime series off the separated rational arcs. -/
def MinorCellEstimate : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℕ in atTop, ∀ H : ℕ,
    (X:ℝ)^(7/120:ℝ) ≤ H → (H:ℝ) < (X:ℝ)^boundary →
    ∀ j < H, (∫ t in ((j:ℝ)/H)..(((j:ℝ)+1)/H), minorPower X H t) ≤
      B*(X:ℝ)/(H:ℝ)^(3/16:ℝ)

theorem cells_of_minor (hGRH : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2)
    (input : MinorCellEstimate) : CellEstimate := by
  obtain ⟨A,hA,hmajor⟩ := major_energy hGRH
  obtain ⟨B,hB,hminor⟩ := input
  refine ⟨A+B, add_pos hA hB, ?_⟩
  filter_upwards [hmajor,hminor,eventually_ge_atTop (1:ℕ)] with X ha hb hX
  intro H hscale hshort j hj
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hH : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hsplit (t : AddCircle (1:ℝ)) : ‖primeSeries X t - arcSeries X H t‖^2 =
      majorPower X H t + minorPower X H t := by
    by_cases ht : t ∈ rationalArcs X H
    · simp [majorPower,minorPower,ht]
    · have hout : ∀ i ∈ majorArcIndices (cutoff H),
          arcWidth X (cutoff H) i.1 < |arcCoordinate i t| := by
        intro i hi
        apply lt_of_not_ge
        intro hw
        apply ht
        simp only [rationalArcs, Set.mem_iUnion, Set.mem_ofPred_eq]
        exact ⟨i,hi,hw⟩
      have hz : arcSeries X H t = 0 := arcModel_eq_zero_of_not_mem _ _ hout
      simp [majorPower,minorPower,ht,hz]
  have haint := majorPower_integrable hx H
  have hbint := minorPower_integrable hx H
  have hcell := intervalIntegral.integral_mono_interval (show (0:ℝ) ≤ j/H by positivity)
    (show (j:ℝ)/H ≤ ((j:ℝ)+1)/H by gcongr; linarith)
    (show ((j:ℝ)+1)/H ≤ 1 by
      apply (div_le_one hH).2
      exact_mod_cast (show j+1 ≤ H by omega))
    (f := fun t : ℝ => majorPower X H t)
    (Eventually.of_forall fun t =>
      Set.indicator_nonneg (fun _ _ => sq_nonneg _) (t:AddCircle (1:ℝ)))
    (lift_integrable haint 0 1)
  rw [unit_integral] at hcell
  simp_rw [hsplit]
  rw [intervalIntegral.integral_add (lift_integrable haint _ _) (lift_integrable hbint _ _)]
  exact (add_le_add (hcell.trans (ha H hscale hshort)) (hb H hscale hshort j hj)).trans_eq (by ring)

/-- At H ≥ X^(3/5) the global exceptional-set estimate already gives the
same saving of one eighth as the localized second moment. -/
theorem target_of_minor_cells (hGRH : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2) (h : MinorCellEstimate) : FrozenTarget := by
  obtain ⟨C,hC,hglobal⟩ := count_from_arc_estimates (show (0:ℝ) < 1/100 by norm_num)
    (rational_arc_error hGRH (by norm_num)) (combined_arc_energy (by norm_num))
  obtain ⟨K,hK,hs⟩ := short_count (short_moment_of_cells (cells_of_minor hGRH h))
  intro ε he
  refine ⟨1/8, max C K, by norm_num, by norm_num, lt_max_of_lt_left hC, ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hs.and (eventually_ge_atTop (1:ℕ)))
  refine ⟨N, ?_⟩
  intro X H hNX _ hscale
  obtain ⟨hshort,hX⟩ := hN X hNX
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hp := (Real.rpow_le_rpow_of_exponent_le hx
    (show (7/120:ℝ) ≤ 7/120+ε by linarith)).trans hscale.le
  rw [← bad_eq, show (1-1/8:ℝ) = 7/8 by norm_num]
  apply (Nat.cast_le.mpr (left_le_full X H)).trans
  by_cases hw : (X:ℝ)^boundary ≤ H
  · have hsub : bad (Icc (X-H) X) ⊆ exceptionSet X := by
      rw [exceptionSet, Nat.range_succ_eq_Icc_zero]
      exact filter_subset_filter _ (Icc_subset_Icc_left (Nat.zero_le _))
    have hexp : (X:ℝ)^(1/2+1/100:ℝ) ≤ (H:ℝ)^(7/8:ℝ) := by
      apply (Real.rpow_le_rpow_of_exponent_le hx
        (by norm_num [boundary] : (1/2+1/100:ℝ) ≤ boundary*(7/8))).trans
      rw [Real.rpow_mul (Nat.cast_nonneg X)]
      exact Real.rpow_le_rpow (by positivity) hw (by norm_num)
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans ((hglobal X hX).trans
      (mul_le_mul (le_max_left _ _) hexp (by positivity) (le_max_of_le_left hC.le)))
  · exact (hshort H hp (lt_of_not_ge hw)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- One reduced fraction covers the entire cell at the original rational-arc radius. -/
theorem cell_in_rational_arc {P H : ℕ} (hp : 0 < P)
    (hsize : (P:ℝ)*((P:ℝ)+1)*(P:ℝ) ≤ H) (u : ℝ) :
    ∃ i ∈ majorArcIndices P, ∃ b : ℝ,
      (u : AddCircle (1:ℝ)) = ((b+arcCenter i:ℝ):AddCircle (1:ℝ)) ∧
      -(((P:ℝ)*i.1)⁻¹) ≤ b ∧ b+(H:ℝ)⁻¹ ≤ ((P:ℝ)*i.1)⁻¹ := by
  obtain ⟨i,hi,b,hu,hb⟩ := exists_rational_arc_approximation (u:AddCircle (1:ℝ)) P hp
  obtain ⟨hq,hqP,_,_⟩ := mem_majorArcIndices.mp hi
  have hpr : (0:ℝ) < P := by exact_mod_cast hp
  have hqr : (0:ℝ) < i.1 := by exact_mod_cast hq
  have hle : (i.1:ℝ) ≤ P := by exact_mod_cast hqP
  have hscale : (P:ℝ)*((P:ℝ)+1)*i.1 ≤ H :=
    (mul_le_mul_of_nonneg_left hle (by positivity)).trans hsize
  have hpos : 0 < (P:ℝ)*((P:ℝ)+1)*i.1 := by positivity
  have hgap := one_div_le_one_div_of_le hpos hscale
  have hsum : 1/(((P:ℝ)+1)*i.1) + 1/((P:ℝ)*((P:ℝ)+1)*i.1) = ((P:ℝ)*i.1)⁻¹ := by
    field_simp
  have hwidth : 1/(((P:ℝ)+1)*i.1) ≤ ((P:ℝ)*i.1)⁻¹ := by linarith [one_div_pos.mpr hpos]
  refine ⟨i,hi,b,hu,?_,?_⟩
  · linarith [(abs_le.mp hb).1]
  · rw [← one_div (H:ℝ)]
    linarith [(abs_le.mp hb).2]

private theorem cutoff_cell_size :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, (X:ℝ)^(7/120:ℝ) ≤ H →
      (cutoff H:ℝ)*((cutoff H:ℝ)+1)*(cutoff H:ℝ) ≤ H := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 7/480)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop 12] with X hX
  intro H hH
  let u := (H:ℝ)^(1/4:ℝ)
  have hm := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg X) (7/120:ℝ)) hH
    (by norm_num : (0:ℝ) ≤ 1/4)
  rw [← Real.rpow_mul (Nat.cast_nonneg X),show (7/120:ℝ)*(1/4) = 7/480 by norm_num] at hm
  have hu : 12 ≤ u := hX.trans hm
  have hceil : (cutoff H:ℝ) < u+1 := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg H) _)
  have hp : (cutoff H:ℝ) ≤ 2*u := by linarith
  have hp' : (cutoff H:ℝ)+1 ≤ 3*u := by linarith
  have hfour : u^4 = H := by
    dsimp [u]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg H)]
    norm_num
  calc
    _ ≤ (2*u)*(3*u)*(2*u) := by gcongr
    _ = 12*u^3 := by ring
    _ ≤ u*u^3 := mul_le_mul_of_nonneg_right hu (pow_nonneg (by linarith) _)
    _ = H := by rw [← hfour]; ring

/-- Outside the major-arc half-width, a wider Laplace parameter majorizes the profile. -/
theorem profile_tail {X w b : ℝ} (hx : 0 < X) (hw : 0 < w) (hb : w ≤ |b|) (q : ℕ) :
    ‖majorProfile X q b‖^2 ≤ 2*‖majorProfile w⁻¹ q b‖^2 := by
  let A := ((ArithmeticFunction.moebius q:ℤ):ℂ)/(q.totient:ℂ)
  have hn (v : ℝ) : ‖laplaceParam v b‖^2 = (v⁻¹)^2+(2*Real.pi*b)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [laplaceParam,Complex.mul_re,Complex.mul_im]
    ring
  have hab : w^2 ≤ b^2 := (pow_le_pow_left₀ hw.le hb 2).trans_eq (sq_abs b)
  have hπ : 1 ≤ (2*Real.pi)^2 := by nlinarith [Real.pi_gt_three,sq_nonneg (Real.pi-3)]
  have hh : ‖laplaceParam w⁻¹ b‖^2 ≤ 2*‖laplaceParam X b‖^2 := by
    rw [hn, hn,inv_inv,mul_pow]
    nlinarith only [hab,mul_le_mul_of_nonneg_right hπ (sq_nonneg b),sq_nonneg X⁻¹]
  have hx' : 0 < ‖laplaceParam X b‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (phase_den_ne hx b))
  have hw' : 0 < ‖laplaceParam w⁻¹ b‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (phase_den_ne (inv_pos.mpr hw) b))
  have hdiv (a : ℂ) : ‖a/laplaceParam X b‖^2 ≤ 2*‖a/laplaceParam w⁻¹ b‖^2 := by
    simp only [norm_div,div_pow]
    rw [← mul_div_assoc,div_le_div_iff₀ hx' hw']
    nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg ‖a‖)]
  exact hdiv A

private theorem totient_square_ratio :
    ∃ K : ℝ, 0 < K ∧ ∀ q : ℕ, 0 < q → (q:ℝ) ≤ K*(q.totient:ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := totient_ratio_bound (by norm_num : (0:ℝ) < 1/2)
  refine ⟨C^2,sq_pos_of_pos hC,?_⟩
  intro q hq
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hp : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hh := h q hq
  rw [← Real.sqrt_eq_rpow,div_le_iff₀ hp] at hh
  have hs := pow_le_pow_left₀ hqr.le hh 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hqr.le] at hs
  apply le_of_mul_le_mul_left (a := (q:ℝ)) _ hqr
  nlinarith only [hs]

private theorem sq_add_norm (a b : ℂ) : ‖a+b‖^2 ≤ 2*‖a‖^2 + 2*‖b‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith only [h,sq_nonneg (‖a‖-‖b‖)]

noncomputable def rationalError (X : ℕ) (i : ℕ × ℕ) (b : ℝ) : ℂ :=
  primeSeries X ((b+arcCenter i:ℝ):AddCircle (1:ℝ)) - majorProfile X i.1 b

private theorem rationalError_continuous {X : ℕ} (hx : (1:ℝ) ≤ X) (i : ℕ × ℕ) :
    Continuous (rationalError X i) := by
  have hF : Continuous (primeSeries X) := series_continuous (mangoldtWeight_summable hx)
  have hshift : Continuous (fun b : ℝ => ((b+arcCenter i:ℝ):AddCircle (1:ℝ))) := by fun_prop
  exact (hF.comp hshift).sub (majorProfile_continuous (zero_lt_one.trans_le hx) _)

private theorem minor_profile_dom {X H : ℕ} (hx : (0:ℝ) < X)
    (hs : 2*(cutoff H:ℝ)*(cutoff H:ℝ) < X) {i : ℕ × ℕ}
    (hi : i ∈ majorArcIndices (cutoff H)) (b : ℝ) :
    minorPower X H ((b+arcCenter i:ℝ):AddCircle (1:ℝ)) ≤
      2*‖rationalError X i b‖^2 +
      4*‖majorProfile (arcWidth X (cutoff H) i.1)⁻¹ i.1 b‖^2 := by
  let t : AddCircle (1:ℝ) := ((b+arcCenter i:ℝ):AddCircle (1:ℝ))
  let w := arcWidth X (cutoff H) i.1
  obtain ⟨hq,hqP,_,_⟩ := mem_majorArcIndices.mp hi
  have hpp : (0:ℝ) < cutoff H := by exact_mod_cast hq.trans_le hqP
  have hw : 0 < w := div_pos hpp (mul_pos (Nat.cast_pos.mpr hq) hx)
  by_cases ht : t ∈ rationalArcs X H
  · change minorPower X H t ≤ _
    simp only [minorPower, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr ht)]
    positivity
  · have hb : w ≤ |b| := by
      by_contra! h
      apply ht
      simp only [rationalArcs,Set.mem_iUnion,Set.mem_ofPred_eq]
      refine ⟨i,hi,?_⟩
      have hsmall : w < 1/2 := arcWidth_lt_half hx hpp.le hs hq hqP
      rw [arcCoordinate_of_lift (h.trans hsmall) (rfl : t = _)]
      exact h.le
    change minorPower X H t ≤ _
    rw [minorPower,Set.indicator_of_mem (Set.mem_compl ht)]
    have hadd : rationalError X i b + majorProfile X i.1 b = primeSeries X t := sub_add_cancel ..
    have he := sq_add_norm (rationalError X i b) (majorProfile X i.1 b)
    rw [hadd] at he
    linarith only [he,profile_tail hx hw hb i.1]

private theorem cell_mass_of_arc {X H : ℕ} (hx : (1:ℝ) ≤ X)
    (hs : 2*(cutoff H:ℝ)*(cutoff H:ℝ) < X) (hH : 0 < H) (u b d : ℝ)
    {i : ℕ × ℕ} (hi : i ∈ majorArcIndices (cutoff H))
    (hu : (u:AddCircle (1:ℝ)) = ((b+arcCenter i:ℝ):AddCircle (1:ℝ)))
    (hl : -d ≤ b) (hr : b+(H:ℝ)⁻¹ ≤ d) :
    (∫ t in u..u+(H:ℝ)⁻¹, minorPower X H t) ≤
      2*(∫ s in -d..d, ‖rationalError X i s‖^2) +
      4*(Real.pi*(arcWidth X (cutoff H) i.1)⁻¹/(i.1.totient:ℝ)^2) := by
  let w := arcWidth X (cutoff H) i.1
  let f := fun s : ℝ => 2*‖rationalError X i s‖^2 + 4*‖majorProfile w⁻¹ i.1 s‖^2
  have hp := zero_lt_one.trans_le hx
  obtain ⟨hq,hqP,_,_⟩ := mem_majorArcIndices.mp hi
  have hw : 0 < w := div_pos (by exact_mod_cast hq.trans_le hqP) (mul_pos (Nat.cast_pos.mpr hq) hp)
  have hE := (rationalError_continuous hx i).norm.pow 2
  have hW := ((majorProfile_continuous (inv_pos.mpr hw) i.1).norm.pow 2)
  have hf : Continuous f := (continuous_const.mul hE).add (continuous_const.mul hW)
  have hlen : 0 ≤ (H:ℝ)⁻¹ := by positivity
  have hshift : Continuous (fun t : ℝ => f (t+(b-u))) := hf.comp (continuous_id.add continuous_const)
  have hdom (t : ℝ) : minorPower X H t ≤ f (t+(b-u)) := by
    have hcircle : (((t+(b-u))+arcCenter i:ℝ):AddCircle (1:ℝ)) = (t:AddCircle (1:ℝ)) := by
      rw [show t+(b-u)+arcCenter i = t-u+(b+arcCenter i) by ring,AddCircle.coe_add,← hu,AddCircle.coe_sub]
      exact sub_add_cancel ..
    have h := minor_profile_dom hp hs hi (t+(b-u))
    rwa [hcircle] at h
  have hh := intervalIntegral.integral_mono_on (μ:=volume) (show u ≤ u+(H:ℝ)⁻¹ by linarith)
    (lift_integrable (minorPower_integrable hx H) _ _) (hshift.intervalIntegrable _ _) (fun t _ => hdom t)
  rw [intervalIntegral.integral_comp_add_right, show u+(b-u)=b by ring,
    show u+(H:ℝ)⁻¹+(b-u)=b+(H:ℝ)⁻¹ by ring] at hh
  have hsub := intervalIntegral.integral_mono_interval (μ:=volume) hl (show b ≤ b+(H:ℝ)⁻¹ by linarith) hr
    (f:=f) (Eventually.of_forall fun t => by dsimp [f]; positivity) (hf.intervalIntegrable _ _)
  apply (hh.trans hsub).trans
  unfold f
  rw [intervalIntegral.integral_add (f:=fun x => 2*‖rationalError X i x‖^2)
    (g:=fun x => 4*‖majorProfile w⁻¹ i.1 x‖^2) ((continuous_const.mul hE).intervalIntegrable _ _)
    ((continuous_const.mul hW).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact majorProfile_interval_energy (inv_pos.mpr hw) hq (by linarith)

/-- An additive mean square on the full Dirichlet arc around one reduced fraction. -/
def RationalArcEstimate : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, ∀ P : ℕ, 0 < P → P*P ≤ X →
    ∀ i ∈ majorArcIndices P, let d := ((P:ℝ)*i.1)⁻¹
    (∫ b in -d..d, ‖rationalError X i b‖^2) ≤ A*(X:ℝ)^(1+1/400:ℝ)/P

private theorem arc_power_budget {X H : ℕ} (hx : (1:ℝ) ≤ X) (hH : 0 < H)
    (hscale : (X:ℝ)^(7/120:ℝ) ≤ H) :
    (X:ℝ)^(1+1/400:ℝ)/(cutoff H:ℝ) ≤ (X:ℝ)/(H:ℝ)^(3/16:ℝ) := by
  have hxp := zero_lt_one.trans_le hx
  have hhp : (0:ℝ) < H := by exact_mod_cast hH
  have hp : (0:ℝ) < cutoff H := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hhp _))
  have hf : (X:ℝ)^(1/400:ℝ)*(H:ℝ)^(3/16:ℝ) ≤ (cutoff H:ℝ) := by
    apply (mul_le_mul_of_nonneg_right (loss_absorbed hx hscale)
      (Real.rpow_nonneg hhp.le (3/16:ℝ))).trans
    rw [← Real.rpow_add hhp,show (1/16:ℝ)+3/16 = 1/4 by norm_num]
    exact Nat.le_ceil _
  apply (div_le_div_iff₀ hp (Real.rpow_pos_of_pos hhp _)).2
  rw [Real.rpow_add hxp,Real.rpow_one,mul_assoc]
  exact mul_le_mul_of_nonneg_left hf hxp.le

theorem minor_cells_of_rational (input : RationalArcEstimate) : MinorCellEstimate := by
  obtain ⟨A,hA,hArc⟩ := input
  obtain ⟨K,hK,hφ⟩ := totient_square_ratio
  refine ⟨2*A+4*Real.pi*K,by positivity,?_⟩
  filter_upwards [hArc,cutoff_cell_size,cutoff_geometry,eventually_ge_atTop (16:ℕ)] with X ha hc hg hX
  intro H hscale hshort j _
  have hx : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hxp := zero_lt_one.trans_le hx
  have hh := (Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 7/120)).trans hscale
  have hH : 0 < H := by exact_mod_cast (zero_lt_one.trans_le hh)
  have hlen := twice_le_of_short hX hshort
  let P := cutoff H
  obtain ⟨hp,_,hsep⟩ := hg H hH (by omega)
  have hpr : (0:ℝ) < P := by exact_mod_cast hp
  have hPP : P*P ≤ X := by
    change 2*(P:ℝ)*P < X at hsep
    exact_mod_cast (show (P:ℝ)*P ≤ X by nlinarith [sq_nonneg (P:ℝ)])
  let u := (j:ℝ)/H
  obtain ⟨i,hi,b,hu,hl,hr⟩ := cell_in_rational_arc hp (hc H hscale) u
  let d := ((P:ℝ)*i.1)⁻¹
  have hcell := cell_mass_of_arc hx hsep hH u b d hi hu hl hr
  obtain ⟨hq,_,_,_⟩ := mem_majorArcIndices.mp hi
  have hqr : (0:ℝ) < i.1 := Nat.cast_pos.mpr hq
  have hφr : (0:ℝ) < i.1.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hprof : Real.pi*(arcWidth X P i.1)⁻¹/(i.1.totient:ℝ)^2 ≤
      Real.pi*K*((X:ℝ)/P) := by
    rw [arcWidth,inv_div]
    apply (div_le_iff₀ (sq_pos_of_pos hφr)).2
    have h := mul_le_mul_of_nonneg_left (hφ i.1 hq) (show 0 ≤ Real.pi*((X:ℝ)/P) by positivity)
    convert h using 1 <;> ring
  have hle : (X:ℝ) ≤ (X:ℝ)^(1+1/400:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx
      (by norm_num : (1:ℝ) ≤ 1+1/400)
  have hb := arc_power_budget hx hH hscale
  have hsmall := (div_le_div_of_nonneg_right hle hpr.le).trans hb
  have he : (∫ b in -d..d, ‖rationalError X i b‖^2) ≤ A*((X:ℝ)/(H:ℝ)^(3/16:ℝ)) := by
    apply (ha P hp hPP i hi).trans
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hb hA.le
  have hm := hprof.trans (mul_le_mul_of_nonneg_left hsmall (by positivity))
  have hend : ((j:ℝ)+1)/H = u+(H:ℝ)⁻¹ := by dsimp [u]; rw [add_div,one_div]
  rw [hend]
  apply hcell.trans
  calc
    _ ≤ 2*(A*((X:ℝ)/(H:ℝ)^(3/16:ℝ))) + 4*(Real.pi*K*((X:ℝ)/(H:ℝ)^(3/16:ℝ))) := by
      exact add_le_add (mul_le_mul_of_nonneg_left he (by norm_num))
        (mul_le_mul_of_nonneg_left hm (by norm_num))
    _ = _ := by ring

/-- A polynomial-loss version of the primitive character mean square in formula (25).
Here R is the product of the conductor and the Dirichlet approximation parameter. -/
def PrimitiveArcEstimate : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ∀ R : ℕ, q ∣ R → q*q ≤ R → R ≤ X →
      (∫ b in -(R:ℝ)⁻¹..(R:ℝ)⁻¹, ‖characterError χ X b‖^2) ≤
        A*(X:ℝ)^(1+1/400:ℝ)*(R:ℝ)⁻¹

private theorem badMass_sq_uniform :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∀ (q : ℕ) [NeZero q], q ≤ X →
      (badMass q X)^2 ≤ D*(X:ℝ)^(1+1/400:ℝ) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(2/Real.log 2)^2,by positivity,?_⟩
  filter_upwards [log_power_cap 4 (by norm_num : (0:ℝ) < 1),eventually_ge_atTop (3:ℕ)] with X hlog hX
  intro q _ hq
  have hx : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hxp := zero_lt_one.trans_le hx
  have hlogX : 1 ≤ Real.log (X:ℝ) := (Real.le_log_iff_exp_le hxp).2
    (by linarith [Real.exp_one_lt_d9,show (3:ℝ) ≤ X by exact_mod_cast hX])
  have hlogq := Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos q)) (Nat.cast_le.mpr hq)
  have hb : 0 ≤ badMass q X := tsum_nonneg fun n => by
    split_ifs <;> positivity [ArithmeticFunction.vonMangoldt_nonneg (n:=n)]
  have hm : badMass q X ≤ (2/Real.log 2)*(Real.log (X:ℝ))^2 := by
    apply (badMass_bound q hx).trans
    calc
      _ ≤ (Real.log (X:ℝ)/Real.log 2)*(2*Real.log (X:ℝ)) := mul_le_mul
        (div_le_div_of_nonneg_right hlogq h2.le) (by linarith) (by linarith)
        (div_nonneg (Real.log_nonneg hx) h2.le)
      _ = _ := by ring
  have hs := pow_le_pow_left₀ hb hm 2
  rw [mul_pow,← pow_mul] at hs
  have hx' := (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1:ℝ) ≤ 1+1/400))
  exact hs.trans (mul_le_mul_of_nonneg_left (hlog.trans hx') (sq_nonneg _))

private theorem imprimitive_error {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) [NeZero χ.conductor]
    {X : ℕ} (hx : (1:ℝ) ≤ X) (b : ℝ) :
    ‖characterError χ X b‖ ≤ badMass q X + ‖characterError χ.primitiveCharacter X b‖ := by
  let w := arcDampedWeight (laplaceParam X b)
  have hw (n : ℕ) : ‖w n‖ = ‖mangoldtWeight X n‖ := norm_arcDampedWeight X b n
  have h := sequenceTwist_changeLevel χ.conductor_dvd_level χ.primitiveCharacter hx w hw
  rw [χ.changeLevel_primitiveCharacter] at h
  have he {r : ℕ} [NeZero r] (ψ : DirichletCharacter ℂ r) :
      sequenceTwist ψ w = smoothedTwist ψ (laplaceParam X b) := by
    simp only [sequenceTwist,smoothedTwist,w,arcDampedWeight,mul_assoc]
  simp_rw [he] at h
  have hc : χ = 1 ↔ χ.primitiveCharacter = 1 := by
    simpa only [χ.changeLevel_primitiveCharacter] using
      (DirichletCharacter.changeLevel_eq_one_iff (χ:=χ.primitiveCharacter) χ.conductor_dvd_level)
  simp only [characterError,hc]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (smoothedTwist χ.primitiveCharacter (laplaceParam X b)) _).trans
    (add_le_add h le_rfl)

/-- Parseval on the units bounds the additive error by the sum of the character energies. -/
theorem rational_error_sq {X q a : ℕ} [NeZero q] (hx : (1:ℝ) ≤ X) (ha : a.Coprime q) (b : ℝ) :
    ‖rationalError X (q,a) b‖^2 ≤ 2*(badMass q X)^2 +
      2*∑ χ : DirichletCharacter ℂ q, ‖characterError χ X b‖^2 := by
  classical
  let w := arcDampedWeight (laplaceParam X b)
  let g := rationalAdditivePhase q a
  let c := charCoefficient (fun u : (ZMod q)ˣ => g (u:ZMod q))
  let T := ∑ χ : DirichletCharacter ℂ q, c χ * sequenceTwist χ w
  let F := primeSeries X ((b+arcCenter (q,a):ℝ):AddCircle (1:ℝ))
  let M := majorProfile X q b
  have hw (n : ℕ) : ‖w n‖ = ‖mangoldtWeight X n‖ := norm_arcDampedWeight X b n
  have h0 : ‖F-T‖ ≤ badMass q X := by
    dsimp only [F,primeSeries]
    rw [local_mangoldt_sum]
    exact rational_expansion_error q g (norm_rationalAdditivePhase q a) hx w hw
  have hc : M = c 1*(laplaceParam X b)⁻¹ := by
    dsimp only [M,c,g]
    rw [rationalAdditive_principal q a ha]
    rfl
  have hsum : T-M = ∑ χ : DirichletCharacter ℂ q, c χ * characterError χ X b := by
    have hmain : c 1*(laplaceParam X b)⁻¹ =
        ∑ χ : DirichletCharacter ℂ q, c χ*(if χ=1 then (laplaceParam X b)⁻¹ else 0) := by
      simp [mul_ite]
    rw [hc,hmain]
    dsimp only [T]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro χ _
    rw [← mul_sub]
    simp only [characterError,sequenceTwist,smoothedTwist,w,arcDampedWeight,mul_assoc]
  have h1 : ‖T-M‖^2 ≤ ∑ χ : DirichletCharacter ℂ q, ‖characterError χ X b‖^2 := by
    rw [hsum]
    have hnorm := norm_sum_le (univ : Finset (DirichletCharacter ℂ q)) (fun χ => c χ*characterError χ X b)
    simp only [norm_mul] at hnorm
    apply (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    have hcs := sum_mul_sq_le_sq_mul_sq (R:=ℝ) univ (fun χ => ‖c χ‖) (fun χ => ‖characterError χ X b‖)
    simpa only [show (∑ χ : DirichletCharacter ℂ q, ‖c χ‖^2) = 1 from
      charCoefficient_sq_sum _ (fun u => norm_rationalAdditivePhase q a u),one_mul] using hcs
  have h := sq_add_norm (F-T) (T-M)
  rw [sub_add_sub_cancel] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h0 2) (by norm_num))
    (mul_le_mul_of_nonneg_left h1 (by norm_num)))

private theorem integral_const_add_twice {d B : ℝ} {f g : ℝ → ℝ} (hd : 0 ≤ d)
    (hf : Continuous f) (hg : Continuous g) (h : ∀ b, f b ≤ B+2*g b) :
    (∫ b in -d..d, f b) ≤ 2*d*B + 2*(∫ b in -d..d, g b) := by
  calc
    _ ≤ ∫ b in -d..d, B+2*g b := intervalIntegral.integral_mono_on (by linarith)
      (hf.intervalIntegrable _ _) ((continuous_const.add (continuous_const.mul hg)).intervalIntegrable _ _)
      (fun b _ => h b)
    _ = _ := by
      rw [intervalIntegral.integral_add (f:=fun _ => B) (g:=fun b => 2*g b)
        intervalIntegrable_const ((continuous_const.mul hg).intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
      ring

private theorem character_energy_changeLevel {X q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero χ.conductor] (hx : (1:ℝ) ≤ X) {d Z : ℝ} (hd : 0 ≤ d)
    (hprim : (∫ b in -d..d, ‖characterError χ.primitiveCharacter X b‖^2) ≤ Z) :
    (∫ b in -d..d, ‖characterError χ X b‖^2) ≤ 4*d*(badMass q X)^2 + 2*Z := by
  have h1 := (characterError_continuous χ hx).norm.pow 2
  have h2 := (characterError_continuous χ.primitiveCharacter hx).norm.pow 2
  have hpoint (b : ℝ) : ‖characterError χ X b‖^2 ≤
      2*(badMass q X)^2 + 2*‖characterError χ.primitiveCharacter X b‖^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (imprimitive_error χ hx b) 2
    nlinarith only [h,sq_nonneg (badMass q X - ‖characterError χ.primitiveCharacter X b‖)]
  have h := integral_const_add_twice (f:=fun b => ‖characterError χ X b‖^2)
    (g:=fun b => ‖characterError χ.primitiveCharacter X b‖^2) hd h1 h2 hpoint
  linarith only [h,hprim]

theorem rational_arcs_of_primitive (input : PrimitiveArcEstimate) : RationalArcEstimate := by
  classical
  obtain ⟨A,hA,hprim⟩ := input
  obtain ⟨D,hD,hbad⟩ := badMass_sq_uniform
  refine ⟨12*D+4*A,by positivity,?_⟩
  filter_upwards [hprim,hbad,eventually_ge_atTop (1:ℕ)] with X h hc hX
  intro P hP hPX i hi
  rcases i with ⟨q,a⟩
  obtain ⟨hq,hqP,_,hcop⟩ := mem_majorArcIndices.mp hi
  let _ : NeZero q := ⟨hq.ne'⟩
  let R := P*q
  let d := ((P:ℝ)*q)⁻¹
  let V := (X:ℝ)^(1+1/400:ℝ)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hv : 0 ≤ V := Real.rpow_nonneg (Nat.cast_nonneg X) _
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hR : R ≤ X := (Nat.mul_le_mul_left P hqP).trans hPX
  have hqX : q ≤ X := (show q ≤ P*q by nlinarith).trans hR
  have hmass := hc q hqX
  have hiχ (χ : DirichletCharacter ℂ q) :
      (∫ b in -d..d, ‖characterError χ X b‖^2) ≤ (4*D+2*A)*V*d := by
    let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hcond := Nat.le_of_dvd hq χ.conductor_dvd_level
    have hcd : χ.conductor ∣ R := dvd_mul_of_dvd_right χ.conductor_dvd_level P
    have hpow : χ.conductor*χ.conductor ≤ R := Nat.mul_le_mul (hcond.trans hqP) hcond
    have hz := h χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive R hcd hpow hR
    change (∫ b in -((R:ℝ)⁻¹)..(R:ℝ)⁻¹, ‖characterError χ.primitiveCharacter X b‖^2) ≤ A*V*(R:ℝ)⁻¹ at hz
    have he : (R:ℝ)⁻¹ = d := by dsimp [R,d]; push_cast; rfl
    rw [he] at hz
    apply (character_energy_changeLevel χ hx hd hz).trans
    calc
      _ ≤ 4*d*(D*V) + 2*(A*V*d) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hmass (by positivity)) le_rfl
      _ = _ := by ring
  have hχ (χ : DirichletCharacter ℂ q) := (characterError_continuous χ hx).norm.pow 2
  let F := fun b : ℝ => ∑ χ : DirichletCharacter ℂ q, ‖characterError χ X b‖^2
  have hF : Continuous F := continuous_finsetSum _ (fun χ _ => hχ χ)
  have hint := integral_const_add_twice (f:=fun b => ‖rationalError X (q,a) b‖^2) (g:=F) hd
    ((rationalError_continuous hx (q,a)).norm.pow 2) hF (fun b => rational_error_sq hx hcop b)
  have hcount : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hsum : (∫ b in -d..d, F b) ≤ (q:ℝ)*((4*D+2*A)*V*d) := by
    unfold F
    rw [intervalIntegral.integral_finsetSum (f:=fun χ b => ‖characterError χ X b‖^2) (fun χ _ => (hχ χ).intervalIntegrable _ _)]
    apply (sum_le_sum (fun χ _ => hiχ χ)).trans
    simp only [sum_const,card_univ,nsmul_eq_mul,hcount]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le q)) (by positivity)
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hlarge := mul_le_mul_of_nonneg_right hqr (show 0 ≤ 4*d*(D*V) by positivity)
  have hqd : (q:ℝ)*d = (P:ℝ)⁻¹ := by
    dsimp [d]
    have hqn : (q:ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
    field_simp
  change (∫ b in -d..d, ‖rationalError X (q,a) b‖^2) ≤ (12*D+4*A)*V/P
  apply hint.trans
  calc
    _ ≤ (q:ℝ)*(4*d*(D*V)) + 2*((q:ℝ)*((4*D+2*A)*V*d)) := by
      apply add_le_add _ (mul_le_mul_of_nonneg_left hsum (by norm_num))
      calc
        _ = 4*d*(badMass q X)^2 := by ring
        _ ≤ 4*d*(D*V) := mul_le_mul_of_nonneg_left hmass (by positivity)
        _ ≤ _ := by simpa only [one_mul] using hlarge
    _ = (12*D+4*A)*V*((q:ℝ)*d) := by ring
    _ = _ := by rw [hqd, div_eq_mul_inv]

theorem target_of_primitive_arcs (hGRH : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ), 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2)
    (input : PrimitiveArcEstimate) : FrozenTarget :=
  target_of_minor_cells hGRH (minor_cells_of_rational (rational_arcs_of_primitive input))

private theorem damped_unit_mass {Z : Finset ℂ} {w : ℂ → ℝ} {q T A : ℝ}
    (hq : 1 ≤ q) (hT : 1 ≤ T) (hA : 0 ≤ A) (hw : ∀ z ∈ Z, 0 ≤ w z)
    (hc : ∀ (u : ℝ) (S : Finset ℂ), (∀ z ∈ S, z ∈ Z ∧ |z.im-u| ≤ 1) →
      (∑ z ∈ S, w z) ≤ A*Real.log (q*(2+|u|)))
    (u : ℝ) (S : Finset ℂ) (hS : ∀ z ∈ S, z ∈ Z ∧ |z.im-u| ≤ 1) :
    (∑ z ∈ S, w z*Real.exp (-|z.im|/T)) ≤ Real.exp 1*A*(Real.log (q*(2+T))+1) := by
  let L := Real.log (q*(2+T))
  let v := |u|/T
  have hq₀ : 0 < q := by linarith
  have hT₀ : 0 < T := by linarith
  have hL : 0 ≤ L := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith))
  have hv : 0 ≤ v := div_nonneg (abs_nonneg _) hT₀.le
  have hlog : Real.log (q*(2+|u|)) ≤ L+v := by
    have h : 2+|u| ≤ (2+T)*Real.exp v := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp v) (by linarith))
      dsimp [v]
      field_simp
      nlinarith only [hT,sq_nonneg T,abs_nonneg u]
    have h' := Real.log_le_log (by positivity : 0 < q*(2+|u|)) (mul_le_mul_of_nonneg_left h hq₀.le)
    rwa [← mul_assoc,Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp] at h'
  have hdecay (z : ℂ) (hz : z ∈ S) : Real.exp (-|z.im|/T) ≤ Real.exp 1*Real.exp (-v) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    have htri : |u| ≤ |z.im|+1 := by
      have hle := abs_sub_abs_le_abs_sub u z.im
      rw [abs_sub_comm u z.im] at hle
      linarith [(hS z hz).2]
    dsimp [v]
    field_simp
    linarith
  have hexp : (L+v)*Real.exp (-v) ≤ L+1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have he := Real.add_one_le_exp v
    nlinarith only [he,mul_nonneg hL (show 0 ≤ Real.exp v-1 by linarith)]
  calc
    _ ≤ (∑ z ∈ S, w z)*(Real.exp 1*Real.exp (-v)) := by
      rw [Finset.sum_mul]
      exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hdecay z hz) (hw z (hS z hz).1)
    _ ≤ (A*(L+v))*(Real.exp 1*Real.exp (-v)) := mul_le_mul_of_nonneg_right
      ((hc u S hS).trans (mul_le_mul_of_nonneg_left hlog hA)) (by positivity)
    _ = Real.exp 1*A*((L+v)*Real.exp (-v)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

private theorem damped_harmonic {T : ℝ} (hT : 1 ≤ T) (J : Finset ℕ) :
    (∑ j ∈ J, Real.exp (-(j:ℝ)/T)/((j:ℝ)+1)) ≤ 3+Real.log (2+T) := by
  classical
  let N := ⌈T⌉₊
  let r := Real.exp (-(1/T))
  have hT₀ : 0 < T := by linarith
  have hr₀ : 0 < r := Real.exp_pos _
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity : 0 < 1/T))
  have hrj (j : ℕ) : r^j = Real.exp (-(j:ℝ)/T) := by
    dsimp [r]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  let f := fun j : ℕ => Real.exp (-(j:ℝ)/T)/((j:ℝ)+1)
  have hlow : (∑ j ∈ J.filter (fun j => j < N), f j) ≤ 1+Real.log (2+T) := by
    calc
      _ ≤ ∑ j ∈ J.filter (fun j => j < N), ((j:ℝ)+1)⁻¹ := by
        apply sum_le_sum
        intro j _
        dsimp only [f]
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg j)) hT₀.le))
      _ ≤ ∑ j ∈ range N, ((j:ℝ)+1)⁻¹ := sum_le_sum_of_subset_of_nonneg
        (fun j hj => mem_range.mpr (mem_filter.mp hj).2) (fun _ _ _ => by positivity)
      _ = (harmonic N : ℝ) := by simp [harmonic]
      _ ≤ 1+Real.log (2+T) := by
        apply (harmonic_le_one_add_log N).trans
        have hN := Nat.le_ceil T
        apply add_le_add_right (Real.log_le_log (by dsimp [N]; linarith)
          (by dsimp [N]; linarith [Nat.ceil_lt_add_one hT₀.le])) _
  have hgeom : (∑ j ∈ J.filter (fun j => ¬j < N), r^j) ≤ 2*T := by
    have hs := (summable_geometric_of_lt_one hr₀.le hr₁).sum_le_tsum
      (J.filter (fun j => ¬j < N)) (fun j _ => pow_nonneg hr₀.le j)
    rw [tsum_geometric_of_lt_one hr₀.le hr₁] at hs
    apply hs.trans
    apply (inv_le_comm₀ (by linarith : 0 < 1-r) (by positivity : 0 < 2*T)).2
    rw [show r = (Real.exp (1/T))⁻¹ from Real.exp_neg _]
    apply (le_sub_iff_add_le).2
    apply le_trans (add_le_add le_rfl (inv_anti₀ (by positivity) (Real.add_one_le_exp (1/T)))) _
    field_simp
    nlinarith only [hT,mul_nonneg (sub_nonneg.mpr hT) hT₀.le]
  have hhigh : (∑ j ∈ J.filter (fun j => ¬j < N), f j) ≤ 2 := by
    calc
      _ ≤ ∑ j ∈ J.filter (fun j => ¬j < N), r^j/T := by
        apply sum_le_sum
        intro j hj
        have hN : N ≤ j := Nat.le_of_not_lt (mem_filter.mp hj).2
        have hj' : T ≤ (j:ℝ) := (Nat.le_ceil T).trans (Nat.cast_le.mpr hN)
        rw [hrj]
        exact div_le_div_of_nonneg_left (Real.exp_pos _).le hT₀ (by linarith)
      _ = (∑ j ∈ J.filter (fun j => ¬j < N), r^j)/T := (sum_div ..).symm
      _ ≤ 2 := (div_le_iff₀ hT₀).2 hgeom
  change ∑ j ∈ J, f j ≤ _
  rw [← sum_filter_add_sum_filter_not J (fun j => j < N) f]
  linarith only [hlow,hhigh]

private theorem damped_row {Z : Finset ℂ} {w : ℂ → ℝ} {q T A : ℝ}
    (hq : 1 ≤ q) (hT : 1 ≤ T) (hA : 0 ≤ A) (hw : ∀ z ∈ Z, 0 ≤ w z)
    (hc : ∀ (u : ℝ) (S : Finset ℂ), (∀ z ∈ S, z ∈ Z ∧ |z.im-u| ≤ 1) →
      (∑ z ∈ S, w z) ≤ A*Real.log (q*(2+|u|))) (t : ℝ) :
    (∑ z ∈ Z, w z*Real.exp (-|z.im|/T) * (Real.exp (-|z.im-t|/T)/(1+|z.im-t|))) ≤
      (2*Real.exp 1*A*(Real.log (q*(2+T))+1))*(3+Real.log (2+T)) := by
  classical
  let level := fun z : ℂ => ⌊|z.im-t|⌋₊
  let shell := fun j => Z.filter (fun z => level z = j)
  let W := fun z : ℂ => w z*Real.exp (-|z.im|/T)
  let D := Real.exp 1*A*(Real.log (q*(2+T))+1)
  have hD : 0 ≤ D := by
    have hl := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith : 1 ≤ 2+T))
    dsimp [D]
    positivity
  have hT₀ : 0 < T := by linarith
  have hloc {j : ℕ} {z : ℂ} (hz : z ∈ shell j) :
      z ∈ Z ∧ (j:ℝ) ≤ |z.im-t| ∧ |z.im-t| < (j:ℝ)+1 := by
    obtain ⟨h,hj⟩ := mem_filter.mp hz
    subst j
    exact ⟨h,Nat.floor_le (abs_nonneg _),Nat.lt_floor_add_one _⟩
  have hs (j : ℕ) : (∑ z ∈ shell j, W z) ≤ 2*D := by
    have hp : (∑ z ∈ (shell j).filter (fun z => 0 ≤ z.im-t), W z) ≤ D := by
      apply damped_unit_mass hq hT hA hw hc (t+j)
      intro z hz
      obtain ⟨hz',hp⟩ := mem_filter.mp hz
      obtain ⟨hzZ,hlo,hhi⟩ := hloc hz'
      rw [abs_of_nonneg hp] at hlo hhi
      exact ⟨hzZ,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    have hn : (∑ z ∈ (shell j).filter (fun z => ¬0 ≤ z.im-t), W z) ≤ D := by
      apply damped_unit_mass hq hT hA hw hc (t-j)
      intro z hz
      obtain ⟨hz',hn⟩ := mem_filter.mp hz
      obtain ⟨hzZ,hlo,hhi⟩ := hloc hz'
      rw [abs_of_neg (lt_of_not_ge hn)] at hlo hhi
      exact ⟨hzZ,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    rw [← sum_filter_add_sum_filter_not (shell j) (fun z => 0 ≤ z.im-t) W]
    linarith only [hp,hn]
  let g := fun n : ℕ => Real.exp (-(n:ℝ)/T)/((n:ℝ)+1)
  let K := fun z : ℂ => Real.exp (-|z.im-t|/T)/(1+|z.im-t|)
  have hbin (j : ℕ) : (∑ z ∈ shell j, W z*K z) ≤ (2*D)*g j := by
    calc
      _ ≤ (∑ z ∈ shell j, W z)*g j := by
        rw [Finset.sum_mul]
        apply sum_le_sum
        intro z hz
        obtain ⟨hzZ,hlo,_⟩ := hloc hz
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw _ hzZ) (Real.exp_pos _).le)
        apply div_le_div₀ (Real.exp_pos _).le
          (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hlo) hT₀.le)) (by positivity)
          (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hs j) (by dsimp [g]; positivity)
  change ∑ z ∈ Z, W z*K z ≤ _
  rw [← sum_fiberwise_of_maps_to (g:=level) (t:=Z.image level) (fun z hz => mem_image_of_mem _ hz)]
  apply (sum_le_sum fun j _ => hbin j).trans
  rw [← Finset.mul_sum]
  simpa only [D,mul_assoc] using
    (mul_le_mul_of_nonneg_left (damped_harmonic hT (Z.image level)) (show 0 ≤ 2*D by positivity))

/-- A first-order oscillatory kernel already suffices in the double sum over zeros.
The bound is uniform in every finite truncation and counts analytic multiplicities. -/
theorem primitive_damped_zero_pairs {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2)
    (Z : Finset ℂ) (hZ : ∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0)
    {T : ℝ} (hT : 1 ≤ T) :
    let w := fun z => (analyticOrderNatAt χ.LFunction z : ℝ)
    let A := 10/Real.log (23/22)
    let L := Real.log ((q:ℝ)*(2+2*T))
    (∑ z ∈ Z, ∑ y ∈ Z, (w z*w y)*Real.exp (-(|z.im|+|y.im|)/T)/(1+|y.im-z.im|)) ≤
      (24*Real.exp 1*A^2)*T*(L+2)*(L+1)*(3+Real.log (2+2*T)) := by
  classical
  dsimp only
  let w := fun z => (analyticOrderNatAt χ.LFunction z : ℝ)
  let A := 10/Real.log (23/22)
  let L := Real.log ((q:ℝ)*(2+2*T))
  let B := (2*Real.exp 1*A*(L+1))*(3+Real.log (2+2*T))
  have hT' : 1 ≤ 2*T := by linarith
  have hT₀ : 0 < T := by linarith
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hA : 0 ≤ A := by dsimp [A]; positivity [Real.log_pos (by norm_num : (1:ℝ)<23/22)]
  have hL : 0 ≤ L := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith))
  have hB : 0 ≤ B := by
    have hl := Real.log_nonneg (by linarith : 1 ≤ 2+2*T)
    dsimp [B]
    positivity
  have hw (z : ℂ) (_ : z ∈ Z) : 0 ≤ w z := Nat.cast_nonneg _
  have hc (u : ℝ) (S : Finset ℂ) (hS : ∀ z ∈ S, z ∈ Z ∧ |z.im-u| ≤ 1) :
      (∑ z ∈ S, w z) ≤ A*Real.log ((q:ℝ)*(2+|u|)) :=
    GoldbachDensityProgression.primitive_character_window_count χ hp u S hGRH (fun z hz =>
      ⟨(hZ z (hS z hz).1).1,(hZ z (hS z hz).1).2.1,(hZ z (hS z hz).1).2.2,(hS z hz).2⟩)
  let W := fun z : ℂ => w z*Real.exp (-|z.im|/(2*T))
  have hterm (z y : ℂ) (hz : z ∈ Z) (hy : y ∈ Z) :
      (w z*w y)*Real.exp (-(|z.im|+|y.im|)/T)/(1+|y.im-z.im|) ≤
        W z*(W y*(Real.exp (-|y.im-z.im|/(2*T))/(1+|y.im-z.im|))) := by
    have he : Real.exp (-(|z.im|+|y.im|)/T) ≤
        Real.exp (-|z.im|/(2*T))*Real.exp (-|y.im|/(2*T))*Real.exp (-|y.im-z.im|/(2*T)) := by
      rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      field_simp
      linarith only [abs_sub y.im z.im]
    have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (mul_nonneg (hw _ hz) (hw _ hy)))
      (by positivity : 0 ≤ 1+|y.im-z.im|)
    convert hm using 1; dsimp [W]; ring
  have hrow (z : ℂ) (hz : z ∈ Z) :
      (∑ y ∈ Z, (w z*w y)*Real.exp (-(|z.im|+|y.im|)/T)/(1+|y.im-z.im|)) ≤ W z*B := by
    apply (sum_le_sum fun y hy => hterm z y hz hy).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (damped_row hq hT' hA hw hc z.im)
      (mul_nonneg (hw _ hz) (Real.exp_pos _).le)
  apply (sum_le_sum fun z hz => hrow z hz).trans
  rw [← Finset.sum_mul]
  have h := damped_window_count (Z:=Z) (w:=w) hq hT' hA hw hc
  apply (mul_le_mul_of_nonneg_right h hB).trans_eq
  dsimp only [A,B,L]
  ring

noncomputable def logRadius (x t : ℝ) := Real.log (x^2+t^2)/2
private noncomputable def radialSlope (x t : ℝ) := t/(x^2+t^2)
noncomputable def logOsc (x δ t : ℝ) : ℂ := Complex.exp ((δ:ℂ)*Complex.I*(logRadius x t:ℂ))

private theorem logRadius_deriv {x : ℝ} (hx : 0 < x) (t : ℝ) :
    HasDerivAt (logRadius x) (radialSlope x t) t := by
  have hn : x^2+t^2 ≠ 0 := (add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) (sq_nonneg t)).ne'
  have h := (((hasDerivAt_id t).pow 2).const_add (x^2)).log hn
  convert h.div_const 2 using 1
  · rfl
  · simp [radialSlope]; ring

private theorem logOsc_continuous {x : ℝ} (hx : 0 < x) (δ : ℝ) : Continuous (logOsc x δ) := by
  have h : Continuous (logRadius x) := continuous_iff_continuousAt.mpr fun t =>
    (logRadius_deriv hx t).continuousAt
  unfold logOsc
  fun_prop

private theorem logOsc_norm (x δ t : ℝ) : ‖logOsc x δ t‖ = 1 := by
  rw [logOsc, Complex.norm_exp]
  simp

private theorem radialSlope_continuous {x : ℝ} (hx : 0 < x) : Continuous (radialSlope x) :=
  continuous_id.div (continuous_const.add (continuous_id.pow 2))
    fun t => (add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) (sq_nonneg t)).ne'

private theorem oscillatory_slope {x B u v : ℝ} (hx : 0 < x) (hB : 0 < B)
    (hu : B ≤ u) (huv : u ≤ v) (hv : v ≤ 2*B) (δ : ℝ) :
    ‖∫ t in u..v, radialSlope x t • logOsc x δ t‖ ≤ 4/(1+|δ|) := by
  by_cases hδ : |δ| ≤ 1
  · have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a:=u) (b:=v)
      (f:=fun t => radialSlope x t • logOsc x δ t) (C:=B⁻¹) (fun t ht => by
        rw [Set.uIoc_of_le huv] at ht
        have ht₀ : 0 < t := hB.trans_le (hu.trans ht.1.le)
        rw [norm_smul,logOsc_norm,mul_one,Real.norm_eq_abs,
          abs_of_nonneg (show 0 ≤ radialSlope x t from div_nonneg ht₀.le (by positivity))]
        rw [radialSlope,← one_div B,div_le_div_iff₀ (by positivity) hB]
        nlinarith only [mul_le_mul_of_nonneg_right (hu.trans ht.1.le) ht₀.le,sq_nonneg x])
    rw [abs_of_nonneg (sub_nonneg.mpr huv)] at hb
    apply hb.trans
    apply le_trans (b:=1)
    · rw [inv_mul_eq_div,div_le_one hB]
      linarith
    · apply (le_div_iff₀ (by positivity : 0 < 1+|δ|)).2
      linarith
  · have hd : 0 < |δ| := by linarith
    let c := (δ:ℂ)*Complex.I
    have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast (abs_pos.mp hd)) Complex.I_ne_zero
    let g := fun t : ℝ => Complex.exp (c*(t:ℂ))
    have hg : Continuous g := by dsimp [g]; fun_prop
    have he : (∫ t in u..v, radialSlope x t • logOsc x δ t) =
        (Complex.exp (c*(logRadius x v:ℂ))-Complex.exp (c*(logRadius x u:ℂ)))/c := by
      change (∫ t in u..v, radialSlope x t • g (logRadius x t)) = _
      exact (intervalIntegral.integral_deriv_smul_comp (a:=u) (b:=v) (fun t _ => logRadius_deriv hx t)
        (radialSlope_continuous hx).continuousOn hg).trans (integral_exp_mul_complex hc)
    rw [he,norm_div]
    have hnum := norm_sub_le (logOsc x δ v) (logOsc x δ u)
    rw [logOsc_norm,logOsc_norm] at hnum
    have hcn : ‖c‖ = |δ| := by simp [c]
    rw [hcn]
    apply (div_le_div_of_nonneg_right hnum hd.le).trans
    apply (div_le_div_iff₀ hd (by positivity)).2
    linarith

private noncomputable def radialJac (x t : ℝ) := Real.sqrt (1+(x/t)^2)

private theorem radialJac_identity {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    radialJac x t * radialSlope x t = (Real.sqrt (x^2+t^2))⁻¹ := by
  have hpos : 0 < x^2+t^2 := by positivity
  have hs := Real.sq_sqrt hpos.le
  have hj : radialJac x t = Real.sqrt (x^2+t^2)/t := by
    rw [radialJac,show 1+(x/t)^2 = (x^2+t^2)/t^2 by field_simp; ring,
      Real.sqrt_div hpos.le,Real.sqrt_sq ht.le]
  rw [hj,radialSlope]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]
  nlinarith only [hs]

private theorem radialJac_anti {x B u v : ℝ} (hx : 0 < x) (hB : 0 < B) (hu : B ≤ u) :
    AntitoneOn (radialJac x) (Set.Icc u v) := by
  intro s hs t ht hst
  apply Real.sqrt_le_sqrt
  apply add_le_add_right
  exact pow_le_pow_left₀ (div_nonneg hx.le (hB.trans_le (hu.trans ht.1)).le)
    (div_le_div_of_nonneg_left hx.le (hB.trans_le (hu.trans hs.1)) hst) 2

private theorem radialJac_le_two {x B t : ℝ} (hx : 0 < x) (hB : x ≤ B) (ht : B ≤ t) :
    radialJac x t ≤ 2 := by
  have ht₀ := hx.trans_le (hB.trans ht)
  have h1 := (div_le_one ht₀).2 (hB.trans ht)
  apply (Real.sqrt_le_iff).2
  constructor
  · norm_num
  · nlinarith only [pow_le_pow_left₀ (div_nonneg hx.le ht₀.le) h1 2]

private theorem inverse_radius_osc {x B u v : ℝ} (hx : 0 < x) (hB : x ≤ B)
    (hu : B ≤ u) (huv : u ≤ v) (hv : v ≤ 2*B) (δ : ℝ) :
    ‖∫ t in u..v, (Real.sqrt (x^2+t^2))⁻¹ • logOsc x δ t‖ ≤ 8/(1+|δ|) := by
  have hB₀ := hx.trans_le hB
  have hi := ((radialSlope_continuous hx).smul (logOsc_continuous hx δ)).intervalIntegrable (μ:=volume) u v
  obtain ⟨s,hs,h⟩ := exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_antitoneOn
    (f:=radialJac x) (g:=fun t => radialSlope x t • logOsc x δ t)
    huv (Real.sqrt_nonneg _) (radialJac_anti hx hB₀ hu) hi
  have he : (∫ t in u..v, (Real.sqrt (x^2+t^2))⁻¹ • logOsc x δ t) =
      ∫ t in u..v, radialJac x t • (radialSlope x t • logOsc x δ t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le huv] at ht
    change (Real.sqrt (x^2+t^2))⁻¹ • logOsc x δ t = radialJac x t • (radialSlope x t • logOsc x δ t)
    rw [smul_smul,radialJac_identity hx (hB₀.trans_le (hu.trans ht.1))]
  rw [he]
  apply h.trans
  calc
    _ ≤ 2*(4/(1+|δ|)) := mul_le_mul (radialJac_le_two hx hB hu)
      (oscillatory_slope hx hB₀ hu hs.1 (hs.2.trans hv) δ) (norm_nonneg _) (by norm_num)
    _ = _ := by ring

/-- On a dyadic imaginary interval away from the real core, a monotone nonnegative
amplitude costs only its maximum. The frequency is the difference of two ordinates. -/
theorem weighted_log_radius_kernel {x B u v M : ℝ} (hx : 0 < x) (hB : x ≤ B)
    (hu : B ≤ u) (huv : u ≤ v) (hv : v ≤ 2*B) (δ : ℝ) (A : ℝ → ℝ)
    (hA : MonotoneOn A (Set.Icc u v) ∨ AntitoneOn A (Set.Icc u v))
    (ha : ∀ t ∈ Set.Icc u v, 0 ≤ A t ∧ A t ≤ M) :
    ‖∫ t in u..v, A t • ((Real.sqrt (x^2+t^2))⁻¹ • logOsc x δ t)‖ ≤ M*(8/(1+|δ|)) := by
  have hu' : u ∈ Set.Icc u v := ⟨le_rfl,huv⟩
  have hv' : v ∈ Set.Icc u v := ⟨huv,le_rfl⟩
  have hnorm : Continuous (fun t : ℝ => (Real.sqrt (x^2+t^2))⁻¹) :=
    (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))).inv₀
      fun t => (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) (sq_nonneg t))).ne'
  have hi := (hnorm.smul (logOsc_continuous hx δ)).intervalIntegrable (μ:=volume) u v
  rcases hA with hm | hm
  · obtain ⟨s,hs,h⟩ := exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_monotoneOn huv (ha u hu').1 hm hi
    exact h.trans (mul_le_mul (ha v hv').2 (inverse_radius_osc hx hB (hu.trans hs.1) hs.2 hv δ)
      (norm_nonneg _) ((ha v hv').1.trans (ha v hv').2))
  · obtain ⟨s,hs,h⟩ := exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_antitoneOn huv (ha v hv').1 hm hi
    exact h.trans (mul_le_mul (ha u hu').2 (inverse_radius_osc hx hB hu hs.1 (hs.2.trans hv) δ)
      (norm_nonneg _) ((ha u hu').1.trans (ha u hu').2))

open scoped ComplexConjugate

/-- Either imaginary half-axis, with a fixed positive real part. -/
def shellPoint (x e t : ℝ) : ℂ := ⟨x,e*t⟩

private theorem shellPoint_norm {x e t : ℝ} (he : e=1 ∨ e = -1) :
    ‖shellPoint x e t‖ = Real.sqrt (x^2+t^2) := by
  rcases he with rfl | rfl <;> simp [Complex.norm_def,Complex.normSq_apply,shellPoint,pow_two]

private theorem critical_cpow_pair {z p s : ℂ} (hz : z ≠ 0) (hp : p.re=1/2) (hs : s.re=1/2) :
    z^(-p)*conj (z^(-s)) = Real.exp ((p.im+s.im)*z.arg) •
      (‖z‖⁻¹ • Complex.exp (((s.im-p.im:ℝ):ℂ)*Complex.I*(Real.log ‖z‖:ℂ))) := by
  have hi : ‖z‖⁻¹ = Real.exp (-Real.log ‖z‖) := by rw [Real.exp_neg,Real.exp_log (norm_pos_iff.mpr hz)]
  simp only [hi,Complex.cpow_def_of_ne_zero hz,← Complex.exp_conj,Complex.real_smul,
    Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hp,hs,Complex.log_re,Complex.log_im] <;> ring

private theorem shell_amplitude_monotone {x : ℝ} (hx : 0 < x) (e k u v : ℝ) :
    let A := fun t => Real.exp (k*(shellPoint x e t).arg)
    MonotoneOn A (Set.Icc u v) ∨ AntitoneOn A (Set.Icc u v) := by
  have he (t : ℝ) : (shellPoint x e t).arg = Real.arctan (e*t/x) := by
    let z := shellPoint x e t
    have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (show 0 < z.re from hx)))
    change z.arg = Real.arctan (z.im/z.re)
    rw [← Complex.tan_arg,Real.arctan_tan harg.1 harg.2]
  dsimp only
  simp_rw [he]
  rcases le_total 0 e with h | h
  · have hm : Monotone (fun t : ℝ => Real.arctan (e*t/x)) := fun a b hab =>
      Real.arctan_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab h) hx.le)
    rcases le_total 0 k with hk | hk
    · exact Or.inl fun a _ b _ hab => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hm hab) hk)
    · exact Or.inr fun a _ b _ hab => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hm hab) hk)
  · have hm : Antitone (fun t : ℝ => Real.arctan (e*t/x)) := fun a b hab =>
      Real.arctan_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left hab h) hx.le)
    rcases le_total 0 k with hk | hk
    · exact Or.inr fun a _ b _ hab => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hm hab) hk)
    · exact Or.inl fun a _ b _ hab => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hm hab) hk)

private theorem critical_gamma_angular {z p : ℂ} (hz : 0 < z.re) (hp : p.re=1/2)
    {T : ℝ} (hT : 0 < T) (hscale : ‖z‖ ≤ z.re*T) :
    ‖Complex.Gamma p‖*Real.exp (p.im*z.arg) ≤ Real.sqrt (2*Real.pi)*Real.exp (-|p.im|/T) := by
  have hn := hz.trans_le (Complex.re_le_norm z)
  have hsep : 1/T ≤ z.re/‖z‖ := (div_le_div_iff₀ hT hn).2 (by simpa only [one_mul] using hscale)
  have ha := hsep.trans (angular_gap_le hz)
  have hprod : p.im*z.arg ≤ |p.im| * |z.arg| := by rw [← abs_mul]; exact le_abs_self _
  apply (mul_le_mul_of_nonneg_right (gamma_half_decay hp) (Real.exp_pos _).le).trans
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left ha (abs_nonneg p.im)
  simp only [div_eq_mul_inv,one_mul] at h ⊢
  linear_combination hprod + h

/-- Integral of an actual pair of critical-line Gamma residues on either half of a
dyadic shell. The first-order frequency denominator includes coincident ordinates. -/
theorem gamma_pair_shell {x e B u v T : ℝ} (hx : 0 < x) (he : e=1 ∨ e = -1)
    (hB : x ≤ B) (hu : B ≤ u) (huv : u ≤ v) (hv : v ≤ 2*B) (hT : 0 < T) (hscale : 3*B ≤ x*T)
    {p s : ℂ} (hp : p.re=1/2) (hs : s.re=1/2) :
    ‖∫ t in u..v, gammaKernel (shellPoint x e t) p * conj (gammaKernel (shellPoint x e t) s)‖ ≤
      16*Real.pi*Real.exp (-(|p.im|+|s.im|)/T)/(1+|s.im-p.im|) := by
  let A := fun t => Real.exp ((p.im+s.im)*(shellPoint x e t).arg)
  let M := max (A u) (A v)
  let C := Complex.Gamma p * conj (Complex.Gamma s)
  have hm := shell_amplitude_monotone hx e (p.im+s.im) u v
  have hA (t : ℝ) (ht : t ∈ Set.Icc u v) : 0 ≤ A t ∧ A t ≤ M := by
    refine ⟨(Real.exp_pos _).le,?_⟩
    rcases hm with h | h
    · exact (h ht (Set.right_mem_Icc.mpr huv) ht.2).trans (le_max_right ..)
    · exact (h (Set.left_mem_Icc.mpr huv) ht ht.1).trans (le_max_left ..)
  have hmain := weighted_log_radius_kernel hx hB hu huv hv (s.im-p.im) A hm hA
  have htmp (t : ℝ) : gammaKernel (shellPoint x e t) p * conj (gammaKernel (shellPoint x e t) s) =
      C*(A t • ((Real.sqrt (x^2+t^2))⁻¹ • logOsc x (s.im-p.im) t)) := by
    let z := shellPoint x e t
    have hz : z ≠ 0 := by intro h; have hh := congrArg Complex.re h; change x = 0 at hh; linarith
    have hlog : Real.log ‖z‖ = logRadius x t := by
      rw [show ‖z‖ = _ from shellPoint_norm he,Real.log_sqrt (by positivity)]
      rfl
    change (Complex.Gamma p*z^(-p))*conj (Complex.Gamma s*z^(-s)) = _
    rw [map_mul,show (Complex.Gamma p*z^(-p))*(conj (Complex.Gamma s)*conj (z^(-s))) =
      C*(z^(-p)*conj (z^(-s))) by dsimp [C]; ring,critical_cpow_pair hz hp hs,hlog,
      show ‖z‖ = _ from shellPoint_norm he]
    rfl
  have hbound (t : ℝ) (ht : t ∈ Set.Icc u v) :
      ‖C‖*A t ≤ 2*Real.pi*Real.exp (-(|p.im|+|s.im|)/T) := by
    let z := shellPoint x e t
    have htp := (hx.trans_le hB).trans_le (hu.trans ht.1)
    have hz : ‖z‖ ≤ z.re*T := by
      apply le_trans (Complex.norm_le_abs_re_add_abs_im z)
      change |x|+|e*t| ≤ x*T
      rcases he with rfl | rfl <;> simp [abs_of_pos hx,abs_of_pos htp] <;> linarith [ht.2]
    have h := mul_le_mul (critical_gamma_angular (z:=z) hx hp hT hz)
      (critical_gamma_angular (z:=z) hx hs hT hz) (by positivity) (by positivity)
    calc
      _ = (‖Complex.Gamma p‖*Real.exp (p.im*z.arg))*(‖Complex.Gamma s‖*Real.exp (s.im*z.arg)) := by
        dsimp only [C,A,z]
        rw [norm_mul,Complex.norm_conj,add_mul,Real.exp_add]
        ring
      _ ≤ _ := h
      _ = _ := by
        rw [show -( |p.im|+|s.im| )/T = -|p.im|/T + -|s.im|/T by ring,Real.exp_add]
        calc
          _ = (Real.sqrt (2*Real.pi))^2*(Real.exp (-|p.im|/T)*Real.exp (-|s.im|/T)) := by ring
          _ = _ := by rw [Real.sq_sqrt (by positivity)]
  have hCM : ‖C‖*M ≤ 2*Real.pi*Real.exp (-(|p.im|+|s.im|)/T) := by
    rcases le_total (A u) (A v) with h | h
    · simpa only [M,max_eq_right h] using hbound v (Set.right_mem_Icc.mpr huv)
    · simpa only [M,max_eq_left h] using hbound u (Set.left_mem_Icc.mpr huv)
  simp_rw [htmp]
  rw [intervalIntegral.integral_const_mul,norm_mul]
  apply (mul_le_mul_of_nonneg_left hmain (norm_nonneg C)).trans
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hCM (by positivity : 0 ≤ 8/(1+|s.im-p.im|))).trans_eq
  ring

private theorem finite_energy_correlation {ι : Type*} (Z : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ Z, Continuous (f i)) {u v : ℝ} :
    (∫ t in u..v, ‖∑ i ∈ Z, f i t‖^2) ≤
      ∑ i ∈ Z, ∑ j ∈ Z, ‖∫ t in u..v, f i t * conj (f j t)‖ := by
  classical
  let F := fun t => ∑ i ∈ Z, f i t
  let g := fun i j t => f i t*conj (f j t)
  have hg (i : ι) (hi : i ∈ Z) (j : ι) (hj : j ∈ Z) : Continuous (g i j) :=
    (hf i hi).mul (Complex.continuous_conj.comp (hf j hj))
  have he : ((∫ t in u..v, ‖F t‖^2 : ℝ):ℂ) =
      ∑ i ∈ Z, ∑ j ∈ Z, ∫ t in u..v, g i j t := by
    rw [← intervalIntegral.integral_ofReal]
    calc
      _ = ∫ t in u..v, ∑ i ∈ Z, ∑ j ∈ Z, g i j t := by
        apply intervalIntegral.integral_congr
        intro t _
        change ((‖F t‖^2:ℝ):ℂ) = ∑ i ∈ Z, ∑ j ∈ Z, g i j t
        rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
        simp only [F,g,map_sum,sum_mul,mul_sum]
        exact sum_comm
      _ = _ := by
        rw [intervalIntegral.integral_finsetSum (f:=fun i t => ∑ j ∈ Z, g i j t) (fun i hi =>
          (continuous_finsetSum _ (fun j hj => hg i hi j hj)).intervalIntegrable _ _)]
        apply sum_congr rfl
        intro i hi
        exact intervalIntegral.integral_finsetSum (fun j hj => (hg i hi j hj).intervalIntegrable _ _)
  have h := norm_sum_le Z (fun i => ∑ j ∈ Z, ∫ t in u..v, g i j t)
  rw [← he,Complex.norm_real,Real.norm_eq_abs] at h
  exact (le_abs_self _).trans (h.trans (sum_le_sum fun i _ => norm_sum_le Z _))

private theorem shell_gamma_continuous {x : ℝ} (hx : 0 < x) (e : ℝ) (p : ℂ) :
    Continuous (fun t => gammaKernel (shellPoint x e t) p) := by
  have hsp : Continuous (shellPoint x e) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_const.prodMk (continuous_const.mul continuous_id))
  apply continuous_const.mul
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (continuousAt_cpow_const (b:= -p) (a:=shellPoint x e t) (Or.inl hx)).comp hsp.continuousAt

/-- The residue part of the smoothed explicit formula on a dyadic shell.
The same bound works for either sign and an arbitrary finite truncation of the zeros. -/
theorem primitive_zero_shell_energy {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2)
    (Z : Finset ℂ) (hZ : ∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0)
    {x e B u v T : ℝ} (hx : 0 < x) (he : e=1 ∨ e = -1) (hB : x ≤ B) (hu : B ≤ u)
    (huv : u ≤ v) (hv : v ≤ 2*B) (hT : 1 ≤ T) (hscale : 3*B ≤ x*T) :
    let A := 10/Real.log (23/22)
    let L := Real.log ((q:ℝ)*(2+2*T))
    (∫ t in u..v, ‖∑ p ∈ Z, (analyticOrderNatAt χ.LFunction p : ℂ)*gammaKernel (shellPoint x e t) p‖^2) ≤
      (16*Real.pi)*(24*Real.exp 1*A^2)*T*(L+2)*(L+1)*(3+Real.log (2+2*T)) := by
  classical
  dsimp only
  let w := fun p => (analyticOrderNatAt χ.LFunction p : ℝ)
  let f := fun p t => (w p:ℂ)*gammaKernel (shellPoint x e t) p
  have hf (p : ℂ) : Continuous (f p) := continuous_const.mul (shell_gamma_continuous hx e p)
  have hpair (p : ℂ) (hp' : p ∈ Z) (s : ℂ) (hs' : s ∈ Z) :
      ‖∫ t in u..v, f p t*conj (f s t)‖ ≤
        (16*Real.pi)*((w p*w s)*Real.exp (-(|p.im|+|s.im|)/T)/(1+|s.im-p.im|)) := by
    let C := ((w p*w s:ℝ):ℂ)
    have heq (t : ℝ) : f p t*conj (f s t) = C*(gammaKernel (shellPoint x e t) p*
        conj (gammaKernel (shellPoint x e t) s)) := by
      simp only [f,C,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
      ring
    simp_rw [heq]
    rw [intervalIntegral.integral_const_mul,norm_mul]
    have hws : 0 ≤ w p*w s := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hwn : ‖C‖ = w p*w s := Complex.norm_of_nonneg hws
    rw [hwn]
    have h := gamma_pair_shell hx he hB hu huv hv (zero_lt_one.trans_le hT) hscale
      (hGRH p (hZ p hp').1 (hZ p hp').2.1 (hZ p hp').2.2)
      (hGRH s (hZ s hs').1 (hZ s hs').2.1 (hZ s hs').2.2)
    apply (mul_le_mul_of_nonneg_left h hws).trans_eq
    ring
  apply (finite_energy_correlation Z f (fun p _ => hf p)).trans
  apply (sum_le_sum fun p hp' => sum_le_sum fun s hs' => hpair p hp' s hs').trans
  simp_rw [← Finset.mul_sum]
  have h := primitive_damped_zero_pairs χ hp hGRH Z hZ hT
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 16*Real.pi)).trans_eq
  ring

private theorem dyadic_integral_bound {f : ℝ → ℝ} (hf : Continuous f) {x Y D : ℝ}
    (hx : 0 < x) (hY : x ≤ Y) (hD : 0 ≤ D)
    (hs : ∀ B v : ℝ, x ≤ B → B ≤ v → v ≤ 2*B → v ≤ Y →
      (∫ t in B..v, f t) ≤ D*(B/x)) :
    (∫ t in x..Y, f t) ≤ 2*D*(Y/x) := by
  have hfull (n : ℕ) : 2^n*x ≤ Y → (∫ t in x..(2^n*x), f t) ≤ D*((2:ℝ)^n-1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have h1 : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
      have hxB : x ≤ 2^n*x := le_mul_of_one_le_left hx.le h1
      have hmul : (2:ℝ)^(n+1)*x = 2*(2^n*x) := by rw [pow_succ]; ring
      rw [hmul] at hn ⊢
      have hBv : 2^n*x ≤ 2*(2^n*x) := by linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals (b:=2^n*x)
        (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
      have hh := hs _ _ hxB hBv le_rfl hn
      rw [mul_div_cancel_right₀ _ hx.ne'] at hh
      rw [pow_succ]
      linarith only [hh,ih (hBv.trans hn)]
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near ((one_le_div hx).2 hY) (by norm_num : (1:ℝ)<2)
  have hlo := (le_div_iff₀ hx).mp hn
  have hhi := (div_lt_iff₀ hx).mp hn'
  have hxB : x ≤ 2^n*x := le_mul_of_one_le_left hx.le (one_le_pow₀ (by norm_num))
  have hv : Y ≤ 2*(2^n*x) := by rw [pow_succ] at hhi; linarith only [hhi]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b:=2^n*x)
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  have hh := hs _ _ hxB hlo hv le_rfl
  rw [mul_div_cancel_right₀ _ hx.ne'] at hh
  have h := mul_le_mul_of_nonneg_left hn hD
  linarith only [hh,hfull n hlo,h,hD]

/-- Sum the dyadic residue estimates from the edge of the central interval to an arbitrary
arc endpoint. The logarithmic loss and the constant are independent of the truncation. -/
theorem primitive_zero_outer_energy {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2)
    (Z : Finset ℂ) (hZ : ∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0)
    {x e Y : ℝ} (hx : 0 < x) (he : e=1 ∨ e = -1) (hY : x ≤ Y) :
    let A := 10/Real.log (23/22)
    let L := Real.log ((q:ℝ)*(2+6*(Y/x)))
    (∫ t in x..Y, ‖∑ p ∈ Z, (analyticOrderNatAt χ.LFunction p : ℂ)*gammaKernel (shellPoint x e t) p‖^2) ≤
      (6*(16*Real.pi)*(24*Real.exp 1*A^2))*(Y/x)*(L+3)^3 := by
  classical
  dsimp only
  let A := 10/Real.log (23/22)
  let K := (16*Real.pi)*(24*Real.exp 1*A^2)
  let L := Real.log ((q:ℝ)*(2+6*(Y/x)))
  let f := fun t => ‖∑ p ∈ Z, (analyticOrderNatAt χ.LFunction p : ℂ)*gammaKernel (shellPoint x e t) p‖^2
  have hf : Continuous f := (continuous_finsetSum _ (fun p _ => continuous_const.mul
    (shell_gamma_continuous hx e p))).norm.pow 2
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hQ := (one_le_div hx).2 hY
  have hL : 0 ≤ L := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have h := dyadic_integral_bound (f:=f) (D:=3*K*(L+3)^3) hf hx hY (by positivity) (by
    intro B v hB hv hv' hvY
    let T := 3*(B/x)
    have hB' := (one_le_div hx).2 hB
    have hT : 1 ≤ T := by dsimp [T]; linarith
    have hscale : 3*B ≤ x*T := by dsimp [T]; field_simp; rfl
    have ht := primitive_zero_shell_energy χ hp hGRH Z hZ hx he hB le_rfl hv hv' hT hscale
    let L' := Real.log ((q:ℝ)*(2+2*T))
    have hBv : B/x ≤ Y/x := div_le_div_of_nonneg_right (hv.trans hvY) hx.le
    have ht' : 2+2*T ≤ 2+6*(Y/x) := by dsimp [T]; linarith
    have hLl : L' ≤ L := Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg q))
    have hsmall : Real.log (2+2*T) ≤ L' := Real.log_le_log (by linarith)
      (le_mul_of_one_le_left (by linarith) hq)
    have hpos : 0 ≤ Real.log (2+2*T) := Real.log_nonneg (by linarith)
    have hLl' := hpos.trans hsmall
    change (∫ t in B..v, f t) ≤ K*T*(L'+2)*(L'+1)*(3+Real.log (2+2*T)) at ht
    apply ht.trans
    calc
      _ ≤ K*T*(L+3)*(L+3)*(L+3) := by
        have h1 : K*T*(L'+2) ≤ K*T*(L+3) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h2 := mul_le_mul h1 (show L'+1 ≤ L+3 by linarith) (by linarith) (by positivity)
        exact mul_le_mul h2 (by linarith) (by linarith) (by positivity)
      _ = _ := by dsimp [T]; ring)
  apply h.trans_eq
  dsimp only [A,K,L]
  ring

private theorem residue_half_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      (∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2) →
      ∀ Z : Finset ℂ, (∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0) →
      ∀ x e Y : ℝ, 0 < x → (e=1 ∨ e = -1) → x ≤ Y →
      (∫ t in 0..Y, ‖∑ p ∈ Z, (analyticOrderNatAt χ.LFunction p : ℂ)*gammaKernel (shellPoint x e t) p‖^2) ≤
        C*(Y/x)*(Real.log ((q:ℝ)*(2+6*(Y/x)))+3)^3 := by
  classical
  let A := 10/Real.log (23/22)
  let S := 6*A*Real.sqrt (2*Real.pi)
  let K := 6*(16*Real.pi)*(24*Real.exp 1*A^2)
  have hA : 0 < A := by dsimp [A]; positivity [Real.log_pos (by norm_num : (1:ℝ)<23/22)]
  have hS : 0 < S := by dsimp [S]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨(2*S)^2+K,by positivity,?_⟩
  intro q _ χ hp hGRH Z hZ x e Y hx he hY
  let L := Real.log ((q:ℝ)*(2+6*(Y/x)))+3
  let f := fun t => ‖∑ p ∈ Z, (analyticOrderNatAt χ.LFunction p : ℂ)*gammaKernel (shellPoint x e t) p‖^2
  have hf : Continuous f := (continuous_finsetSum _ (fun p _ => continuous_const.mul
    (shell_gamma_continuous hx e p))).norm.pow 2
  have hQ := (one_le_div hx).2 hY
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hl := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith : 1 ≤ 2+6*(Y/x)))
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hpt (t : ℝ) (ht : t ∈ Set.Icc 0 x) : f t ≤ (2*S)^2*x⁻¹*L^2 := by
    let z := shellPoint x e t
    have hxn : x ≤ ‖z‖ := Complex.re_le_norm z
    have hnx : ‖z‖ ≤ 2*x := by
      apply (Complex.norm_le_abs_re_add_abs_im z).trans
      change |x|+|e*t| ≤ 2*x
      rcases he with rfl|rfl <;> simp [abs_of_pos hx,abs_of_nonneg ht.1] <;> linarith [ht.2]
    have hT : ‖z‖/x ≤ 2 := (div_le_iff₀ hx).2 hnx
    have hpow := Real.rpow_le_rpow_of_nonpos hx hxn (by norm_num : (-(1/2):ℝ) ≤ 0)
    have hlog : Real.log ((q:ℝ)*(2+‖z‖/x))+2 ≤ L := by
      have h := Real.log_le_log (by positivity : 0 < (q:ℝ)*(2+‖z‖/x))
        (mul_le_mul_of_nonneg_left (show 2+‖z‖/x ≤ 2+6*(Y/x) by linarith) (Nat.cast_nonneg q))
      dsimp [L]; linarith
    have hlog0 := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq
      (by linarith [(one_le_div hx).2 hxn] : 1 ≤ 2+‖z‖/x))
    have ht' := primitive_gamma_zero_sum_bound χ hp hGRH (z:=z) hx Z hZ
    change ‖∑ p ∈ Z, (analyticOrderNatAt χ.LFunction p : ℂ)*gammaKernel z p‖ ≤
      S*(‖z‖^(-(1/2):ℝ)*(‖z‖/x))*(Real.log ((q:ℝ)*(2+‖z‖/x))+2) at ht'
    have hh : ‖∑ p ∈ Z, (analyticOrderNatAt χ.LFunction p : ℂ)*gammaKernel z p‖ ≤
        S*(x^(-(1/2):ℝ)*2)*L := ht'.trans (mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul hpow hT (by positivity) (by positivity)) hS.le) hlog (by linarith) (by positivity))
    apply (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq
    have hsq : (x^(-(1/2):ℝ))^2 = x⁻¹ := by
      rw [← Real.rpow_mul_natCast hx.le]
      norm_num
      exact Real.rpow_neg_one x
    ring_nf at hsq ⊢
    rw [hsq]
  have hcore := intervalIntegral.integral_mono_on (μ:=volume) hx.le (hf.intervalIntegrable _ _)
    (intervalIntegrable_const (b:=x)) hpt
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hcore
  have hcenter : (∫ t in 0..x, f t) ≤ (2*S)^2*L^2 := by
    apply hcore.trans_eq
    field_simp
  have htail := primitive_zero_outer_energy χ hp hGRH Z hZ hx he hY
  change (∫ t in x..Y, f t) ≤ K*(Y/x)*L^3 at htail
  have hbig : (2*S)^2*L^2 ≤ (2*S)^2*((Y/x)*L^3) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    calc
      L^2 ≤ L^3 := by nlinarith only [mul_le_mul_of_nonneg_left hL (sq_nonneg L)]
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hQ
  change (∫ t in 0..Y, f t) ≤ ((2*S)^2+K)*(Y/x)*L^3
  rw [← intervalIntegral.integral_add_adjacent_intervals (b:=x) (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  apply (add_le_add (hcenter.trans hbig) htail).trans_eq
  ring

/-- Convert a common bound on both signed rays to the integral in the
additive-frequency variable. This change of variables applies equally to the
finite residue sum and the left contour integral. -/
private theorem symmetric_arc_energy (q : ℕ) (X d C : ℝ) (w : ℂ → ℂ)
    (hc : Continuous (fun t => w (shellPoint X⁻¹ (-1) t)))
    (hh : ∀ e : ℝ, e = 1 ∨ e = -1 →
      (∫ t in 0..(2*Real.pi*d), ‖w (shellPoint X⁻¹ e t)‖^2) ≤
        C*((2*Real.pi*d)/X⁻¹)*(Real.log ((q:ℝ)*(2+6*((2*Real.pi*d)/X⁻¹)))+3)^3) :
    (∫ b in -d..d, ‖w (laplaceParam X b)‖^2) ≤
      2*C*(X*d)*(Real.log ((q:ℝ)*(2+12*Real.pi*(X*d)))+3)^3 := by
  let k := 2*Real.pi
  let f := fun b => ‖w (laplaceParam X b)‖^2
  let F := fun e t => ‖w (shellPoint X⁻¹ e t)‖^2
  let L := Real.log ((q:ℝ)*(2+12*Real.pi*(X*d)))+3
  have hk : 0 < k := mul_pos (by norm_num) Real.pi_pos
  have hsym (e : ℝ) (he : e=1 ∨ e= -1) : (∫ b in 0..d, F e (k*b)) ≤ C*(X*d)*L^3 := by
    rw [intervalIntegral.integral_comp_mul_left (F e) hk.ne', mul_zero, smul_eq_mul]
    apply (mul_le_mul_of_nonneg_left (hh e he) (inv_nonneg.mpr hk.le)).trans_eq
    have hlog : Real.log ((q:ℝ)*(2+6*((2*Real.pi*d)/X⁻¹)))+3 = L := by
      simp only [L, div_inv_eq_mul]
      congr 2; ring
    rw [hlog, div_inv_eq_mul]
    field_simp
    ring
  have hpos (b : ℝ) : laplaceParam X b = shellPoint X⁻¹ (-1) (k*b) := by
    apply Complex.ext <;> simp [laplaceParam,shellPoint,k,Complex.mul_re,Complex.mul_im]
  have hneg (b : ℝ) : laplaceParam X (-b) = shellPoint X⁻¹ 1 (k*b) := by
    apply Complex.ext <;> simp [laplaceParam,shellPoint,k,Complex.mul_re,Complex.mul_im]
  have hf : f = fun b => F (-1) (k*b) := by funext b; simp only [f,F,hpos]
  have hcont : Continuous f := hf ▸ (hc.norm.pow 2).comp (continuous_const.mul continuous_id)
  have hleft : (∫ b in -d..0, f b) ≤ C*(X*d)*L^3 := by
    rw [← neg_zero, ← intervalIntegral.integral_comp_neg (a:=0) (b:=d) f]
    simpa only [f,F,hneg] using hsym 1 (Or.inl rfl)
  have hright : (∫ b in 0..d, f b) ≤ C*(X*d)*L^3 := by rw [hf]; exact hsym (-1) (Or.inr rfl)
  change (∫ b in -d..d, f b) ≤ 2*C*(X*d)*L^3
  rw [← intervalIntegral.integral_add_adjacent_intervals (b:=0)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  linarith only [hleft,hright]

/-- The full symmetric arc in the original additive-frequency normalization.
This is the entire finite zero-residue contribution to the primitive mean square. -/
theorem primitive_residue_arc_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      (∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2) →
      ∀ Z : Finset ℂ, (∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0) →
      ∀ X d : ℝ, 0 < X → X⁻¹ ≤ d →
      (∫ b in -d..d, ‖∑ p ∈ Z, (analyticOrderNatAt χ.LFunction p : ℂ)*gammaKernel (laplaceParam X b) p‖^2) ≤
        C*(X*d)*(Real.log ((q:ℝ)*(2+12*Real.pi*(X*d)))+3)^3 := by
  classical
  obtain ⟨C,hC,h⟩ := residue_half_energy
  refine ⟨2*C,by positivity,?_⟩
  intro q _ χ hp hGRH Z hZ X d hx hd
  have hx' := inv_pos.mpr hx
  have hY : X⁻¹ ≤ 2*Real.pi*d :=
    hd.trans (le_mul_of_one_le_left (hx'.le.trans hd) (by linarith [Real.pi_gt_three]))
  apply symmetric_arc_energy q X d C (fun z => ∑ p ∈ Z,
    (analyticOrderNatAt χ.LFunction p : ℂ)*gammaKernel z p)
  · exact continuous_finsetSum _ (fun p _ => continuous_const.mul (shell_gamma_continuous hx' (-1) p))
  · intro e he
    exact h q χ hp hGRH Z hZ X⁻¹ e _ hx' he hY

/-- Residues of all nontrivial zeros through the given ordinate, with analytic multiplicity. -/
noncomputable def truncatedResidue {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (X : ℝ) (n : ℕ) (b : ℝ) : ℂ :=
  ∑ p ∈ (GoldbachDensityProgression.finite_character_zeros_in_window χ 0 n).toFinset,
    (analyticOrderNatAt χ.LFunction p : ℂ)*gammaKernel (laplaceParam X b) p

private theorem truncatedResidue_continuous {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X : ℝ} (hx : 0 < X) (n : ℕ) : Continuous (truncatedResidue χ X n) := by
  unfold truncatedResidue
  apply continuous_finsetSum
  intro p _
  apply continuous_const.mul
  have heq (b : ℝ) : laplaceParam X b = shellPoint X⁻¹ (-1) (2*Real.pi*b) := by
    apply Complex.ext <;> simp [laplaceParam,shellPoint,Complex.mul_re,Complex.mul_im]
  simp_rw [heq]
  exact (shell_gamma_continuous (inv_pos.mpr hx) (-1) p).comp (continuous_const.mul continuous_id)

private theorem arc_log_budget {X q R : ℕ} [NeZero q] {C : ℝ} (hC : 0 ≤ C) (hX : 50≤X)
    (hqX : q≤X) (hR : 0<R) (hlog : Real.log (X:ℝ)^3 ≤ (X:ℝ)^(1/400:ℝ)) :
    C*((X:ℝ)*(R:ℝ)⁻¹)*(Real.log ((q:ℝ)*(2+12*Real.pi*((X:ℝ)*(R:ℝ)⁻¹)))+3)^3 ≤
      216*C*(X:ℝ)^(1+1/400:ℝ)*(R:ℝ)⁻¹ := by
  have hx50 : (50:ℝ) ≤ X := by exact_mod_cast hX
  have hx : (0:ℝ) < X := by linarith
  have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hr' : (0:ℝ) < R := by linarith
  let d := (R:ℝ)⁻¹
  have hd : 0 < d := inv_pos.mpr hr'
  have hd' : d ≤ 1 := (inv_le_one₀ hr').2 hr
  let L := Real.log ((q:ℝ)*(2+12*Real.pi*((X:ℝ)*d)))+3
  have hl : 1 ≤ Real.log (X:ℝ) := (Real.le_log_iff_exp_le hx).2 (by linarith [Real.exp_one_lt_d9])
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hp' : 0 ≤ Real.log ((q:ℝ)*(2+12*Real.pi*((X:ℝ)*d))) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith [show 0 ≤ 12*Real.pi*((X:ℝ)*d) by positivity]))
  have hsize : (q:ℝ)*(2+12*Real.pi*((X:ℝ)*d)) ≤ (X:ℝ)^3 := by
    have hxd := mul_le_of_le_one_right hx.le hd'
    have hpx := mul_le_mul (show 12*Real.pi ≤ 48 by linarith [Real.pi_lt_four]) hxd
      (mul_nonneg hx.le hd.le) (by norm_num)
    have h₂ : 2+12*Real.pi*((X:ℝ)*d) ≤ (X:ℝ)^2 := by
      nlinarith only [hpx,hx50,mul_nonneg (show 0 ≤ (X:ℝ)-50 by linarith) hx.le]
    calc
      _ ≤ (X:ℝ)*(X:ℝ)^2 := mul_le_mul (Nat.cast_le.mpr hqX) h₂ (by positivity) hx.le
      _ = _ := by ring
  have hlog' := Real.log_le_log (by positivity) hsize
  rw [Real.log_pow] at hlog'
  norm_num at hlog'
  have hcube := pow_le_pow_left₀ (show 0 ≤ L by dsimp [L]; linarith)
    (show L ≤ 6*Real.log (X:ℝ) by unfold L; linarith only [hlog',hl]) 3
  rw [mul_pow] at hcube
  calc
    _ ≤ C*((X:ℝ)*d)*(6^3*(X:ℝ)^(1/400:ℝ)) := mul_le_mul_of_nonneg_left
      (hcube.trans (mul_le_mul_of_nonneg_left hlog (by norm_num))) (by positivity)
    _ = _ := by rw [Real.rpow_add hx,Real.rpow_one]; dsimp [d]; ring

/-- At the required scales the genuine residue part alone satisfies the polynomial-loss budget. -/
theorem truncated_residue_budget :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → (∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2) →
      q ≤ X → ∀ R : ℕ, 0 < R → R ≤ X → ∀ n : ℕ,
      (∫ b in -(R:ℝ)⁻¹..(R:ℝ)⁻¹, ‖truncatedResidue χ X n b‖^2) ≤
        C*(X:ℝ)^(1+1/400:ℝ)*(R:ℝ)⁻¹ := by
  obtain ⟨C,hC,h⟩ := primitive_residue_arc_energy
  refine ⟨216*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (50:ℕ), log_power_cap 3 (by norm_num : (0:ℝ) < 1/400)] with X hX hlog
  intro q _ χ hp hGRH hqX R hR hRX n
  let Z := (GoldbachDensityProgression.finite_character_zeros_in_window χ 0 n).toFinset
  have hZ (p : ℂ) (hp : p ∈ Z) : 0 < p.re ∧ p.re < 1 ∧ χ.LFunction p = 0 := by
    obtain ⟨h₀,h₁,_,hL⟩ := (GoldbachDensityProgression.finite_character_zeros_in_window χ 0 n).mem_toFinset.mp hp
    exact ⟨h₀,h₁,hL⟩
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0<X by omega)
  have hr : (0:ℝ) < R := by exact_mod_cast hR
  have hdX := inv_anti₀ hr (Nat.cast_le.mpr hRX : (R:ℝ)≤X)
  have hh := h q χ hp hGRH Z hZ X (R:ℝ)⁻¹ hx hdX
  exact hh.trans (arc_log_budget hC.le hX hqX hR hlog)

private theorem quarter_shift_ratio {s : ℂ} (hs : s.re=1/4) :
    ‖Complex.Gamma s/Complex.Gamma (s+((1/4:ℝ):ℂ))‖ ≤ Real.Gamma (1/4)/Real.Gamma (1/2) := by
  have hh : (s+((1/4:ℝ):ℂ)).re=1/2 := by simp [hs]; norm_num
  have hn := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (s:=s+((1/4:ℝ):ℂ)) (by rw [hh]; norm_num))
  rw [norm_div,div_le_div_iff₀ hn (Real.Gamma_pos_of_pos (by norm_num))]
  have h := gamma_norm_shift_le s (1/4) (by rw [hs]; norm_num) (by norm_num)
  rwa [hs,show (1/4:ℝ)+1/4 = 1/2 by norm_num] at h

/-- The same frequency saving on the left vertical contour, with the extra
square root of the shell radius arising from its real part one quarter. -/
theorem quarter_gamma_pair_shell {x e B u v T : ℝ} (hx : 0 < x) (he : e=1 ∨ e = -1)
    (hB : x ≤ B) (hu : B ≤ u) (huv : u ≤ v) (hv : v ≤ 2*B) (hT : 0 < T) (hscale : 3*B ≤ x*T)
    {p s : ℂ} (hp : p.re=1/4) (hs : s.re=1/4) :
    ‖∫ t in u..v, gammaKernel (shellPoint x e t) p * conj (gammaKernel (shellPoint x e t) s)‖ ≤
      (Real.Gamma (1/4)/Real.Gamma (1/2))^2 * Real.sqrt (3*B) *
      (16*Real.pi*Real.exp (-(|p.im|+|s.im|)/T)/(1+|s.im-p.im|)) := by
  let a : ℂ := ((1/4:ℝ):ℂ)
  let P := p+a
  let S := s+a
  let z := shellPoint x e
  let w := fun t => Real.sqrt ‖z t‖
  let F := fun t => gammaKernel (z t) P*conj (gammaKernel (z t) S)
  let c := fun s : ℂ => Complex.Gamma s/Complex.Gamma (s+a)
  let C := c p*conj (c s)
  let D := Real.Gamma (1/4)/Real.Gamma (1/2)
  have hP : P.re=1/2 := by simp [P,a,hp]; norm_num
  have hS : S.re=1/2 := by simp [S,a,hs]; norm_num
  have hC : ‖C‖ ≤ D^2 := by
    rw [show ‖C‖ = ‖c p‖*‖c s‖ by simp [C],sq]
    exact mul_le_mul (quarter_shift_ratio hp) (quarter_shift_ratio hs) (norm_nonneg _)
      (div_nonneg (Real.Gamma_pos_of_pos (by norm_num)).le (Real.Gamma_pos_of_pos (by norm_num)).le)
  have ht0 (t : ℝ) (ht : t ∈ Set.Icc u v) : 0 < t := (hx.trans_le hB).trans_le (hu.trans ht.1)
  have hm : MonotoneOn w (Set.Icc u v) := by
    intro t ht b hb htb
    apply Real.sqrt_le_sqrt
    rw [show ‖z t‖ = _ from shellPoint_norm he,show ‖z b‖ = _ from shellPoint_norm he]
    exact Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ (ht0 t ht).le htb 2) _)
  have hw : w v ≤ Real.sqrt (3*B) := by
    apply Real.sqrt_le_sqrt
    apply (Complex.norm_le_abs_re_add_abs_im (z v)).trans
    change |x|+|e*v| ≤ 3*B
    have hv₀ := ht0 v (Set.right_mem_Icc.mpr huv)
    rcases he with rfl|rfl <;> simp [abs_of_pos hx,abs_of_pos hv₀] <;> linarith
  have heq (t : ℝ) : gammaKernel (z t) p*conj (gammaKernel (z t) s) = C*(w t • F t) := by
    have hz : z t ≠ 0 := by intro h; have hh := congrArg Complex.re h; change x=0 at hh; linarith
    have hk (r : ℂ) (hr : r.re=1/4) : gammaKernel (z t) r = c r*((z t)^a)*gammaKernel (z t) (r+a) := by
      have hh : 0 < (r+a).re := by simp [a,hr]
      have hg := Complex.Gamma_ne_zero_of_re_pos hh
      unfold gammaKernel c
      rw [show Complex.Gamma r/Complex.Gamma (r+a)*(z t)^a*(Complex.Gamma (r+a)*(z t)^(-(r+a))) =
        (Complex.Gamma r/Complex.Gamma (r+a)*Complex.Gamma (r+a))*((z t)^a*(z t)^(-(r+a))) by ring,
        div_mul_cancel₀ _ hg,← Complex.cpow_add _ _ hz,show a+ -(r+a) = -r by ring]
    have hnorm : ((z t)^a)*conj ((z t)^a) = (w t:ℂ) := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
      congr 1
      rw [show ‖(z t)^a‖ = ‖z t‖^(1/4:ℝ) from Complex.norm_cpow_real _ _,
        ← Real.rpow_mul_natCast (norm_nonneg _),show (1/4:ℝ)*(2:ℕ) = 1/2 by norm_num,
        ← Real.sqrt_eq_rpow]
    rw [hk p hp,hk s hs]
    simp only [map_mul]
    change _ = (c p*conj (c s))*((w t:ℂ)*(gammaKernel (z t) (p+a)*conj (gammaKernel (z t) (s+a))))
    rw [← hnorm]
    ring
  have hF : Continuous F := (shell_gamma_continuous hx e P).mul
    (Complex.continuous_conj.comp (shell_gamma_continuous hx e S))
  obtain ⟨b,hb,h⟩ := exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_monotoneOn (f:=w) (g:=F)
    huv (Real.sqrt_nonneg _) hm (hF.intervalIntegrable u v)
  have hi := gamma_pair_shell hx he hB (hu.trans hb.1) hb.2 hv hT hscale hP hS
  have hpim : P.im = p.im := by simp [P,a]
  have hsim : S.im = s.im := by simp [S,a]
  rw [hpim,hsim] at hi
  change ‖∫ t in u..v, gammaKernel (z t) p*conj (gammaKernel (z t) s)‖ ≤ _
  simp_rw [heq]
  rw [intervalIntegral.integral_const_mul,norm_mul,mul_assoc]
  exact mul_le_mul hC (h.trans (mul_le_mul hw hi (norm_nonneg _) (Real.sqrt_nonneg _)))
    (norm_nonneg _) (sq_nonneg _)

/-- Pairwise shell estimate for the full integrand on the left edge of the
explicit-formula contour, including both logarithmic derivatives. -/
theorem left_contour_pair_shell {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2)
    {x e B u v T : ℝ} (hx : 0 < x) (he : e=1 ∨ e = -1) (hB : x ≤ B) (hu : B ≤ u)
    (huv : u ≤ v) (hv : v ≤ 2*B) (hT : 0 < T) (hscale : 3*B ≤ x*T) (r s : ℝ) :
    ‖∫ t in u..v, twistIntegrand χ (shellPoint x e t) (vertical (1/4) r) *
      conj (twistIntegrand χ (shellPoint x e t) (vertical (1/4) s))‖ ≤
      (GoldbachDensityProgression.contourLogDerivBound*Real.log ((q:ℝ)*(2+|r|)))*
      (GoldbachDensityProgression.contourLogDerivBound*Real.log ((q:ℝ)*(2+|s|))) *
      ((Real.Gamma (1/4)/Real.Gamma (1/2))^2 * Real.sqrt (3*B) *
        (16*Real.pi*Real.exp (-(|r|+|s|)/T)/(1+|s-r|))) := by
  let p := vertical (1/4) r
  let p' := vertical (1/4) s
  let C := (-logDeriv χ.LFunction p)*conj (-logDeriv χ.LFunction p')
  have hre : p.re = 1/4 := by simp [p,vertical]
  have hre' : p'.re = 1/4 := by simp [p',vertical]
  have hg := quarter_gamma_pair_shell hx he hB hu huv hv hT hscale hre hre'
  have hr' := GoldbachDensityProgression.primitive_logDeriv_left χ hp p hre hGRH
  have hs' := GoldbachDensityProgression.primitive_logDeriv_left χ hp p' hre' hGRH
  have him : p.im = r := by simp [p,vertical]
  have him' : p'.im = s := by simp [p',vertical]
  rw [him,him'] at hg
  rw [him] at hr'
  rw [him'] at hs'
  have hC : ‖C‖ ≤ (GoldbachDensityProgression.contourLogDerivBound*Real.log ((q:ℝ)*(2+|r|)))*
      (GoldbachDensityProgression.contourLogDerivBound*Real.log ((q:ℝ)*(2+|s|))) := by
    dsimp only [C]
    rw [norm_mul,Complex.norm_conj,norm_neg,norm_neg]
    exact mul_le_mul hr' hs' (norm_nonneg _) ((norm_nonneg _).trans hr')
  have hfactor (t : ℝ) : twistIntegrand χ (shellPoint x e t) p * conj (twistIntegrand χ (shellPoint x e t) p') =
      C*(gammaKernel (shellPoint x e t) p*conj (gammaKernel (shellPoint x e t) p')) := by
    simp only [twistIntegrand,map_mul,C]
    ring
  change ‖∫ t in u..v, twistIntegrand χ (shellPoint x e t) p*conj (twistIntegrand χ (shellPoint x e t) p')‖ ≤ _
  simp_rw [hfactor]
  rw [intervalIntegral.integral_const_mul,norm_mul]
  exact mul_le_mul hC hg (norm_nonneg _) ((norm_nonneg _).trans hC)

open GoldbachDensity GoldbachDensityProgression GoldbachDensityCircle GoldbachDensityTransfer Finset Filter MeasureTheory Set
open scoped ComplexConjugate Topology Interval

private theorem exp_abs_integrable {A : ℝ} (hA : 0<A) :
    Integrable (fun t : ℝ => Real.exp (-|t|/A)) ∧ (∫ t : ℝ, Real.exp (-|t|/A)) = 2*A := by
  have h := damped_abs_mass (T:=A/2) (by positivity)
  rw [show 2*(A/2) = A by ring,show 4*(A/2) = 2*A by ring] at h
  refine ⟨?_,h⟩
  by_contra hn
  rw [integral_undef hn] at h
  linarith

private theorem abs_row_kernel {A a b : ℝ} (hA : 0<A) (hab : a≤b) (r : ℝ) :
    (∫ s in a..b, Real.exp (-|s-r|/A)/(1+|s-r|)) ≤ 2*Real.log (1+A)+2 := by
  let g := fun t : ℝ => (1+|t|)⁻¹
  let f := fun t : ℝ => Real.exp (-|t|/A)/(1+|t|)
  let h := fun t : ℝ => (Ioc (-A) A).indicator g t + A⁻¹*Real.exp (-|t|/A)
  have hg : Continuous g := (continuous_const.add continuous_abs).inv₀ fun t => by change 1+|t| ≠ 0; linarith [abs_nonneg t]
  have hf : Continuous f := by
    unfold f
    exact (Real.continuous_exp.comp (continuous_abs.neg.div_const A)).div (continuous_const.add continuous_abs) (fun t => by change 1+|t| ≠ 0; linarith [abs_nonneg t])
  have hi := ((hg.intervalIntegrable (μ:=volume) (-A) A).1).integrable_indicator measurableSet_Ioc
  obtain ⟨hd,hm⟩ := exp_abs_integrable hA
  have hh : Integrable h := hi.add (hd.const_mul _)
  have hp (t : ℝ) : f t ≤ h t := by
    by_cases ht : t ∈ Ioc (-A) A
    · simp only [h,indicator_of_mem ht]
      have he : Real.exp (-|t|/A) ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg t)) hA.le)
      apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hA.le) (Real.exp_pos _).le))
      change Real.exp (-|t|/A)/(1+|t|) ≤ (1+|t|)⁻¹
      rw [← one_div]
      exact div_le_div_of_nonneg_right he (by positivity)
    · simp only [h,indicator_of_notMem ht,zero_add]
      have ht' : A ≤ |t| := by
        by_contra! hlt
        exact ht ⟨(abs_lt.mp hlt).1,(abs_lt.mp hlt).2.le⟩
      rw [mul_comm A⁻¹,← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le hA (by linarith)
  have hpos : (∫ t in 0..A, g t) = Real.log (1+A) := by
    calc
      _ = ∫ t in 0..A, (1+t)⁻¹ := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hA.le] at ht
        simp only [g,abs_of_nonneg ht.1]
      _ = ∫ t in 1..1+A, t⁻¹ := by
        simpa only [add_zero] using intervalIntegral.integral_comp_add_left (a:=0) (b:=A) (fun t : ℝ => t⁻¹) 1
      _ = _ := by rw [integral_inv_of_pos (by norm_num) (by positivity),div_one]
  have hneg := intervalIntegral.integral_comp_neg (a:=0) (b:=A) g
  simp only [g,abs_neg,neg_zero] at hneg
  have hm' : (∫ t in -A..A, g t) = 2*Real.log (1+A) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b:=0) (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    change (∫ t in -A..0, (1+|t|)⁻¹) + _ = _
    rw [← hneg]
    change (∫ t in 0..A, g t) + (∫ t in 0..A, g t) = _
    rw [hpos]; ring
  change (∫ s in a..b, f (s-r)) ≤ _
  rw [intervalIntegral.integral_comp_sub_right]
  apply (intervalIntegral.integral_mono_on (sub_le_sub_right hab r) (hf.intervalIntegrable _ _)
    hh.intervalIntegrable (fun t _ => hp t)).trans
  rw [intervalIntegral.integral_of_le (sub_le_sub_right hab r)]
  have hnon : 0 ≤ᵐ[volume] h := Eventually.of_forall fun t =>
    (div_nonneg (Real.exp_pos _).le (by positivity) : 0 ≤ f t).trans (hp t)
  apply (setIntegral_le_integral hh hnon).trans_eq
  change (∫ t : ℝ, (Ioc (-A) A).indicator g t + A⁻¹*Real.exp (-|t|/A)) = _
  rw [integral_add hi (hd.const_mul _),integral_indicator measurableSet_Ioc,integral_const_mul,hm,
    ← intervalIntegral.integral_of_le (by linarith : -A ≤ A),hm']
  field_simp

noncomputable def spectralWeight (q T r s : ℝ) : ℝ :=
  Real.log (q*(2+|r|))*Real.log (q*(2+|s|))*Real.exp (-(|r|+|s|)/T)/(1+|s-r|)

theorem spectral_cont {q T : ℝ} (hq : 1≤q) :
    Continuous (fun p : ℝ × ℝ => spectralWeight q T p.1 p.2) := by
  have hq' : 0<q := by linarith
  unfold spectralWeight
  fun_prop (disch := (intros; positivity))

set_option maxHeartbeats 1200000 in
/-- Integral of the continuous two-ordinate majorant, uniformly over the spectral cutoff. -/
theorem double_spectral_mass {q T l h : ℝ} (hq : 1≤q) (hT : 1≤T) (hlh : l≤h) :
    (∫ r in l..h, ∫ s in l..h, spectralWeight q T r s) ≤
      8*T*(Real.log (q*(2+T))+2)^2*(2*Real.log (1+4*T)+2) := by
  let L := Real.log (q*(2+T))+2
  let H := 2*Real.log (1+4*T)+2
  have hT₀ : 0<T := by linarith
  have hq₀ : 0<q := by linarith
  have hL : 0≤L := by dsimp [L]; linarith [Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith : 1≤2+T))]
  have hH : 0≤H := by dsimp [H]; linarith [Real.log_nonneg (by linarith : 1≤1+4*T)]
  have hlog (r : ℝ) : 0 ≤ Real.log (q*(2+|r|)) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith [abs_nonneg r]))
  let W := fun r : ℝ => Real.exp (-|r|/(4*T))
  have hW : Continuous W := by dsimp [W]; fun_prop
  have hpoint (r s : ℝ) : spectralWeight q T r s ≤ (L^2*W r)*(W (s-r)/(1+|s-r|)) := by
    have hh := mul_le_mul (laplace_log_damp hq hT (abs_nonneg r)) (laplace_log_damp hq hT (abs_nonneg s))
      (mul_nonneg (hlog s) (Real.exp_pos _).le) (mul_nonneg hL (Real.exp_pos _).le)
    have hangle : Real.exp (-|r|/(2*T))*Real.exp (-|s|/(2*T)) ≤ W r*W (s-r) := by
      dsimp only [W]
      rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      rw [show -|r|/(2*T)+ -|s|/(2*T) = (-2*|r|-2*|s|)/(4*T) by ring,
        show -|r|/(4*T)+ -|s-r|/(4*T) = (-|r|-|s-r|)/(4*T) by ring]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [abs_sub s r,abs_nonneg s]
    have hnum : Real.log (q*(2+|r|))*Real.log (q*(2+|s|))*Real.exp (-(|r|+|s|)/T) ≤
        L^2*(W r*W (s-r)) := by
      calc
        _ = (Real.log (q*(2+|r|))*Real.exp (-|r|/T))*(Real.log (q*(2+|s|))*Real.exp (-|s|/T)) := by
          rw [show -(|r|+|s|)/T = -|r|/T + -|s|/T by ring,Real.exp_add]; ring
        _ ≤ _ := hh
        _ = L^2*(Real.exp (-|r|/(2*T))*Real.exp (-|s|/(2*T))) := by dsimp only [L]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hangle (sq_nonneg L)
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by ring)
  have hinner (r : ℝ) : (∫ s in l..h, spectralWeight q T r s) ≤ (L^2*W r)*H := by
    have h1 : Continuous (fun s : ℝ => spectralWeight q T r s) :=
      Continuous.comp (f:=fun s : ℝ => (r,s)) (g:=fun p : ℝ×ℝ => spectralWeight q T p.1 p.2)
        (spectral_cont (T:=T) hq) (continuous_const.prodMk continuous_id)
    have h2 : Continuous (fun s => W (s-r)/(1+|s-r|)) := by unfold W; fun_prop (disch := (intros; positivity))
    calc
      _ ≤ ∫ s in l..h, (L^2*W r)*(W (s-r)/(1+|s-r|)) :=
        intervalIntegral.integral_mono_on hlh (h1.intervalIntegrable _ _)
          ((continuous_const.mul h2).intervalIntegrable _ _) (fun s _ => hpoint r s)
      _ = (L^2*W r)*(∫ s in l..h, W (s-r)/(1+|s-r|)) := intervalIntegral.integral_const_mul ..
      _ ≤ _ := mul_le_mul_of_nonneg_left (abs_row_kernel (A:=4*T) (by positivity) hlh r)
        (mul_nonneg (sq_nonneg L) (Real.exp_pos _).le)
  have hmain : Continuous (fun r => ∫ s in l..h, spectralWeight q T r s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (spectral_cont (T:=T) hq) l h
  have hright : Continuous (fun r => L^2*W r*H) := (continuous_const.mul hW).mul continuous_const
  have hmono := intervalIntegral.integral_mono_on (μ:=volume) hlh (hmain.intervalIntegrable _ _)
    (hright.intervalIntegrable _ _) (fun r _ => hinner r)
  have hmass : (∫ r in l..h, W r) ≤ 8*T := by
    obtain ⟨hI,hm⟩ := exp_abs_integrable (A:=4*T) (by positivity)
    rw [intervalIntegral.integral_of_le hlh]
    apply (setIntegral_le_integral hI (Eventually.of_forall fun r => (Real.exp_pos _).le)).trans
    rw [hm]; linarith
  apply hmono.trans
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]
  calc
    _ ≤ (L^2*(8*T))*H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass (sq_nonneg L)) hH
    _ = _ := by dsimp only [L,H]; ring

private theorem swap_rectangle {f : ℝ → ℝ → ℂ} (hf : Continuous f.uncurry) (a b l h : ℝ) :
    (∫ x in a..b, ∫ r in l..h, f x r) = ∫ r in l..h, ∫ x in a..b, f x r := by
  apply intervalIntegral_intervalIntegral_swap
  exact (hf.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

set_option maxHeartbeats 1200000 in
theorem rectangle_energy {f : ℝ → ℝ → ℂ} {K : ℝ → ℝ → ℝ}
    (hf : Continuous f.uncurry) (hK : Continuous K.uncurry) {a b l h : ℝ} (hlh : l≤h)
    (hk : ∀ r s : ℝ, ‖∫ t in a..b, f t r*conj (f t s)‖ ≤ K r s) :
    (∫ t in a..b, ‖∫ r in l..h, f t r‖^2) ≤ ∫ r in l..h, ∫ s in l..h, K r s := by
  let G := fun t r s => f t r*conj (f t s)
  let J := fun r s => ∫ t in a..b, G t r s
  have hc₁ : Continuous (Function.uncurry fun (p : ℝ×ℝ) s => G p.1 p.2 s) :=
    (hf.comp continuous_fst).mul (Complex.continuous_conj.comp (hf.comp (continuous_fst.fst.prodMk continuous_snd)))
  have hc₂ : Continuous (Function.uncurry fun (p : ℝ×ℝ) t => G t p.1 p.2) :=
    (hf.comp (continuous_snd.prodMk continuous_fst.fst)).mul
      (Complex.continuous_conj.comp (hf.comp (continuous_snd.prodMk continuous_fst.snd)))
  have hcJ : Continuous J.uncurry := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc₂ a b
  have htr (t : ℝ) : ((‖∫ r in l..h, f t r‖^2:ℝ):ℂ) = ∫ r in l..h, ∫ s in l..h, G t r s := by
    simp only [G,intervalIntegral.integral_const_mul,intervalIntegral.intervalIntegral_conj,
      intervalIntegral.integral_mul_const,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have he : ((∫ t in a..b, ‖∫ r in l..h, f t r‖^2:ℝ):ℂ) = ∫ r in l..h, ∫ s in l..h, J r s := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [htr]
    rw [swap_rectangle (f:=fun t r => ∫ s in l..h, G t r s)
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc₁ l h)]
    apply intervalIntegral.integral_congr
    intro r _
    exact swap_rectangle (f:=fun t s => G t r s)
      ((hf.comp (continuous_fst.prodMk continuous_const)).mul (Complex.continuous_conj.comp hf)) a b l h
  have h1 := intervalIntegral.norm_integral_le_integral_norm (μ:=volume) (f:=fun r => ∫ s in l..h, J r s) hlh
  rw [← he,Complex.norm_real,Real.norm_eq_abs] at h1
  apply ((le_abs_self _).trans h1).trans
  have hleft : Continuous (fun r => ‖∫ s in l..h, J r s‖) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcJ l h).norm
  have hright : Continuous (fun r => ∫ s in l..h, K r s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hK l h
  apply intervalIntegral.integral_mono_on hlh (hleft.intervalIntegrable _ _) (hright.intervalIntegrable _ _)
  intro r _
  apply (intervalIntegral.norm_integral_le_integral_norm (f:=J r) hlh).trans
  exact intervalIntegral.integral_mono_on hlh
    ((hcJ.comp (continuous_const.prodMk continuous_id)).norm.intervalIntegrable _ _)
    ((hK.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _) (fun s _ => hk r s)

set_option maxHeartbeats 1200000 in
theorem quarter_joint {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2) {x : ℝ} (hx : 0<x) (e : ℝ) :
    Continuous (fun p : ℝ×ℝ => twistIntegrand χ (shellPoint x e p.1) (vertical (1/4) p.2)) := by
  have hv : Continuous (vertical (1/4)) := by unfold vertical; fun_prop
  have hz : Continuous (shellPoint x e) := by
    have he (t : ℝ) : shellPoint x e t = (x:ℂ)+((e*t:ℝ):ℂ)*Complex.I := by
      apply Complex.ext <;> simp [shellPoint]
    change Continuous (fun t => shellPoint x e t)
    simp_rw [he]
    fun_prop
  have ha : AnalyticOnNhd ℂ χ.LFunction ({1}ᶜ : Set ℂ) :=
    (show DifferentiableOn ℂ χ.LFunction ({1}ᶜ : Set ℂ) from fun s hs =>
      (DirichletCharacter.differentiableAt_LFunction χ s (.inl hs)).differentiableWithinAt).analyticOnNhd
        isOpen_compl_singleton
  apply continuous_iff_continuousAt.mpr
  intro p
  let s := vertical (1/4) p.2
  have hre : s.re = 1/4 := by simp [s,vertical]
  have hs₀ : 0<s.re := by rw [hre]; norm_num
  have hs₁ : s.re<1 := by rw [hre]; norm_num
  have hne : s ≠ 1 := by intro hh; rw [hh] at hs₁; norm_num at hs₁
  have hn : χ.LFunction s ≠ 0 := fun h => by linarith only [hGRH s hs₀ hs₁ h,hre]
  have hAna := ha s hne
  have hld : ContinuousAt (logDeriv χ.LFunction) s := (hAna.deriv.div hAna hn).continuousAt
  have hg : ContinuousAt Complex.Gamma s := (Complex.differentiableAt_Gamma _ (fun n hh => by
    have he := congrArg Complex.re hh
    change s.re = _ at he
    simp only [hre,Complex.neg_re,Complex.natCast_re] at he
    linarith [Nat.cast_nonneg (α:=ℝ) n])).continuousAt
  have hv' : Continuous (fun p : ℝ×ℝ => vertical (1/4) p.2) := hv.comp continuous_snd
  have hz' : Continuous (fun p : ℝ×ℝ => shellPoint x e p.1) := hz.comp continuous_fst
  let v : ℝ×ℝ → ℂ := fun w => vertical (1/4) w.2
  let z : ℝ×ℝ → ℂ := fun w => shellPoint x e w.1
  have hld' := ContinuousAt.comp (f:=v) (x:=p) hld hv'.continuousAt
  have hg' := ContinuousAt.comp (f:=v) (x:=p) hg hv'.continuousAt
  have hpair : ContinuousAt (fun w => (z w, -v w)) p := hz'.continuousAt.prodMk hv'.continuousAt.neg
  have hc := ContinuousAt.comp (f:=fun w => (z w, -v w)) (x:=p)
    (continuousAt_cpow (p:=(z p,-v p)) (Or.inl hx)) hpair
  exact hld'.neg.mul (hg'.mul hc)

/- The uniform choice of horizontal ordinates uses the contour construction of
GoldbachDensity.gamma_good_horizontals, with the Laplace parameter chosen afterwards. -/
open Complex Real in
set_option maxHeartbeats 1200000 in
private theorem shared_gamma_horizontals {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    (hGRH : ∀ s : ℂ, 0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2) :
    ∃ u v : ℕ → ℝ, Tendsto u atTop atBot ∧ Tendsto v atTop atTop ∧
      (∀ n, u n<0 ∧ 0<v n ∧ ∀ ρ : ℂ, 0<ρ.re → ρ.re<1 → χ.LFunction ρ=0 →
        ρ.im≠u n ∧ ρ.im≠v n) ∧
      ∀ z : ℂ, 0<z.re →
      Tendsto (fun n => ‖gammaHorizontal χ z (u n)‖) atTop (𝓝 0) ∧
      Tendsto (fun n => ‖gammaHorizontal χ z (v n)‖) atTop (𝓝 0) := by
  classical
  let T (n : ℕ) := (n:ℝ)+2
  let D : ℝ := 10/Real.log (23/22)
  let K := contourLogDerivBound
  have hD : 0≤D := by dsimp [D]; positivity [Real.log_pos (by norm_num : (1:ℝ)<23/22)]
  have hK : 0≤K := contourLogDerivBound_pos.le
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast q.pos_of_neZero
  have hT (n : ℕ) : 2≤T n := by dsimp [T]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  choose u hu v hv hsafe hhor _ using fun n => primitive_good_contour χ hprim (T n) (hT n) hGRH
  have hTlim : Tendsto T atTop atTop := tendsto_atTop_mono (fun n => by dsimp [T]; linarith)
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hu₀ (n : ℕ) : u n<0 := by linarith [(hu n).2,hT n]
  have hv₀ (n : ℕ) : 0<v n := by linarith [(hv n).1,hT n]
  refine ⟨u,v,tendsto_atBot_mono (fun n => (hu n).2) (tendsto_neg_atBot_iff.mpr hTlim),
    tendsto_atTop_mono (fun n => (hv n).1) hTlim,fun n => ⟨hu₀ n,hv₀ n,hsafe n⟩,?_⟩
  intro z hz
  let c := z.re/‖z‖
  have hc : 0<c := div_pos hz (hz.trans_le (Complex.re_le_norm z))
  obtain ⟨B,hB,hker⟩ := gammaKernel_strip_bound hz
  let M := 2*(K*(4+3*D)*(3*(q:ℝ))^2)*(9*B)
  have hM : 0≤M := by dsimp [M]; positivity
  have hedge (n : ℕ) (t : ℝ) (hte : t=u n ∨ t=v n) :
      ‖gammaHorizontal χ z t‖ ≤ M*((T n)^4*Real.exp (-c*T n)) := by
    let R := T n
    let Y := Real.log ((q:ℝ)*(2+(R+1)))
    let A := K*(4+3*D)*(3*(q:ℝ))^2
    have hR : 2≤R := hT n
    have hR₀ : 0≤R := by linarith
    have ht : R≤|t| ∧ |t|≤R+1 := by
      rcases hte with rfl|rfl
      · rw [abs_of_neg (hu₀ n)]; exact ⟨by linarith [(hu n).2],by linarith [(hu n).1]⟩
      · rw [abs_of_pos (hv₀ n)]; exact hv n
    have hY : 0≤Y := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith))
    have hQ : 1≤(3*(q:ℝ))*R := by nlinarith [mul_nonneg (sub_nonneg.mpr hq) hR₀]
    have hY' : Y≤(3*(q:ℝ))*R := by
      have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < (q:ℝ)*(2+(R+1)))
      dsimp only [Y]
      nlinarith [mul_nonneg (show 0 ≤ (q:ℝ) by positivity) (show 0≤2*R-3 by linarith)]
    have hfac : 1+3*(D*Y+1) ≤ (4+3*D)*((3*(q:ℝ))*R) := by
      nlinarith [mul_le_mul_of_nonneg_left hY' hD]
    have hld : K*(1+3*(D*Y+1))*Y ≤ A*R^2 := by
      have h := mul_le_mul (mul_le_mul_of_nonneg_left hfac hK) hY' hY (by positivity)
      exact h.trans_eq (by dsimp [A]; ring)
    have hpol : (3+|t|)^2 ≤ 9*R^2 := by
      have h := pow_le_pow_left₀ (by positivity : 0≤3+|t|) (by linarith [ht.2] : 3+|t|≤3*R) 2
      linarith
    have hep : Real.exp (-c*|t|) ≤ Real.exp (-c*R) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left ht.1 (neg_nonpos.mpr hc.le))
    have hk : B*(3+|t|)^2*Real.exp (-c*|t|) ≤ (9*B)*R^2*Real.exp (-c*R) := by
      apply (mul_le_mul (mul_le_mul_of_nonneg_left hpol hB.le) hep (Real.exp_pos _).le (by positivity)).trans_eq
      ring
    have hb (σ : ℝ) (hσ : σ ∈ Ι (1/4:ℝ) 2) :
        ‖twistIntegrand χ z (vertical σ t)‖ ≤ (A*R^2)*((9*B)*R^2*Real.exp (-c*R)) := by
      rw [uIoc_of_le (by norm_num)] at hσ
      let s := vertical σ t
      have hs : s.re=σ := by simp [s,vertical]
      have hs' : s.im=t := by simp [s,vertical]
      have hh := hhor n s (hs ▸ hσ.1.le) (hs ▸ hσ.2) (hs' ▸ hte)
      have hb' := hker s (hs ▸ hσ.1.le) (hs ▸ hσ.2)
      rw [hs'] at hb'
      change ‖-logDeriv χ.LFunction s*gammaKernel z s‖ ≤ _
      rw [norm_mul,norm_neg]
      exact mul_le_mul (hh.trans hld) (hb'.trans hk) (norm_nonneg _) (by dsimp [A]; positivity)
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const hb
    change ‖∫ σ : ℝ in (1/4)..2, twistIntegrand χ z (vertical σ t)‖ ≤ _
    apply hh.trans
    norm_num
    have hA : 0≤A := by dsimp [A]; positivity
    change _ ≤ (2*A*(9*B))*(R^4*Real.exp (-(c*R)))
    nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hA hB.le) (pow_nonneg hR₀ 4)) (Real.exp_pos (-(c*R))).le]
  have hlim : Tendsto (fun n => M*((T n)^4*Real.exp (-c*T n))) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 c hc).comp hTlim).const_mul M
    simpa only [Function.comp_def,Real.rpow_ofNat,mul_zero] using h
  exact ⟨squeeze_zero (fun _ => norm_nonneg _) (fun n => hedge n (u n) (.inl rfl)) hlim,
    squeeze_zero (fun _ => norm_nonneg _) (fun n => hedge n (v n) (.inr rfl)) hlim⟩


open Complex Real in
private theorem twist_right_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : 0<z.re) : Integrable (fun t : ℝ => twistIntegrand χ z (vertical 2 t)) := by
  have hG := gammaKernel_vertical_integrable hz (σ:=2) (by norm_num) (by norm_num)
  have hm (t : ℝ) : twistIntegrand χ z (vertical 2 t) =
      negLogL χ (verticalPoint 2 t) * gammaKernel z (vertical 2 t) := by
    simp [twistIntegrand,negLogL,logDeriv_apply,vertical,verticalPoint,neg_div]
  simp_rw [hm]
  apply (hG.norm.const_mul rightLineBound).mono'
    ((negLogL_continuous_right χ).aestronglyMeasurable.mul hG.aestronglyMeasurable)
  refine Eventually.of_forall fun t => ?_
  simp only [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (negLogL_bound_right χ (by simp [verticalPoint])) (norm_nonneg _)



noncomputable def leftSegment {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (l h : ℝ) (z : ℂ) : ℂ := ∫ r in l..h, twistIntegrand χ z (vertical (1/4) r)

noncomputable def residueSegment {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (Z : Finset ℂ) (z : ℂ) : ℂ :=
  ∑ p ∈ Z, (analyticOrderNatAt χ.LFunction p : ℂ)*gammaKernel z p

set_option maxHeartbeats 1200000 in
/-- The same rectangles work for every Laplace parameter in the open right half-plane. -/
theorem finite_contour_limit {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    (hGRH : ∀ s : ℂ, 0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2) :
    ∃ (u v : ℕ → ℝ) (Z : ℕ → Finset ℂ), (∀ n, u n ≤ v n) ∧
      (∀ n p, p ∈ Z n → 0<p.re ∧ p.re<1 ∧ χ.LFunction p=0) ∧
      ∀ z : ℂ, 0<z.re → Tendsto
        (fun n => (1/(2*Real.pi):ℝ) • leftSegment χ (u n) (v n) z - residueSegment χ (Z n) z)
        atTop (𝓝 (smoothedTwist χ z - (if χ=1 then z⁻¹ else 0))) := by
  classical
  obtain ⟨u,v,hu,hv,hsafe,hhor⟩ := shared_gamma_horizontals χ hp hGRH
  have rect (n : ℕ) (z : ℂ) (hz : 0<z.re) := character_weighted_rectangle_of_GRH χ (gammaKernel z)
    (fun _ hs => gammaKernel_analyticAt hz hs) (a:=1/4) (b:=2) (by norm_num) (by norm_num)
    (by norm_num) (hsafe n).1 (hsafe n).2.1 hGRH (hsafe n).2.2
  choose Z hZ _ using fun n => rect n 1 (by norm_num)
  refine ⟨u,v,Z,fun n => (hsafe n).1.le.trans (hsafe n).2.1.le,?_,?_⟩
  · intro n p h
    obtain ⟨ha,hb,_,_,hc⟩ := (hZ n p).1 h
    exact ⟨ha,hb,hc⟩
  intro z hz
  let H := gammaHorizontal χ z
  let V := fun (n : ℕ) => ∫ t in u n..v n, twistIntegrand χ z (vertical 2 t)
  let W := ∫ t : ℝ, twistIntegrand χ z (vertical 2 t)
  let m := if χ=1 then z⁻¹ else 0
  let c : ℂ := (2:ℂ)*(Real.pi:ℂ)
  have hc : c ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  have he (n : ℕ) :
      (1/(2*Real.pi):ℝ) • leftSegment χ (u n) (v n) z-residueSegment χ (Z n) z =
      c⁻¹*V n - m + (H (u n)-H (v n))/(c*Complex.I) := by
    obtain ⟨Z',hZ',hr⟩ := rect n z hz
    have heq : Z'=Z n := Finset.ext (fun p => (hZ' p).trans (hZ n p).symm)
    rw [heq] at hr
    have hmass : gammaKernel z 1 = z⁻¹ := by simp [gammaKernel,Complex.cpow_neg_one]
    rw [hmass] at hr
    change H (u n) - H (v n) + Complex.I*V n - Complex.I*leftSegment χ (u n) (v n) z =
      (c*Complex.I)*(m-residueSegment χ (Z n) z) at hr
    rw [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_ofNat]
    change (1/c)*_ - _ = _
    field_simp [hc,Complex.I_ne_zero]
    linear_combination -hr
  obtain ⟨h1,h2⟩ := hhor z hz
  have hb : Tendsto (fun n => H (u n)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr h1
  have ht : Tendsto (fun n => H (v n)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr h2
  have hW : Tendsto V atTop (𝓝 W) := intervalIntegral_tendsto_integral (twist_right_integrable χ hz) hu hv
  have hlim := (((hW.const_mul c⁻¹).sub_const m).add ((hb.sub ht).div_const (c*Complex.I)))
  simp only [sub_zero,zero_div,add_zero] at hlim
  simp_rw [he]
  have hsm : smoothedTwist χ z = c⁻¹*W := by
    rw [smoothedTwist_eq_right_integral χ hz,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,
      Complex.ofReal_mul,Complex.ofReal_ofNat,one_div]
    rfl
  rw [hsm]
  exact hlim

private noncomputable def leftShellConst : ℝ :=
  contourLogDerivBound^2*(Real.Gamma (1/4)/Real.Gamma (1/2))^2*(16*Real.pi)

private theorem leftShellConst_nonneg : 0 ≤ leftShellConst := by
  unfold leftShellConst
  positivity

theorem left_segment_cont {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hGRH : ∀ s : ℂ, 0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2)
    {x : ℝ} (hx : 0<x) (e l h : ℝ) : Continuous (fun t => leftSegment χ l h (shellPoint x e t)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (quarter_joint χ hGRH hx e) l h

set_option maxHeartbeats 1200000 in
private theorem left_outer_energy {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (hGRH : ∀ s : ℂ, 0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2)
    {x e Y l h : ℝ} (hx : 0<x) (he : e=1 ∨ e = -1) (hY : x≤Y) (hY' : Y≤8) (hlh : l≤h) :
    (∫ t in x..Y, ‖leftSegment χ l h (shellPoint x e t)‖^2) ≤
      (480*leftShellConst)*(Y/x)*(Real.log ((q:ℝ)*(2+6*(Y/x)))+3)^3 := by
  let L := Real.log ((q:ℝ)*(2+6*(Y/x)))+3
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hQ := (one_le_div hx).2 hY
  have hL : 0≤L := by dsimp [L]; linarith [Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith : 1≤2+6*(Y/x)))]
  have hA := leftShellConst_nonneg
  have hdy := dyadic_integral_bound (f:=fun t => ‖leftSegment χ l h (shellPoint x e t)‖^2)
    ((left_segment_cont χ hGRH hx e l h).norm.pow 2) hx hY (D:=240*leftShellConst*L^3) (by positivity) (by
    intro B v hB hv hv' hvY
    let T := 3*(B/x)
    have hBx := (one_le_div hx).2 hB
    have hT : 1≤T := by dsimp [T]; linarith
    have hscale : 3*B≤x*T := by dsimp [T]; field_simp; rfl
    let A := leftShellConst*Real.sqrt (3*B)
    have hA' : 0≤A := mul_nonneg hA (Real.sqrt_nonneg _)
    have hK : Continuous (fun p : ℝ×ℝ => A*spectralWeight q T p.1 p.2) :=
      continuous_const.mul (spectral_cont (T:=T) hq)
    have hpair (r s : ℝ) := left_contour_pair_shell χ hp hGRH hx he hB le_rfl hv hv'
      (zero_lt_one.trans_le hT) hscale r s
    have hrect := rectangle_energy (f:=fun t r => twistIntegrand χ (shellPoint x e t) (vertical (1/4) r))
      (K:=fun r s => A*spectralWeight q T r s) (a:=B) (b:=v)
      (quarter_joint χ hGRH hx e) hK hlh (fun r s => (hpair r s).trans_eq (by
        dsimp only [A,leftShellConst,spectralWeight]; ring))
    simp only [intervalIntegral.integral_const_mul] at hrect
    have hmass := double_spectral_mass hq hT hlh
    have hBV := div_le_div_of_nonneg_right (hv.trans hvY) hx.le
    have ht : 2+T ≤ 2+6*(Y/x) := by dsimp [T]; linarith
    have ht' : 1+4*T ≤ 2*(2+6*(Y/x)) := by dsimp [T]; linarith
    have hlog := Real.log_le_log (by positivity : 0<(q:ℝ)*(2+T))
      (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg q))
    have hlog' := Real.log_le_log (by linarith : 0<1+4*T)
      (ht'.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity : 0≤2+6*(Y/x)) hq) (by norm_num : (0:ℝ)≤2)))
    rw [Real.log_mul (by norm_num) (by positivity)] at hlog'
    have h1 : (Real.log ((q:ℝ)*(2+T))+2)^2 ≤ L^2 := pow_le_pow_left₀
      (by linarith [Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith : 1≤2+T))])
      (by dsimp [L]; linarith) 2
    have h2 : 2*Real.log (1+4*T)+2 ≤ 2*L := by
      dsimp [L]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have h3 : Real.sqrt (3*B) ≤ 5 := (Real.sqrt_le_iff).2 ⟨by norm_num,by linarith⟩
    have h4 : A ≤ leftShellConst*5 := mul_le_mul_of_nonneg_left h3 hA
    apply hrect.trans ((mul_le_mul_of_nonneg_left hmass hA').trans _)
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left h1 (show 0≤8*T by linarith)) h2
      (show 0≤2*Real.log (1+4*T)+2 by linarith [Real.log_nonneg (by linarith : 1≤1+4*T)]) (by positivity)
    exact (mul_le_mul h4 hprod (by positivity [Real.log_nonneg (by linarith : 1≤1+4*T)]) (by positivity)).trans_eq
      (by dsimp only [T]; ring))
  exact hdy.trans_eq (by dsimp only [L]; ring)

set_option maxHeartbeats 1200000 in
private theorem left_half_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      (∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2) →
      ∀ l h : ℝ, l ≤ h →
      ∀ x e Y : ℝ, 0 < x → 2*x ≤ 1 → (e=1 ∨ e = -1) → x ≤ Y → Y ≤ 8 →
      (∫ t in 0..Y, ‖leftSegment χ l h (shellPoint x e t)‖^2) ≤
        C*(Y/x)*(Real.log ((q:ℝ)*(2+6*(Y/x)))+3)^3 := by
  classical
  let S := 4*leftGammaConst
  let K := 480*leftShellConst
  have hS : 0 < S := by dsimp [S,leftGammaConst]; positivity [contourLogDerivBound_pos,
    Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/4), Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/2)]
  have hK : 0 ≤ K := mul_nonneg (by norm_num) leftShellConst_nonneg
  refine ⟨(2*S)^2+K,by positivity,?_⟩
  intro q _ χ hp hGRH l h hlh x e Y hx hx' he hY hY'
  let L := Real.log ((q:ℝ)*(2+6*(Y/x)))+3
  let f := fun t => ‖leftSegment χ l h (shellPoint x e t)‖^2
  have hf : Continuous f := (left_segment_cont χ hGRH hx e l h).norm.pow 2
  have hQ := (one_le_div hx).2 hY
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hl := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith : 1 ≤ 2+6*(Y/x)))
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hpt (t : ℝ) (ht : t ∈ Set.Icc 0 x) : f t ≤ (2*S)^2*x⁻¹*L^2 := by
    let z := shellPoint x e t
    have hxn : x ≤ ‖z‖ := Complex.re_le_norm z
    have hnx : ‖z‖ ≤ 2*x := by
      apply (Complex.norm_le_abs_re_add_abs_im z).trans
      change |x|+|e*t| ≤ 2*x
      rcases he with rfl|rfl <;> simp [abs_of_pos hx,abs_of_nonneg ht.1] <;> linarith [ht.2]
    have hT : ‖z‖/x ≤ 2 := (div_le_iff₀ hx).2 hnx
    have hpow := Real.rpow_le_rpow_of_nonpos hx hxn (by norm_num : (-(1/2):ℝ) ≤ 0)
    have hlog : Real.log ((q:ℝ)*(2+‖z‖/x))+2 ≤ L := by
      have h := Real.log_le_log (by positivity : 0 < (q:ℝ)*(2+‖z‖/x))
        (mul_le_mul_of_nonneg_left (show 2+‖z‖/x ≤ 2+6*(Y/x) by linarith) (Nat.cast_nonneg q))
      dsimp [L]; linarith
    have hlog0 := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq
      (by linarith [(one_le_div hx).2 hxn] : 1 ≤ 2+‖z‖/x))
    have ht' := gamma_left_edge χ hp hGRH (z:=z) hx (hnx.trans hx') hlh
    change ‖leftSegment χ l h z‖ ≤
      S*(‖z‖^(-(1/2):ℝ)*(‖z‖/x))*(Real.log ((q:ℝ)*(2+‖z‖/x))+2) at ht'
    have hh : ‖leftSegment χ l h z‖ ≤
        S*(x^(-(1/2):ℝ)*2)*L := ht'.trans (mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul hpow hT (by positivity) (by positivity)) hS.le) hlog (by linarith) (by positivity))
    apply (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq
    have hsq : (x^(-(1/2):ℝ))^2 = x⁻¹ := by
      rw [← Real.rpow_mul_natCast hx.le]
      norm_num
      exact Real.rpow_neg_one x
    ring_nf at hsq ⊢
    rw [hsq]
  have hcore := intervalIntegral.integral_mono_on (μ:=volume) hx.le (hf.intervalIntegrable _ _)
    (intervalIntegrable_const (b:=x)) hpt
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hcore
  have hcenter : (∫ t in 0..x, f t) ≤ (2*S)^2*L^2 := by
    apply hcore.trans_eq
    field_simp
  have htail := left_outer_energy χ hp hGRH hx he hY hY' hlh
  change (∫ t in x..Y, f t) ≤ K*(Y/x)*L^3 at htail
  have hbig : (2*S)^2*L^2 ≤ (2*S)^2*((Y/x)*L^3) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    calc
      L^2 ≤ L^3 := by nlinarith only [mul_le_mul_of_nonneg_left hL (sq_nonneg L)]
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hQ
  change (∫ t in 0..Y, f t) ≤ ((2*S)^2+K)*(Y/x)*L^3
  rw [← intervalIntegral.integral_add_adjacent_intervals (b:=x) (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  apply (add_le_add (hcenter.trans hbig) htail).trans_eq
  ring

set_option maxHeartbeats 1200000 in
/-- Mean square of the full truncated left vertical edge, uniformly in both heights. -/
theorem primitive_left_arc_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      (∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2) →
      ∀ l h' : ℝ, l ≤ h' →
      ∀ X d : ℝ, 2 ≤ X → X⁻¹ ≤ d → d ≤ 1 →
      (∫ b in -d..d, ‖leftSegment χ l h' (laplaceParam X b)‖^2) ≤
        C*(X*d)*(Real.log ((q:ℝ)*(2+12*Real.pi*(X*d)))+3)^3 := by
  classical
  obtain ⟨C,hC,h⟩ := left_half_energy
  refine ⟨2*C,by positivity,?_⟩
  intro q _ χ hp hGRH l h' hlh X d hX hd hd1
  have hx : 0 < X := by linarith
  have hx' := inv_pos.mpr hx
  have hY : X⁻¹ ≤ 2*Real.pi*d :=
    hd.trans (le_mul_of_one_le_left (hx'.le.trans hd) (by linarith [Real.pi_gt_three]))
  have hx2 : 2*X⁻¹ ≤ 1 := by rw [← div_eq_mul_inv]; exact (div_le_one hx).2 hX
  have hY' : 2*Real.pi*d ≤ 8 := (mul_le_of_le_one_right (by positivity : 0 ≤ 2*Real.pi) hd1).trans
    (by linarith [Real.pi_lt_four])
  exact symmetric_arc_energy q X d C (leftSegment χ l h') (left_segment_cont χ hGRH hx' (-1) l h')
    (fun e he => h q χ hp hGRH l h' hlh X⁻¹ e _ hx' hx2 he hY hY')

/-- Lower semicontinuity of the arc energy under pointwise convergence of continuous truncations. -/
theorem arc_fatou {a b M : ℝ} (hab : a≤b) (hM : 0≤M) {f : ℕ → ℝ → ℂ} {g : ℝ → ℂ}
    (hf : ∀ n, Continuous (f n)) (hg : Continuous g)
    (hlim : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (g t)))
    (hbound : ∀ n, (∫ t in a..b, ‖f n t‖^2) ≤ M) : (∫ t in a..b, ‖g t‖^2) ≤ M := by
  let μ := volume.restrict (Ioc a b)
  let F (n : ℕ) (t : ℝ) := ENNReal.ofReal (‖f n t‖^2)
  have hF (n : ℕ) : Measurable (F n) := ENNReal.continuous_ofReal.measurable.comp (((hf n).norm.pow 2).measurable)
  have he (t : ℝ) : liminf (fun n => F n t) atTop = ENNReal.ofReal (‖g t‖^2) :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hlim t).norm.pow 2)).liminf_eq
  have hint {k : ℝ → ℂ} (hk : Continuous k) : Integrable (fun t => ‖k t‖^2) μ := by
    change IntegrableOn (fun t => ‖k t‖^2) (Set.Ioc a b) volume
    have hk' : Continuous (fun t => ‖k t‖^2) := hk.norm.pow 2
    exact (hk'.intervalIntegrable (μ:=volume) a b).1
  have hb (n : ℕ) : (∫⁻ t, F n t ∂μ) ≤ ENNReal.ofReal M := by
    have hbn := hbound n
    rw [intervalIntegral.integral_of_le hab] at hbn
    change (∫⁻ t, ENNReal.ofReal (‖f n t‖^2) ∂μ) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (μ:=μ) (f:=fun t => ‖f n t‖^2) (hint (hf n))
      (Eventually.of_forall fun t => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hbn
  apply (ENNReal.ofReal_le_ofReal_iff hM).mp
  rw [intervalIntegral.integral_of_le hab,ofReal_integral_eq_lintegral_ofReal (μ:=μ) (f:=fun t => ‖g t‖^2)
    (hint hg) (Eventually.of_forall fun t => sq_nonneg _)]
  change (∫⁻ t, ENNReal.ofReal (‖g t‖^2) ∂μ) ≤ _
  simp_rw [← he]
  exact (lintegral_liminf_le (μ:=μ) hF).trans (liminf_le_of_frequently_le' (Frequently.of_forall hb))

private theorem laplace_shell (X b : ℝ) : laplaceParam X b = shellPoint X⁻¹ (-1) (2*Real.pi*b) := by
  apply Complex.ext <;> simp [laplaceParam,shellPoint,Complex.mul_re,Complex.mul_im]

private theorem finite_sum_energy {a b : ℝ} (hab : a≤b) {f g : ℝ→ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ t in a..b, ‖f t+g t‖^2) ≤ 2*(∫ t in a..b, ‖f t‖^2) + 2*(∫ t in a..b, ‖g t‖^2) := by
  let u := fun t => 2*‖f t‖^2
  let v := fun t => 2*‖g t‖^2
  have hu : Continuous u := continuous_const.mul (hf.norm.pow 2)
  have hv : Continuous v := continuous_const.mul (hg.norm.pow 2)
  have h := intervalIntegral.integral_mono_on (μ:=volume) hab (((hf.add hg).norm.pow 2).intervalIntegrable _ _)
    ((hu.add hv).intervalIntegrable _ _) (fun t _ => sq_add_norm (f t) (g t))
  apply h.trans_eq
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _)]
  simp only [u,v,intervalIntegral.integral_const_mul]

set_option maxHeartbeats 1200000 in
/-- The primitive arc estimate from the shared explicit-formula rectangles. -/
theorem primitive_arcs_of_grh (hGRH : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2) : PrimitiveArcEstimate := by
  obtain ⟨A,hA,ha⟩ := primitive_left_arc_energy
  obtain ⟨B,hB,hb⟩ := primitive_residue_arc_energy
  let c : ℝ := 1/(2*Real.pi)
  let K := 2*c^2*A+2*B
  have hc : 0<c := by dsimp [c]; positivity
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨216*K,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (50:ℕ),log_power_cap 3 (by norm_num : (0:ℝ)<1/400)] with X hX hlog
  intro q _ χ hp R _ hqR hRX
  have hq := NeZero.pos q
  have hqR' : q ≤ R := (show q ≤ q*q by nlinarith).trans hqR
  have hR := hq.trans_le hqR'
  have hX' : (50:ℝ) ≤ X := by exact_mod_cast hX
  have hx : (0:ℝ) < X := by linarith
  have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
  let d := (R:ℝ)⁻¹
  have hd : 0<d := inv_pos.mpr (by linarith)
  have hd' : d ≤ 1 := (inv_le_one₀ (by linarith : (0:ℝ)<R)).2 hr
  have hxd : (X:ℝ)⁻¹ ≤ d := inv_anti₀ (by linarith : (0:ℝ)<R) (Nat.cast_le.mpr hRX)
  let E := characterError χ (X:ℝ)
  let M := ((X:ℝ)*d)*(Real.log ((q:ℝ)*(2+12*Real.pi*((X:ℝ)*d)))+3)^3
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hM : 0≤M := by
    have hl := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 (by
      linarith only [show 0≤12*Real.pi*((X:ℝ)*d) by positivity] : 1≤2+12*Real.pi*((X:ℝ)*d)))
    dsimp only [M]; positivity
  obtain ⟨u,v,Z,huv,hZ,hlim⟩ := finite_contour_limit χ hp (hGRH q χ)
  let V := fun n b => leftSegment χ (u n) (v n) (laplaceParam X b)
  let S := fun n b => residueSegment χ (Z n) (laplaceParam X b)
  have hV (n : ℕ) : Continuous (V n) := by
    change Continuous (fun b => leftSegment χ (u n) (v n) (laplaceParam X b))
    simp_rw [laplace_shell]
    exact Continuous.comp (f:=fun b : ℝ => 2*Real.pi*b)
      (left_segment_cont χ (hGRH q χ) (inv_pos.mpr hx) (-1) _ _) (continuous_const.mul continuous_id)
  have hS (n : ℕ) : Continuous (S n) := by
    change Continuous (fun b => ∑ p ∈ Z n, (analyticOrderNatAt χ.LFunction p : ℂ)*gammaKernel (laplaceParam X b) p)
    simp_rw [laplace_shell]
    exact Continuous.comp (f:=fun b : ℝ => 2*Real.pi*b) (continuous_finsetSum _ (fun p _ =>
      continuous_const.mul (shell_gamma_continuous (inv_pos.mpr hx) (-1) p))) (continuous_const.mul continuous_id)
  have hE : Continuous E := characterError_continuous χ (by linarith)
  have hbound := arc_fatou (a:= -d) (b:=d) (M:=K*M) (by linarith) (mul_nonneg hK.le hM)
    (f:=fun n b => c • V n b - S n b) (g:=E)
    (fun n => ((hV n).const_smul c).sub (hS n)) hE
    (fun b => hlim (laplaceParam X b) (by rw [laplace_re]; exact inv_pos.mpr hx)) (by
      intro n
      have hleft := ha q χ hp (hGRH q χ) _ _ (huv n) X d (by linarith) hxd hd'
      have hzero := hb q χ hp (hGRH q χ) (Z n) (hZ n) X d hx hxd
      have hl : (∫ b in -d..d, ‖V n b‖^2) ≤ A*M := hleft.trans_eq (by dsimp only [M]; ring)
      have hs : (∫ b in -d..d, ‖S n b‖^2) ≤ B*M := hzero.trans_eq (by dsimp only [M]; ring)
      have hh := finite_sum_energy (a:= -d) (b:=d) (by linarith) (f:=fun b => c • V n b)
        (g:=fun b => -S n b) ((hV n).const_smul c) (hS n).neg
      simp only [← sub_eq_add_neg,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hc,mul_pow,
        intervalIntegral.integral_const_mul] at hh
      apply hh.trans
      dsimp only [K]
      nlinarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg c),hs])
  apply hbound.trans
  exact (show K*M = _ by dsimp only [M]; ring).le.trans
    (arc_log_budget hK.le hX (hqR'.trans hRX) hR hlog)

/-- The height-truncated remainder is uniformly bounded at every height on the required arcs. -/
theorem primitive_remainder_all_heights (hGRH : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ), 0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ R : ℕ, q ∣ R → q*q ≤ R → R ≤ X → ∀ n : ℕ,
      (∫ b in -(R:ℝ)⁻¹..(R:ℝ)⁻¹, ‖characterError χ X b + truncatedResidue χ X n b‖^2) ≤
        C*(X:ℝ)^(1+1/400:ℝ)*(R:ℝ)⁻¹ := by
  obtain ⟨A,hA,ha⟩ := primitive_arcs_of_grh hGRH
  obtain ⟨B,hB,hb⟩ := truncated_residue_budget
  refine ⟨2*A+2*B,by positivity,?_⟩
  filter_upwards [ha,hb,eventually_ge_atTop (1:ℕ)] with X h hres hX
  intro q _ χ hp R hdiv hqR hRX
  have hq := NeZero.pos q
  have hqR' : q ≤ R := (show q ≤ q*q by nlinarith).trans hqR
  have h := h q χ hp R hdiv hqR hRX
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  intro n
  have hz := hres q χ hp (hGRH q χ) (hqR'.trans hRX) R (hq.trans_le hqR') hRX n
  have hd : 0 ≤ (R:ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg R)
  have hh := finite_sum_energy (a:= -(R:ℝ)⁻¹) (b:=(R:ℝ)⁻¹) (by linarith)
    (characterError_continuous χ hx) (truncatedResidue_continuous χ (zero_lt_one.trans_le hx) n)
  exact hh.trans (by linarith only [h,hz])

end GoldbachLeftWindow

theorem Conjectures.Cuts.Task594014aeb5554f88cc0971c8 :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) < (↑x7 : ℝ) → (↑{x11 ∈ Finset.Icc (x6 - x7) (x6 - x7 / (2 : ℕ)) | (4 : ℕ) ≤ x11 ∧ Even x11 ∧ ∀ x12 ∈ Finset.range (x11 + (1 : ℕ)), ¬(Nat.Prime x12 ∧ Nat.Prime (x11 - x12))}.card : ℝ) ≤ x4 * (↑x7 : ℝ) ^ ((1 : ℝ) - x3) :=
  GoldbachLeftWindow.target_of_primitive_arcs LFunction_eq_zero_re
    (GoldbachLeftWindow.primitive_arcs_of_grh LFunction_eq_zero_re)
