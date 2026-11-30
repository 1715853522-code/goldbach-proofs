import Mathlib
import Conjectures.Cuts.Task063e90ebf2c8d027ddd823d2
import Conjectures.Cuts.Taskae971b73dde6b5019af37380
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.LowSkirtFromShortProgressions
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Main

/- The long-window estimate uses the modulus-one progression result. For the short
   windows, Mellin inversion and Plancherel give a bound for character increments;
   Gallagher's inequality transfers this to the local energy of the prime sum.
   The major-arc lower bound and the windowed Bessel inequality bound the exceptions. -/

namespace GoldbachLeftWindow

open Finset

private def exceptionalCount (lo hi : ℕ) : ℝ :=
  (({n ∈ Icc lo hi | Even n ∧
    ¬∃ p ∈ range (n + 1), Nat.Prime p ∧ Nat.Prime (n - p)}).card : ℝ)

private theorem count_mono {lo hi lo' hi' : ℕ} (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    exceptionalCount lo hi ≤ exceptionalCount lo' hi' := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hn, he⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo.trans (mem_Icc.mp hn).1,
    (mem_Icc.mp hn).2.trans hhi⟩, he⟩

private theorem count_eq_noPositiveCard (lo hi : ℕ) :
    exceptionalCount lo hi =
      (({n ∈ Icc lo hi | Even n ∧
        ¬0 < ({p ∈ range (n + 1) | Nat.Prime p ∧ Nat.Prime (n - p)}).card}).card : ℝ) := by
  classical
  unfold exceptionalCount
  congr 2
  ext n
  simp only [mem_filter, card_pos, filter_nonempty_iff]

private theorem enlargeConstant {C D : ℝ} {X H A : ℕ} (hCD : C ≤ D) (hX : 1 ≤ X) :
    C * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A ≤
      D * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ X by exact_mod_cast hX)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCD (Nat.cast_nonneg H))
    (pow_nonneg (by linarith) A)

/- The progression estimate with modulus one covers the band between the
   cube root and the square root. Above it we use the full-window estimate. -/
private theorem cubeRootFullWindow (ε : ℝ) (hε : 0 < ε) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → H ≤ X →
      (X : ℝ) ^ ((1 / 18 : ℝ) + ε) ≤ (H : ℝ) → (X : ℝ) ^ (1 / 3 : ℝ) ≤ (H : ℝ) →
      exceptionalCount (X - H) X ≤ C * H / (1 + Real.log X) ^ A := by
  obtain ⟨D, hD, U, hlong⟩ := Conjectures.Cuts.Taskae971b73dde6b5019af37380 ε hε A
  obtain ⟨C, hC, T, hprog⟩ :=
    Conjectures.Cuts.Task063e90ebf2c8d027ddd823d2 0 (11 / 40) (by norm_num) A
  refine ⟨max C D, hC.trans_le (le_max_left _ _), max 1 (max T U), ?_⟩
  intro X H hX hHX hwidth hcube
  have hXone : 1 ≤ X := by omega
  rw [count_eq_noPositiveCard]
  by_cases hroot : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (H : ℝ)
  · exact (hlong X H (by omega) hHX hwidth hroot).trans
      (enlargeConstant (le_max_right C D) hXone)
  · have hthird : (X : ℝ) ^ ((7 / 120 : ℝ) + 11 / 40) ≤ (H : ℝ) := by
      simpa only [show (7 / 120 : ℝ) + 11 / 40 = 1 / 3 by norm_num] using hcube
    have hb := hprog X H (by omega) hHX hthird 0 0 1 (by decide) (by simp)
      (by decide) (by decide) (by decide) (by decide) (lt_of_not_ge hroot) hcube
    apply le_trans _ (enlargeConstant (H := H) (A := A) (le_max_left C D) hXone)
    simpa only [Nat.mod_one, Nat.zero_add, eq_self, and_true, true_and] using hb

end GoldbachLeftWindow

namespace GoldbachLeftFourier

open Conjectures.Goldbach Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open Conjectures.Cuts.Task063e90ebf2c8d027ddd823d2_aux
open Conjectures.Cuts.Task063e90ebf2c8d027ddd823d2_aux.BilinearBesselAndMainTheorem

noncomputable def bandProduct (y Z : ℕ) (t : ℝ) : ℂ :=
  apBandSum (y - 2 * Z - 1) Z 1 0 t * apBandSum Z Z 1 0 t

end GoldbachLeftFourier

section
open MeasureTheory Filter Set Complex Asymptotics
open scoped Topology
open GoldbachProgression GoldbachSmoothing

namespace GoldbachLeftMellin

/-- Sharp centered twisted sums. The unsmoothing estimate is from
GoldbachProgression.progressionBound_of_smoothedTwistedBound. -/
theorem sharp_twisted_sum (hg : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q) (X : ℕ), 2 ≤ X →
        ‖twistedVonMangoldt χ X - principalMainTerm χ X‖ ≤
          C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 := by
  classical
  obtain ⟨D, hD, hEstimate⟩ := Goldbach.uniform_smoothed_dirichlet_estimate hg
  refine ⟨D + 2, by linarith, ?_⟩
  intro q _ χ X hX
  let h := Real.sqrt (X : ℝ)
  let L := Real.log (2 * (q : ℝ) * (X : ℝ))
  let A : ℂ := ∑' n, twistedCoefficient χ n * cutoff (X : ℝ) h n
  let M : ℂ := Goldbach.principalFlag χ * kernel (X : ℝ) h 1
  let S : ℂ := twistedVonMangoldt χ X
  let P : ℂ := principalMainTerm χ X
  have hXR : 2 ≤ (X : ℝ) := by exact_mod_cast hX
  have hqR : 1 ≤ (q : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hh : 0 < h := Real.sqrt_pos.2 (by linarith)
  have hArg : 2 * (X : ℝ) ≤ 2 * (q : ℝ) * (X : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hL : 1 ≤ L := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hlog2
    have hlog4 : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact hlog4.trans (Real.log_le_log (by norm_num)
      ((by linarith : (4 : ℝ) ≤ 2 * (X : ℝ)).trans hArg))
  have hLsq : L ≤ L ^ 2 := by
    nlinarith [mul_nonneg (zero_le_one.trans hL) (sub_nonneg.mpr hL)]
  have hXS : ‖S - A‖ ≤ h * L ^ 2 := by
    calc
      ‖S - A‖ = ‖A - S‖ := norm_sub_rev _ _
      _ ≤ h * Real.log (2 * (X : ℝ)) := norm_twisted_smoothing_error χ X hX
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left
        ((Real.log_le_log (by linarith) hArg).trans hLsq) hh.le
  have hAM : ‖A - M‖ ≤ D * h * L ^ 2 := hEstimate q χ X hX
  have hP : P = Goldbach.principalFlag χ * (X : ℂ) := by
    by_cases hχ : χ = 1 <;> simp [P, principalMainTerm, Goldbach.principalFlag, hχ]
  have hFlag : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
  have hKernel : kernel (X : ℝ) h 1 - (X : ℂ) = ((h / 2 : ℝ) : ℂ) := by
    simp only [kernel_at_one hh, Complex.ofReal_add, Complex.ofReal_natCast, add_sub_cancel_left]
  have hHalf : 0 ≤ h / 2 := div_nonneg hh.le (by norm_num)
  have hMP : ‖M - P‖ ≤ h * L ^ 2 := by
    change ‖Goldbach.principalFlag χ * kernel (X : ℝ) h 1 - P‖ ≤ _
    rw [hP, ← mul_sub, hKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hHalf]
    calc
      _ ≤ 1 * (h / 2) := mul_le_mul_of_nonneg_right hFlag hHalf
      _ ≤ h := by linarith
      _ = h * 1 := (mul_one _).symm
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left (hL.trans hLsq) hh.le
  change ‖S - P‖ ≤ (D + 2) * h * L ^ 2
  calc
    ‖S - P‖ ≤ ‖S - A‖ + ‖A - P‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖S - A‖ + (‖A - M‖ + ‖M - P‖) :=
      (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
    _ ≤ h * L ^ 2 + (D * h * L ^ 2 + h * L ^ 2) :=
      (add_le_add hXS (add_le_add hAM hMP))
    _ = _ := by ring

noncomputable def twistSum {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, twistedCoefficient χ k

noncomputable def twistError {q : ℕ} (χ : DirichletCharacter ℂ q) : ℝ → ℂ :=
  (Ioi 1).indicator (fun x : ℝ => twistSum χ x - Goldbach.principalFlag χ * (x : ℂ))

theorem twistSum_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) :
    twistSum χ x = twistedVonMangoldt χ ⌊x⌋₊ := by
  rw [twistedVonMangoldt, Nat.range_succ_eq_Icc_zero,
    ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le ⌊x⌋₊), Finset.sum_insert (by simp)]
  simp [twistSum, twistedCoefficient]

theorem flag_norm {q : ℕ} (χ : DirichletCharacter ℂ q) : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
  classical
  by_cases h : χ = 1 <;> simp [Goldbach.principalFlag, h]

theorem twistSum_norm {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0 ≤ x) :
    ‖twistSum χ x‖ ≤ (Real.log 4 + 4) * x := by
  rw [twistSum_eq, twistedVonMangoldt]
  calc
    _ ≤ ∑ k ∈ Finset.range (⌊x⌋₊+1), ‖χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (⌊x⌋₊+1), ArithmeticFunction.vonMangoldt k := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul, Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
    _ = Chebyshev.psi x := by rw [Chebyshev.psi_eq_sum_Icc, Nat.range_succ_eq_Icc_zero]
    _ ≤ _ := Chebyshev.psi_le_const_mul_self hx

theorem twistSum_measurable {q : ℕ} (χ : DirichletCharacter ℂ q) : Measurable (twistSum χ) :=
  (measurable_of_countable (f := fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, twistedCoefficient χ k)).comp
    Nat.measurable_floor

theorem twistError_measurable {q : ℕ} (χ : DirichletCharacter ℂ q) : Measurable (twistError χ) :=
  ((twistSum_measurable χ).sub (measurable_const.mul Complex.measurable_ofReal)).indicator measurableSet_Ioi

theorem twistError_loc {q : ℕ} (χ : DirichletCharacter ℂ q) :
    LocallyIntegrableOn (twistError χ) (Ioi 0) := by
  apply (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).2
  intro K hK hcompact
  obtain ⟨M, hM⟩ := hcompact.bddAbove
  apply Measure.integrableOn_of_bounded hcompact.measure_lt_top.ne (twistError_measurable χ).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) hcompact.measurableSet] with x hx
  have hx₀ : 0 ≤ x := (hK hx).le
  have hc : 0 ≤ Real.log 4 + 4 := by positivity
  have hxM := hM hx
  by_cases ht : 1 < x
  · rw [twistError, indicator_of_mem ht]
    calc
      _ ≤ ‖twistSum χ x‖ + ‖Goldbach.principalFlag χ * (x : ℂ)‖ := norm_sub_le ..
      _ ≤ (Real.log 4 + 4) * x + 1 * x := by
        rw [norm_mul, Complex.norm_of_nonneg hx₀]
        exact add_le_add (twistSum_norm χ hx₀) (mul_le_mul_of_nonneg_right (flag_norm χ) hx₀)
      _ ≤ (Real.log 4 + 4) * M + 1 * M := by gcongr
  · rw [twistError, indicator_of_notMem ht, norm_zero]
    exact add_nonneg (mul_nonneg hc (hx₀.trans hxM)) (by linarith)

theorem twistError_top (hg : Goldbach.GRH) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {d : ℝ} (hd : 0 < d) :
    twistError χ =O[atTop] fun x : ℝ => x ^ (1/2 + d) := by
  obtain ⟨C, hC, hsharp⟩ := sharp_twisted_sum hg
  have hlog := (isLittleO_log_rpow_rpow_atTop 2 hd).bound (by norm_num : (0:ℝ)<1)
  apply Asymptotics.IsBigO.of_bound (4 * C + 1)
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (2*(q : ℝ)), hlog]
    with x hx hxq hlogx
  have hx₀ : 0 < x := by linarith
  have hx₁ : 1 < x := by linarith
  have htwo : 2 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx₀.le).2 (by exact_mod_cast hx)
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hxfl := Nat.floor_le hx₀.le
  have harg : 1 ≤ 2 * (q : ℝ) * ⌊x⌋₊ := by
    have hh : (2:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast htwo
    nlinarith [mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg ⌊x⌋₊)]
  have harg' : 2 * (q : ℝ) * ⌊x⌋₊ ≤ x*x := mul_le_mul hxq hxfl (Nat.cast_nonneg _) hx₀.le
  have hl : (Real.log (2 * (q : ℝ) * ⌊x⌋₊))^2 ≤ (2*Real.log x)^2 := by
    apply pow_le_pow_left₀ (Real.log_nonneg harg)
    rw [two_mul (Real.log x), ← Real.log_mul hx₀.ne' hx₀.ne']
    exact Real.log_le_log (by linarith) harg'
  have hsub : ‖principalMainTerm χ ⌊x⌋₊ - Goldbach.principalFlag χ * (x : ℂ)‖ ≤ 1 := by
    have hp : principalMainTerm χ ⌊x⌋₊ = Goldbach.principalFlag χ * (⌊x⌋₊ : ℂ) := by
      by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, principalMainTerm, hχ]
    rw [hp, ← mul_sub, norm_mul]
    have hn : ‖(⌊x⌋₊ : ℂ) - (x : ℂ)‖ ≤ 1 := by
      rw [norm_sub_rev, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
        Complex.norm_of_nonneg (Nat.zero_le_self_sub_floor hx₀.le)]
      exact (Nat.self_sub_floor_lt_one x).le
    simpa using mul_le_mul (flag_norm χ) hn (norm_nonneg _) zero_le_one
  have hlogs : (Real.log x)^2 ≤ x ^ d := by
    simpa only [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg (Real.log x)),
      Real.norm_of_nonneg (Real.rpow_nonneg hx₀.le d), one_mul] using hlogx
  have hprod : Real.sqrt x * x^d = x^(1/2+d) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx₀]
  have hpow : 1 ≤ x^(1/2+d) := Real.one_le_rpow hx₁.le (by positivity)
  rw [twistError, indicator_of_mem hx₁, Real.norm_of_nonneg (Real.rpow_nonneg hx₀.le _)]
  calc
    ‖twistSum χ x - Goldbach.principalFlag χ * ↑x‖ ≤
        ‖twistedVonMangoldt χ ⌊x⌋₊ - principalMainTerm χ ⌊x⌋₊‖ + 1 := by
      rw [twistSum_eq]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (principalMainTerm χ ⌊x⌋₊) _).trans (add_le_add le_rfl hsub)
    _ ≤ C * Real.sqrt (⌊x⌋₊ : ℝ) * (Real.log (2 * (q : ℝ) * ↑⌊x⌋₊))^2 + 1 := by
      linarith only [hsharp q χ _ htwo]
    _ ≤ C * Real.sqrt x * (2*Real.log x)^2 + 1 := by gcongr
    _ = (4*C) * (Real.sqrt x * (Real.log x)^2) + 1 := by ring
    _ ≤ (4*C) * (Real.sqrt x * x^d) + 1 := by gcongr
    _ ≤ _ := by rw [hprod]; nlinarith only [hpow]

end GoldbachLeftMellin

namespace GoldbachLeftMellin
open MeasureTheory Filter Set Complex Asymptotics

private theorem mellin_error_integral {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) :
    mellin (twistError χ) (-s) = ∫ t in Ioi (1 : ℝ),
      (twistSum χ t - Goldbach.principalFlag χ * t) * (t : ℂ)^(-(s+1)) := by
  have h : (fun t : ℝ => (t : ℂ) ^ (-s - 1) • twistError χ t) =
      (Ioi (1 : ℝ)).indicator (fun t : ℝ =>
        (twistSum χ t - Goldbach.principalFlag χ * t) * (t : ℂ) ^ (-(s+1))) := by
    funext t
    by_cases ht : t ∈ Ioi (1 : ℝ) <;>
      simp [twistError, Set.indicator, ht, smul_eq_mul, show -s-1 = -(s+1) by ring, mul_comm]
  rw [mellin, h, setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1))]

private theorem raw_kernel_integrable {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ => twistSum χ t * (t : ℂ)^(-(s+1))) (Ioi 1) := by
  have hi := (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re < -1) zero_lt_one).const_mul
    (Real.log 4 + 4)
  apply hi.mono' ((twistSum_measurable χ).mul (by fun_prop)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have ht₀ : 0 < t := zero_lt_one.trans ht
  change ‖twistSum χ t * (t : ℂ)^(-(s+1))‖ ≤ _
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht₀, neg_re, add_re, one_re]
  calc
    _ ≤ ((Real.log 4 + 4) * t) * t^(-(s.re+1)) :=
      mul_le_mul_of_nonneg_right (twistSum_norm χ ht₀.le) (Real.rpow_nonneg ht₀.le _)
    _ = _ := by
      rw [mul_assoc, show t * t ^ (-(s.re+1)) = t ^ (-s.re) by
        nth_rw 1 [← Real.rpow_one t]
        rw [← Real.rpow_add ht₀]; congr 1; ring]

private theorem mellin_right {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    s * mellin (twistError χ) (-s) = - logDeriv (Goldbach.regularizedL χ) s - Goldbach.principalFlag χ := by
  let δ := Goldbach.principalFlag χ
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, twistedCoefficient χ k)
      =O[atTop] (fun n : ℕ => (n:ℝ) ^ (1:ℝ)) := by
    apply Asymptotics.IsBigO.of_bound (Real.log 4+4)
    exact Eventually.of_forall fun n => by
      simpa only [twistSum, Nat.floor_natCast, Real.rpow_one, Real.norm_natCast] using
        twistSum_norm χ (Nat.cast_nonneg n)
  have hraw : s * (∫ t in Ioi (1:ℝ), twistSum χ t * (t:ℂ)^(-(s+1))) =
      -logDeriv χ.LFunction s :=
    (LSeries_eq_mul_integral _ zero_le_one hs (χ.LSeriesSummable_twist_vonMangoldt hs) hO).symm.trans
      (LSeries_twistedCoefficient_eq χ hs)
  have he : (-s).re < -1 := by simpa using hs
  have hsing : (s-1) * (∫ t in Ioi (1:ℝ), (t:ℂ)^(-s)) = 1 := by
    rw [integral_Ioi_cpow_of_lt he zero_lt_one, ofReal_one, one_cpow,
      show -s + 1 = -(s - 1) by ring, neg_div_neg_eq]
    field_simp [sub_ne_zero.mpr hs1]
  have hsplit : mellin (twistError χ) (-s) =
      (∫ t in Ioi (1:ℝ), twistSum χ t * (t:ℂ)^(-(s+1))) -
        δ * (∫ t in Ioi (1:ℝ), (t:ℂ)^(-s)) := by
    rw [mellin_error_integral, ← integral_const_mul, ← integral_sub (raw_kernel_integrable χ hs)
      ((integrableOn_Ioi_cpow_of_lt he zero_lt_one).const_mul δ)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have hz : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
    have hp : (t:ℂ)^(-s) = t * (t:ℂ)^(-(s+1)) := by
      conv_lhs => rw [show -s = 1 + (-(s+1)) by ring, cpow_add _ _ hz, cpow_one]
    dsimp [δ]
    rw [hp]
    ring
  have hL := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hs1) hs.le
  have hJ : (∫ t in Ioi (1:ℝ), (t:ℂ)^(-s)) = 1/(s-1) := by
    apply (eq_div_iff (sub_ne_zero.mpr hs1)).2
    rwa [mul_comm]
  rw [hsplit, mul_sub, hraw, hJ, Goldbach.logDeriv_regularizedL_eq χ hs1 hL]
  dsimp [δ]
  field_simp [sub_ne_zero.mpr hs1]
  ring

/-- Mellin transform of the sharp, pole-subtracted sum on the full GRH half-plane. -/
theorem mellin_twistError (hg : Goldbach.GRH) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1/2 < s.re) :
    s * mellin (twistError χ) (-s) = - logDeriv (Goldbach.regularizedL χ) s - Goldbach.principalFlag χ := by
  let U := {z : ℂ | 1/2 < z.re}
  have ho : IsOpen U := continuous_re.isOpen_preimage (Set.Ioi (1/2:ℝ)) isOpen_Ioi
  have hbot (b : ℝ) : twistError χ =O[𝓝[>] 0] (fun t : ℝ => t ^ (-b)) := by
    apply Asymptotics.IsBigO.of_bound 0
    filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 from
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with t ht
    simp [twistError, not_lt.mpr ht.le]
  have han : AnalyticOnNhd ℂ (fun z : ℂ => z * mellin (twistError χ) (-z)) U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    change 1/2 < z.re at hz
    let d := (z.re - 1/2)/2
    have hd : 0 < d := by dsimp [d]; linarith
    have htop := twistError_top hg χ hd
    have hh : twistError χ =O[atTop] (fun x : ℝ => x ^ (-(-(1/2+d)))) := by simpa only [neg_neg]
    have hm := mellin_differentiableAt_of_isBigO_rpow (s := -z) (twistError_loc χ) hh
      (show (-z).re < -(1/2+d) by rw [neg_re]; dsimp [d]; linarith)
      (hbot ((-z).re-1)) (by linarith)
    exact (differentiableAt_id.mul (hm.comp z differentiableAt_id.neg)).differentiableWithinAt
  have hreg : AnalyticOnNhd ℂ (fun z => -logDeriv (Goldbach.regularizedL χ) z - Goldbach.principalFlag χ) U := by
    intro z hz
    have ha := Goldbach.analytic_regularizedL χ z (mem_univ z)
    have hn : Goldbach.regularizedL χ z ≠ 0 := by
      intro h
      have hz' : 1/2 < z.re := hz
      exact hz'.ne' (Goldbach.regularizedL_zero_line χ hg (by linarith) h)
    exact ((ha.deriv.div ha hn).neg.sub analyticAt_const)
  have hagree : (fun z : ℂ => z * mellin (twistError χ) (-z)) =ᶠ[𝓝 (2:ℂ)]
      (fun z => -logDeriv (Goldbach.regularizedL χ) z - Goldbach.principalFlag χ) := by
    filter_upwards [(continuous_re.isOpen_preimage (Set.Ioi (1:ℝ)) isOpen_Ioi).mem_nhds
      (show 1 < (2:ℂ).re by norm_num)] with z hz
    exact mellin_right χ hz
  exact han.eqOn_of_preconnected_of_eventuallyEq hreg (convex_halfSpace_re_gt _).isPreconnected
    (show (2:ℂ) ∈ U by change (1/2:ℝ)<(2:ℂ).re; norm_num) hagree hs

end GoldbachLeftMellin

namespace GoldbachLeftMellin
open Real FourierTransform
open scoped FourierTransform

/-- The logarithmic-coordinate function in the library's Mellin--Fourier convention. -/
noncomputable def logSignal {q : ℕ} (χ : DirichletCharacter ℂ q) (σ u : ℝ) : ℂ :=
  Real.exp (σ*u) • twistError χ (Real.exp (-u))

theorem fourier_logSignal {q : ℕ} (χ : DirichletCharacter ℂ q) (σ t : ℝ) :
    𝓕 (logSignal χ σ) t = mellin (twistError χ) (-(⟨σ, -(2*π*t)⟩ : ℂ)) := by
  rw [mellin_eq_fourier]
  simp only [Complex.neg_re, Complex.neg_im, neg_neg, mul_div_cancel_left₀ _ (by positivity : 2*π ≠ 0)]
  rfl

/-- The constant is uniform over the conductor, the character and the height. -/
theorem fourier_logSignal_bound (hg : Goldbach.GRH) {σ ν : ℝ}
    (hσ : 1/2 < σ) (hσ' : σ ≤ 2) (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      ‖𝓕 (logSignal χ σ) t‖ ≤ C * (q : ℝ)^ν * (1 + |t|) ^ (ν-1) := by
  obtain ⟨C, hC, hline⟩ := Goldbach.norm_logDeriv_regularizedL_le
  let d := σ - 1/2
  let K := 2 * (2+2*π)
  have hd : 0 < d := sub_pos.mpr hσ
  have hK : 0 < K := by dsimp [K]; positivity
  let B := C * (1 + d⁻¹) * K^ν / ν
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨3*(B+1), by positivity, ?_⟩
  intro q _ χ t
  let F := 𝓕 (logSignal χ σ) t
  let s : ℂ := ⟨σ, -(2*π*t)⟩
  let T := 1 + |t|
  have hT : 1 ≤ T := le_add_of_nonneg_right (abs_nonneg t)
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hq0 : 0 < (q:ℝ) := zero_lt_one.trans_le hq
  have him : |s.im| = (2*π)*|t| := by simp [s, abs_mul, abs_of_pos Real.pi_pos]
  have hscale : T ≤ 3*‖s‖ := by
    have hr := Complex.re_le_norm s
    have hi := Complex.abs_im_le_norm s
    change σ ≤ _ at hr
    rw [him] at hi
    have ht := mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three] : (1:ℝ) ≤ 2*π) (abs_nonneg t)
    dsimp [T]; linarith
  have hsep (ρ : ℂ) (hρ : 0 < ρ.re) (hz : Goldbach.regularizedL χ ρ = 0) : d ≤ ‖s-ρ‖ := by
    have hre := Goldbach.regularizedL_zero_line χ hg hρ hz
    calc d = (s-ρ).re := by rw [Complex.sub_re, hre]
         _ ≤ _ := Complex.re_le_norm _
  have hbase := hline q χ s.im σ d (by linarith) hσ' hd hsep
  change ‖logDeriv (Goldbach.regularizedL χ) s‖ ≤ C * Real.log (2 * (q:ℝ) * (2+|s.im|)) * (1+d⁻¹) at hbase
  have harg : 2 * (q:ℝ) * (2 + |s.im|) ≤ K*(q:ℝ)*T := by
    rw [him]
    have ht := abs_nonneg t
    dsimp [K,T]
    nlinarith [mul_nonneg (Nat.cast_nonneg q) ht, mul_nonneg (Nat.cast_nonneg q) Real.pi_pos.le]
  have hlog : Real.log (2 * (q:ℝ) * (2+|s.im|)) ≤ (K^ν * (q:ℝ)^ν * T^ν)/ν := by
    calc
      _ ≤ Real.log (K*(q:ℝ)*T) := Real.log_le_log (by positivity) harg
      _ ≤ (K*(q:ℝ)*T)^ν/ν := Real.log_le_rpow_div (by positivity) hν
      _ = _ := by rw [Real.mul_rpow (by positivity) hT0.le, Real.mul_rpow hK.le hq0.le]
  have hZ : ‖logDeriv (Goldbach.regularizedL χ) s‖ ≤ B * (q:ℝ)^ν * T^ν := by
    calc
      _ ≤ _ := hbase
      _ ≤ C * ((K^ν*(q:ℝ)^ν*T^ν)/ν) * (1+d⁻¹) := by gcongr
      _ = _ := by dsimp [B]; ring
  have hp : 1 ≤ (q:ℝ)^ν*T^ν := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hq hν.le)
    (Real.one_le_rpow hT hν.le)
  have he : s * F = -logDeriv (Goldbach.regularizedL χ) s - Goldbach.principalFlag χ := by
    dsimp only [F]; rw [fourier_logSignal]
    exact mellin_twistError hg χ hσ
  have hmass : ‖s‖ * ‖F‖ ≤ (B+1)*((q:ℝ)^ν*T^ν) := by
    rw [← norm_mul, he]
    calc
      _ ≤ ‖-logDeriv (Goldbach.regularizedL χ) s‖ + ‖Goldbach.principalFlag χ‖ := norm_sub_le ..
      _ ≤ B*(q:ℝ)^ν*T^ν+1 := by rw [norm_neg]; exact add_le_add hZ (flag_norm χ)
      _ ≤ _ := by nlinarith only [hp]
  change ‖F‖ ≤ 3*(B+1)*(q:ℝ)^ν*T^(ν-1)
  rw [Real.rpow_sub_one hT0.ne', ← mul_div_assoc, le_div_iff₀ hT0]
  calc
    ‖F‖*T ≤ ‖F‖*(3*‖s‖) := mul_le_mul_of_nonneg_left hscale (norm_nonneg _)
    _ = 3*(‖s‖*‖F‖) := by ring
    _ ≤ 3*((B+1)*((q:ℝ)^ν*T^ν)) := by gcongr
    _ = _ := by ring

private theorem global_power_envelope (hg : Goldbach.GRH) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {a : ℝ} (ha : 1/2 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → ‖twistError χ x‖ ≤ C*x^a := by
  have ht := twistError_top hg χ (sub_pos.mpr ha)
  rw [show (1/2:ℝ) + (a-1/2) = a by ring] at ht
  obtain ⟨B, hB, he⟩ := ht.exists_pos
  obtain ⟨M, hM⟩ := eventually_atTop.1 he
  let K := Real.log 4 + 5
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨max B (K*(max 1 M)), hB.trans_le (le_max_left ..), ?_⟩
  intro x hx
  have hx₀ := zero_lt_one.trans_le hx
  by_cases hmx : M ≤ x
  · have hh := hM x hmx
    simp only [Real.norm_of_nonneg (Real.rpow_nonneg hx₀.le _)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg hx₀.le _))
  · have hl : ‖twistError χ x‖ ≤ K*x := by
      by_cases h : 1<x
      · rw [twistError, indicator_of_mem h]
        calc _ ≤ ‖twistSum χ x‖ + ‖Goldbach.principalFlag χ * x‖ := norm_sub_le ..
             _ ≤ (Real.log 4+4)*x+1*x := by
               rw [norm_mul, Complex.norm_of_nonneg hx₀.le]
               exact add_le_add (twistSum_norm χ hx₀.le) (mul_le_mul_of_nonneg_right (flag_norm χ) hx₀.le)
             _ = _ := by dsimp [K]; ring
      · rw [twistError, indicator_of_notMem h, norm_zero]; positivity
    have hxM : x ≤ max 1 M := (le_of_lt (lt_of_not_ge hmx)).trans (le_max_right ..)
    calc
      _ ≤ K*x := hl
      _ ≤ K*(max 1 M) := by gcongr
      _ ≤ max B (K*(max 1 M)) := le_max_right ..
      _ ≤ _ := le_mul_of_one_le_right (hB.le.trans (le_max_left ..)) (Real.one_le_rpow hx (by linarith))

theorem logSignal_integrability (hg : Goldbach.GRH) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : 1/2 < σ) :
    Integrable (logSignal χ σ) ∧ MemLp (logSignal χ σ) 2 := by
  let a := (σ + 1/2)/2
  have ha : 1/2 < a := by dsimp [a]; linarith
  have hgap : 0 < σ-a := by dsimp [a]; linarith
  obtain ⟨C, hC, hc⟩ := global_power_envelope hg χ ha
  have hm : Measurable (logSignal χ σ) := by
    unfold logSignal
    exact (by fun_prop : Measurable (fun u : ℝ => Real.exp (σ*u))).smul
      ((twistError_measurable χ).comp (by fun_prop))
  have hen (u : ℝ) : ‖logSignal χ σ u‖ ≤
      (Iic (0:ℝ)).indicator (fun u => C*Real.exp ((σ-a)*u)) u := by
    by_cases hu : u ≤ 0
    · have hx : 1 ≤ Real.exp (-u) := Real.one_le_exp (by linarith)
      rw [logSignal, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, indicator_of_mem hu]
      calc
        _ ≤ Real.exp (σ*u) * (C*(Real.exp (-u))^a) :=
          mul_le_mul_of_nonneg_left (hc _ hx) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_mul]; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    · have hx : ¬1 < Real.exp (-u) := not_lt.mpr (Real.exp_le_one_iff.mpr (by linarith))
      simp [logSignal, twistError, hx, hu]
  have hreal := (integrableOn_exp_mul_Iic hgap 0).const_mul C
  have hI : Integrable (logSignal χ σ) := ((integrable_indicator_iff measurableSet_Iic).mpr hreal).mono'
    hm.aestronglyMeasurable (Eventually.of_forall hen)
  refine ⟨hI, (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 ?_⟩
  have hreal2 := (integrableOn_exp_mul_Iic (by linarith : 0 < 2*(σ-a)) 0).const_mul (C^2)
  apply ((integrable_indicator_iff measurableSet_Iic).mpr hreal2).mono' (by fun_prop)
  filter_upwards with u
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hl := pow_le_pow_left₀ (norm_nonneg _) (hen u) 2
  refine hl.trans_eq ?_
  by_cases hu : u ≤ 0
  · rw [indicator_of_mem hu, indicator_of_mem hu]
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  · have hu' : u ∉ Iic (0 : ℝ) := hu
    rw [indicator_of_notMem hu', indicator_of_notMem hu', zero_pow (by decide)]

end GoldbachLeftMellin
end

section
open MeasureTheory Filter FourierTransform Real
open scoped Topology FourierTransform SchwartzMap ENNReal

namespace GoldbachLeftMellin

set_option maxHeartbeats 800000 in
theorem real_fourier_plancherel {f : ℝ → ℂ} (hf : Integrable f)
    (h₂ : MemLp f 2) (hF : MemLp (𝓕 f) 2) :
    (∫ x : ℝ, ‖f x‖ ^ 2) = ∫ t : ℝ, ‖𝓕 f t‖ ^ 2 := by
  let u := h₂.toLp f
  let v := hF.toLp (𝓕 f)
  have hu : (u : ℝ → ℂ) =ᵐ[volume] f := h₂.coeFn_toLp
  have hv : (v : ℝ → ℂ) =ᵐ[volume] (𝓕 f) := hF.coeFn_toLp
  have heq : 𝓕 u = v := by
    have hinj := LinearMap.ker_eq_bot.mp
      (Lp.ker_toTemperedDistributionCLM_eq_bot (μ := (volume : Measure ℝ)) (F := ℂ) (p := 2))
    apply hinj
    change ((𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) = (v : 𝓢'(ℝ, ℂ))
    rw [← Lp.fourier_toTemperedDistribution_eq]
    ext1 g
    rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
      Lp.toTemperedDistribution_apply]
    have hleft : (∫ x : ℝ, (𝓕 g) x • u x) = ∫ x : ℝ, (𝓕 g) x • f x := by
      apply integral_congr_ae
      filter_upwards [hu] with x hx
      rw [hx]
    have hright : (∫ x : ℝ, g x • v x) = ∫ x : ℝ, g x • 𝓕 f x := by
      apply integral_congr_ae
      filter_upwards [hv] with x hx
      rw [hx]
    rw [hleft, hright]
    have hdual := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner (g.integrable (μ := volume)) hf
    have hflip : (innerₗ ℝ).flip = innerₗ ℝ := by
      exact LinearMap.ext fun x => LinearMap.ext fun y => real_inner_comm (x : ℝ) y
    rw [hflip] at hdual
    exact hdual
  have hnorm (g : ℝ → ℂ) (hg : MemLp g 2) :
      ‖hg.toLp g‖ ^ 2 = ∫ x : ℝ, ‖g x‖ ^ 2 := by
    rw [Lp.norm_def, eLpNorm_congr_ae hg.coeFn_toLp,
      eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hg.aestronglyMeasurable, eLpNorm']
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
    have hi : Integrable (fun x : ℝ => ‖g x‖ ^ 2) := by
      simpa [Real.rpow_two] using hg.integrable_norm_rpow (by norm_num) (by norm_num)
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _)
      hi.aestronglyMeasurable]
    congr 1
    apply lintegral_congr
    intro x
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have he : ‖u‖ = ‖v‖ := (Lp.norm_fourier_eq u).symm.trans (congrArg norm heq)
  exact (hnorm f h₂).symm.trans ((congrArg (fun x : ℝ => x ^ 2) he).trans (hnorm (𝓕 f) hF))

end GoldbachLeftMellin

namespace GoldbachLeftMellin
open Complex Filter Set MeasureTheory Real FourierTransform
open scoped FourierTransform Real

noncomputable def logIncrement (f : ℝ → ℂ) (σ d u : ℝ) : ℂ :=
  (Real.exp (σ*d) : ℂ) * f (u + (-d)) - f u

theorem fourier_logIncrement {f : ℝ → ℂ} (hf : Integrable f) (σ d t : ℝ) :
    𝓕 (logIncrement f σ d) t =
      (Complex.exp ((σ*d : ℝ) - (2*π*d*t : ℝ)*Complex.I) - 1) * 𝓕 f t := by
  let c : ℂ := Real.exp (σ*d)
  let g := f ∘ fun u : ℝ => u + (-d)
  have hg : Integrable g := (measurePreserving_add_right volume (-d)).integrable_comp_of_integrable hf
  have hplus := VectorFourier.fourierIntegral_add (L := innerₗ ℝ) Real.continuous_fourierChar
    continuous_inner (hg.smul c) (hf.smul (-1:ℂ))
  rw [VectorFourier.fourierIntegral_const_smul, VectorFourier.fourierIntegral_const_smul] at hplus
  have htr := VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume (innerₗ ℝ) f (-d)
  have hfun : logIncrement f σ d = c • g + (-1:ℂ) • f := by funext u; simp [logIncrement,c,g,sub_eq_add_neg]
  rw [hfun]
  change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) _ t = _
  rw [hplus]
  change c * (VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) g t) +
    (-1) * (𝓕 f t) = _
  dsimp only [g]; rw [htr]
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, innerₗ_apply_apply, Real.inner_apply]
  change c * (Complex.exp _ * 𝓕 f t) + _ = _
  dsimp only [c]
  rw [Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

private theorem increment_multiplier {σ d β : ℝ} (hσ : 0 ≤ σ) (hσ' : σ ≤ 2)
    (hd : 0 < d) (hd' : d ≤ 1) (hβ : 0 ≤ β) (hβ' : β ≤ 1) (t : ℝ) :
    ‖Complex.exp ((σ*d : ℝ) - (2*π*d*t : ℝ)*Complex.I) - 1‖ ≤
      (Real.exp 2 + 2)*(2+2*π)^β*d^β*(1+|t|)^β := by
  let z : ℂ := (σ*d : ℝ) - (2*π*d*t : ℝ)*Complex.I
  let K := 2+2*π
  let V := K*d*(1+|t|)
  have hK : 0 < K := by dsimp [K]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hz : ‖z‖ ≤ V := by
    calc
      ‖z‖ ≤ ‖((σ*d:ℝ):ℂ)‖ + ‖((2*π*d*t:ℝ):ℂ)*I‖ := norm_sub_le ..
      _ = σ*d + 2*π*d*|t| := by
        rw [Complex.norm_of_nonneg (mul_nonneg hσ hd.le), norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*π*d)]
      _ ≤ V := by
        dsimp [V,K]
        nlinarith [mul_le_mul_of_nonneg_right hσ' hd.le, mul_nonneg hd.le (abs_nonneg t),
          mul_nonneg Real.pi_pos.le hd.le]
  have hw : ‖Complex.exp z - 1‖ ≤ (Real.exp 2 + 2)*V^β := by
    by_cases h : V ≤ 1
    · have hp := Real.self_le_rpow_of_le_one hV.le h hβ'
      calc
        _ ≤ 2*‖z‖ := Complex.norm_exp_sub_one_le (hz.trans h)
        _ ≤ 2*V^β := by gcongr; exact hz.trans hp
        _ ≤ _ := by gcongr; linarith [Real.exp_pos 2]
    · have hzre : z.re ≤ 2 := by
        dsimp [z]; simp only [Complex.mul_I_re,Complex.ofReal_im,neg_zero,sub_zero]
        exact (mul_le_of_le_one_right hσ hd').trans hσ'
      calc
        _ ≤ ‖Complex.exp z‖ + ‖(1:ℂ)‖ := norm_sub_le ..
        _ ≤ Real.exp 2 + 2 := by rw [Complex.norm_exp,norm_one]; gcongr; norm_num
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (le_of_not_ge h) hβ)
  dsimp only [V,K] at hw
  rwa [Real.mul_rpow (mul_nonneg hK.le hd.le) (by positivity),
    Real.mul_rpow hK.le hd.le, ← mul_assoc, ← mul_assoc] at hw

/-- Decay of the Fourier transform controls the fractional translation seminorm. -/
theorem logarithmic_increment_energy {σ ν β : ℝ} (hσ : 0 ≤ σ) (hσ' : σ ≤ 2)
    (hβ : 0 ≤ β) (hβ' : β+ν < 1/2) (hν : 0 ≤ ν) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℝ → ℂ) (D d : ℝ), 0 ≤ D → 0 < d → d ≤ 1 →
      Integrable f → MemLp f 2 →
      (∀ t : ℝ, ‖𝓕 f t‖ ≤ D*(1+|t|)^(ν-1)) →
      (∫ u : ℝ, ‖logIncrement f σ d u‖^2) ≤ K*D^2*d^(2*β) := by
  let k := (Real.exp 2+2)*(2+2*π)^β
  let r := 2*(1-ν-β)
  let w := fun t : ℝ => (1+|t|)^(-r)
  have hk : 0 < k := by dsimp [k]; positivity
  have hr : 1 < r := by dsimp [r]; linarith
  have hwi : Integrable w := by
    simpa only [Real.norm_eq_abs] using (integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=r)
      (by simpa using hr))
  have hw₀ : 0 ≤ ∫ t, w t := integral_nonneg fun t => Real.rpow_nonneg (by positivity) _
  refine ⟨k^2*(1+∫ t, w t), by positivity, ?_⟩
  intro f D d hD hd hd' hf hf₂ hF
  let g := logIncrement f σ d
  have ht : Integrable (f ∘ fun u : ℝ => u + (-d)) :=
    (measurePreserving_add_right volume (-d)).integrable_comp_of_integrable hf
  have ht₂ := hf₂.comp_measurePreserving (measurePreserving_add_right volume (-d))
  have hg : Integrable g := (ht.const_mul (Real.exp (σ*d) : ℂ)).sub hf
  have hg₂ : MemLp g 2 := (ht₂.const_mul (Real.exp (σ*d) : ℂ)).sub hf₂
  have hcont : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar continuous_inner hg
  have hfpoint (t : ℝ) : ‖𝓕 g t‖^2 ≤ (k*D*d^β)^2 * w t := by
    let T := 1 + |t|
    have hT : 0 < T := by dsimp [T]; positivity
    have hp : ‖𝓕 g t‖ ≤ (k*D*d^β) * T^(β+ν-1) := by
      dsimp only [g]
      rw [fourier_logIncrement hf, norm_mul]
      calc
        _ ≤ (k*d^β*T^β) * (D*T^(ν-1)) :=
          mul_le_mul (increment_multiplier hσ hσ' hd hd' hβ (by linarith) t) (hF t)
            (norm_nonneg _) (by positivity)
        _ = _ := by
          rw [show β+ν-1 = β+(ν-1) by ring, Real.rpow_add hT]
          ring
    refine (pow_le_pow_left₀ (norm_nonneg _) hp 2).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (T^(β+ν-1)), ← Real.rpow_mul hT.le]
    dsimp only [w,r,T]; congr 2; push_cast; ring
  have hwin := hwi.const_mul ((k*D*d^β)^2)
  have hspec : Integrable (fun t => ‖𝓕 g t‖^2) := hwin.mono' (by fun_prop)
    (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hfpoint t)
  rw [real_fourier_plancherel hg hg₂ ((memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2 hspec)]
  calc
    _ ≤ ∫ t : ℝ, (k*D*d^β)^2 * w t := integral_mono hspec hwin hfpoint
    _ = (k*D*d^β)^2 * ∫ t, w t := integral_const_mul _ _
    _ ≤ _ := by
      rw [show 2*β=β*2 by ring, Real.rpow_mul hd.le, Real.rpow_two]
      nlinarith [sq_nonneg (k*D*d^β)]

end GoldbachLeftMellin
end

namespace GoldbachLeftMellin
open Complex Filter Set MeasureTheory Real FourierTransform
open scoped FourierTransform

noncomputable def relativeError {q : ℕ} (χ : DirichletCharacter ℂ q) (δ x : ℝ) : ℂ :=
  twistError χ ((1+δ)*x) - twistError χ x

private theorem increment_at_log {q : ℕ} (χ : DirichletCharacter ℂ q) (σ : ℝ)
    {δ x : ℝ} (hδ : 0 < 1+δ) (hx : 0 < x) :
    logIncrement (logSignal χ σ) σ (Real.log (1+δ)) (-Real.log x) =
      (x ^ (-σ) : ℝ) • relativeError χ δ x := by
  have hlog : Real.exp (-( -Real.log x + -Real.log (1+δ))) = (1+δ)*x := by
    rw [show -(-Real.log x + -Real.log (1+δ)) = Real.log (1+δ) + Real.log x by ring,
      Real.exp_add, Real.exp_log hδ, Real.exp_log hx]
  have hw : x^(-σ) = Real.exp (σ*(-Real.log x)) := by rw [Real.rpow_def_of_pos hx]; congr 1; ring
  have hw' : Real.exp (σ*Real.log (1+δ)) * Real.exp (σ*(-Real.log x + -Real.log (1+δ))) =
      Real.exp (σ*(-Real.log x)) := by rw [← Real.exp_add]; congr 1; ring
  rw [logIncrement, logSignal, logSignal, hlog, neg_neg, Real.exp_log hx, hw, relativeError, smul_sub]
  simp only [Complex.real_smul]
  rw [← mul_assoc, ← Complex.ofReal_mul, hw']

private theorem dyadic_transfer {q : ℕ} (χ : DirichletCharacter ℂ q) {σ δ Z : ℝ}
    (hσ : 0 ≤ σ) (hδ : 0 < 1+δ) (hZ : 0 < Z)
    (hG : Integrable (fun u => ‖logIncrement (logSignal χ σ) σ (Real.log (1+δ)) u‖^2)) :
    IntegrableOn (fun x => ‖relativeError χ δ x‖^2) (Icc Z (2*Z)) ∧
    (∫ x in Icc Z (2*Z), ‖relativeError χ δ x‖^2) ≤
      (2*Z)^(1+2*σ) * ∫ u : ℝ, ‖logIncrement (logSignal χ σ) σ (Real.log (1+δ)) u‖^2 := by
  let G := fun u => ‖logIncrement (logSignal χ σ) σ (Real.log (1+δ)) u‖^2
  let V := fun x : ℝ => x⁻¹ • G (-Real.log x)
  have hI : IntegrableOn V (Ioi 0) :=
    (integrableOn_comp_log_Ioi_zero (fun u => G (-u))).2 hG.comp_neg
  have hfull : (∫ x in Ioi 0, V x) = ∫ u, G u := by
    rw [show (∫ x in Ioi 0, V x) = ∫ u, G (-u) from integral_comp_log_Ioi_zero (fun u => G (-u))]
    exact integral_neg_eq_self G volume
  have hs : Icc Z (2*Z) ⊆ Ioi 0 := fun x hx => hZ.trans_le hx.1
  have hV (x : ℝ) (hx : 0 < x) :
      x^(1+2*σ) * V x = ‖relativeError χ δ x‖^2 := by
    simp only [V,G,smul_eq_mul,increment_at_log χ σ hδ hx,norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),mul_pow]
    rw [← Real.rpow_natCast (x^(-σ)), ← Real.rpow_mul hx.le]
    rw [← Real.rpow_neg_one x]
    have hp : x^(1+2*σ)*(x^(-1:ℝ)*x^((-σ)*2)) = 1 := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx, show 1+2*σ+(-1+-σ*2)=0 by ring,Real.rpow_zero]
    push_cast
    linear_combination ‖relativeError χ δ x‖^2 * hp
  have hV₀ (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) : 0 ≤ V x := by
    change 0 ≤ x⁻¹ * _^2
    exact mul_nonneg (inv_nonneg.mpr hx.le) (sq_nonneg _)
  have hM (x : ℝ) (hx : x ∈ Icc Z (2*Z)) : ‖relativeError χ δ x‖^2 ≤ (2*Z)^(1+2*σ)*V x := by
    rw [← hV x (hs hx)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hs hx).le hx.2 (by positivity)) (hV₀ x (hs hx))
  have hm : Measurable (relativeError χ δ) := ((twistError_measurable χ).comp (by fun_prop)).sub (twistError_measurable χ)
  have hbound := (hI.mono_set hs).const_mul ((2*Z)^(1+2*σ))
  have hE : IntegrableOn (fun x => ‖relativeError χ δ x‖^2) (Icc Z (2*Z)) := by
    apply hbound.mono' (hm.norm.pow_const 2).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with x hx
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hM x hx
  refine ⟨hE, ?_⟩
  calc
    _ ≤ ∫ x in Icc Z (2*Z), (2*Z)^(1+2*σ)*V x := setIntegral_mono_on hE hbound measurableSet_Icc hM
    _ = (2*Z)^(1+2*σ) * ∫ x in Icc Z (2*Z), V x := integral_const_mul _ _
    _ ≤ (2*Z)^(1+2*σ) * ∫ x in Ioi 0, V x := mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hI ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hV₀))
        hs.eventuallySubset) (Real.rpow_nonneg (by positivity) _)
    _ = _ := by rw [hfull]

/-- Uniform dyadic mean-square bound for character-twisted von Mangoldt increments.
The exponents are chosen with slack for the eventual short Goldbach windows. -/
theorem dyadic_relative_energy (hg : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (Z h δ : ℝ),
      1 ≤ Z → (q:ℝ) ≤ Z → 1 ≤ h → h ≤ Z → 0 < δ → δ ≤ h/Z →
      IntegrableOn (fun x => ‖relativeError χ δ x‖^2) (Icc Z (2*Z)) ∧
      (∫ x in Icc Z (2*Z), ‖relativeError χ δ x‖^2) ≤ C*Z^(1+(1/1000:ℝ))*h := by
  let σ : ℝ := 1/2+1/10000
  let ν : ℝ := 1/10000
  let β : ℝ := 1/2-1/5000
  have hσ : 1/2 < σ := by norm_num [σ]
  have hσ₀ : 0 ≤ σ := by norm_num [σ]
  have hβ : 0 < β := by norm_num [β]
  have hν : 0 < ν := by norm_num [ν]
  obtain ⟨D,hD,hline⟩ := fourier_logSignal_bound hg hσ (by norm_num [σ]) hν
  obtain ⟨K,hK,henergy⟩ := logarithmic_increment_energy hσ₀ (by norm_num [σ]) hβ.le
    (show β+ν < 1/2 by norm_num [β,ν]) hν.le
  refine ⟨(2:ℝ)^(1+2*σ)*K*D^2, by positivity, ?_⟩
  intro q _ χ Z h δ hZ hq hh hhZ hδ hδ'
  have hZ₀ := zero_lt_one.trans_le hZ
  have hh₀ := zero_lt_one.trans_le hh
  have hd : 0 < Real.log (1+δ) := Real.log_pos (by linarith)
  have hδ0 : 0 < 1+δ := by linarith
  have hlog : Real.log (1+δ) ≤ h/Z := by linarith [Real.log_le_sub_one_of_pos hδ0]
  have hlog1 := hlog.trans ((div_le_one hZ₀).2 hhZ)
  obtain ⟨hf,hf₂⟩ := logSignal_integrability hg χ hσ
  have htrans₂ := hf₂.comp_measurePreserving (measurePreserving_add_right volume (-Real.log (1+δ)))
  have hG₂ : MemLp (logIncrement (logSignal χ σ) σ (Real.log (1+δ))) 2 :=
    (htrans₂.const_mul (Real.exp (σ*Real.log (1+δ)) : ℂ)).sub hf₂
  have hi := (memLp_two_iff_integrable_sq_norm hG₂.aestronglyMeasurable).mp hG₂
  obtain ⟨hint,hweighted⟩ := dyadic_transfer χ hσ₀ hδ0 hZ₀ hi
  refine ⟨hint, hweighted.trans ?_⟩
  have ht := henergy (logSignal χ σ) (D*(q:ℝ)^ν) _ (by positivity) hd hlog1 hf hf₂ (hline q χ)
  have hrq : (q:ℝ)^ν ≤ Z^ν := Real.rpow_le_rpow (Nat.cast_nonneg _) hq hν.le
  have hβ2 : 2*β ≤ 1 := by norm_num [β]
  calc
    _ ≤ (2*Z)^(1+2*σ)*(K*(D*Z^ν)^2*(h/Z)^(2*β)) := by
      apply mul_le_mul_of_nonneg_left (ht.trans ?_) (by positivity)
      gcongr
    _ = ((2:ℝ)^(1+2*σ)*K*D^2)*Z^(1+2*σ+2*ν-2*β)*h^(2*β) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hZ₀.le,
        Real.div_rpow hh₀.le hZ₀.le, Real.rpow_sub hZ₀, Real.rpow_add hZ₀ (1+2*σ) (2*ν),
        show Z^(2*ν) = (Z^ν)^2 by rw [mul_comm, Real.rpow_mul hZ₀.le, Real.rpow_two]]
      ring
    _ ≤ _ := by gcongr <;> first | exact Real.rpow_le_self_of_one_le hh hβ2 | norm_num [σ,ν,β]

end GoldbachLeftMellin

namespace GoldbachLeftMellin
open Complex Filter Set MeasureTheory Real
open scoped BigOperators Interval

noncomputable def additiveError {q : ℕ} (χ : DirichletCharacter ℂ q) (y h : ℕ) : ℂ :=
  twistSum χ (y+h : ℕ) - twistSum χ y - Goldbach.principalFlag χ * (h:ℂ)

private theorem twistSum_distance {q : ℕ} (χ : DirichletCharacter ℂ q) (a : ℕ) {x R : ℝ}
    (ha : (a:ℝ) ≤ x) (hx : x ≤ R) (hR : 1 ≤ R) :
    ‖twistSum χ x - twistSum χ a‖ ≤ (x-a) * Real.log R := by
  have hx₀ := (Nat.cast_nonneg a).trans ha
  have haf : a ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx₀).2 ha
  let f := GoldbachSmoothing.twistedCoefficient χ
  have he (t : ℝ) : twistSum χ t = ∑ n ∈ Finset.range (⌊t⌋₊+1), f n := twistSum_eq χ t
  rw [he, he, Nat.floor_natCast, ← Finset.sum_Ico_eq_sub _ (show a+1 ≤ ⌊x⌋₊+1 by omega)]
  calc
    _ ≤ ∑ k ∈ Finset.Ico (a+1) (⌊x⌋₊+1), ‖f k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Ico (a+1) (⌊x⌋₊+1), Real.log R := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' := Finset.mem_Ico.mp hk
      have hkn : 0 < k := by omega
      have hkr : (k:ℝ) ≤ R := (Nat.cast_le.mpr (show k ≤ ⌊x⌋₊ by omega)).trans ((Nat.floor_le hx₀).trans hx)
      change ‖χ (k:ZMod q) * (ArithmeticFunction.vonMangoldt k:ℂ)‖ ≤ _
      rw [norm_mul, Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans
        (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hkn) hkr))
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico, Nat.cast_sub (by omega)]
      push_cast
      apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg hR)
      linarith [Nat.floor_le hx₀]

private noncomputable def relGrid (Z h J j : ℕ) : ℝ := ((j:ℝ)+1)*h/((J:ℝ)*Z)

private theorem grid_bounds {Z h J j : ℕ} (hZ : 0<Z) (hh : 0<h) (hJ : 0<J) (hj : j<J) :
    0 < relGrid Z h J j ∧ relGrid Z h J j ≤ (h:ℝ)/Z := by
  have hz : (0:ℝ)<Z := by exact_mod_cast hZ
  have hJ' : (0:ℝ)<J := by exact_mod_cast hJ
  have hh' : (0:ℝ)<h := by exact_mod_cast hh
  have hj' : (j:ℝ)+1 ≤ J := by exact_mod_cast hj
  unfold relGrid
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) hz]
  nlinarith [mul_le_mul_of_nonneg_right hj' (mul_nonneg hh'.le hz.le)]

private theorem grid_approx {Z h J : ℕ} (hZ : 0<Z) (hh : 0<h) (hJ : 0<J)
    {x : ℝ} (hx : x ∈ Icc (Z:ℝ) (2*Z)) :
    ∃ j < J, (h:ℝ) ≤ relGrid Z h J j * x ∧
      relGrid Z h J j * x ≤ h + 2*(h:ℝ)/J := by
  have hZ' : (0:ℝ)<Z := by exact_mod_cast hZ
  have hJ' : (0:ℝ)<J := by exact_mod_cast hJ
  have hh' : (0:ℝ)<h := by exact_mod_cast hh
  have hx₀ := hZ'.trans_le hx.1
  let k := ⌈(J:ℝ)*Z/x⌉₊
  have hklo : (J:ℝ)*Z/x ≤ k := Nat.le_ceil _
  have hkhi : (k:ℝ) < (J:ℝ)*Z/x + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk₀ : 0 < k := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < (J:ℝ)*Z/x) hklo)
  have hkJ : k ≤ J := Nat.ceil_le.mpr ((div_le_iff₀ hx₀).2 (mul_le_mul_of_nonneg_left hx.1 hJ'.le))
  refine ⟨k-1, by omega, ?_⟩
  have he : ((k-1:ℕ):ℝ) + 1 = k := by exact_mod_cast (show k - 1 + 1 = k by omega)
  rw [relGrid, he]
  have hlo : (J:ℝ)*Z ≤ (k:ℝ)*x := (div_le_iff₀ hx₀).mp hklo
  have hhi : (k:ℝ)*x ≤ (J:ℝ)*Z + x := by
    have he' := mul_le_mul_of_nonneg_right hkhi.le hx₀.le
    rwa [add_mul,div_mul_cancel₀ _ hx₀.ne',one_mul] at he'
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hJ' hZ')]
    nlinarith [mul_le_mul_of_nonneg_left hlo hh'.le]
  · rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hJ' hZ')]
    have hfactor : ((h:ℝ) + 2*h/J)*((J:ℝ)*Z) = (h:ℝ)*((J:ℝ)*Z)+2*h*Z := by
      field_simp
    rw [hfactor]
    nlinarith [mul_le_mul_of_nonneg_left hhi hh'.le,mul_le_mul_of_nonneg_left hx.2 hh'.le]

/-- Round the relative endpoint upwards so that the discrepancy consists of a single end interval. -/
private theorem additive_grid_row {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {Z h J y : ℕ} (hZ : 2 ≤ Z) (hh : 0<h) (hhZ : h ≤ Z) (hJ : 0<J)
    (hy : y ∈ Finset.Ico Z (2*Z)) {x : ℝ} (hx : x ∈ Ico (y:ℝ) (↑(y+1):ℝ)) :
    ‖additiveError χ y h‖^2 ≤
      2*∑ j ∈ Finset.range J, ‖relativeError χ (relGrid Z h J j) x‖^2 +
        2*((1+2*(h:ℝ)/J)*(1+Real.log (4*(Z:ℝ))))^2 := by
  have ylo := (Finset.mem_Ico.mp hy).1
  have yhi := (Finset.mem_Ico.mp hy).2
  have hZ' : (1:ℝ)<Z := by exact_mod_cast (show 1<Z by omega)
  have hy' : (Z:ℝ) ≤ y := by exact_mod_cast ylo
  have htop : ((y+1:ℕ):ℝ) ≤ 2*(Z:ℝ) := by exact_mod_cast (show y+1 ≤ 2*Z by omega)
  have hxZ : x ∈ Icc (Z:ℝ) (2*Z) := ⟨hy'.trans hx.1, hx.2.le.trans htop⟩
  have hx₁ := hZ'.trans_le hxZ.1
  have hxp : 0 < x := zero_lt_one.trans hx₁
  have hyx : x < (y:ℝ)+1 := by exact_mod_cast hx.2
  have hlog : 0 ≤ Real.log (4*(Z:ℝ)) := Real.log_nonneg (by linarith)
  obtain ⟨j,hj,hlo,hhi⟩ := grid_approx (by omega : 0<Z) hh hJ hxZ
  let δ := relGrid Z h J j
  let t := (1+δ)*x
  have hd := grid_bounds (by omega : 0<Z) hh hJ hj
  have hd₁ : δ ≤ 1 := hd.2.trans ((div_le_one (zero_lt_one.trans hZ')).2 (by exact_mod_cast hhZ))
  have htlo : (↑(y+h):ℝ) ≤ t := by dsimp [t,δ]; push_cast; linarith [hx.1,hlo]
  have hthi : t ≤ 4*(Z:ℝ) := (mul_le_mul (by linarith : 1+δ ≤ 2) hxZ.2 hxp.le (by norm_num)).trans_eq (by ring)
  have ht₁ : 1 < t := hx₁.trans_le (le_mul_of_one_le_left hxp.le (by linarith [hd.1] : 1 ≤ 1+δ))
  have hfloor : ⌊x⌋₊ = y := (Nat.floor_eq_iff hxp.le).2 ⟨hx.1,hyx⟩
  have hbase : twistSum χ x = twistSum χ y := by simp only [twistSum,hfloor,Nat.floor_natCast]
  have hdist := twistSum_distance χ (y+h) htlo hthi (by linarith)
  have hr : relativeError χ δ x =
      (twistSum χ t - twistSum χ y) - Goldbach.principalFlag χ * (δ*x : ℝ) := by
    change twistError χ t - twistError χ x = _
    simp only [twistError,indicator_of_mem (show t ∈ Ioi (1:ℝ) from ht₁),
      indicator_of_mem (show x ∈ Ioi (1:ℝ) from hx₁),hbase]
    dsimp only [t]; push_cast; ring
  have he : additiveError χ y h - relativeError χ δ x =
      (twistSum χ (y+h : ℕ) - twistSum χ t) +
        Goldbach.principalFlag χ * (δ*x-(h:ℝ) : ℝ) := by
    rw [hr,additiveError]; push_cast; ring
  let b := (1+2*(h:ℝ)/J)*(1+Real.log (4*(Z:ℝ)))
  have hdiff : ‖additiveError χ y h - relativeError χ δ x‖ ≤ b := by
    rw [he]
    apply (norm_add_le ..).trans
    rw [norm_sub_rev,norm_mul,Complex.norm_of_nonneg (sub_nonneg.mpr hlo)]
    have hmain := mul_le_mul_of_nonneg_right (flag_norm χ) (sub_nonneg.mpr hlo)
    apply (add_le_add hdist hmain).trans
    have hlen : t-((y+h:ℕ):ℝ) ≤ 1+2*(h:ℝ)/J := by dsimp [t,δ]; push_cast; linarith
    have hp := mul_le_mul_of_nonneg_right hlen hlog
    dsimp only [b]; change δ*x ≤ _ at hhi
    nlinarith only [hp,hhi]
  have hn : ‖additiveError χ y h‖ ≤ ‖relativeError χ δ x‖ + b := by
    calc _ ≤ ‖additiveError χ y h - relativeError χ δ x‖ + ‖relativeError χ δ x‖ := norm_le_norm_sub_add _ _
         _ ≤ _ := by linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hs := Finset.single_le_sum (fun j (_ : j ∈ Finset.range J) => sq_nonneg ‖relativeError χ (relGrid Z h J j) x‖)
    (Finset.mem_range.mpr hj)
  change ‖relativeError χ δ x‖^2 ≤ _ at hs
  change _ ≤ _ + 2*b^2
  nlinarith only [hsq,hs,sq_nonneg (‖relativeError χ δ x‖ - b)]

end GoldbachLeftMellin

namespace GoldbachLeftMellin
open MeasureTheory Set
open scoped BigOperators Interval

/-- Unsmooth the relative step without averaging over the discrete starting point. -/
theorem dyadic_additive_energy (hg : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (Z h J : ℕ),
      2 ≤ Z → q ≤ Z → 0<h → h ≤ Z → 0<J →
      (∑ y ∈ Finset.Ico Z (2*Z), ‖additiveError χ y h‖^2) ≤
        C * J * (Z:ℝ)^(1+(1/1000:ℝ)) * h +
          2*Z*((1+2*(h:ℝ)/J)*(1+Real.log (4*(Z:ℝ))))^2 := by
  obtain ⟨C,hC,hrel⟩ := dyadic_relative_energy hg
  refine ⟨2*C, by positivity, ?_⟩
  intro q _ χ Z h J hZ hq hh hhZ hJ
  let I := Icc (Z:ℝ) (2*(Z:ℝ))
  let b := (1+2*(h:ℝ)/J)*(1+Real.log (4*(Z:ℝ)))
  let f := fun j x => ‖relativeError χ (relGrid Z h J j) x‖^2
  let g := fun x => 2*∑ j ∈ Finset.range J, f j x + 2*b^2
  have hle : (Z:ℝ) ≤ 2*Z := by linarith [show (0:ℝ) ≤ Z from Nat.cast_nonneg Z]
  have hf (j : ℕ) (hj : j ∈ Finset.range J) : IntegrableOn (f j) I ∧
      (∫ x in I, f j x) ≤ C*(Z:ℝ)^(1+(1/1000:ℝ))*h := by
    have hpos := grid_bounds (by omega : 0<Z) hh hJ (Finset.mem_range.mp hj)
    exact hrel q χ Z h (relGrid Z h J j) (by exact_mod_cast (show 1 ≤ Z by omega))
      (by exact_mod_cast hq) (by exact_mod_cast hh) (by exact_mod_cast hhZ) hpos.1 hpos.2
  have hs : IntegrableOn (fun x => ∑ j ∈ Finset.range J, f j x) I :=
    integrable_finsetSum _ fun j hj => (hf j hj).1
  have hc : IntegrableOn (fun _ : ℝ => 2*b^2) I :=
    integrableOn_const (by exact isCompact_Icc.measure_lt_top.ne)
  have hg' : IntegrableOn g I := (hs.const_mul 2).add hc
  have hi : IntegrableOn g (Ico (Z:ℝ) ((2*Z:ℕ):ℝ)) := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact hg'.mono_set Ico_subset_Icc_self
  let F := fun t : ℝ => ‖additiveError χ ⌊t⌋₊ h‖^2
  have hrows := sum_Ico_le_integral_of_le (f:=F) (g:=g) (show Z ≤ 2*Z by omega)
    (fun y hy x hx => by simpa only [F,Nat.floor_natCast] using additive_grid_row χ hZ hh hhZ hJ (Finset.mem_Ico.mpr hy) hx) hi
  simp only [F,Nat.floor_natCast,Nat.cast_mul,Nat.cast_ofNat,intervalIntegral.integral_of_le hle,
    ← integral_Icc_eq_integral_Ioc] at hrows
  have hvol : volume.real I = Z := by
    rw [Real.volume_real_Icc_of_le hle]; ring
  apply hrows.trans
  calc
    (∫ x in I, g x) = 2*(∑ j ∈ Finset.range J, ∫ x in I, f j x) + (Z:ℝ)*(2*b^2) := by
      dsimp only [g]
      rw [integral_add (hs.const_mul 2) hc,integral_const_mul,
        integral_finsetSum _ (fun j hj => (hf j hj).1),setIntegral_const,hvol,smul_eq_mul]
    _ ≤ 2*(∑ _j ∈ Finset.range J, C*(Z:ℝ)^(1+(1/1000:ℝ))*h) + (Z:ℝ)*(2*b^2) := by
      gcongr with j hj
      exact (hf j hj).2
    _ = _ := by rw [Finset.sum_const, Finset.card_range,nsmul_eq_mul]; dsimp only [b]; ring

end GoldbachLeftMellin

namespace GoldbachLeftMellin
open MeasureTheory Finset
open scoped BigOperators Interval

noncomputable def charBand (Z : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  if n ∈ Ioc Z (2*Z) then GoldbachSmoothing.twistedCoefficient χ n - Goldbach.principalFlag χ else 0

private def bandWindow (Z h m : ℕ) := (Ioc Z (2*Z)).filter fun n => m+1-h ≤ n ∧ n ≤ m

private theorem bandMoving {q : ℕ} (χ : DirichletCharacter ℂ q) (Z h m : ℕ) :
    GoldbachWindow.moving (2*Z+1) h (charBand Z χ) m =
      ∑ k ∈ bandWindow Z h m, (GoldbachSmoothing.twistedCoefficient χ k - Goldbach.principalFlag χ) := by
  rw [GoldbachWindow.moving_eq_sum]
  simp only [charBand, ← Finset.sum_filter]
  congr 1
  ext n
  simp only [bandWindow,Finset.mem_filter,Finset.mem_range,Finset.mem_Ioc]
  omega

private theorem bandMoving_zero {q : ℕ} (χ : DirichletCharacter ℂ q) {Z h m : ℕ}
    (hm : m ≤ Z ∨ 2*Z+h ≤ m) :
    GoldbachWindow.moving (2*Z+1) h (charBand Z χ) m = 0 := by
  rw [bandMoving,show bandWindow Z h m = ∅ by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    simp only [bandWindow,mem_filter,mem_Ioc] at hn
    omega, Finset.sum_empty]

private theorem bandMoving_norm {q : ℕ} (χ : DirichletCharacter ℂ q) {Z h m : ℕ} (hZ : 1≤Z) :
    ‖GoldbachWindow.moving (2*Z+1) h (charBand Z χ) m‖ ≤ (h:ℝ)*(1+Real.log (4*(Z:ℝ))) := by
  rw [bandMoving]
  have hz : (1:ℝ) ≤ Z := by exact_mod_cast hZ
  have hcard : (bandWindow Z h m).card ≤ h := by
    have hs : bandWindow Z h m ⊆ Icc (m+1-h) m := fun n hn => mem_Icc.mpr (mem_filter.mp hn).2
    have hi := card_le_card hs
    rw [Nat.card_Icc] at hi
    omega
  calc
    _ ≤ ∑ k ∈ bandWindow Z h m, ‖GoldbachSmoothing.twistedCoefficient χ k - Goldbach.principalFlag χ‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _k ∈ bandWindow Z h m, (1+Real.log (4*(Z:ℝ))) := by
      apply sum_le_sum
      intro k hk
      obtain ⟨hkl,hku⟩ := mem_Ioc.mp (mem_filter.mp hk).1
      have hkr : (k:ℝ) ≤ 4*(Z:ℝ) := by exact_mod_cast (show k ≤ 4*Z by omega)
      have hkp : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
      have hnorm : ‖GoldbachSmoothing.twistedCoefficient χ k‖ ≤ Real.log (4*(Z:ℝ)) := by
        change ‖χ (k:ZMod q) * (ArithmeticFunction.vonMangoldt k:ℂ)‖ ≤ _
        rw [norm_mul, Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans
          (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hkp hkr))
      exact (norm_sub_le ..).trans ((add_le_add hnorm (flag_norm χ)).trans_eq (add_comm ..))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by linarith [Real.log_nonneg (by linarith : 1 ≤ 4*(Z:ℝ))])

private theorem bandMoving_full {q : ℕ} (χ : DirichletCharacter ℂ q) {Z h m : ℕ}
    (hm : m ∈ Icc (Z+h) (2*Z)) :
    GoldbachWindow.moving (2*Z+1) h (charBand Z χ) m = additiveError χ (m-h) h := by
  have hm' := mem_Icc.mp hm
  have he : bandWindow Z h m = Ico (m-h+1) (m+1) := by
    ext k
    simp only [bandWindow,mem_filter,mem_Ico,mem_Ioc]
    omega
  have hs (a : ℕ) : twistSum χ a = ∑ k ∈ range (a+1), GoldbachSmoothing.twistedCoefficient χ k := by
    simpa only [Nat.floor_natCast, GoldbachProgression.twistedVonMangoldt,
      GoldbachSmoothing.twistedCoefficient,Pi.mul_apply] using twistSum_eq χ (a:ℝ)
  rw [bandMoving,he,Finset.sum_sub_distrib,Finset.sum_Ico_eq_sub _ (by omega),
    sum_const,Nat.card_Ico,show m+1-(m-h+1)=h by omega,additiveError,
    Nat.sub_add_cancel (by omega : h ≤ m),hs,hs,nsmul_eq_mul,mul_comm (h:ℂ)]

private theorem band_moving_energy (hg : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (Z h J : ℕ),
      2 ≤ Z → q ≤ Z → 0<h → h ≤ Z → 0<J →
      (∑ m ∈ range (2*Z+1+h), ‖GoldbachWindow.moving (2*Z+1) h (charBand Z χ) m‖^2) ≤
        C*J*(Z:ℝ)^(1+(1/1000:ℝ))*h +
        2*Z*((1+2*(h:ℝ)/J)*(1+Real.log (4*(Z:ℝ))))^2 +
        (2*h:ℝ)*((h:ℝ)*(1+Real.log (4*(Z:ℝ))))^2 := by
  obtain ⟨C,hC,hdy⟩ := dyadic_additive_energy hg
  refine ⟨C,hC,?_⟩
  intro q _ χ Z h J hZ hq hh hhZ hJ
  let g := fun m => ‖GoldbachWindow.moving (2*Z+1) h (charBand Z χ) m‖^2
  let S := range (2*Z+1+h)
  let U := Icc (Z+h) (2*Z)
  let B := Ico (Z+1) (Z+h) ∪ Ioc (2*Z) (2*Z+h)
  have hBcard : B.card ≤ 2*h := by
    have hb := Finset.card_union_le (Ico (Z+1) (Z+h)) (Ioc (2*Z) (2*Z+h))
    simp only [Nat.card_Ico,Nat.card_Ioc] at hb
    dsimp [B]; omega
  have hsub : ∑ m ∈ S, g m ≤ ∑ m ∈ U, g m + ∑ m ∈ B, g m := by
    have he : ∑ m ∈ S, g m = ∑ m ∈ S.filter (fun m => m ∈ U ∨ m ∈ B), g m := by
      rw [sum_filter]
      apply sum_congr rfl
      intro m hm
      by_cases hmem : m ∈ U ∨ m ∈ B
      · rw [ite_eq_left hmem]
      · rw [ite_eq_right hmem]
        have hk : m ≤ Z ∨ 2*Z+h ≤ m := by
          simp only [U,B,mem_Icc,mem_union,mem_Ico,mem_Ioc] at hmem
          omega
        simp [g,bandMoving_zero χ hk]
    rw [he]
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t:=U∪B) (fun m hm => mem_union.mpr (mem_filter.mp hm).2)
      (fun i _ _ => sq_nonneg _))
    have hd : Disjoint U B := by
      apply disjoint_left.mpr
      intro m hm hb
      simp only [U,mem_Icc] at hm
      simp only [B,mem_union,mem_Ico,mem_Ioc] at hb
      omega
    rw [Finset.sum_union hd]
  have hU : ∑ m ∈ U, g m ≤ ∑ y ∈ Ico Z (2*Z), ‖additiveError χ y h‖^2 := by
    have hmap : U.image (fun m => m-h) ⊆ Ico Z (2*Z) := by
      intro y hy
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hy
      have := mem_Icc.mp hm
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    calc
      _ = ∑ m ∈ U, ‖additiveError χ (m-h) h‖^2 :=
        sum_congr rfl fun m hm => by dsimp only [g]; rw [bandMoving_full χ hm]
      _ = ∑ y ∈ U.image (fun m => m-h), ‖additiveError χ y h‖^2 := by
        symm; apply sum_image
        intro m hm n hn he
        have hm' := mem_Icc.mp hm
        have hn' := mem_Icc.mp hn
        dsimp only at he; omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hmap fun _ _ _ => sq_nonneg _
  have hB : ∑ m ∈ B, g m ≤ (2*h:ℝ)*((h:ℝ)*(1+Real.log (4*(Z:ℝ))))^2 := by
    calc
      _ ≤ ∑ _m ∈ B, ((h:ℝ)*(1+Real.log (4*(Z:ℝ))))^2 :=
        sum_le_sum fun m _ => pow_le_pow_left₀ (norm_nonneg _) (bandMoving_norm χ (m:=m) (by omega)) 2
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hBcard) (sq_nonneg _)
  exact hsub.trans (add_le_add (hU.trans (hdy q χ Z h J hZ hq hh hhZ hJ)) hB)

/-- A rational-centered low-frequency bound for each centered character polynomial. -/
theorem band_character_energy (hg : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (Z h J : ℕ) (w : ℝ),
      2 ≤ Z → q ≤ Z → 0<h → h ≤ Z → 0<J → 0≤w → 6*(h:ℝ)*w ≤ 1 →
      (h:ℝ)^2/4*(∫ t in (-w)..w, ‖GoldbachWindow.poly (2*Z+1) (charBand Z χ) t‖^2) ≤
        C*J*(Z:ℝ)^(1+(1/1000:ℝ))*h +
        2*Z*((1+2*(h:ℝ)/J)*(1+Real.log (4*(Z:ℝ))))^2 +
        (2*h:ℝ)*((h:ℝ)*(1+Real.log (4*(Z:ℝ))))^2 := by
  obtain ⟨C,hC,hM⟩ := band_moving_energy hg
  refine ⟨C,hC,?_⟩
  intro q _ χ Z h J w hZ hq hh hhZ hJ hw hwidth
  exact (GoldbachWindow.low_frequency_le (2*Z+1) h (charBand Z χ) w hh hw hwidth).trans
    (hM q χ Z h J hZ hq hh hhZ hJ)

end GoldbachLeftMellin

namespace GoldbachLeftMellin
open MeasureTheory Finset Complex
open scoped BigOperators Interval
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

private noncomputable def phaseWeight {q : ℕ} [NeZero q] (a : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  GoldbachDensity.charCoefficient (fun u : (ZMod q)ˣ => GoldbachDensity.rationalAdditivePhase q a u) χ

private noncomputable def unitPhase (q a n : ℕ) [NeZero q] : ℂ :=
  if IsUnit (n:ZMod q) then GoldbachDensity.rationalAdditivePhase q a n else 0

private theorem phase_invert (q a n : ℕ) [NeZero q] :
    ∑ χ : DirichletCharacter ℂ q, phaseWeight a χ * χ (n:ZMod q) = unitPhase q a n := by
  classical
  by_cases h : IsUnit (n:ZMod q)
  · have hi := GoldbachDensity.charCoefficient_inversion
      (fun u : (ZMod q)ˣ => GoldbachDensity.rationalAdditivePhase q a u) h.unit
    simpa only [phaseWeight,unitPhase,ite_eq_left h,IsUnit.unit_spec] using hi
  · simp [phaseWeight,unitPhase,h,MulChar.map_nonunit _ h]

private theorem phase_main (q a : ℕ) [NeZero q] :
    ∑ χ : DirichletCharacter ℂ q, phaseWeight a χ * Goldbach.principalFlag χ =
      GoldbachGRHWindow.additiveModel q a := by
  classical
  simp only [Goldbach.principalFlag,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  unfold phaseWeight GoldbachDensity.charCoefficient GoldbachGRHWindow.additiveModel
  simp [GoldbachDensity.rationalAdditivePhase]

private theorem phase_norm_sq_sum (q a : ℕ) [NeZero q] :
    ∑ χ : DirichletCharacter ℂ q, ‖phaseWeight a χ‖^2 = 1 :=
  GoldbachDensity.charCoefficient_sq_sum _ (fun u => GoldbachDensity.norm_rationalAdditivePhase q a u)

private theorem charBand_poly {q : ℕ} (χ : DirichletCharacter ℂ q) (Z : ℕ) (β : ℝ) :
    GoldbachWindow.poly (2*Z+1) (charBand Z χ) β =
      ∑ n ∈ Ioc Z (2*Z), (GoldbachSmoothing.twistedCoefficient χ n-Goldbach.principalFlag χ) *
        GoldbachFourthMoment.phase ((n:ℝ)*β) := by
  unfold GoldbachWindow.poly charBand
  simp_rw [ite_mul,zero_mul]
  rw [←sum_filter]
  congr 1
  ext n
  simp only [mem_filter,mem_range,mem_Ioc]; omega

private noncomputable def charCombination (q a Z : ℕ) [NeZero q] (β : ℝ) :=
  ∑ χ : DirichletCharacter ℂ q, phaseWeight a χ * GoldbachWindow.poly (2*Z+1) (charBand Z χ) β

private theorem charCombination_eq (q a Z : ℕ) [NeZero q] (β : ℝ) :
    charCombination q a Z β =
      ∑ n ∈ Ioc Z (2*Z), (unitPhase q a n*(ArithmeticFunction.vonMangoldt n:ℂ) -
        GoldbachGRHWindow.additiveModel q a)*GoldbachFourthMoment.phase ((n:ℝ)*β) := by
  classical
  unfold charCombination
  simp_rw [charBand_poly,mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro n _
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  simp only [GoldbachSmoothing.twistedCoefficient,Pi.mul_apply,mul_sub,← mul_assoc,Finset.sum_sub_distrib,
    ← Finset.sum_mul, phase_invert,phase_main]

private theorem charCombination_sq (q a Z : ℕ) [NeZero q] (β : ℝ) :
    ‖charCombination q a Z β‖^2 ≤
      ∑ χ : DirichletCharacter ℂ q, ‖GoldbachWindow.poly (2*Z+1) (charBand Z χ) β‖^2 := by
  classical
  let u := fun χ : DirichletCharacter ℂ q => ‖phaseWeight a χ‖
  let v := fun χ : DirichletCharacter ℂ q => ‖GoldbachWindow.poly (2*Z+1) (charBand Z χ) β‖
  have hab : ‖charCombination q a Z β‖ ≤ ∑ χ, u χ * v χ := by
    dsimp only [charCombination,u,v]; simpa only [norm_mul] using norm_sum_le
      Finset.univ (fun χ : DirichletCharacter ℂ q => phaseWeight a χ * GoldbachWindow.poly (2*Z+1) (charBand Z χ) β)
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  change _ ≤ (∑ χ : DirichletCharacter ℂ q, ‖phaseWeight a χ‖^2) * _ at hh
  rw [phase_norm_sq_sum,one_mul] at hh
  exact (pow_le_pow_left₀ (norm_nonneg _) hab 2).trans hh

private theorem unitPhase_norm_le (q a n : ℕ) [NeZero q] : ‖unitPhase q a n‖ ≤ 1 := by
  unfold unitPhase
  split_ifs
  · exact (GoldbachDensity.norm_rationalAdditivePhase ..).le
  · simp

private theorem primePower_term (q a Z n : ℕ) [NeZero q] (hq : q ≤ Z) (hn : n ∈ Ioc Z (2*Z)) :
    ‖GoldbachGRHWindow.primeLog n * ZMod.stdAddChar ((a:ZMod q)*(n:ZMod q)) -
      unitPhase q a n * (ArithmeticFunction.vonMangoldt n:ℂ)‖ ≤
      if n.Prime then 0 else ArithmeticFunction.vonMangoldt n := by
  by_cases hp : n.Prime
  · have hun : IsUnit (n:ZMod q) := (ZMod.isUnit_iff_coprime ..).2
      (Nat.coprime_of_lt_prime (NeZero.ne q) (hq.trans_lt (mem_Ioc.mp hn).1) hp)
    simp [GoldbachGRHWindow.primeLog,hp,unitPhase,hun,GoldbachDensity.rationalAdditivePhase,
      ArithmeticFunction.vonMangoldt_apply_prime hp,mul_comm]
  · simp only [GoldbachGRHWindow.primeLog,ite_eq_right hp,Complex.ofReal_zero,zero_mul,zero_sub,norm_neg,norm_mul,
      Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (unitPhase_norm_le q a n)

private theorem exception_residual (q a Z : ℕ) [NeZero q] (hZ : 2 ≤ Z) (hq : q ≤ Z) (β : ℝ) :
    ‖(BulkCircle.S Z Z ((a:ℝ)/q+β) - Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.unitMean q a * BulkCircle.U Z Z β) -
      charCombination q a Z β‖ ≤ 8*Real.sqrt Z*(1+Real.log (4*(Z:ℝ))) := by
  classical
  let b := GoldbachGRHAnalytic.errorCoeff (a:ZMod q)
  let e := fun n : ℕ => GoldbachFourthMoment.phase ((n:ℝ)*β)
  let c := fun n : ℕ => unitPhase q a n * (ArithmeticFunction.vonMangoldt n:ℂ) - GoldbachGRHWindow.additiveModel q a
  have hde : (BulkCircle.S Z Z ((a:ℝ)/q+β) - Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.unitMean q a * BulkCircle.U Z Z β) =
      (∑ n ∈ Ioc Z (2*Z), b n * e n) + b (2*Z+1)*e (2*Z+1) := by
    rw [← BeaumontSmallModuliBand.band_error_eq q a Z Z]
    change (∑ n ∈ range (Z+Z+2), b n * e n) - (∑ n ∈ range (Z+1), b n * e n) = _
    rw [show Z+Z+2=(2*Z+1)+1 by omega,sum_range_succ]
    have he : (∑ n ∈ range (2*Z+1), b n*e n) - ∑ n ∈ range (Z+1), b n*e n =
        ∑ n ∈ Ioc Z (2*Z), b n*e n := by
      rw [← sum_Ico_eq_sub _ (by omega)]
      congr 1
      ext n; simp only [mem_Ico,mem_Ioc]; omega
    linear_combination he
  have hnorm (n : ℕ) : ‖e n‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hZ₁ : (1:ℝ) ≤ Z := by exact_mod_cast (show 1≤Z by omega)
  have hlog : 0 ≤ Real.log (4*(Z:ℝ)) := Real.log_nonneg (by linarith)
  have hmono : Real.log (2*(Z:ℝ)) ≤ Real.log (4*(Z:ℝ)) := Real.log_le_log (by linarith) (by linarith)
  have hpow : (∑ n ∈ Ioc Z (2*Z), if n.Prime then (0:ℝ) else ArithmeticFunction.vonMangoldt n)
      ≤ 2*Real.sqrt (2*(Z:ℝ))*Real.log (2*(Z:ℝ)) := by
    calc
      _ = ∑ n ∈ (Ioc Z (2*Z)).filter (fun n => ¬n.Prime), ArithmeticFunction.vonMangoldt n := by
        rw [sum_filter]; simp only [ite_not]
      _ ≤ ∑ n ∈ (Ioc 0 (2*Z)).filter (fun n => ¬n.Prime), ArithmeticFunction.vonMangoldt n := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        intro n hn
        simp only [mem_filter,mem_Ioc] at hn ⊢
        exact ⟨⟨by omega,hn.1.2⟩,hn.2⟩
      _ = Chebyshev.psi (2*(Z:ℝ))-Chebyshev.theta (2*(Z:ℝ)) := by
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,show 2*(Z:ℝ) = ((2*Z:ℕ):ℝ) by norm_cast,Nat.floor_natCast]
      _ ≤ _ := Chebyshev.psi_sub_theta_le (by linarith)
  have hmain : ‖∑ n ∈ Ioc Z (2*Z), (b n-c n)*e n‖ ≤
      2*Real.sqrt (2*(Z:ℝ))*Real.log (2*(Z:ℝ)) := by
    apply (norm_sum_le _ _).trans
    apply le_trans _ hpow
    apply sum_le_sum
    intro n hn
    rw [norm_mul,hnorm,mul_one]
    dsimp only [b,c,GoldbachGRHAnalytic.errorCoeff]
    rw [sub_sub_sub_cancel_right]
    exact primePower_term q a Z n hq hn
  have hendpoint : ‖b (2*Z+1)*e (2*Z+1)‖ ≤ 1+Real.log (4*(Z:ℝ)) := by
    rw [norm_mul,hnorm,mul_one]
    have hunit : ‖GoldbachGRHWindow.additiveModel q (a:ZMod q)‖ ≤ 1 := by
      rw [BeaumontSmallModuliBand.additiveModel_eq_unitMean]
      exact BulkCircle.unitMean_norm q a (NeZero.pos q)
    apply (norm_sub_le ..).trans
    rw [norm_mul,show ‖(ZMod.stdAddChar ((a:ZMod q)*((2*Z+1:ℕ):ZMod q)):ℂ)‖ = 1 from
      GoldbachDensity.norm_rationalAdditivePhase q a _,mul_one]
    have hprime : ‖GoldbachGRHWindow.primeLog (2*Z+1)‖ ≤ Real.log (4*(Z:ℝ)) := by
      unfold GoldbachGRHWindow.primeLog
      split_ifs
      · rw [Complex.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤2*Z+1 by omega)))]
        exact Real.log_le_log (by positivity) (by exact_mod_cast (show 2*Z+1≤4*Z by omega))
      · simpa using hlog
    linarith
  have hr : Real.sqrt (2*(Z:ℝ)) ≤ 2*Real.sqrt Z := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    gcongr
    norm_num
  have hzroot : 1 ≤ Real.sqrt (Z:ℝ) := by simpa using Real.sqrt_le_sqrt hZ₁
  have htotal : 2*Real.sqrt (2*(Z:ℝ))*Real.log (2*(Z:ℝ)) ≤ 4*Real.sqrt Z*Real.log (4*(Z:ℝ)) := by
    calc
      _ ≤ 2*(2*Real.sqrt Z)*Real.log (4*(Z:ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num)) hmono (Real.log_nonneg (by linarith)) (by positivity)
      _ = _ := by ring
  rw [hde,charCombination_eq]
  change ‖(_ + _) - ∑ n ∈ Ioc Z (2*Z), c n * e n‖ ≤ _
  rw [add_sub_right_comm, ← sum_sub_distrib]
  simp_rw [← sub_mul]
  apply (norm_add_le ..).trans
  have hs := add_le_add (hmain.trans htotal) hendpoint
  exact hs.trans (by nlinarith [mul_le_mul_of_nonneg_right hzroot hlog])

end GoldbachLeftMellin

namespace GoldbachLeftMellin
open MeasureTheory Finset Complex
open scoped BigOperators Interval
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

private noncomputable def primeBandError (q a Z : ℕ) (t : ℝ) : ℂ :=
  BulkCircle.S Z Z ((a:ℝ)/q+t) - Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.unitMean q a * BulkCircle.U Z Z t

private theorem continuous_primeBandError (q a Z : ℕ) : Continuous (primeBandError q a Z) := by
  unfold primeBandError BulkCircle.S BulkCircle.U Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum
    Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.kernel
    Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
  fun_prop

theorem rational_error_energy (hg : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (a Z h J : ℕ) (w : ℝ),
      2 ≤ Z → q ≤ Z → 0<h → h ≤ Z → 0<J → 0≤w → 6*(h:ℝ)*w ≤ 1 →
      (∫ β in (-w)..w, ‖primeBandError q a Z β‖^2) ≤
        8*q*(C*J*(Z:ℝ)^(1+(1/1000:ℝ))*h +
          2*Z*((1+2*(h:ℝ)/J)*(1+Real.log (4*(Z:ℝ))))^2 +
          (2*h:ℝ)*((h:ℝ)*(1+Real.log (4*(Z:ℝ))))^2)/(h:ℝ)^2 +
          4*w*(8*Real.sqrt Z*(1+Real.log (4*(Z:ℝ))))^2 := by
  classical
  obtain ⟨C,hC,hbands⟩ := band_character_energy hg
  refine ⟨C,hC,?_⟩
  intro q _ a Z h J w hZ hq hh hhZ hJ hw hwidth
  let L := 1+Real.log (4*(Z:ℝ))
  let B := 8*Real.sqrt Z*L
  let E := C*J*(Z:ℝ)^(1+(1/1000:ℝ))*h + 2*Z*((1+2*(h:ℝ)/J)*L)^2 + (2*h:ℝ)*((h:ℝ)*L)^2
  let P := fun χ : DirichletCharacter ℂ q => GoldbachWindow.poly (2*Z+1) (charBand Z χ)
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hp (χ : DirichletCharacter ℂ q) : Continuous (fun t => ‖P χ t‖^2) := by
    unfold P GoldbachWindow.poly GoldbachFourthMoment.phase; fun_prop
  have hA (χ : DirichletCharacter ℂ q) : (∫ t in (-w)..w, ‖P χ t‖^2) ≤ 4*E/(h:ℝ)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hh')).2
    have hb := hbands q χ Z h J w hZ hq hh hhZ hJ hw hwidth
    change (h:ℝ)^2/4*(∫ t in (-w)..w, ‖P χ t‖^2) ≤ E at hb
    linarith
  have hsum : (∑ χ : DirichletCharacter ℂ q, ∫ t in (-w)..w, ‖P χ t‖^2) ≤ (q:ℝ)*(4*E/(h:ℝ)^2) := by
    calc _ ≤ ∑ _χ : DirichletCharacter ℂ q, 4*E/(h:ℝ)^2 := sum_le_sum fun χ _ => hA χ
         _ = (q.totient:ℝ)*(4*E/(h:ℝ)^2) := by
           rw [sum_const, card_univ, ← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,
             nsmul_eq_mul]
         _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le q)) (by positivity)
  have hpoint (t : ℝ) : ‖primeBandError q a Z t‖^2 ≤
      2*(∑ χ : DirichletCharacter ℂ q, ‖P χ t‖^2) + 2*B^2 := by
    have hd := exception_residual q a Z hZ hq t
    change ‖primeBandError q a Z t -charCombination q a Z t‖ ≤ B at hd
    have hn := norm_le_norm_sub_add (primeBandError q a Z t) (charCombination q a Z t)
    have hn' : ‖primeBandError q a Z t‖ ≤ B+‖charCombination q a Z t‖ := by linarith
    have hp' := pow_le_pow_left₀ (norm_nonneg _) hn' 2
    have hsq := charCombination_sq q a Z t
    change _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖P χ t‖^2 at hsq
    nlinarith only [hp',hsq,sq_nonneg (B-‖charCombination q a Z t‖)]
  have hscont : Continuous (fun t => ∑ χ : DirichletCharacter ℂ q, ‖P χ t‖^2) :=
    continuous_finsetSum _ fun χ _ => hp χ
  calc
    _ ≤ ∫ t in (-w)..w, (2*(∑ χ : DirichletCharacter ℂ q, ‖P χ t‖^2) + 2*B^2) :=
      intervalIntegral.integral_mono_on (by linarith) (((continuous_primeBandError ..).norm.pow 2).intervalIntegrable ..)
        (((hscont.const_mul 2).add continuous_const).intervalIntegrable ..) (fun t _ => hpoint t)
    _ = 2*(∑ χ : DirichletCharacter ℂ q, ∫ t in (-w)..w, ‖P χ t‖^2) + 4*w*B^2 := by
      rw [intervalIntegral.integral_add ((hscont.const_mul 2).intervalIntegrable ..) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun χ _ => (hp χ).intervalIntegrable ..),
        intervalIntegral.integral_const]
      simp only [smul_eq_mul]; ring
    _ ≤ 2*((q:ℝ)*(4*E/(h:ℝ)^2)) + 4*w*B^2 := by gcongr
    _ = _ := by dsimp only [B,E,L]; ring

end GoldbachLeftMellin

namespace GoldbachLeftMellin
open MeasureTheory Finset
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open scoped BigOperators Interval

private theorem error_budget {C Z k q h L P w : ℝ}
    (hC : 0 ≤ C) (hZ : 1 ≤ Z) (hk : 32 ≤ k) (hq : 1 ≤ q) (hq' : q ≤ k^3)
    (hh : 0 < h) (hlo : q*k^3 ≤ 32*h) (hhi : h ≤ q*k^3) (hkZ : k^10 ≤ Z)
    (hL : 1 ≤ L) (hP : 1 ≤ P) (hw : w ≤ 2/k) :
    8*q*(C*k^2*(Z*P)*h + 2*Z*((1+2*h/k^2)*L)^2 + 2*h*(h*L)^2)/h^2 +
      4*w*(8*Real.sqrt Z*L)^2 ≤ (256*C+1024)*Z*P*L^2/k := by
  have hk₀ : 0 < k := by linarith
  have hk₁ : 1 ≤ k := by linarith
  have hq₀ := zero_lt_one.trans_le hq
  have hL₂ : 1 ≤ L^2 := one_le_pow₀ hL
  have hJ : k^2 ≤ h := by
    have hleft : 32*k^2 ≤ k*k^2 := mul_le_mul_of_nonneg_right hk (sq_nonneg _)
    have hright := le_mul_of_one_le_left (pow_nonneg hk₀.le 3) hq
    nlinarith only [hleft,hright,hlo]
  have h1 : q*k^2/h ≤ 32/k := by
    rw [div_le_div_iff₀ hh hk₀]
    nlinarith only [hlo]
  have hf : 1+2*h/k^2 ≤ 3*h/k^2 := by
    have hp := (div_le_div_iff_of_pos_right (sq_pos_of_pos hk₀)).2 hJ
    field_simp [hk₀.ne']
    linarith
  have h2 : q*(1+2*h/k^2)^2/h^2 ≤ 9/k := by
    calc
      _ ≤ q*(3*h/k^2)^2/h^2 := by gcongr
      _ = 9*q/k^4 := by field_simp; ring
      _ ≤ _ := by
        rw [div_le_div_iff₀ (pow_pos hk₀ _) hk₀]
        nlinarith only [mul_le_mul_of_nonneg_right hq' hk₀.le]
  have h3 : q*h ≤ Z/k := by
    rw [le_div_iff₀ hk₀]
    calc
      _ ≤ k^3*(k^3*k^3)*k := by
        have hhbound := hhi.trans (mul_le_mul_of_nonneg_right hq' (pow_nonneg hk₀.le 3))
        gcongr
      _ = k^10 := by ring
      _ ≤ _ := hkZ
  let base := Z*P*L^2
  have h0 : 0 ≤ base := by dsimp [base]; positivity
  have hb1 : Z*P ≤ base := le_mul_of_one_le_right (by positivity) hL₂
  have hb2 : Z*L^2 ≤ base := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) hP) (sq_nonneg _)
  have hs : (8*Real.sqrt Z*L)^2 = 64*Z*L^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (by linarith)]; ring
  rw [hs]
  calc
    _ = 8*C*(q*k^2/h)*(Z*P) + 16*(q*(1+2*h/k^2)^2/h^2)*(Z*L^2) +
        16*(q*h)*L^2 + 256*w*(Z*L^2) := by field_simp; ring
    _ ≤ 8*C*(32/k)*base + 16*(9/k)*base + 16*(Z/k)*L^2 + 256*(2/k)*base := by
      gcongr
    _ = (256*C*base + 144*base + 16*(Z*L^2) + 512*base)/k := by ring
    _ ≤ ((256*C+1024)*base)/k := by
      apply div_le_div_of_nonneg_right _ hk₀.le
      linarith only [hb2,h0]
    _ = _ := by dsimp only [base]; ring

/-- Power saving uniform up to all the denominators in the Dirichlet approximation. -/
theorem scaled_rational_energy (hg : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (a Z k : ℕ),
      2 ≤ Z → 32≤k → q≤k^3 → k^10≤Z →
      (∫ β in (-(2/((q:ℝ)*(k:ℝ)^3)))..(2/((q:ℝ)*(k:ℝ)^3)),
        ‖BulkCircle.S Z Z ((a:ℝ)/q+β) -
          Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.unitMean q a * BulkCircle.U Z Z β‖^2) ≤
        C*(Z:ℝ)*(Z:ℝ)^(1/1000:ℝ)*(1+Real.log (4*(Z:ℝ)))^2/k := by
  obtain ⟨C,hC,hper⟩ := rational_error_energy hg
  refine ⟨256*C+1024, by positivity, ?_⟩
  intro q _ a Z k hZ hk hq hkZ
  let h := (q*k^3)/16
  have hk' : (32:ℝ) ≤ k := by exact_mod_cast hk
  have hZ' : (1:ℝ) ≤ Z := by exact_mod_cast (show 1≤Z by omega)
  have hk₀ : (0:ℝ) < k := by linarith
  have hq₀ : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hqk : q ≤ q*k^3 := Nat.le_mul_of_pos_right q (pow_pos (by omega) _)
  have hk3 : 32 ≤ k^3 := hk.trans (Nat.le_self_pow (by decide) _)
  have hqk32 : 32 ≤ q*k^3 := hk3.trans (Nat.le_mul_of_pos_left _ (NeZero.pos q))
  have hpos : 0<h := by dsimp [h]; omega
  have hlo : q*k^3 ≤ 32*h := by dsimp [h]; omega
  have hhi : 16*h ≤ q*k^3 := by dsimp [h]; omega
  have hk6 : q*k^3 ≤ k^6 := calc
    _ ≤ k^3*k^3 := Nat.mul_le_mul_right _ hq
    _ = _ := by ring
  have hk10 : k^6 ≤ k^10 := Nat.pow_le_pow_right (by omega) (by decide)
  have hqZ := hqk.trans (hk6.trans (hk10.trans hkZ))
  have hhZ : h ≤ Z := (show h ≤ q*k^3 by omega).trans (hk6.trans (hk10.trans hkZ))
  let w := 2/((q:ℝ)*(k:ℝ)^3)
  have hw₀ : 0 < w := by dsimp [w]; positivity
  have hwidth : 6*(h:ℝ)*w ≤ 1 := by
    dsimp only [w]; rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    have hhi' : 16*(h:ℝ) ≤ (q:ℝ)*(k:ℝ)^3 := by exact_mod_cast hhi
    linarith [show (0:ℝ)≤h from Nat.cast_nonneg h]
  have hw : w ≤ 2/(k:ℝ) := by
    dsimp only [w]
    apply div_le_div_of_nonneg_left (by norm_num) hk₀
    exact_mod_cast (show k ≤ q*k^3 from (Nat.le_self_pow (by decide : 3≠0) k).trans
      (Nat.le_mul_of_pos_left _ (NeZero.pos q)))
  have hres := hper q a Z h (k^2) w hZ hqZ hpos hhZ (pow_pos (by omega) _) hw₀.le hwidth
  refine hres.trans ?_
  rw [Nat.cast_pow, Real.rpow_add (zero_lt_one.trans_le hZ'), Real.rpow_one]
  apply error_budget hC.le hZ' hk' hq₁ (by exact_mod_cast hq) (by exact_mod_cast hpos)
    (by exact_mod_cast hlo) (by exact_mod_cast (show h ≤ q*k^3 by omega)) (by exact_mod_cast hkZ)
    (by linarith [Real.log_nonneg (by linarith : 1≤4*(Z:ℝ))])
    (Real.one_le_rpow hZ' (by norm_num)) hw

end GoldbachLeftMellin

namespace GoldbachLeftMellin
open Finset Filter MeasureTheory
open scoped Topology Interval BigOperators Classical
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

/- The mask translation and principal-model tail follow the community
   BeaumontLowPacket.cell_minor_energy argument. The input below is a
   single denominator estimate coming from the character Selberg integral. -/
private theorem normsq_le_error (z w : ℂ) : ‖z‖^2 ≤ 2*‖z-w‖^2+2*‖w‖^2 := by
  have h := norm_add_le (z-w) w
  rw [sub_add_cancel] at h
  have hp := pow_le_pow_left₀ (norm_nonneg z) h 2
  nlinarith only [hp, sq_nonneg (‖z-w‖-‖w‖)]

/-- A complete local prime-energy bound on one rational packet.  The mask is
the complement of the actual major arcs, and the prime spectrum is the actual
central band, with no prime-power replacement. -/
private theorem packet_minor_energy_of_error (L D q a R : ℕ) (E : ℝ)
    (hq : 0 < q) (ha : a ≤ q) (hc : a.Coprime q)
    (hR : 0 < R) (hDR : 2*R ≤ D) (δ : ℝ) (hδ : 0 ≤ δ) (hδhalf : δ ≤ 1/2)
    (herrorInput : (∫ β in (-δ)..δ, ‖BulkCircle.S L D ((a : ℝ)/q+β) -
      Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.unitMean q a*BulkCircle.U L D β‖^2) ≤ E)
    (B : Set ℝ) (hB : B ⊆ Set.Icc (-δ) δ)
    (hminor : ∀ β ∈ B, (a : ℝ)/q+β ∉ GoldbachBlockGeometry.arcs R D) :
    (∫ β in B, ‖BulkCircle.S L D ((a : ℝ)/q+β)‖^2) ≤
      2*E + 8*((D : ℝ)+1)/(R : ℝ) := by
  let F : ℝ → ℂ := fun β => BulkCircle.S L D ((a : ℝ)/q+β)
  let M : ℝ → ℂ := fun β => Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.unitMean q a*BulkCircle.U L D β
  have hF : Continuous F := by
    unfold F BulkCircle.S Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
    fun_prop
  have hM : Continuous M := by
    unfold M BulkCircle.U Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.kernel Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
    fun_prop
  have hiF : IntegrableOn (fun β => ‖F β‖^2) B volume :=
    ((hF.norm.pow 2).integrableOn_Icc).mono_set hB
  have hiM : IntegrableOn (fun β => ‖M β‖^2) B volume :=
    ((hM.norm.pow 2).integrableOn_Icc).mono_set hB
  have hiE : IntegrableOn (fun β => ‖F β-M β‖^2) B volume :=
    (((hF.sub hM).norm.pow 2).integrableOn_Icc).mono_set hB
  have hpoint : ∀ β : ℝ, ‖F β‖^2 ≤ 2*‖F β-M β‖^2+2*‖M β‖^2 :=
    fun β => normsq_le_error _ _
  have hcharge := MeasureTheory.integral_mono hiF ((hiE.const_mul 2).add (hiM.const_mul 2)) hpoint
  simp only [Pi.add_apply] at hcharge
  rw [MeasureTheory.integral_add (hiE.const_mul 2) (hiM.const_mul 2),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hcharge
  have herror : (∫ β in B, ‖F β-M β‖^2) ≤
      E := by
    apply le_trans _ herrorInput
    rw [intervalIntegral.integral_of_le (by linarith : -δ ≤ δ),
      ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set ((hF.sub hM).norm.pow 2 |>.integrableOn_Icc)
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hB)
  have hhalf : B ⊆ Set.Icc (-(1/2) : ℝ) (1/2) :=
    hB.trans (Set.Icc_subset_Icc (neg_le_neg hδhalf) hδhalf)
  have hmodel := BeaumontLowModel.model_minor_mass_le L D q a R hq hc hR hDR B hhalf (by
    intro hqR β hβ
    by_contra hfail
    have hbound : |β| ≤ (R : ℝ)/((q : ℝ)*(D : ℝ)) := le_of_not_gt hfail
    apply hminor β hβ
    refine ⟨q, a, hq, hqR, ha, hc, ?_⟩
    change |(a : ℝ)/q+β-(a : ℝ)/q| ≤ (R : ℝ)/((q : ℝ)*(D : ℝ))
    simpa only [add_sub_cancel_left] using hbound)
  change (∫ β in B, ‖M β‖^2) ≤ 4*((D : ℝ)+1)/(R : ℝ) at hmodel
  change (∫ β in B, ‖F β‖^2) ≤ _
  calc
    _ ≤ 2*(∫ β in B, ‖F β-M β‖^2) + 2*(∫ β in B, ‖M β‖^2) := hcharge
    _ ≤ 2*E + 2*(4*((D : ℝ)+1)/(R : ℝ)) :=
      id <| add_le_add (mul_le_mul_of_nonneg_left herror (by norm_num))
        (mul_le_mul_of_nonneg_left hmodel (by norm_num))
    _ = _ := by ring

/-- The preceding packet estimate in the original frequency variable, ready
to be used on a mesh cell. -/
private theorem cell_minor_energy_of_error (L D q a R : ℕ) (E : ℝ)
    (hq : 0 < q) (ha : a ≤ q) (hc : a.Coprime q)
    (hR : 0 < R) (hDR : 2*R ≤ D) (δ l u : ℝ)
    (hδ : 0 ≤ δ) (hδhalf : δ ≤ 1/2)
    (herrorInput : (∫ β in (-δ)..δ, ‖BulkCircle.S L D ((a : ℝ)/q+β) -
      Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.unitMean q a*BulkCircle.U L D β‖^2) ≤ E) (hlu : l ≤ u)
    (hl : (a : ℝ)/q-δ ≤ l) (hu : u ≤ (a : ℝ)/q+δ) :
    (∫ t in l..u, (GoldbachBlockGeometry.arcs R D)ᶜ.indicator
      (fun t => ‖BulkCircle.S L D t‖^2) t) ≤
      2*E + 8*((D : ℝ)+1)/(R : ℝ) := by
  let c : ℝ := (a : ℝ)/q
  let W : Set ℝ := (GoldbachBlockGeometry.arcs R D)ᶜ
  let V : Set ℝ := (fun β : ℝ => c+β) ⁻¹' W
  let B : Set ℝ := Set.Ioc (l-c) (u-c) ∩ V
  have hW : MeasurableSet W :=
    (GoldbachEstermann.measurable_block_arcs R D).compl
  have hV : MeasurableSet V := hW.preimage (continuous_const.add continuous_id).measurable
  have hB : B ⊆ Set.Icc (-δ) δ := by
    intro β hβ
    have hb := hβ.1
    change l-c < β ∧ β ≤ u-c at hb
    change c-δ ≤ l at hl
    change u ≤ c+δ at hu
    constructor <;> linarith
  have hminor : ∀ β ∈ B, c+β ∉ GoldbachBlockGeometry.arcs R D := by
    intro β hβ
    exact hβ.2
  have he : (∫ t in l..u, W.indicator (fun t => ‖BulkCircle.S L D t‖^2) t) =
      ∫ β in B, ‖BulkCircle.S L D (c+β)‖^2 := by
    have hs := intervalIntegral.integral_comp_add_left
      (f := W.indicator (fun t => ‖BulkCircle.S L D t‖^2)) (a := l-c) (b := u-c) c
    have hs' : (∫ β in (l-c)..(u-c), W.indicator (fun t => ‖BulkCircle.S L D t‖^2) (c+β)) =
        ∫ t in l..u, W.indicator (fun t => ‖BulkCircle.S L D t‖^2) t := by
      simpa only [show c+(l-c) = l by ring, show c+(u-c) = u by ring] using hs
    rw [← hs', intervalIntegral.integral_of_le (sub_le_sub_right hlu c)]
    change (∫ β in Set.Ioc (l-c) (u-c), V.indicator (fun β => ‖BulkCircle.S L D (c+β)‖^2) β) = _
    rw [MeasureTheory.integral_indicator hV, Measure.restrict_restrict hV]
    simp only [B, Set.inter_comm]
  change (∫ t in l..u, W.indicator (fun t => ‖BulkCircle.S L D t‖^2) t) ≤ _
  rw [he]
  exact packet_minor_energy_of_error L D q a R E hq ha hc hR hDR δ hδ hδhalf herrorInput B hB hminor

theorem mesh_minor_energy (hg : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z H k R j : ℕ), 2≤Z → 32≤k → k^6≤H → k^10≤Z →
      0<R → 2*R≤Z → j<H →
      (∫ t in ((j:ℝ)/H)..(((j:ℝ)+1)/H), (GoldbachBlockGeometry.arcs R Z)ᶜ.indicator
        (fun t => ‖BulkCircle.S Z Z t‖^2) t) ≤
          C*(Z:ℝ)*(Z:ℝ)^(1/1000:ℝ)*(1+Real.log (4*(Z:ℝ)))^2/k + 8*((Z:ℝ)+1)/R := by
  obtain ⟨C,hC,herr⟩ := scaled_rational_energy hg
  refine ⟨2*C, by positivity, ?_⟩
  intro Z H k R j hZ hk hkH hkZ hR hRZ hj
  let l := (j:ℝ)/H
  let u := ((j:ℝ)+1)/H
  have hH : (0:ℝ)<H := by exact_mod_cast (show 0<H by omega)
  have hk₀ : 0<k := by omega
  have hk' : (0:ℝ)<k := by exact_mod_cast hk₀
  have hl : l ∈ Set.Icc (0:ℝ) 1 := ⟨by dsimp [l]; positivity,
    (div_le_one hH).2 (by exact_mod_cast hj.le)⟩
  obtain ⟨q,a,hq,hqk,ha,hcop,happ⟩ := GoldbachBeaumontHigh.endpoint_approximant
    (k^3) (pow_pos hk₀ 3) l hl
  let : NeZero q := ⟨hq.ne'⟩
  let c := (a:ℝ)/q
  let v := 1/((q:ℝ)*(k:ℝ)^3)
  let w := 2/((q:ℝ)*(k:ℝ)^3)
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hv : 0<v := by dsimp [v]; positivity
  have hw : 0<w := by dsimp [w]; positivity
  have hwv : w=v+v := by dsimp [w,v]; ring
  have hh : 1/(H:ℝ) ≤ v := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact_mod_cast (show q*k^3 ≤ H from (Nat.mul_le_mul_right (k^3) hqk).trans
      ((by ring : k^3*k^3=k^6).le.trans hkH))
  have hhalf : w ≤ 1/2 := by
    dsimp only [w]
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<2)]
    have hn : 4 ≤ q*k^3 := (show 4≤k by omega).trans ((Nat.le_self_pow (by decide : 3≠0) k).trans
      (Nat.le_mul_of_pos_left _ hq))
    simpa only [one_mul,show (2:ℝ)*2=4 by norm_num] using
      (show (4:ℝ) ≤ q*(k:ℝ)^3 by exact_mod_cast hn)
  have hdist : |l-c| ≤ v := by simpa only [c,v,Nat.cast_pow] using happ
  have hu : u=l+1/H := by dsimp [u,l]; ring
  let E := C*(Z:ℝ)*(Z:ℝ)^(1/1000:ℝ)*(1+Real.log (4*(Z:ℝ)))^2/k
  have hE := herr q a Z k hZ hk hqk hkZ
  have hcell := cell_minor_energy_of_error Z Z q a R E hq ha hcop hR hRZ w l u
    hw.le hhalf hE (by rw [hu]; exact le_add_of_nonneg_right (by positivity) : l≤u)
    (by change c-w≤l; linarith [(abs_le.mp hdist).1])
    (by change u≤c+w; linarith [(abs_le.mp hdist).2])
  refine hcell.trans_eq ?_
  dsimp [E]; ring

end GoldbachLeftMellin

namespace GoldbachLeftMellin
open Filter Real Asymptotics
open scoped Topology
open Conjectures.Cuts.Task063e90ebf2c8d027ddd823d2_aux

noncomputable def logFactor (X : ℕ) : ℝ := 1+Real.log (X:ℝ)

private theorem eventually_logFactor (A : ℕ) {s C : ℝ} (hs : 0<s) (hC : 0≤C) :
    ∀ᶠ X : ℕ in atTop, C*(logFactor X)^A ≤ (X:ℝ)^s := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have ho := ((isLittleO_log_rpow_rpow_atTop (A:ℝ) hs).const_mul_left (C*2^A)).comp_tendsto ht
  filter_upwards [ho.bound one_pos,(Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1]
    with X hb hx
  have hl : 1 ≤ Real.log (X:ℝ) := hx
  have h0 : 0 ≤ Real.log (X:ℝ) := by linarith
  have hbound : C*2^A*(Real.log (X:ℝ))^A ≤ (X:ℝ)^s := by
    simpa only [Function.comp_apply, Real.rpow_natCast,one_mul,
      Real.norm_of_nonneg (by positivity : 0 ≤ C*2^A*(Real.log (X:ℝ))^A),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _)] using hb
  calc
    _ ≤ C*(2*Real.log (X:ℝ))^A := by dsimp [logFactor]; gcongr; linarith
    _ = C*2^A*(Real.log (X:ℝ))^A := by rw [mul_pow]; ring
    _ ≤ _ := hbound

noncomputable def smallParameter (X : ℕ) : ℕ := ⌊(X:ℝ)^(1/120:ℝ)⌋₊
noncomputable def arcCutoff (A X : ℕ) : ℕ := ⌈(logFactor X)^(A+2)⌉₊

theorem eventually_window_parameters (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, (X:ℝ)^(1/18:ℝ) ≤ H → (H:ℝ) ≤ (X:ℝ)^(1/3:ℝ) →
      let Z := X/12
      let k := smallParameter X
      let R := arcCutoff A X
      2≤Z ∧ (X:ℝ)^(8/11:ℝ)/2 ≤ Z ∧ H≤win11 Z ∧ 32≤k ∧ k^6≤H ∧ k^10≤Z ∧
        0<R ∧ 2*R≤Z ∧ (R:ℝ)≤(logFactor X)^(A+3) ∧ (logFactor X)^(A+2)≤(R:ℝ) ∧
        (Z:ℝ)^(1/1000:ℝ)*(logFactor X)^(A+4)≤k ∧ 2≤logFactor X := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [eventually_ge_atTop (24:ℕ),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).comp ht).eventually_ge_atTop 24,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/120)).comp ht).eventually_ge_atTop 64,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    eventually_logFactor (A+2) (by norm_num : (0:ℝ)<4/5) (by norm_num : (0:ℝ)≤4),
    eventually_logFactor (A+4) (by norm_num : (0:ℝ)<1/120-1/1000) (by norm_num : (0:ℝ)≤2)]
    with X hX hx5 hx120 hlog hcut hsave
  intro H hsmall hbig
  let Z := X/12
  let k := smallParameter X
  let R := arcCutoff A X
  let L := logFactor X
  have hx : (1:ℝ) ≤ X := by exact_mod_cast (show 1≤X by omega)
  have hx0 := zero_lt_one.trans_le hx
  have hZ : 2≤Z := by dsimp [Z]; omega
  have hZX : Z≤X := Nat.div_le_self _ _
  have hZr : (Z:ℝ)≤X := by exact_mod_cast hZX
  have h24 : (X:ℝ) ≤ 24*Z := by exact_mod_cast (show X ≤ 24*Z by dsimp [Z]; omega)
  have hscale : (X:ℝ)^(4/5:ℝ) ≤ (Z:ℝ) := by
    have hp : 24*(X:ℝ)^(4/5:ℝ) ≤ X := calc
      _ ≤ (X:ℝ)^(1/5:ℝ)*(X:ℝ)^(4/5:ℝ) :=
        mul_le_mul_of_nonneg_right hx5 (Real.rpow_nonneg hx0.le _)
      _ = _ := by rw [← Real.rpow_add hx0,show (1/5:ℝ)+4/5=1 by norm_num,Real.rpow_one]
    linarith
  have hmaj : (X:ℝ)^(8/11:ℝ)/2 ≤ (Z:ℝ) := by
    have hp := Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (8/11:ℝ) ≤ 4/5)
    linarith [Real.rpow_nonneg hx0.le (8/11:ℝ)]
  have hwin : H ≤ win11 Z := by
    apply Nat.le_floor
    calc
      (H:ℝ) ≤ (X:ℝ)^(1/3:ℝ) := hbig
      _ ≤ (X:ℝ)^((4/5:ℝ)*(11/24)) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ = ((X:ℝ)^(4/5:ℝ))^(11/24:ℝ) := Real.rpow_mul hx0.le _ _
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hx0.le _) hscale (by norm_num)
  have hk : 32≤k := Nat.le_floor (show (32:ℝ)≤(X:ℝ)^(1/120:ℝ) from (by norm_num : (32:ℝ)≤64).trans hx120)
  have hklo : (X:ℝ)^(1/120:ℝ) ≤ 2*(k:ℝ) := by
    have hfloor : (X:ℝ)^(1/120:ℝ) < (k:ℝ)+1 := Nat.lt_floor_add_one _
    have h32 : (32:ℝ)≤k := by exact_mod_cast hk
    linarith
  have hkpow (n:ℕ) : ((k^n:ℕ):ℝ) ≤ (X:ℝ)^((1/120:ℝ)*n) := by
    rw [Real.rpow_mul hx0.le,Real.rpow_natCast,Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.floor_le (Real.rpow_nonneg hx0.le _)) n
  have h6 : k^6 ≤ H := by
    exact_mod_cast (hkpow 6).trans ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1/120:ℝ)*(6:ℕ)≤1/18)).trans hsmall)
  have h10 : k^10 ≤ Z := by
    exact_mod_cast (hkpow 10).trans ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1/120:ℝ)*(10:ℕ)≤4/5)).trans hscale)
  have hL : 2≤L := by change 2≤1+Real.log (X:ℝ); change 1≤Real.log (X:ℝ) at hlog; linarith
  have hL1 : 1≤L := by linarith
  have hLpos := zero_lt_one.trans_le hL1
  have hpow : 1 ≤ L^(A+2) := one_le_pow₀ hL1
  have hRlo : L^(A+2) ≤ (R:ℝ) := Nat.le_ceil _
  have hRpos : 0<R := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0<L^(A+2)) hRlo)
  have hRhi : (R:ℝ) ≤ 2*L^(A+2) := by
    have hu : (R:ℝ) < L^(A+2)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hRZ : 2*R ≤ Z := by
    change 4*L^(A+2) ≤ (X:ℝ)^(4/5:ℝ) at hcut
    exact_mod_cast (show 2*(R:ℝ) ≤ Z by linarith)
  have hRpoly : (R:ℝ) ≤ L^(A+3) := by
    rw [show A+3=A+2+1 by omega,pow_succ,mul_comm]
    exact hRhi.trans (mul_le_mul_of_nonneg_right hL (pow_nonneg hLpos.le _))
  have hsk : (Z:ℝ)^(1/1000:ℝ)*L^(A+4) ≤ (k:ℝ) := by
    have hzmono := Real.rpow_le_rpow (Nat.cast_nonneg Z) hZr (by norm_num : (0:ℝ)≤1/1000)
    change 2*L^(A+4) ≤ (X:ℝ)^(1/120-1/1000:ℝ) at hsave
    have hh := mul_le_mul_of_nonneg_left hsave (Real.rpow_nonneg hx0.le (1/1000))
    rw [← Real.rpow_add hx0,show (1/1000:ℝ)+(1/120-1/1000)=1/120 by norm_num] at hh
    calc
      _ ≤ (X:ℝ)^(1/1000:ℝ)*L^(A+4) := mul_le_mul_of_nonneg_right hzmono (pow_nonneg hLpos.le _)
      _ ≤ _ := by nlinarith only [hh,hklo]
  exact ⟨hZ,hmaj,hwin,hk,h6,h10,hRpos,hRZ,hRpoly,hRlo,hsk,hL⟩

end GoldbachLeftMellin

namespace GoldbachLeftFourier
open Finset MeasureTheory
open scoped BigOperators Interval
open Conjectures.Goldbach Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open Conjectures.Cuts.Task063e90ebf2c8d027ddd823d2_aux
open Conjectures.Cuts.Task063e90ebf2c8d027ddd823d2_aux.BilinearBesselAndMainTheorem
open GoldbachBeaumontLocalBessel

theorem count_of_mesh_bound (D : ℕ) :
    ∃ T : ℕ, ∀ (X Z Q H : ℕ) (M : ℝ), T ≤ X →
      (X : ℝ) ^ (8 / 11 : ℝ) / 2 ≤ (Z : ℝ) → Z ≤ X / 12 →
      1 ≤ Q → (Q : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ D →
      0 < H → H ≤ X → H ≤ win11 Z → 2≤Z → 0<M →
      (∀ j < H, (∫ t in ((j:ℝ)/H)..(((j:ℝ)+1)/H), (GoldbachBlockGeometry.arcs Q Z)ᶜ.indicator
        (fun t => ‖BulkCircle.S Z Z t‖^2) t) ≤ M) →
      (({n ∈ Finset.Icc (X - H) X | Even n ∧ ¬∃ p ∈ range (n + 1),
        Nat.Prime p ∧ Nat.Prime (n - p)}.card : ℝ) * ((Z : ℝ) / 288) ^ 2) ≤
        (2 * (1 + 4 * Real.pi) * (H : ℝ) * M) * (((Z:ℝ)+1) * (Real.log (X:ℝ))^2) := by
  classical
  obtain ⟨T,hmaj⟩ := eventually_ap_major_floor 0 D
  refine ⟨T,?_⟩
  intro X Z Q H M hX hlo hhi hQ hQD hH hHX hwin hZ hM hcell
  let W := (GoldbachBlockGeometry.arcs Q Z)ᶜ
  let E := {n ∈ Finset.Icc (X-H) X | Even n ∧ ¬∃ p ∈ range (n+1),
    Nat.Prime p ∧ Nat.Prime (n-p)}
  have hcont : Continuous (bandProduct X Z) :=
    (continuous_apBandSum (X-2*Z-1) Z 1 0).mul (continuous_apBandSum Z Z 1 0)
  have hlow {n : ℕ} (hn : n ∈ E) : (Z : ℝ) / 288 ≤ ‖maskedCoeff W (bandProduct X Z) n‖ := by
    obtain ⟨hI, he, hno⟩ := Finset.mem_filter.mp hn
    have hnoAP : ({p ∈ range (n+1) | Nat.Prime p ∧ Nat.Prime (n-p) ∧
        p % 1 = 0 ∧ (n-p) % 1 = 0}).card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp', hp₁, hp₂, _⟩ := Finset.mem_filter.mp hp
      exact hno ⟨p, hp', hp₁, hp₂⟩
    have hzero := apIntegrand_integral_eq_zero_of_no_rep (X-2*Z-1) Z 1 0 0 n hnoAP
    have hc : Continuous (apIntegrand (X-2*Z-1) Z 1 0 0 n) := by
      unfold apIntegrand EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
      exact hcont.mul (by fun_prop)
    have hsplit := WindowBessel.ExceptionalCoefficients.indicator_integral_split
      (GoldbachEstermann.measurable_block_arcs Q Z) (hc.intervalIntegrable 0 1)
    rw [hzero] at hsplit
    have hneg : maskedCoeff W (bandProduct X Z) n =
        -(GoldbachBlockGeometry.majorContribution Q Z (apIntegrand (X-2*Z-1) Z 1 0 0 n)) := by
      unfold maskedCoeff bandProduct GoldbachBlockGeometry.majorContribution apIntegrand
        EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
      simp_rw [conj_wave]
      exact eq_neg_of_add_eq_zero_right hsplit
    have hnwide : n ∈ Finset.Icc (X - win11 Z) X :=
      Finset.mem_Icc.mpr ⟨(Nat.sub_le_sub_left hwin X).trans (Finset.mem_Icc.mp hI).1,
        (Finset.mem_Icc.mp hI).2⟩
    have hmajor := hmaj X hX Z X Q 1 0 0 n hlo hhi (by omega) le_rfl
      (by decide) (by simp) hQ hQD (by decide) (by decide) (by decide) (by decide)
      hnwide he (by omega)
    rw [hneg, norm_neg]
    simpa only [Nat.cast_one, mul_one] using hmajor.trans (Complex.re_le_norm _)
  let S₁ := apBandSum (X-2*Z-1) Z 1 0
  let S₂ := apBandSum Z Z 1 0
  have hs : S₂ = BulkCircle.S Z Z := by
    funext t
    simp only [S₂, apBandSum, bulk_S_eq_Ioc, Nat.mod_one, Finset.filter_true]
  have hB := bilinear_masked_window_bessel H (X-H) hH W (GoldbachEstermann.measurable_block_arcs Q Z).compl
    S₁ S₂ (continuous_apBandSum ..) (continuous_apBandSum ..) M hM (by simpa only [hs] using hcell)
  rw [Nat.sub_add_cancel hHX] at hB
  have hP := parseval_apBandSum (X-2*Z-1) Z X 1 0 (by omega) (by omega)
  have hB' := hB.trans (mul_le_mul_of_nonneg_left hP (by positivity))
  change (E.card : ℝ) * _ ≤ _
  apply le_trans _ hB'
  calc
    (E.card : ℝ) * ((Z : ℝ) / 288) ^ 2 = ∑ _n ∈ E, ((Z : ℝ) / 288) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ E, ‖maskedCoeff W (bandProduct X Z) n‖ ^ 2 :=
      Finset.sum_le_sum fun n hn => pow_le_pow_left₀ (by positivity) (hlow hn) 2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun n _ _ => sq_nonneg _

end GoldbachLeftFourier

namespace GoldbachLeftMellin
open Finset Filter
open scoped BigOperators Topology Interval
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

theorem short_window_count (hg : Goldbach.GRH) (A : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X →
      (X:ℝ)^(1/18:ℝ) ≤ H → (H:ℝ) ≤ (X:ℝ)^(1/3:ℝ) →
      (({n ∈ Finset.Icc (X-H) X | Even n ∧ ¬∃ p ∈ range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)}.card : ℝ) ≤
        C*(H:ℝ)/(1+Real.log (X:ℝ))^A) := by
  classical
  obtain ⟨T₁,hmajor⟩ := GoldbachLeftFourier.count_of_mesh_bound (A+3)
  obtain ⟨D,hD,hminor⟩ := mesh_minor_energy hg
  obtain ⟨T₂,hpar⟩ := eventually_atTop.1 (eventually_window_parameters A)
  let C := 4*(1+4*Real.pi)*(D+16)*288^2
  refine ⟨C, by dsimp [C]; positivity, max T₁ T₂, ?_⟩
  intro X H hX hHX hmin hmax
  let Z := X/12
  let k := smallParameter X
  let R := arcCutoff A X
  let L := logFactor X
  obtain ⟨hZ,hscale,hwin,hk,hkH,hkZ,hR,hRZ,hRup,hRlo,hsk,hL⟩ :=
    hpar X (by omega) H hmin hmax
  change 2≤Z at hZ
  change 32≤k at hk
  change 0<R at hR
  change 2*R≤Z at hRZ
  change 2≤L at hL
  change (Z:ℝ)^(1/1000:ℝ)*L^(A+4)≤k at hsk
  change L^(A+2)≤(R:ℝ) at hRlo
  have hZ₁ : (1:ℝ)≤Z := by exact_mod_cast (show 1≤Z by omega)
  have hk₀ : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hR₀ : 0<(R:ℝ) := by exact_mod_cast hR
  have hL₀ : 0<L := by linarith
  have hx : (1:ℝ)≤X := by exact_mod_cast (show 1≤X by dsimp [Z] at hZ; omega)
  have hH : 0<H := by
    by_contra! hh
    have hz : H=0 := by omega
    rw [hz,Nat.cast_zero] at hmin
    exact (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) (1/18:ℝ)).not_ge hmin
  have hlogZ : 1+Real.log (4*(Z:ℝ)) ≤ L := by
    apply add_le_add_right
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show 4*Z ≤ X by dsimp [Z]; omega)
  have hlogZ₀ : 0 ≤ 1+Real.log (4*(Z:ℝ)) := by linarith [Real.log_nonneg (by linarith : 1≤4*(Z:ℝ))]
  have hcell1 : D*(Z:ℝ)*(Z:ℝ)^(1/1000:ℝ)*(1+Real.log (4*(Z:ℝ)))^2/k ≤ D*Z/L^(A+2) := by
    rw [div_le_div_iff₀ hk₀ (pow_pos hL₀ _)]
    have hh : (1+Real.log (4*(Z:ℝ)))^2*L^(A+2) ≤ L^(A+4) := by
      calc
        _ ≤ L^2 * L^(A+2) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlogZ₀ hlogZ _) (pow_nonneg hL₀.le _)
        _ = _ := by rw [← pow_add,show 2+(A+2)=A+4 by omega]
    calc
      _ = (D*Z)*((Z:ℝ)^(1/1000:ℝ)*((1+Real.log (4*(Z:ℝ)))^2*L^(A+2))) := by ring
      _ ≤ (D*Z)*((Z:ℝ)^(1/1000:ℝ)*L^(A+4)) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left hsk (by positivity)
  have hcell2 : 8*((Z:ℝ)+1)/R ≤ 16*Z/L^(A+2) := by
    calc
      _ ≤ 8*((Z:ℝ)+1)/L^(A+2) := div_le_div_of_nonneg_left (by positivity) (pow_pos hL₀ _) hRlo
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (pow_nonneg hL₀.le _)
  let M := (D+16)*Z/L^(A+2)
  have hM : 0<M := by dsimp [M]; positivity
  have hb := hmajor X Z R H M (by omega) hscale le_rfl hR hRup hH hHX hwin hZ hM (by
    intro j hj
    apply (hminor Z H k R j hZ hk hkH hkZ hR hRZ hj).trans
    exact (add_le_add hcell1 hcell2).trans_eq (by dsimp only [M]; ring))
  let E := (({n ∈ Finset.Icc (X-H) X | Even n ∧ ¬∃ p ∈ range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)}.card):ℝ)
  change E*((Z:ℝ)/288)^2 ≤ 2*(1+4*Real.pi)*H*M*(((Z:ℝ)+1)*(Real.log (X:ℝ))^2) at hb
  change E ≤ C*(H:ℝ)/L^A
  apply le_of_mul_le_mul_right (a:=((Z:ℝ)/288)^2) _ (by positivity)
  have hlog := Real.log_nonneg hx
  have hlogle : Real.log (X:ℝ)≤L := by dsimp [L,logFactor]; linarith
  calc
    _ ≤ _ := hb
    _ ≤ 2*(1+4*Real.pi)*H*M*((2*Z)*L^2) := by gcongr; linarith
    _ = _ := by
      dsimp only [M,C]
      rw [pow_add]
      field_simp [hL₀.ne']
      ring

end GoldbachLeftMellin

namespace GoldbachLeftWindow

private theorem left_bound_of_zeros (hg : Goldbach.GRH) :
  ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((1 / 18 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑{x11 ∈ Finset.Icc (x6 - x7) (x6 - x7 / (2 : ℕ)) | Even x11 ∧ ¬∃ x12 ∈ Finset.range (x11 + (1 : ℕ)), Nat.Prime x12 ∧ Nat.Prime (x11 - x12)}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3 := by
  intro ε hε A
  obtain ⟨C, hC, T, hsmall⟩ := GoldbachLeftMellin.short_window_count hg A
  obtain ⟨D, hD, U, hlarge⟩ := cubeRootFullWindow ε hε A
  refine ⟨max C D, hC.trans_le (le_max_left _ _), max 2 (max T U), ?_⟩
  intro X H hX hHX hwidth
  have hx : 1 ≤ X := by omega
  have hsub := count_mono (lo := X - H) le_rfl (Nat.sub_le X (H / 2))
  by_cases hw : (X : ℝ) ^ (1 / 3 : ℝ) ≤ (H : ℝ)
  · exact (hsub.trans (hlarge X H (by omega) hHX hwidth hw)).trans
      (enlargeConstant (le_max_right C D) hx)
  · have hx' : (1 : ℝ) ≤ X := by exact_mod_cast hx
    have hmin : (X : ℝ) ^ (1 / 18 : ℝ) ≤ H :=
      (Real.rpow_le_rpow_of_exponent_le hx' (by linarith : (1 / 18 : ℝ) ≤ 1 / 18 + ε)).trans hwidth
    exact (hsub.trans (hsmall X H (by omega) hHX hmin (lt_of_not_ge hw).le)).trans
      (enlargeConstant (le_max_left C D) hx)

end GoldbachLeftWindow

theorem Conjectures.Cuts.Task8d7b0b0e95e99f95ecf2e768 :
  ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((1 / 18 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑{x11 ∈ Finset.Icc (x6 - x7) (x6 - x7 / (2 : ℕ)) | Even x11 ∧ ¬∃ x12 ∈ Finset.range (x11 + (1 : ℕ)), Nat.Prime x12 ∧ Nat.Prime (x11 - x12)}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3 :=
  GoldbachLeftWindow.left_bound_of_zeros LFunction_eq_zero_re
