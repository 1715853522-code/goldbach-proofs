import Mathlib
import UnconditionalAudit

/-!
# Genuine spectral zeros for one admissible width

This Lean 4.35 audit uses the locked project of Leiming Fu. The question and
the full statement are independent of those imports. The proof supplies
convergence and genuine spectral data on the eligible moduli.
-/

set_option autoImplicit false

open ConditionalGoldbach
open scoped Topology ComplexConjugate

namespace LiLiuHypothesisSAudit

def statement : Prop := (
  by
    classical
    exact
      let alpha : ℕ → ℝ := fun N => 1 / Real.log N
      let beta : ℝ := 1 / 8
      let strip : ℕ → Set ℂ := fun N => {s | alpha N < s.re ∧ s.re < beta}
      let hardyWeight : ℕ → ℝ → ℝ := fun N τ =>
        Real.exp (2 * alpha N * τ) + Real.exp (2 * beta * τ)
      let measure : ℕ → MeasureTheory.Measure ℝ := fun N =>
        MeasureTheory.Measure.withDensity MeasureTheory.volume
          (fun τ => ENNReal.ofReal (hardyWeight N τ))
      let H : ℕ → Type := fun N => MeasureTheory.Lp ℂ 2 (measure N)
      let evalIntegrand : (N : ℕ) → H N → ℂ → ℝ → ℂ :=
        fun N v s τ => v τ * Complex.exp (s * τ)
      let eval : (N : ℕ) → H N → ℂ → ℂ := fun N v s =>
        (↑(Real.sqrt (2 * Real.pi)) : ℂ)⁻¹ * ∫ τ : ℝ, evalIntegrand N v s τ
      let twin : ℕ → ℝ := fun p =>
        if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
      let sigma : ℕ → ℝ := fun N => 2 * (∏' p : ℕ, twin p) *
        ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))
      let localGRH : ℕ → Prop := fun N =>
        ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
          ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2
      let diagonal : ℕ → ℂ → ℕ → ℂ := fun N w n =>
        if 0 < n ∧ Nat.Coprime n N then
          (↑(ArithmeticFunction.vonMangoldt n) : ℂ) ^ 2 / (n : ℂ) ^ (1 + w) else 0
      let euler : ℕ → ℂ → ℕ → ℂ := fun N w p =>
        if p.Prime ∧ 2 < p ∧ ¬ p ∣ N then 1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2) else 1
      let gammaRatio : ℂ → ℂ := fun s =>
        Complex.Gamma ((3 / 2 - s) / 2) / Complex.Gamma ((3 / 2 + s) / 2)
      let logDeriv : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → ℂ → ℂ :=
        fun _ _ χ s => deriv χ.LFunction (1 / 2 + s) / χ.LFunction (1 / 2 + s)
      let kernel : (N : ℕ) → [NeZero N] → ℂ → ℂ → ℂ := fun N _ s z =>
        let w := s + star z
        let P := (2 / (N.totient : ℂ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
            logDeriv N χ s * star (logDeriv N χ z)
        let M := (↑(sigma N) : ℂ) * ((Real.pi : ℂ) / N) ^ w *
          (∏' p : ℕ, euler N w p) * riemannZeta (1 - w) * gammaRatio s * gammaRatio (star z)
        (P - (∑' n : ℕ, diagonal N w n) - M) / ((1 + s) * (1 + star z))
      let realizes : (N : ℕ) → [NeZero N] → (H N →L[ℂ] H N) → Prop :=
        fun N _ T => ∀ s z : ℂ, s ∈ strip N → z ∈ strip N →
          Summable (fun n => ‖diagonal N (s + star z) n‖) ∧
          Multipliable (euler N (s + star z)) ∧
          (∀ χ : DirichletCharacter ℂ N, χ (-1) = -1 →
            χ.LFunction (1 / 2 + s) ≠ 0 ∧ χ.LFunction (1 / 2 + z) ≠ 0) ∧
          (∀ v : H N, MeasureTheory.Integrable (evalIntegrand N v s) ∧
            MeasureTheory.Integrable (evalIntegrand N v z)) ∧
          ∃ k : H N, (∀ v : H N, eval N v z = inner ℂ k v) ∧ eval N (T k) s = kernel N s z
      let delta : ℕ → ℝ := fun N =>
        Real.sqrt (sigma N / N) * Real.rpow (Real.log N) (3 / 2)
      let h : ℕ → ℝ := fun N =>
        if 1 < N then Real.sqrt ((N : ℝ) * sigma N / (4 * Real.log N ^ 4)) else 1
      let width : ℕ → ℝ := fun N => h N ^ 2 * Real.log N ^ 3 / ((N : ℝ) * sigma N)
      Multipliable twin ∧ (∀ N, 0 < h N) ∧ Filter.Tendsto h Filter.atTop Filter.atTop ∧
        Filter.Eventually (fun N => width N ≤ 1 / 4 ∧ width N = 1 / (4 * Real.log N)) Filter.atTop ∧
        ∀ K : ℕ, ∃ N : ℕ, K ≤ N ∧ Even N ∧ Real.exp 10 < (N : ℝ) ∧
          localGRH N ∧ 0 < delta N ∧ ∃ inst : NeZero N,
          ∃ T : H N →L[ℂ] H N, @realizes N inst T ∧
            IsCompactOperator T ∧ IsSelfAdjoint T ∧
            ∃ (basis : HilbertBasis ℕ ℂ (H N)) (mu : ℕ → ℝ),
              Summable (fun j => mu j ^ 2) ∧
              (∀ j, T (basis j) = (↑(mu j) : ℂ) • basis j) ∧
              ∃ x : ℝ, 1 - 1 / (4 * Real.log N) < x ∧ x < 1 ∧
                let q : Quaternion ℝ := x
                let factor : ℕ → Quaternion ℝ := fun j =>
                  1 - (4 * mu j ^ 2 / delta N ^ 2) • (q * (1 - q))
                (∃ j, mu j ≠ 0 ∧ factor j = 0) ∧
                Filter.Tendsto (fun k : ℕ => (List.range k).foldl
                  (fun a j => a * factor j) 1) Filter.atTop (nhds 0)
)

/-- The exact catalogue proposition, with local GRH at every modulus as an input. -/
theorem refutation (global : ∀ N : ℕ, GRH N) : statement := by
  classical
  obtain ⟨positive, grows, cap⟩ := GoldbachSpectral.prescribed_admissible 1
  refine ⟨GoldbachSpectral.twin_convergence.1, positive, grows, ?_, ?_⟩
  · filter_upwards [cap, Filter.eventually_gt_atTop (1 : ℕ)] with N hcap hN
    have widthEq := GoldbachSpectral.prescribed_width 1 N hN
    simp only [GoldbachSpectral.logWidth, pow_one] at widthEq
    exact ⟨hcap, widthEq⟩
  intro K
  obtain ⟨F, large⟩ := evenEventually_large
  obtain ⟨N, hN, even, inst, ha, x, lower, upper, zero⟩ :=
    GoldbachSpectral435.cofinal_original_zeros global 1 (max K F)
  let _ : NeZero N := inst
  have big := large N (le_trans (le_max_right K F) hN) even
  have localGRH := global N
  let T := residualOperator ha N
  obtain ⟨_, _, compact, symmetric, _, data, _⟩ :=
    proposition_5_3 N even big localGRH ha
  have deltaPos := spectralScale_pos N
    ((Real.exp_pos 10).trans big) (singularSeries_pos N) (large_parameters big).2.1
  have deltaEq : spectralScale N =
      Real.sqrt (GoldbachSpectral.singular N / N) * Real.rpow (Real.log N) (3 / 2) := by
    rw [spectralScale, GoldbachSpectral435.original_series]
  refine ⟨N, le_trans (le_max_left K F) hN, even, big, localGRH, ?_, inst, T,
    ?_, compact, symmetric, ?_⟩
  · rw [deltaEq] at deltaPos
    exact deltaPos
  · intro s z hs hz
    change s ∈ strip (alpha N) beta at hs
    change z ∈ strip (alpha N) beta at hz
    have haPos := large_alpha_pos big
    have hw : 0 < (s + star z).re := by
      change alpha N < s.re ∧ s.re < beta at hs
      change alpha N < z.re ∧ z.re < beta at hz
      have hzRe : (star z).re = z.re := rfl
      rw [Complex.add_re, hzRe]
      linarith [hs.1, hz.1]
    have hwmem : s + star z ∈ ({w : ℂ | 0 < w.re} : Set ℂ) := hw
    have hsubset : ({s + star z} : Set ℂ) ⊆ {w : ℂ | 0 < w.re} :=
      Set.singleton_subset_iff.mpr hwmem
    have heuler := (densityEulerProduct_hasProdUniformlyOn N {s + star z}
      isCompact_singleton hsubset).hasProd (Set.mem_singleton _)
    refine ⟨?_, ?_, ?_, ?_,
      evaluationVector z, evaluationVector_spec hz, ?_⟩
    · simpa only [ConditionalGoldbach.mangoldt, apply_ite norm, norm_zero] using
        diagonalSeries_summable N hw
    · convert heuler.multipliable using 1
      funext p
      by_cases hp : p.Prime ∧ 2 < p ∧ ¬ p ∣ N
      · simp only [densityEulerTerm, ite_eq_left hp]
      · simp only [densityEulerTerm, ite_eq_right hp, add_zero]
    · intro χ hχ
      have nonprincipal := odd_character_ne_one χ hχ
      change alpha N < s.re ∧ s.re < beta at hs
      change alpha N < z.re ∧ z.re < beta at hz
      constructor
      · apply LFunction_ne_zero_of_GRH localGRH χ nonprincipal
        have hHalf : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
        rw [Complex.add_re, hHalf]
        linarith [hs.1]
      · apply LFunction_ne_zero_of_GRH localGRH χ nonprincipal
        have hHalf : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
        rw [Complex.add_re, hHalf]
        linarith [hz.1]
    · intro v
      exact ⟨fourierLaplace_integrable v hs, fourierLaplace_integrable v hz⟩
    · have hpair := proposition_5_4_kernel_pairing N even big localGRH ha s z hs hz
      rw [← evaluationVector_spec hs] at hpair
      have hzeta : (1 : ℂ) - s - starRingEnd ℂ z = 1 - (s + starRingEnd ℂ z) := sub_sub ..
      rw [weightedKernel, ConditionalGoldbach.residual, characterKernel, continuedModel,
        GoldbachSpectral435.original_series, starRingEnd_self_apply, hzeta] at hpair
      exact hpair.symm
  · let d := Classical.choice data
    have hvalues : eigenvalues T = d.values := by
      rw [eigenvalues, dite_eq_left data]
    have hlim := spectralPartialQuaternion_tendsto N T data (x : Quaternion ℝ)
    rw [zero] at hlim
    obtain ⟨j, hmu, hroot⟩ := (spectralQuaternion_eq_zero_iff N T data deltaPos.ne'
      (x : Quaternion ℝ)).mp zero
    have factorZero :
        1 - (4 * eigenvalues T j ^ 2 / spectralScale N ^ 2 : ℝ) •
          ((x : Quaternion ℝ) * (1 - x)) = 0 := by
      rw [hroot, Quaternion.smul_coe]
      have cancel : (4 * eigenvalues T j ^ 2 / spectralScale N ^ 2 : ℝ) *
          (spectralScale N ^ 2 / (4 * eigenvalues T j ^ 2)) = 1 := by
        field_simp [deltaPos.ne', hmu]
      rw [cancel, Quaternion.coe_one, sub_self]
    change Filter.Tendsto (fun k : ℕ => (List.range k).foldl
      (fun a i => a * (1 - (4 * eigenvalues T i ^ 2 / spectralScale N ^ 2 : ℝ) •
        ((x : Quaternion ℝ) * (1 - x)))) 1) Filter.atTop (nhds 0) at hlim
    rw [hvalues, deltaEq] at hlim
    rw [hvalues, deltaEq] at factorZero
    rw [hvalues] at hmu
    simp only [GoldbachSpectral.logWidth, pow_one] at lower
    exact ⟨d.basis, d.values, d.squareSummable, d.diagonal, x,
      lower, upper, ⟨j, hmu, factorZero⟩, hlim⟩

end LiLiuHypothesisSAudit

/-- Arbitrarily large genuine spectral zeros for the task's admissible width. -/
theorem LiLiuHypothesisSRefutation : LiLiuHypothesisSAudit.statement :=
  LiLiuHypothesisSAudit.refutation GoldbachSpectral435.Unconditional.local_GRH

#print axioms LiLiuHypothesisSRefutation
