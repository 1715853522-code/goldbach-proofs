import Mathlib

/-!
# Erdos Problem 1221

Adapted from lefttosolve2/open-math-agents
(proofs/Erdos1221.erdos_1221.parts.i.lean,
proofs/Erdos1221.erdos_1221.parts.ii.lean, and
proofs/Erdos1221.erdos_1221.parts.iii.lean, Apache License 2.0)
for standalone Mathlib verification.
Upstream statement definitions (pts, sortedPoint, unrolled, rSpan, maxSpan,
minSpan, bigLambda, smallLambda, mu) are inlined from
google-deepmind/formal-conjectures
(FormalConjectures/ErdosProblems/1221.lean, Apache License 2.0).
-/

namespace Erdos1221

noncomputable def pts (a : ℕ → ℝ) (n : ℕ) : Fin n → ℝ := fun j => Int.fract (a j.val)

noncomputable def sortedPoint (a : ℕ → ℝ) (n : ℕ) : Fin n → ℝ :=
  fun i => pts a n (Tuple.sort (pts a n) i)

noncomputable def unrolled (a : ℕ → ℝ) (n i : ℕ) : ℝ :=
  if h : 0 < n then
    sortedPoint a n ⟨i % n, Nat.mod_lt i h⟩ + ((i / n : ℕ) : ℝ)
  else 0

noncomputable def rSpan (a : ℕ → ℝ) (n r i : ℕ) : ℝ :=
  unrolled a n (i + r) - unrolled a n i

noncomputable def maxSpan (a : ℕ → ℝ) (n r : ℕ) : ℝ :=
  ⨆ i : Fin n, rSpan a n r i.val

noncomputable def minSpan (a : ℕ → ℝ) (n r : ℕ) : ℝ :=
  ⨅ i : Fin n, rSpan a n r i.val

noncomputable def bigLambda (r : ℕ) : ENNReal :=
  ⨅ (a : ℕ → ℝ) (_ : Function.Injective fun i => Int.fract (a i)),
    Filter.limsup (fun n : ℕ => ENNReal.ofReal ((n : ℝ) * maxSpan a n r)) Filter.atTop

noncomputable def smallLambda (r : ℕ) : ENNReal :=
  ⨆ (a : ℕ → ℝ) (_ : Function.Injective fun i => Int.fract (a i)),
    Filter.liminf (fun n : ℕ => ENNReal.ofReal ((n : ℝ) * minSpan a n r)) Filter.atTop

noncomputable def mu (r : ℕ) : ENNReal :=
  ⨅ (a : ℕ → ℝ) (_ : Function.Injective fun i => Int.fract (a i)),
    Filter.limsup (fun n : ℕ => ENNReal.ofReal (maxSpan a n r) / ENNReal.ofReal (minSpan a n r)) Filter.atTop

end Erdos1221

namespace OMA.R_Erdos1221_erdos_1221_parts_i_R1

open Filter Erdos1221 MeasureTheory
open scoped ENNReal

/-- Halász's `L¹` lower bound for planar discrepancy (the paper's Theorem 7.1). -/
def H1 : Prop :=
  ∃ cH : ℝ, 0 < cH ∧ ∀ P : Finset (ℝ × ℝ), 2 ≤ P.card →
    (∀ p ∈ P, 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 ≤ 1) →
    cH * Real.sqrt (Real.log P.card) ≤ ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, |(((P.filter fun p => 0 < p.1 ∧ p.1 ≤ u ∧ 0 < p.2 ∧ p.2 ≤ v).card : ℝ) - P.card * u * v)|

/-- `L¹` short-arc regularity from the one-sided bound `n M_n - r ≤ A` (the paper's Lemmas
6.1–6.3 and Proposition 6.4). -/
def H2 : Prop :=
  ∃ C₂ C₃ : ℝ, ∀ (r : ℕ) (A : ℝ), 1 ≤ A → C₂ * A ≤ r →
    ∀ a : ℕ → ℝ, Function.Injective (fun k ↦ Int.fract (a k)) →
    (∀ᶠ n : ℕ in atTop, (n : ℝ) * maxSpan a n r ≤ r + A) →
    ∀ᶠ n : ℕ in atTop, ∀ D : ℝ, 0 ≤ D → D ≤ Real.sqrt (A * r) / Real.log (r / A) ^ 2 →
      ∫ x in (0 : ℝ)..1, |(((Finset.range n).filter fun j => 0 < Int.fract (a j - x) ∧ Int.fract (a j - x) ≤ D / n).card : ℝ) - D| ≤ C₃ * A

/-- From `L¹` short-arc regularity to a planar point set with small `L¹` discrepancy (the paper's
Lemma 7.2, before Halász's theorem is applied). -/
def H3 : Prop :=
  ∀ a : ℕ → ℝ, Function.Injective (fun k ↦ Int.fract (a k)) → ∀ B S : ℝ, 1 ≤ B → 8 ≤ S →
    4 * B ≤ ⌊S⌋₊ →
    (∀ᶠ n : ℕ in atTop, ∀ D : ℝ, 0 ≤ D → D ≤ S →
      ∫ x in (0 : ℝ)..1, |(((Finset.range n).filter fun j => 0 < Int.fract (a j - x) ∧ Int.fract (a j - x) ≤ D / n).card : ℝ) - D| ≤ B) →
    ∃ P : Finset (ℝ × ℝ), (∀ p ∈ P, 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 ≤ 1) ∧
      (⌊S⌋₊ : ℝ) / 2 ≤ P.card ∧
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, |(((P.filter fun p => 0 < p.1 ∧ p.1 ≤ u ∧ 0 < p.2 ∧ p.2 ≤ v).card : ℝ) - P.card * u * v)| ≤ 3 * B

lemma log_le_two_sqrt {y : ℝ} (hy : 0 ≤ y) : Real.log y ≤ 2 * Real.sqrt y := by
  have h := Real.log_le_rpow_div hy (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← Real.sqrt_eq_rpow] at h
  linarith

set_option maxHeartbeats 2000000 in
/-- All the size conditions of Section 8 hold for large `r`. -/
lemma eventually_conditions (c C₂ B₀ : ℝ) (hc : 0 < c) (hB₀ : 0 ≤ B₀) :
    ∀ᶠ r : ℕ in atTop,
      let A : ℝ := c * Real.sqrt (Real.log r)
      let S : ℝ := Real.sqrt (A * r) / Real.log (r / A) ^ 2
      1 ≤ A ∧ C₂ * A ≤ r ∧ 8 ≤ S ∧ 4 * (B₀ * A) ≤ ⌊S⌋₊ ∧
        Real.log r / 3 ≤ Real.log ((⌊S⌋₊ : ℝ) / 2) := by
  have hc0 := sq_nonneg (C₂ + 1)
  have t2 := sq_nonneg (1 / c)
  have t3 := sq_nonneg ((c + 1) * (|C₂| + 1) * 4)
  have t4 := sq_nonneg (4 * (B₀ + 1) * (c + 1) + 8)
  have t5 := sq_nonneg (c + 1)
  obtain ⟨Y, hY1, hY2, hY3, hY4, hY5⟩ : ∃ Y : ℝ, 10 ^ 6 ≤ Y ∧ (1 / c) ^ 2 ≤ Y ∧
      ((c + 1) * (|C₂| + 1) * 4) ^ 2 ≤ Y ∧ (4 * (B₀ + 1) * (c + 1) + 8) ^ 2 ≤ Y ∧
      (c + 1) ^ 2 ≤ Y :=
    ⟨10 ^ 6 + (1 / c) ^ 2 + ((c + 1) * (|C₂| + 1) * 4) ^ 2 + (4 * (B₀ + 1) * (c + 1) + 8) ^ 2
      + (c + 1) ^ 2, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hlog : Tendsto (fun r : ℕ => Real.log (r : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop Y, eventually_gt_atTop 0] with r hr hr0
  intro A S
  set y := Real.log (r : ℝ) with hy
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr0
  have hy0 : 0 ≤ y := by linarith
  have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy0
  have hs0 : 0 ≤ Real.sqrt y := Real.sqrt_nonneg _
  have hsy : 1000 ≤ Real.sqrt y := by
    rw [show (1000 : ℝ) = Real.sqrt (1000 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  -- A ≥ 1
  have hcs : 1 / c ≤ Real.sqrt y := by
    rw [show 1 / c = Real.sqrt ((1 / c) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (hY2.trans hr)
  have hA : 1 ≤ A := by
    simp only [A]
    have := mul_le_mul_of_nonneg_left hcs hc.le
    rwa [mul_one_div_cancel hc.ne'] at this
  have hApos : 0 < A := by linarith
  -- A ≤ (c+1) √y and √y ≤ y
  have hAle : A ≤ (c + 1) * Real.sqrt y := by simp only [A]; nlinarith
  have hsyy : Real.sqrt y ≤ y := by nlinarith
  -- log A ≤ log y
  have hlogA0 : 0 ≤ Real.log A := Real.log_nonneg hA
  have hlogA : Real.log A ≤ 2 * Real.sqrt y := by
    have h1 : A ≤ (c + 1) * Real.sqrt y := hAle
    have h2 : Real.log A ≤ Real.log ((c + 1) * Real.sqrt y) := Real.log_le_log hApos h1
    have h3 : Real.log ((c + 1) * Real.sqrt y) ≤ 2 * Real.sqrt ((c + 1) * Real.sqrt y) :=
      log_le_two_sqrt (by positivity)
    have h4 : (c + 1) * Real.sqrt y ≤ y / (c + 1) ^ 2 * (c + 1) ^ 2 := by
      rw [div_mul_cancel₀ _ (by positivity)]
      have : (c + 1) ≤ Real.sqrt y := by
        rw [show c + 1 = Real.sqrt ((c + 1) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
        exact Real.sqrt_le_sqrt (hY5.trans hr)
      nlinarith
    have h5 : Real.sqrt ((c + 1) * Real.sqrt y) ≤ Real.sqrt y := Real.sqrt_le_sqrt (by
      rw [div_mul_cancel₀ _ (by positivity)] at h4; exact h4)
    linarith
  -- Λ = y - log A ∈ [y/2, y]
  have hΛ : Real.log (r / A) = y - Real.log A := by rw [Real.log_div hrpos.ne' hApos.ne']
  have hΛlo : y / 2 ≤ Real.log (r / A) := by rw [hΛ]; nlinarith
  have hΛhi : Real.log (r / A) ≤ y := by rw [hΛ]; linarith
  have hΛpos : 0 < Real.log (r / A) := by linarith
  have hAr : 0 < A * r := by positivity
  have hSpos : 0 < S := by simp only [S]; positivity
  -- log S ≥ y/2 - 4 √y
  have hlogS : y / 2 - 4 * Real.sqrt y ≤ Real.log S := by
    have e1 : Real.log S = Real.log (A * r) / 2 - 2 * Real.log (Real.log (r / A)) := by
      simp only [S]
      rw [Real.log_div (Real.sqrt_pos.mpr hAr).ne' (by positivity), Real.log_sqrt hAr.le,
        Real.log_pow]
      push_cast; ring
    have e2 : Real.log (A * r) = Real.log A + y := by rw [Real.log_mul hApos.ne' hrpos.ne']
    have e3 : Real.log (Real.log (r / A)) ≤ Real.log y := Real.log_le_log hΛpos hΛhi
    have e4 := log_le_two_sqrt hy0
    rw [e1, e2]; nlinarith
  -- S ≥ exp(...) is huge
  have hbig : y / 3 + 2 ≤ Real.log S := by nlinarith
  have hSge : Real.exp (y / 3 + 2) ≤ S := by
    have := Real.exp_le_exp.mpr hbig; rwa [Real.exp_log hSpos] at this
  have hexp1 : y / 3 + 3 ≤ Real.exp (y / 3 + 2) := by
    have := Real.add_one_le_exp (y / 3 + 2); linarith
  have hexp2 : 1 + (y / 3 + 2) + (y / 3 + 2) ^ 2 / 2 ≤ Real.exp (y / 3 + 2) :=
    Real.quadratic_le_exp_of_nonneg (by positivity)
  have hSy : y + 9 ≤ S := by nlinarith
  have hS8 : 8 ≤ S := by nlinarith
  have hflS : S - 1 ≤ (⌊S⌋₊ : ℝ) := by have := Nat.lt_floor_add_one S; linarith
  refine ⟨hA, ?_, hS8, ?_, ?_⟩
  · -- C₂ A ≤ r
    have h1 : y ≤ 2 * Real.sqrt (r : ℝ) := log_le_two_sqrt hrpos.le
    have h2 : Real.sqrt (r : ℝ) ^ 2 = r := Real.sq_sqrt hrpos.le
    have hsr : 0 ≤ Real.sqrt (r : ℝ) := Real.sqrt_nonneg _
    have h3 : (c + 1) * (|C₂| + 1) * 4 ≤ Real.sqrt y := by
      rw [show (c + 1) * (|C₂| + 1) * 4 = Real.sqrt (((c + 1) * (|C₂| + 1) * 4) ^ 2) by
        rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (hY3.trans hr)
    have hC2abs : C₂ ≤ |C₂| := le_abs_self C₂
    rcases le_or_gt C₂ 0 with h | h
    · nlinarith
    · have hA2 : A ≤ (c + 1) * Real.sqrt y := hAle
      nlinarith [mul_le_mul_of_nonneg_left hA2 h.le, mul_nonneg hs0 hsr]
  · -- 4 B₀ A ≤ ⌊S⌋
    have h1 : 4 * (B₀ * A) ≤ 4 * (B₀ + 1) * (c + 1) * Real.sqrt y := by nlinarith
    have h2 : 4 * (B₀ + 1) * (c + 1) * Real.sqrt y + 8 ≤ y := by
      have : 4 * (B₀ + 1) * (c + 1) + 8 ≤ Real.sqrt y := by
        rw [show 4 * (B₀ + 1) * (c + 1) + 8 = Real.sqrt ((4 * (B₀ + 1) * (c + 1) + 8) ^ 2) by
          rw [Real.sqrt_sq (by positivity)]]
        exact Real.sqrt_le_sqrt (hY4.trans hr)
      nlinarith
    linarith
  · -- log(⌊S⌋/2) ≥ y/3
    have h1 : S / 4 ≤ (⌊S⌋₊ : ℝ) / 2 := by linarith
    have h2 : Real.log (S / 4) ≤ Real.log ((⌊S⌋₊ : ℝ) / 2) := Real.log_le_log (by positivity) h1
    have h3 : Real.log (S / 4) = Real.log S - Real.log 4 := Real.log_div hSpos.ne' (by norm_num)
    have h4 : Real.log 4 < 2 := by
      have := Real.log_two_lt_d9
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
    linarith

theorem main : H1 → H2 → H3 → (∀ K : ℝ, ∀ᶠ r : ℕ in Filter.atTop, ENNReal.ofReal ((r : ℝ) + K) < Erdos1221.bigLambda r) := by
  rintro ⟨cH, hcH, hH1⟩ ⟨C₂, C₃, h2⟩ h3 K
  set B₀ : ℝ := |C₃| + 1 with hB₀
  have hB₀pos : 0 < B₀ := by positivity
  set c : ℝ := cH / (6 * B₀) with hc
  have hcpos : 0 < c := by positivity
  have hlog : Tendsto (fun r : ℕ => Real.log (r : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hK : ∀ᶠ r : ℕ in atTop, (K / c) ^ 2 + 1 ≤ Real.log r := hlog.eventually_ge_atTop _
  filter_upwards [eventually_conditions c C₂ B₀ hcpos hB₀pos.le, hK, eventually_gt_atTop 0]
    with r hc8 hKr hr0
  dsimp only at hc8
  obtain ⟨hA, hC2, hS8, hBS, hlogM⟩ := hc8
  set y := Real.log (r : ℝ) with hy
  set A : ℝ := c * Real.sqrt y with hAdef
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr0
  have hy0 : 0 ≤ y := by nlinarith [sq_nonneg (K / c)]
  -- every admissible sequence has limsup n M_n ≥ r + A
  have key : ∀ a : ℕ → ℝ, Function.Injective (fun k ↦ Int.fract (a k)) →
      ENNReal.ofReal (r + A) ≤
        limsup (fun n : ℕ => ENNReal.ofReal ((n : ℝ) * maxSpan a n r)) atTop := by
    intro a ha
    by_contra hlt
    push Not at hlt
    have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) * maxSpan a n r ≤ r + A :=
      (eventually_lt_of_limsup_lt hlt).mono fun n h =>
        ((ENNReal.ofReal_lt_ofReal_iff'.mp h).1).le
    have hreg := h2 r A hA hC2 a ha hev
    have hreg' : ∀ᶠ n : ℕ in atTop, ∀ D : ℝ, 0 ≤ D →
        D ≤ Real.sqrt (A * r) / Real.log (r / A) ^ 2 →
        ∫ x in (0 : ℝ)..1, |(((Finset.range n).filter fun j => 0 < Int.fract (a j - x) ∧ Int.fract (a j - x) ≤ D / n).card : ℝ) - D| ≤ B₀ * A :=
      hreg.mono fun n hn D hD0 hDS => (hn D hD0 hDS).trans
        (mul_le_mul_of_nonneg_right (by simp only [hB₀]; linarith [le_abs_self C₃]) (by linarith))
    have hB1 : 1 ≤ B₀ := by rw [hB₀]; linarith [abs_nonneg C₃]
    have hB1A : 1 ≤ B₀ * A := by nlinarith
    have hfl4 : (4 : ℝ) ≤ (⌊Real.sqrt (A * r) / Real.log (r / A) ^ 2⌋₊ : ℝ) := by linarith
    obtain ⟨P, hP, hPcard, hPint⟩ := h3 a ha (B₀ * A) _ hB1A hS8 hBS hreg'
    have hS2 : (2 : ℝ) ≤ P.card := by linarith
    have hP2 : 2 ≤ P.card := by exact_mod_cast hS2
    have hH := hH1 P hP2 hP
    -- log |P| ≥ y/3
    have hlogP : y / 3 ≤ Real.log P.card := by
      have hpos : (0 : ℝ) < (⌊Real.sqrt (A * r) / Real.log (r / A) ^ 2⌋₊ : ℝ) / 2 := by linarith
      exact le_trans hlogM (Real.log_le_log hpos hPcard)
    have hsq3 : Real.sqrt (y / 3) ≤ Real.sqrt (Real.log P.card) := Real.sqrt_le_sqrt hlogP
    -- √(y/3) > √y / 2
    have hy3 : Real.sqrt y / 2 < Real.sqrt (y / 3) := by
      have hypos : 0 < y := by nlinarith [sq_nonneg (K / c)]
      have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hypos
      rw [show y / 3 = y * (1 / 3) by ring, Real.sqrt_mul hy0]
      have : (1 / 2 : ℝ) < Real.sqrt (1 / 3) := by
        rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      nlinarith
    -- contradiction: cH √(log |P|) ≤ 3 B₀ A = (cH/2) √y
    have h3B : 3 * (B₀ * A) = cH / 2 * Real.sqrt y := by
      simp only [hAdef, hc]; field_simp; ring
    nlinarith
  have hlam : ENNReal.ofReal (r + A) ≤ bigLambda r := le_iInf₂ fun a ha => key a ha
  refine lt_of_lt_of_le ?_ hlam
  rw [ENNReal.ofReal_lt_ofReal_iff (by
    have : 0 ≤ A := by positivity
    linarith)]
  -- K < A since √y > K / c
  have : K < A := by
    have h1 : (K / c) ^ 2 < y := by linarith
    have h2 : |K / c| < Real.sqrt y := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
    have h3 : K / c < Real.sqrt y := lt_of_le_of_lt (le_abs_self _) h2
    have := mul_lt_mul_of_pos_left h3 hcpos
    rwa [mul_div_cancel₀ _ hcpos.ne'] at this
  linarith

end OMA.R_Erdos1221_erdos_1221_parts_i_R1
section StepH1

/-!
Proof of hypothesis `H1` of reduction R1 of `Erdos1221.erdos_1221.parts.i`: Halász's `L¹` lower
bound for planar discrepancy (Halász 1981; the paper's Theorem 7.1 in Korsky, arXiv:2609.07196),
with the explicit constant `c_H = 1/5120`.

Proof (Halász's complex Riesz product, run on a finite grid): take `n = ⌊log₂ N⌋ + 2`, so
`2N ≤ 2^n ≤ 4N`, and the grid of `2^(n+1) × 2^(n+1)` cells. The `L¹` norm dominates the sum of the
absolute cell integrals `d i j` of the discrepancy (`grid`). For each splitting `k` of `n` into the
two coordinates, the test function `f_k` is a sum of products of two Rademacher signs over the dyadic
blocks of that shape that contain no point, with sign chosen so that `⟨f_k, d⟩ ≥ N/(32·2^n)` (at
least half of the `2^n` blocks are empty) (`main_term`); for any test function constant on blocks
the pairing is at most `(5/4)·B·N·δx·δy` (`BD`, `KB'`). The Riesz product `Π_k (1 + i ρ f_k)` with
`ρ = 1/√(n+1)` has sup-norm at most `2`, and the imaginary part of its pairing with `d` is at least
`√(n+1)·N/(32·2^n) - (5/8)·N/2^n` (`riesz_expand`, `riesz_lower`). Hence `Σ|d| ≥ √(n+1)/5120`, and
`log N ≤ n + 1`.
-/

/-!
Halász's L¹ lower bound, part A: one-dimensional block sums, the block decomposition (BD)
and the key bound (KB). See `Halasz_blueprint.md`.
-/

open Finset

namespace Halasz

noncomputable def G (x y : ℝ) : ℝ := max (y - x) 0

noncomputable def hh (n : ℕ) : ℝ := 1 / 2 ^ (n + 1)

noncomputable def a (n i : ℕ) (x : ℝ) : ℝ := G x (((i : ℝ) + 1) * hh n) - G x ((i : ℝ) * hh n)

noncomputable def al (n i : ℕ) : ℝ := ((((i : ℝ) + 1) * hh n) ^ 2 - ((i : ℝ) * hh n) ^ 2) / 2

noncomputable def d (P : Finset (ℝ × ℝ)) (n i j : ℕ) : ℝ :=
  ∑ p ∈ P, a n i p.1 * a n j p.2 - (P.card : ℝ) * al n i * al n j

def blk (c i : ℕ) : ℕ := i / 2 ^ (c + 1)

noncomputable def rad (c i : ℕ) : ℝ := if (i / 2 ^ c) % 2 = 1 then 1 else -1

noncomputable def dl (n c : ℕ) : ℝ := 2 ^ c * hh n

noncomputable def Dl (x s δ : ℝ) : ℝ := G x (s + 2 * δ) - 2 * G x (s + δ) + G x s

noncomputable def K (P : Finset (ℝ × ℝ)) (n cx cy I J : ℕ) : ℝ :=
  ∑ p ∈ P, Dl p.1 (2 * I * dl n cx) (dl n cx) * Dl p.2 (2 * J * dl n cy) (dl n cy) -
    (P.card : ℝ) * dl n cx ^ 2 * dl n cy ^ 2

def Inv (cx cy : ℕ) (τ : ℕ → ℕ → ℂ) : Prop :=
  ∀ i i' j j', blk cx i = blk cx i' → blk cy j = blk cy j' → τ i j = τ i' j'

lemma rad_lo (c I t : ℕ) (ht : t < 2 ^ c) : rad c (I * 2 ^ (c + 1) + t) = -1 := by
  have hp : 0 < 2 ^ c := by positivity
  have e : (I * 2 ^ (c + 1) + t) / 2 ^ c = 2 * I := by
    rw [pow_succ, show I * (2 ^ c * 2) + t = t + (2 * I) * 2 ^ c by ring,
      Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt ht, zero_add]
  unfold rad
  rw [e, Nat.mul_mod_right]
  simp

lemma rad_hi (c I t : ℕ) (ht : t < 2 ^ c) : rad c (I * 2 ^ (c + 1) + (2 ^ c + t)) = 1 := by
  have hp : 0 < 2 ^ c := by positivity
  have e : (I * 2 ^ (c + 1) + (2 ^ c + t)) / 2 ^ c = 2 * I + 1 := by
    rw [pow_succ, show I * (2 ^ c * 2) + (2 ^ c + t) = t + (2 * I + 1) * 2 ^ c by ring,
      Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt ht, zero_add]
  unfold rad
  rw [e]
  simp [Nat.add_mod]

lemma T1 (F : ℝ → ℝ) (h : ℝ) (c I : ℕ) :
    ∑ t ∈ range (2 ^ (c + 1)), (F ((((I * 2 ^ (c + 1) + t : ℕ) : ℝ) + 1) * h) -
      F (((I * 2 ^ (c + 1) + t : ℕ) : ℝ) * h)) * rad c (I * 2 ^ (c + 1) + t) =
    F (((I * 2 ^ (c + 1) + 2 ^ c + 2 ^ c : ℕ) : ℝ) * h) -
      2 * F (((I * 2 ^ (c + 1) + 2 ^ c : ℕ) : ℝ) * h) + F (((I * 2 ^ (c + 1) : ℕ) : ℝ) * h) := by
  have e : range (2 ^ (c + 1)) = range (2 ^ c + 2 ^ c) := by rw [pow_succ, mul_two]
  rw [e, sum_range_add]
  have h1 : ∀ t ∈ range (2 ^ c), (F ((((I * 2 ^ (c + 1) + t : ℕ) : ℝ) + 1) * h) -
      F (((I * 2 ^ (c + 1) + t : ℕ) : ℝ) * h)) * rad c (I * 2 ^ (c + 1) + t) =
      -(F (((I * 2 ^ (c + 1) + (t + 1) : ℕ) : ℝ) * h) - F (((I * 2 ^ (c + 1) + t : ℕ) : ℝ) * h)) := by
    intro t ht
    rw [rad_lo c I t (mem_range.mp ht)]
    push_cast; ring_nf
  have h2 : ∀ t ∈ range (2 ^ c), (F ((((I * 2 ^ (c + 1) + (2 ^ c + t) : ℕ) : ℝ) + 1) * h) -
      F (((I * 2 ^ (c + 1) + (2 ^ c + t) : ℕ) : ℝ) * h)) * rad c (I * 2 ^ (c + 1) + (2 ^ c + t)) =
      (F (((I * 2 ^ (c + 1) + 2 ^ c + (t + 1) : ℕ) : ℝ) * h) -
        F (((I * 2 ^ (c + 1) + 2 ^ c + t : ℕ) : ℝ) * h)) := by
    intro t ht
    rw [rad_hi c I t (mem_range.mp ht)]
    push_cast; ring_nf
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_neg_distrib,
    sum_range_sub (fun t => F (((I * 2 ^ (c + 1) + t : ℕ) : ℝ) * h)),
    sum_range_sub (fun t => F (((I * 2 ^ (c + 1) + 2 ^ c + t : ℕ) : ℝ) * h))]
  simp only [add_zero]
  ring_nf

lemma cast_blk1 (n c I : ℕ) :
    ((I * 2 ^ (c + 1) + 2 ^ c + 2 ^ c : ℕ) : ℝ) * hh n = 2 * I * dl n c + 2 * dl n c := by
  unfold dl; push_cast; ring

lemma cast_blk2 (n c I : ℕ) :
    ((I * 2 ^ (c + 1) + 2 ^ c : ℕ) : ℝ) * hh n = 2 * I * dl n c + dl n c := by
  unfold dl; push_cast; ring

lemma cast_blk3 (n c I : ℕ) :
    ((I * 2 ^ (c + 1) : ℕ) : ℝ) * hh n = 2 * I * dl n c := by
  unfold dl; push_cast; ring

lemma blockA (n c I : ℕ) (x : ℝ) :
    ∑ t ∈ range (2 ^ (c + 1)), a n (I * 2 ^ (c + 1) + t) x * rad c (I * 2 ^ (c + 1) + t) =
      Dl x (2 * I * dl n c) (dl n c) := by
  unfold a
  rw [T1 (G x) (hh n) c I, cast_blk1, cast_blk2, cast_blk3]
  unfold Dl
  ring_nf

lemma blockAl (n c I : ℕ) :
    ∑ t ∈ range (2 ^ (c + 1)), al n (I * 2 ^ (c + 1) + t) * rad c (I * 2 ^ (c + 1) + t) =
      dl n c ^ 2 := by
  have e : ∀ t ∈ range (2 ^ (c + 1)), al n (I * 2 ^ (c + 1) + t) * rad c (I * 2 ^ (c + 1) + t) =
      ((fun y : ℝ => y ^ 2 / 2) ((((I * 2 ^ (c + 1) + t : ℕ) : ℝ) + 1) * hh n) -
        (fun y : ℝ => y ^ 2 / 2) (((I * 2 ^ (c + 1) + t : ℕ) : ℝ) * hh n)) *
        rad c (I * 2 ^ (c + 1) + t) := by
    intro t _
    unfold al
    ring
  rw [sum_congr rfl e, T1 (fun y : ℝ => y ^ 2 / 2) (hh n) c I, cast_blk1, cast_blk2, cast_blk3]
  ring

lemma D1 {x s δ : ℝ} (hx : x ≤ s) (hδ : 0 ≤ δ) : Dl x s δ = 0 := by
  unfold Dl G
  rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

lemma D2 {x s δ : ℝ} (hx : s + 2 * δ ≤ x) (hδ : 0 ≤ δ) : Dl x s δ = 0 := by
  unfold Dl G
  rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

lemma D3 (x s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : |Dl x s δ| ≤ δ := by
  rcases le_or_gt x s with h1 | h1
  · rw [D1 h1 hδ, abs_zero]; exact hδ
  rcases le_or_gt (s + 2 * δ) x with h2 | h2
  · rw [D2 h2 hδ, abs_zero]; exact hδ
  unfold Dl G
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ s + 2 * δ - x), max_eq_right (by linarith : s - x ≤ 0)]
  rcases le_total (s + δ - x) 0 with h3 | h3
  · rw [max_eq_right h3, abs_le]; constructor <;> linarith
  · rw [max_eq_left h3, abs_le]; constructor <;> linarith

lemma D4 (x : ℝ) {δ : ℝ} (hδ : 0 < δ) (A : ℕ) :
    ∑ I ∈ range A, |Dl x (2 * I * δ) δ| ≤ δ := by
  set S := (range A).filter (fun I : ℕ => 2 * I * δ < x ∧ x < 2 * I * δ + 2 * δ) with hS
  have hpt : ∀ I ∈ range A, |Dl x (2 * I * δ) δ| ≤
      if (2 * I * δ < x ∧ x < 2 * I * δ + 2 * δ) then δ else 0 := by
    intro I _
    split_ifs with hc
    · exact D3 _ _ hδ.le
    · rw [not_and_or, not_lt, not_lt] at hc
      rcases hc with hc | hc
      · rw [D1 hc hδ.le, abs_zero]
      · rw [D2 hc hδ.le, abs_zero]
  refine (sum_le_sum hpt).trans ?_
  rw [← sum_filter, sum_const, ← hS, nsmul_eq_mul]
  have hc : S.card ≤ 1 := by
    rw [card_le_one]
    intro I hI J hJ
    rw [hS, mem_filter] at hI hJ
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have : (I : ℝ) + 1 ≤ J := by exact_mod_cast h
      nlinarith [hI.2.2, hJ.2.1]
    · have : (J : ℝ) + 1 ≤ I := by exact_mod_cast h
      nlinarith [hI.2.1, hJ.2.2]
  have : (S.card : ℝ) ≤ 1 := by exact_mod_cast hc
  nlinarith

lemma sum_blocks {M : Type*} [AddCommMonoid M] (A ℓ : ℕ) (F : ℕ → M) :
    ∑ i ∈ range (A * ℓ), F i = ∑ I ∈ range A, ∑ t ∈ range ℓ, F (I * ℓ + t) := by
  induction A with
  | zero => simp
  | succ A ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

lemma blk_eq (c I t : ℕ) (ht : t < 2 ^ (c + 1)) : blk c (I * 2 ^ (c + 1) + t) = I := by
  unfold blk
  have hp : 0 < 2 ^ (c + 1) := by positivity
  rw [add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt ht, zero_add]

lemma blockK (P : Finset (ℝ × ℝ)) (n cx cy I J : ℕ) :
    ∑ t ∈ range (2 ^ (cx + 1)), ∑ u ∈ range (2 ^ (cy + 1)),
      d P n (I * 2 ^ (cx + 1) + t) (J * 2 ^ (cy + 1) + u) * rad cx (I * 2 ^ (cx + 1) + t) *
        rad cy (J * 2 ^ (cy + 1) + u) = K P n cx cy I J := by
  have lhs : ∑ t ∈ range (2 ^ (cx + 1)), ∑ u ∈ range (2 ^ (cy + 1)),
      d P n (I * 2 ^ (cx + 1) + t) (J * 2 ^ (cy + 1) + u) * rad cx (I * 2 ^ (cx + 1) + t) *
        rad cy (J * 2 ^ (cy + 1) + u) =
      ∑ t ∈ range (2 ^ (cx + 1)), ∑ u ∈ range (2 ^ (cy + 1)), ∑ p ∈ P,
        (a n (I * 2 ^ (cx + 1) + t) p.1 * rad cx (I * 2 ^ (cx + 1) + t)) *
        (a n (J * 2 ^ (cy + 1) + u) p.2 * rad cy (J * 2 ^ (cy + 1) + u)) -
      (P.card : ℝ) * ∑ t ∈ range (2 ^ (cx + 1)), ∑ u ∈ range (2 ^ (cy + 1)),
        (al n (I * 2 ^ (cx + 1) + t) * rad cx (I * 2 ^ (cx + 1) + t)) *
        (al n (J * 2 ^ (cy + 1) + u) * rad cy (J * 2 ^ (cy + 1) + u)) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    unfold d
    rw [sub_mul, sub_mul, sum_mul, sum_mul]
    congr 1
    · refine sum_congr rfl fun p _ => ?_
      ring
    · ring
  have rhs : K P n cx cy I J =
      ∑ p ∈ P, ∑ t ∈ range (2 ^ (cx + 1)), ∑ u ∈ range (2 ^ (cy + 1)),
        (a n (I * 2 ^ (cx + 1) + t) p.1 * rad cx (I * 2 ^ (cx + 1) + t)) *
        (a n (J * 2 ^ (cy + 1) + u) p.2 * rad cy (J * 2 ^ (cy + 1) + u)) -
      (P.card : ℝ) * ∑ t ∈ range (2 ^ (cx + 1)), ∑ u ∈ range (2 ^ (cy + 1)),
        (al n (I * 2 ^ (cx + 1) + t) * rad cx (I * 2 ^ (cx + 1) + t)) *
        (al n (J * 2 ^ (cy + 1) + u) * rad cy (J * 2 ^ (cy + 1) + u)) := by
    unfold K
    rw [← sum_mul_sum, blockAl, blockAl]
    congr 1
    · refine sum_congr rfl fun p _ => ?_
      rw [← sum_mul_sum, blockA, blockA]
    · ring
  rw [lhs, rhs]
  congr 1
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]

lemma range_split (n c : ℕ) (hc : c ≤ n) :
    range (2 ^ (n + 1)) = range (2 ^ (n - c) * 2 ^ (c + 1)) := by
  rw [← pow_add, show n - c + (c + 1) = n + 1 by omega]

lemma BD (P : Finset (ℝ × ℝ)) (n cx cy : ℕ) (hcx : cx ≤ n) (hcy : cy ≤ n) (τ : ℕ → ℕ → ℂ)
    (hτ : Inv cx cy τ) :
    ∑ i ∈ range (2 ^ (n + 1)), ∑ j ∈ range (2 ^ (n + 1)),
      (d P n i j : ℂ) * τ i j * (rad cx i : ℂ) * (rad cy j : ℂ) =
    ∑ I ∈ range (2 ^ (n - cx)), ∑ J ∈ range (2 ^ (n - cy)),
      τ (I * 2 ^ (cx + 1)) (J * 2 ^ (cy + 1)) * (K P n cx cy I J : ℂ) := by
  have e1 : ∀ i ∈ range (2 ^ (n + 1)), ∑ j ∈ range (2 ^ (n + 1)),
      (d P n i j : ℂ) * τ i j * (rad cx i : ℂ) * (rad cy j : ℂ) =
      ∑ J ∈ range (2 ^ (n - cy)), ∑ u ∈ range (2 ^ (cy + 1)),
      (d P n i (J * 2 ^ (cy + 1) + u) : ℂ) * τ i (J * 2 ^ (cy + 1) + u) * (rad cx i : ℂ) *
        (rad cy (J * 2 ^ (cy + 1) + u) : ℂ) := by
    intro i _
    rw [range_split n cy hcy, sum_blocks]
  rw [sum_congr rfl e1, range_split n cx hcx, sum_blocks]
  refine sum_congr rfl fun I _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  rw [← blockK P n cx cy I J]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [mul_sum]
  refine sum_congr rfl fun u hu => ?_
  have hp1 : 0 < 2 ^ (cx + 1) := by positivity
  have hp2 : 0 < 2 ^ (cy + 1) := by positivity
  have : τ (I * 2 ^ (cx + 1) + t) (J * 2 ^ (cy + 1) + u) =
      τ (I * 2 ^ (cx + 1)) (J * 2 ^ (cy + 1)) := by
    apply hτ
    · rw [blk_eq _ _ _ (mem_range.mp ht), ← add_zero (I * 2 ^ (cx + 1)), blk_eq _ _ _ hp1]
    · rw [blk_eq _ _ _ (mem_range.mp hu), ← add_zero (J * 2 ^ (cy + 1)), blk_eq _ _ _ hp2]
  rw [this]
  ring

/-! ## Part B: the key bound and the main term -/

lemma idx_lt (n c I : ℕ) (hc : c ≤ n) (hI : I < 2 ^ (n - c)) : I * 2 ^ (c + 1) < 2 ^ (n + 1) := by
  have h1 : I * 2 ^ (c + 1) < 2 ^ (n - c) * 2 ^ (c + 1) :=
    Nat.mul_lt_mul_of_pos_right hI (by positivity)
  rwa [← pow_add, show n - c + (c + 1) = n + 1 by omega] at h1

lemma dl_pos (n c : ℕ) : 0 < dl n c := by unfold dl hh; positivity

lemma abs_K (P : Finset (ℝ × ℝ)) (n cx cy I J : ℕ) :
    |K P n cx cy I J| ≤ ∑ p ∈ P, |Dl p.1 (2 * I * dl n cx) (dl n cx)| *
      |Dl p.2 (2 * J * dl n cy) (dl n cy)| + (P.card : ℝ) * dl n cx ^ 2 * dl n cy ^ 2 := by
  unfold K
  refine (abs_sub _ _).trans (add_le_add ?_ (le_of_eq ?_))
  · refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine sum_congr rfl fun p _ => abs_mul _ _
  · rw [abs_of_nonneg (by positivity)]

lemma KB (P : Finset (ℝ × ℝ)) (n cx cy : ℕ) (hcx : cx ≤ n) (hcy : cy ≤ n) (τ : ℕ → ℕ → ℂ)
    (hτ : Inv cx cy τ) (B : ℝ)
    (hB : ∀ i < 2 ^ (n + 1), ∀ j < 2 ^ (n + 1), ‖τ i j‖ ≤ B) :
    ‖∑ i ∈ range (2 ^ (n + 1)), ∑ j ∈ range (2 ^ (n + 1)),
      (d P n i j : ℂ) * τ i j * (rad cx i : ℂ) * (rad cy j : ℂ)‖ ≤
    B * ((P.card : ℝ) * dl n cx * dl n cy +
      (2 ^ (n - cx) : ℝ) * 2 ^ (n - cy) * (P.card : ℝ) * dl n cx ^ 2 * dl n cy ^ 2) := by
  rw [BD P n cx cy hcx hcy τ hτ]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by positivity) 0 (by positivity))
  have hx := dl_pos n cx
  have hy := dl_pos n cy
  calc ‖∑ I ∈ range (2 ^ (n - cx)), ∑ J ∈ range (2 ^ (n - cy)),
        τ (I * 2 ^ (cx + 1)) (J * 2 ^ (cy + 1)) * (K P n cx cy I J : ℂ)‖
      ≤ ∑ I ∈ range (2 ^ (n - cx)), ∑ J ∈ range (2 ^ (n - cy)),
        ‖τ (I * 2 ^ (cx + 1)) (J * 2 ^ (cy + 1)) * (K P n cx cy I J : ℂ)‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun I _ => norm_sum_le _ _)
    _ ≤ ∑ I ∈ range (2 ^ (n - cx)), ∑ J ∈ range (2 ^ (n - cy)),
        B * (∑ p ∈ P, |Dl p.1 (2 * I * dl n cx) (dl n cx)| *
          |Dl p.2 (2 * J * dl n cy) (dl n cy)| + (P.card : ℝ) * dl n cx ^ 2 * dl n cy ^ 2) := by
        refine sum_le_sum fun I hI => sum_le_sum fun J hJ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hB _ (idx_lt n cx I hcx (mem_range.mp hI)) _
          (idx_lt n cy J hcy (mem_range.mp hJ))) (abs_K P n cx cy I J) (abs_nonneg _) hB0
    _ = B * (∑ p ∈ P, (∑ I ∈ range (2 ^ (n - cx)), |Dl p.1 (2 * I * dl n cx) (dl n cx)|) *
          (∑ J ∈ range (2 ^ (n - cy)), |Dl p.2 (2 * J * dl n cy) (dl n cy)|) +
          (2 ^ (n - cx) : ℝ) * 2 ^ (n - cy) * (P.card : ℝ) * dl n cx ^ 2 * dl n cy ^ 2) := by
        have hpt : ∑ p ∈ P, (∑ I ∈ range (2 ^ (n - cx)), |Dl p.1 (2 * I * dl n cx) (dl n cx)|) *
            (∑ J ∈ range (2 ^ (n - cy)), |Dl p.2 (2 * J * dl n cy) (dl n cy)|) =
            ∑ I ∈ range (2 ^ (n - cx)), ∑ J ∈ range (2 ^ (n - cy)), ∑ p ∈ P,
              |Dl p.1 (2 * I * dl n cx) (dl n cx)| * |Dl p.2 (2 * J * dl n cy) (dl n cy)| := by
          simp_rw [sum_mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun I _ => ?_
          rw [sum_comm]
        rw [hpt]
        simp only [mul_add, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ B * (∑ p ∈ P, dl n cx * dl n cy +
          (2 ^ (n - cx) : ℝ) * 2 ^ (n - cy) * (P.card : ℝ) * dl n cx ^ 2 * dl n cy ^ 2) := by
        have hpt2 : ∑ p ∈ P, (∑ I ∈ range (2 ^ (n - cx)), |Dl p.1 (2 * I * dl n cx) (dl n cx)|) *
            (∑ J ∈ range (2 ^ (n - cy)), |Dl p.2 (2 * J * dl n cy) (dl n cy)|) ≤
            ∑ p ∈ P, dl n cx * dl n cy :=
          sum_le_sum fun p _ => mul_le_mul (D4 _ hx _) (D4 _ hy _)
            (sum_nonneg fun _ _ => abs_nonneg _) hx.le
        exact mul_le_mul_of_nonneg_left (add_le_add hpt2 le_rfl) hB0
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

lemma pow_dl (n c : ℕ) (hc : c ≤ n) : (2 : ℝ) ^ (n - c) * dl n c = 1 / 2 := by
  unfold dl hh
  rw [← mul_assoc, ← pow_add, show n - c + c = n by omega, pow_succ]
  field_simp

lemma KB' (P : Finset (ℝ × ℝ)) (n cx cy : ℕ) (hcx : cx ≤ n) (hcy : cy ≤ n) (τ : ℕ → ℕ → ℂ)
    (hτ : Inv cx cy τ) (B : ℝ)
    (hB : ∀ i < 2 ^ (n + 1), ∀ j < 2 ^ (n + 1), ‖τ i j‖ ≤ B) :
    ‖∑ i ∈ range (2 ^ (n + 1)), ∑ j ∈ range (2 ^ (n + 1)),
      (d P n i j : ℂ) * τ i j * (rad cx i : ℂ) * (rad cy j : ℂ)‖ ≤
    B * (5 / 4) * (P.card : ℝ) * dl n cx * dl n cy := by
  refine (KB P n cx cy hcx hcy τ hτ B hB).trans (le_of_eq ?_)
  have e : (2 ^ (n - cx) : ℝ) * 2 ^ (n - cy) * (P.card : ℝ) * dl n cx ^ 2 * dl n cy ^ 2 =
      ((2 : ℝ) ^ (n - cx) * dl n cx) * ((2 : ℝ) ^ (n - cy) * dl n cy) * (P.card : ℝ) *
        dl n cx * dl n cy := by ring
  rw [e, pow_dl n cx hcx, pow_dl n cy hcy]
  ring

/-- The block `(I, J)` of shape `2^{-k} × 2^{-(n-k)}` contains a point of `P` in its interior. -/
def occ (P : Finset (ℝ × ℝ)) (n k I J : ℕ) : Prop :=
  ∃ p ∈ P, 2 * I * dl n (n - k) < p.1 ∧ p.1 < 2 * I * dl n (n - k) + 2 * dl n (n - k) ∧
    2 * J * dl n k < p.2 ∧ p.2 < 2 * J * dl n k + 2 * dl n k

open Classical in
noncomputable def sig (P : Finset (ℝ × ℝ)) (n k I J : ℕ) : ℂ := if occ P n k I J then 0 else -1

noncomputable def f (P : Finset (ℝ × ℝ)) (n k i j : ℕ) : ℂ :=
  sig P n k (blk (n - k) i) (blk k j) * (rad (n - k) i : ℂ) * (rad k j : ℂ)

lemma K_unocc (P : Finset (ℝ × ℝ)) (n k I J : ℕ) (h : ¬ occ P n k I J) :
    K P n (n - k) k I J = -((P.card : ℝ) * dl n (n - k) ^ 2 * dl n k ^ 2) := by
  unfold K
  have hx := (dl_pos n (n - k)).le
  have hy := (dl_pos n k).le
  rw [sum_eq_zero, zero_sub]
  intro p hp
  unfold occ at h
  push Not at h
  have h' := h p hp
  by_cases h1 : 2 * I * dl n (n - k) < p.1
  · by_cases h2 : p.1 < 2 * I * dl n (n - k) + 2 * dl n (n - k)
    · by_cases h3 : 2 * J * dl n k < p.2
      · have h4 := h' h1 h2 h3
        rw [D2 h4 hy, mul_zero]
      · rw [D1 (not_lt.mp h3) hy, mul_zero]
    · rw [D2 (not_lt.mp h2) hx, zero_mul]
  · rw [D1 (not_lt.mp h1) hx, zero_mul]

open Classical in
lemma card_occ (P : Finset (ℝ × ℝ)) (n k : ℕ) :
    ((range (2 ^ (n - (n - k))) ×ˢ range (2 ^ (n - k))).filter
      (fun x => occ P n k x.1 x.2)).card ≤ P.card := by
  have hx := dl_pos n (n - k)
  have hy := dl_pos n k
  refine (card_le_card ?_).trans (card_image_le (s := P)
    (f := fun p => (⌊p.1 / (2 * dl n (n - k))⌋₊, ⌊p.2 / (2 * dl n k)⌋₊)))
  intro x hx'
  rw [mem_filter] at hx'
  obtain ⟨p, hp, h1, h2, h3, h4⟩ := hx'.2
  rw [mem_image]
  refine ⟨p, hp, ?_⟩
  have e1 : ⌊p.1 / (2 * dl n (n - k))⌋₊ = x.1 := by
    rw [Nat.floor_eq_iff (by
      have : 0 ≤ 2 * (x.1 : ℝ) * dl n (n - k) := by positivity
      exact div_nonneg (by linarith) (by positivity))]
    rw [le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    constructor <;> nlinarith
  have e2 : ⌊p.2 / (2 * dl n k)⌋₊ = x.2 := by
    rw [Nat.floor_eq_iff (by
      have : 0 ≤ 2 * (x.2 : ℝ) * dl n k := by positivity
      exact div_nonneg (by linarith) (by positivity))]
    rw [le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    constructor <;> nlinarith
  simp only [e1, e2]

lemma dl_prod (n k : ℕ) (hk : k ≤ n) :
    dl n (n - k) * dl n k = 1 / (4 * 2 ^ n) := by
  unfold dl hh
  have e : (2 : ℝ) ^ (n - k) * (1 / 2 ^ (n + 1)) * (2 ^ k * (1 / 2 ^ (n + 1))) =
      2 ^ (n - k + k) / (2 ^ (n + 1)) ^ 2 := by rw [pow_add]; ring
  rw [e, show n - k + k = n by omega, pow_succ]
  field_simp
  ring

lemma inv_f (P : Finset (ℝ × ℝ)) (n k : ℕ) :
    Inv (n - k) k (fun i j => sig P n k (blk (n - k) i) (blk k j)) := by
  intro i i' j j' h1 h2
  simp only [h1, h2]

open Classical in
lemma main_term (P : Finset (ℝ × ℝ)) (n k : ℕ) (hk : k ≤ n)
    (hN : 2 * (P.card : ℝ) ≤ 2 ^ n) :
    (P.card : ℝ) / (32 * 2 ^ n) ≤
      (∑ i ∈ range (2 ^ (n + 1)), ∑ j ∈ range (2 ^ (n + 1)), (d P n i j : ℂ) * f P n k i j).re := by
  have e0 : ∑ i ∈ range (2 ^ (n + 1)), ∑ j ∈ range (2 ^ (n + 1)), (d P n i j : ℂ) * f P n k i j =
      ∑ i ∈ range (2 ^ (n + 1)), ∑ j ∈ range (2 ^ (n + 1)), (d P n i j : ℂ) *
        (fun i j => sig P n k (blk (n - k) i) (blk k j)) i j *
        (rad (n - k) i : ℂ) * (rad k j : ℂ) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold f; ring
  rw [e0, BD P n (n - k) k (Nat.sub_le n k) hk _ (inv_f P n k)]
  have hb1 : ∀ I : ℕ, blk (n - k) (I * 2 ^ (n - k + 1)) = I := fun I => by
    rw [← add_zero (I * 2 ^ (n - k + 1))]; exact blk_eq _ _ _ (by positivity)
  have hb2 : ∀ J : ℕ, blk k (J * 2 ^ (k + 1)) = J := fun J => by
    rw [← add_zero (J * 2 ^ (k + 1))]; exact blk_eq _ _ _ (by positivity)
  simp only [hb1, hb2]
  set c0 : ℝ := (P.card : ℝ) * dl n (n - k) ^ 2 * dl n k ^ 2 with hc0
  have e1 : ∀ I J : ℕ, (sig P n k I J * (K P n (n - k) k I J : ℂ)).re =
      if occ P n k I J then 0 else c0 := by
    intro I J
    unfold sig
    split_ifs with h
    · simp
    · rw [K_unocc P n k I J h, ← hc0]; simp
  simp only [Complex.re_sum, e1]
  rw [← sum_product' (f := fun I J => if occ P n k I J then (0 : ℝ) else c0), sum_ite,
    sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
  have hcard := card_filter_add_card_filter_not (s := range (2 ^ (n - (n - k))) ×ˢ
    range (2 ^ (n - k))) (fun x => occ P n k x.1 x.2)
  rw [card_product, card_range, card_range, ← pow_add,
    show n - (n - k) + (n - k) = n by omega] at hcard
  have hocc := card_occ P n k
  have hun : (2 : ℝ) ^ n - P.card ≤
      (((range (2 ^ (n - (n - k))) ×ˢ range (2 ^ (n - k))).filter
        (fun x => ¬ occ P n k x.1 x.2)).card : ℝ) := by
    have : (2 ^ n : ℕ) ≤ P.card + ((range (2 ^ (n - (n - k))) ×ˢ range (2 ^ (n - k))).filter
        (fun x => ¬ occ P n k x.1 x.2)).card := by omega
    have : ((2 ^ n : ℕ) : ℝ) ≤ P.card + (((range (2 ^ (n - (n - k))) ×ˢ range (2 ^ (n - k))).filter
        (fun x => ¬ occ P n k x.1 x.2)).card : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith
  have hc0' : c0 = (P.card : ℝ) * (1 / (4 * 2 ^ n)) ^ 2 := by
    rw [hc0, ← dl_prod n k hk]; ring
  have hX : (0 : ℝ) < 2 ^ n := by positivity
  have hN0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  calc (P.card : ℝ) / (32 * 2 ^ n) = (2 ^ n / 2) * ((P.card : ℝ) * (1 / (4 * 2 ^ n)) ^ 2) := by
        field_simp; ring
    _ ≤ (2 ^ n - P.card) * ((P.card : ℝ) * (1 / (4 * 2 ^ n)) ^ 2) := by
        gcongr; linarith
    _ ≤ _ := by rw [← hc0']; exact mul_le_mul_of_nonneg_right hun (by rw [hc0']; positivity)

/-! ## Part C: the Riesz product -/

open Classical in
noncomputable def fR (P : Finset (ℝ × ℝ)) (n k i j : ℕ) : ℝ :=
  (if occ P n k (blk (n - k) i) (blk k j) then 0 else -1) * rad (n - k) i * rad k j

lemma f_eq (P : Finset (ℝ × ℝ)) (n k i j : ℕ) : f P n k i j = (fR P n k i j : ℂ) := by
  unfold f sig fR
  split_ifs <;> push_cast <;> ring

lemma abs_rad (c i : ℕ) : |rad c i| = 1 := by
  unfold rad; split_ifs <;> simp

lemma norm_rad (c i : ℕ) : ‖(rad c i : ℂ)‖ = 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_rad]

lemma norm_sig (P : Finset (ℝ × ℝ)) (n k I J : ℕ) : ‖sig P n k I J‖ ≤ 1 := by
  unfold sig; split_ifs <;> simp

lemma abs_fR (P : Finset (ℝ × ℝ)) (n k i j : ℕ) : |fR P n k i j| ≤ 1 := by
  unfold fR
  rw [abs_mul, abs_mul, abs_rad, abs_rad]
  split_ifs <;> simp

noncomputable def R1 (P : Finset (ℝ × ℝ)) (n : ℕ) (ρ : ℝ) (k i j : ℕ) : ℂ :=
  1 + Complex.I * ((ρ : ℂ) * f P n k i j)

noncomputable def Pr (P : Finset (ℝ × ℝ)) (n : ℕ) (ρ : ℝ) (s m i j : ℕ) : ℂ :=
  ∏ k ∈ Ico s m, R1 P n ρ k i j

lemma norm_R1 (P : Finset (ℝ × ℝ)) (n : ℕ) (ρ : ℝ) (k i j : ℕ) :
    ‖R1 P n ρ k i j‖ ≤ 1 + ρ ^ 2 / 2 := by
  unfold R1
  rw [f_eq]
  have ht := abs_fR P n k i j
  set t := fR P n k i j
  have h2 : ‖(1 : ℂ) + Complex.I * ((ρ : ℂ) * (t : ℂ))‖ ^ 2 = 1 + (ρ * t) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have ht2 : t ^ 2 ≤ 1 := by
    have := sq_abs t
    nlinarith [abs_nonneg t]
  have h3 : (ρ * t) ^ 2 ≤ ρ ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg ρ]
  nlinarith [norm_nonneg ((1 : ℂ) + Complex.I * ((ρ : ℂ) * (t : ℂ))), sq_nonneg ρ]

lemma pow_bound (ρ : ℝ) (n : ℕ) (h : ρ ^ 2 * (n + 1) ≤ 1) : (1 + ρ ^ 2 / 2) ^ (n + 1) ≤ 2 := by
  have h1 : 1 + ρ ^ 2 / 2 ≤ Real.exp (ρ ^ 2 / 2) := by linarith [Real.add_one_le_exp (ρ ^ 2 / 2)]
  have h2 := pow_le_pow_left₀ (by positivity) h1 (n + 1)
  rw [← Real.exp_nat_mul] at h2
  have h3 : Real.exp (((n + 1 : ℕ) : ℝ) * (ρ ^ 2 / 2)) ≤ Real.exp (1 / 2) :=
    Real.exp_le_exp.mpr (by push_cast; nlinarith)
  have h4 : Real.exp (1 / 2) < 2 := by
    have := Real.exp_one_lt_d9
    have e : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  linarith

lemma norm_Pr (P : Finset (ℝ × ℝ)) (n : ℕ) (ρ : ℝ) (hρ : ρ ^ 2 * (n + 1) ≤ 1) (s m i j : ℕ)
    (hm : m ≤ n + 1) : ‖Pr P n ρ s m i j‖ ≤ 2 := by
  unfold Pr
  calc ‖∏ k ∈ Ico s m, R1 P n ρ k i j‖ ≤ ∏ k ∈ Ico s m, ‖R1 P n ρ k i j‖ :=
        Finset.norm_prod_le _ _
    _ ≤ ∏ k ∈ Ico s m, (1 + ρ ^ 2 / 2) :=
        by gcongr with k _; exact norm_R1 _ _ _ _ _ _
    _ = (1 + ρ ^ 2 / 2) ^ (m - s) := by rw [prod_const, Nat.card_Ico]
    _ ≤ (1 + ρ ^ 2 / 2) ^ (n + 1) :=
        pow_le_pow_right₀ (by nlinarith [sq_nonneg ρ]) (by omega)
    _ ≤ 2 := pow_bound ρ n hρ

lemma Tel1 (P : Finset (ℝ × ℝ)) (n : ℕ) (ρ : ℝ) (i j M : ℕ) :
    ∏ k ∈ range M, R1 P n ρ k i j =
      1 + ∑ m ∈ range M, Complex.I * ((ρ : ℂ) * f P n m i j) * ∏ k ∈ range m, R1 P n ρ k i j := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [prod_range_succ, sum_range_succ, ← add_assoc, ← ih]
    unfold R1
    ring

lemma Tel2 (P : Finset (ℝ × ℝ)) (n : ℕ) (ρ : ℝ) (i j m : ℕ) :
    ∏ k ∈ range m, R1 P n ρ k i j =
      1 + ∑ s ∈ range m, Complex.I * ((ρ : ℂ) * f P n s i j) * Pr P n ρ (s + 1) m i j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ih, sum_range_succ]
    have e1 : Pr P n ρ (m + 1) (m + 1) i j = 1 := by unfold Pr; simp
    have e2 : ∀ s ∈ range m, Complex.I * ((ρ : ℂ) * f P n s i j) * Pr P n ρ (s + 1) (m + 1) i j =
        Complex.I * ((ρ : ℂ) * f P n s i j) * Pr P n ρ (s + 1) m i j * R1 P n ρ m i j := by
      intro s hs
      unfold Pr
      rw [prod_Ico_succ_top (by have := mem_range.mp hs; omega)]
      ring
    rw [e1, sum_congr rfl e2, ← sum_mul]
    unfold R1
    ring

/-- The pairing of the grid array `d` with a test function. -/
noncomputable def ip (P : Finset (ℝ × ℝ)) (n : ℕ) (g : ℕ → ℕ → ℂ) : ℂ :=
  ∑ i ∈ range (2 ^ (n + 1)), ∑ j ∈ range (2 ^ (n + 1)), (d P n i j : ℂ) * g i j

lemma ip_add (P : Finset (ℝ × ℝ)) (n : ℕ) (g h : ℕ → ℕ → ℂ) :
    ip P n (fun i j => g i j + h i j) = ip P n g + ip P n h := by
  unfold ip
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  ring

lemma ip_smul (P : Finset (ℝ × ℝ)) (n : ℕ) (c : ℂ) (g : ℕ → ℕ → ℂ) :
    ip P n (fun i j => c * g i j) = c * ip P n g := by
  unfold ip
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

lemma ip_sum (P : Finset (ℝ × ℝ)) (n : ℕ) (S : Finset ℕ) (g : ℕ → ℕ → ℕ → ℂ) :
    ip P n (fun i j => ∑ m ∈ S, g m i j) = ∑ m ∈ S, ip P n (g m) := by
  unfold ip
  simp only [mul_sum]
  rw [Finset.sum_comm (s := S)]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := S)]

lemma ip_one_im (P : Finset (ℝ × ℝ)) (n : ℕ) : (ip P n (fun _ _ => 1)).im = 0 := by
  unfold ip
  simp [Complex.im_sum]

lemma norm_ip (P : Finset (ℝ × ℝ)) (n : ℕ) (g : ℕ → ℕ → ℂ) (B : ℝ)
    (hg : ∀ i j, ‖g i j‖ ≤ B) :
    ‖ip P n g‖ ≤ B * ∑ i ∈ range (2 ^ (n + 1)), ∑ j ∈ range (2 ^ (n + 1)), |d P n i j| := by
  unfold ip
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hg i j) (abs_nonneg _)

lemma blk_mono {c c' i i' : ℕ} (h : c ≤ c') (he : blk c i = blk c i') : blk c' i = blk c' i' := by
  unfold blk at *
  have e : ∀ x : ℕ, x / 2 ^ (c' + 1) = x / 2 ^ (c + 1) / 2 ^ (c' - c) := by
    intro x
    rw [Nat.div_div_eq_div_mul, ← pow_add, show c + 1 + (c' - c) = c' + 1 by omega]
  rw [e i, e i', he]

lemma rad_mono {c c' i i' : ℕ} (h : c < c') (he : blk c i = blk c i') : rad c' i = rad c' i' := by
  unfold blk at he
  unfold rad
  have e : ∀ x : ℕ, x / 2 ^ c' = x / 2 ^ (c + 1) / 2 ^ (c' - (c + 1)) := by
    intro x
    rw [Nat.div_div_eq_div_mul, ← pow_add, show c + 1 + (c' - (c + 1)) = c' by omega]
  rw [e i, e i', he]

lemma f_inv (P : Finset (ℝ × ℝ)) (n k cx cy i i' j j' : ℕ) (hx : cx < n - k) (hy : cy < k)
    (h1 : blk cx i = blk cx i') (h2 : blk cy j = blk cy j') : f P n k i j = f P n k i' j' := by
  unfold f
  rw [blk_mono hx.le h1, blk_mono hy.le h2, rad_mono hx h1, rad_mono hy h2]

/-- The coefficient function of the product term `f m · f s · Π_{s<k<m} (1 + iρ f k)`. -/
noncomputable def tau (P : Finset (ℝ × ℝ)) (n : ℕ) (ρ : ℝ) (s m i j : ℕ) : ℂ :=
  (sig P n m (blk (n - m) i) (blk m j) * (rad m j : ℂ)) *
    (sig P n s (blk (n - s) i) (blk s j) * (rad (n - s) i : ℂ)) * Pr P n ρ (s + 1) m i j

lemma tau_inv (P : Finset (ℝ × ℝ)) (n : ℕ) (ρ : ℝ) (s m : ℕ) (hsm : s < m) (hm : m ≤ n) :
    Inv (n - m) s (tau P n ρ s m) := by
  intro i i' j j' h1 h2
  unfold tau
  have hPr : Pr P n ρ (s + 1) m i j = Pr P n ρ (s + 1) m i' j' := by
    unfold Pr
    refine prod_congr rfl fun k hk => ?_
    rw [mem_Ico] at hk
    unfold R1
    rw [f_inv P n k (n - m) s i i' j j' (by omega) (by omega) h1 h2]
  rw [hPr, h1, blk_mono (show s ≤ m by omega) h2, rad_mono hsm h2,
    blk_mono (show n - m ≤ n - s by omega) h1, h2, rad_mono (show n - m < n - s by omega) h1]

lemma norm_tau (P : Finset (ℝ × ℝ)) (n : ℕ) (ρ : ℝ) (hρ : ρ ^ 2 * (n + 1) ≤ 1) (s m : ℕ)
    (hm : m ≤ n) (i j : ℕ) : ‖tau P n ρ s m i j‖ ≤ 2 := by
  unfold tau
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_rad, norm_rad, mul_one, mul_one]
  have h1 := norm_sig P n m (blk (n - m) i) (blk m j)
  have h2 := norm_sig P n s (blk (n - s) i) (blk s j)
  have h3 := norm_Pr P n ρ hρ (s + 1) m i j (by omega)
  have h4 := norm_nonneg (sig P n m (blk (n - m) i) (blk m j))
  have h5 := norm_nonneg (sig P n s (blk (n - s) i) (blk s j))
  have h6 := norm_nonneg (Pr P n ρ (s + 1) m i j)
  have h7 := mul_le_mul (mul_le_mul h1 h2 h5 zero_le_one) h3 h6 (by norm_num)
  linarith

lemma prod_term (P : Finset (ℝ × ℝ)) (n : ℕ) (ρ : ℝ) (hρ : ρ ^ 2 * (n + 1) ≤ 1) (s m : ℕ)
    (hsm : s < m) (hm : m ≤ n) :
    ‖ip P n (fun i j => f P n m i j * f P n s i j * Pr P n ρ (s + 1) m i j)‖ ≤
      2 * (5 / 4) * (P.card : ℝ) * dl n (n - m) * dl n s := by
  have e : ip P n (fun i j => f P n m i j * f P n s i j * Pr P n ρ (s + 1) m i j) =
      ∑ i ∈ range (2 ^ (n + 1)), ∑ j ∈ range (2 ^ (n + 1)),
        (d P n i j : ℂ) * tau P n ρ s m i j * (rad (n - m) i : ℂ) * (rad s j : ℂ) := by
    unfold ip
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold tau f
    ring
  rw [e]
  exact KB' P n (n - m) s (Nat.sub_le n m) (by omega) _ (tau_inv P n ρ s m hsm hm) 2
    (fun i _ j _ => norm_tau P n ρ hρ s m hm i j)

lemma geom2 (m : ℕ) : ∑ s ∈ range m, (2 : ℝ) ^ s ≤ 2 ^ m := by
  have : ∀ m : ℕ, ∑ s ∈ range m, (2 : ℝ) ^ s + 1 = 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, pow_succ]; linarith
  linarith [this m]

lemma sum_dl (n m : ℕ) : ∑ s ∈ range m, dl n s ≤ dl n m := by
  unfold dl
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (geom2 m) (by unfold hh; positivity)

lemma prod_terms_sum (P : Finset (ℝ × ℝ)) (n : ℕ) (ρ : ℝ) (hρ : ρ ^ 2 * (n + 1) ≤ 1) (m : ℕ)
    (hm : m ≤ n) :
    ∑ s ∈ range m,
      ‖ip P n (fun i j => f P n m i j * f P n s i j * Pr P n ρ (s + 1) m i j)‖ ≤
      (5 / 2) * (P.card : ℝ) / (4 * 2 ^ n) := by
  calc _ ≤ ∑ s ∈ range m, 2 * (5 / 4) * (P.card : ℝ) * dl n (n - m) * dl n s :=
        sum_le_sum fun s hs => prod_term P n ρ hρ s m (mem_range.mp hs) hm
    _ = 2 * (5 / 4) * (P.card : ℝ) * dl n (n - m) * ∑ s ∈ range m, dl n s := by rw [mul_sum]
    _ ≤ 2 * (5 / 4) * (P.card : ℝ) * dl n (n - m) * dl n m := by
        have := (dl_pos n (n - m)).le
        exact mul_le_mul_of_nonneg_left (sum_dl n m) (by positivity)
    _ = 2 * (5 / 4) * (P.card : ℝ) * (dl n (n - m) * dl n m) := by ring
    _ = (5 / 2) * (P.card : ℝ) / (4 * 2 ^ n) := by
        rw [dl_prod n m hm]; ring

/-- The expansion of the Riesz product. -/
lemma riesz_expand (P : Finset (ℝ × ℝ)) (n : ℕ) (ρ : ℝ) (i j : ℕ) :
    ∏ k ∈ range (n + 1), R1 P n ρ k i j =
      1 + ((Complex.I * (ρ : ℂ)) * ∑ m ∈ range (n + 1), f P n m i j +
        (-(ρ : ℂ) ^ 2) * ∑ m ∈ range (n + 1), ∑ s ∈ range m,
          f P n m i j * f P n s i j * Pr P n ρ (s + 1) m i j) := by
  rw [Tel1]
  congr 1
  simp_rw [Tel2]
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have e : ∀ s ∈ range m, -(ρ : ℂ) ^ 2 * (f P n m i j * f P n s i j * Pr P n ρ (s + 1) m i j) =
      Complex.I * ((ρ : ℂ) * f P n m i j) *
        (Complex.I * ((ρ : ℂ) * f P n s i j) * Pr P n ρ (s + 1) m i j) := by
    intro s _
    linear_combination (-(ρ : ℂ) ^ 2 * f P n m i j * f P n s i j * Pr P n ρ (s + 1) m i j) * hI
  rw [sum_congr rfl e, ← mul_sum]
  ring

lemma riesz_lower (P : Finset (ℝ × ℝ)) (n : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ^ 2 * (n + 1) ≤ 1) (hN : 2 * (P.card : ℝ) ≤ 2 ^ n) :
    ρ * ((n + 1) * ((P.card : ℝ) / (32 * 2 ^ n))) -
        ρ ^ 2 * ((n + 1) * ((5 / 2) * (P.card : ℝ) / (4 * 2 ^ n))) ≤
      2 * ∑ i ∈ range (2 ^ (n + 1)), ∑ j ∈ range (2 ^ (n + 1)), |d P n i j| := by
  set Z := ip P n (fun i j => ∏ k ∈ range (n + 1), R1 P n ρ k i j) with hZ
  have hZ1 : Z.im ≤ 2 * ∑ i ∈ range (2 ^ (n + 1)), ∑ j ∈ range (2 ^ (n + 1)), |d P n i j| := by
    refine (Complex.im_le_norm Z).trans (norm_ip P n _ 2 fun i j => ?_)
    have := norm_Pr P n ρ hρ 0 (n + 1) i j le_rfl
    unfold Pr at this
    rwa [← range_eq_Ico] at this
  set M := ∑ m ∈ range (n + 1), ip P n (f P n m) with hM
  set E := ∑ m ∈ range (n + 1), ∑ s ∈ range m,
    ip P n (fun i j => f P n m i j * f P n s i j * Pr P n ρ (s + 1) m i j) with hEd
  have hZ2 : Z = ip P n (fun _ _ => 1) + ((Complex.I * (ρ : ℂ)) * M + (-(ρ : ℂ) ^ 2) * E) := by
    rw [hZ]
    simp_rw [riesz_expand]
    rw [ip_add, ip_add, ip_smul, ip_smul, ip_sum]
    congr 3
    rw [ip_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [ip_sum]
  have hMre : (n + 1) * ((P.card : ℝ) / (32 * 2 ^ n)) ≤ M.re := by
    rw [hM, Complex.re_sum]
    calc (n + 1) * ((P.card : ℝ) / (32 * 2 ^ n)) =
          ∑ m ∈ range (n + 1), (P.card : ℝ) / (32 * 2 ^ n) := by
          rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ _ := sum_le_sum fun m hm => main_term P n m (by have := mem_range.mp hm; omega) hN
  have hE : ‖E‖ ≤ (n + 1) * ((5 / 2) * (P.card : ℝ) / (4 * 2 ^ n)) := by
    rw [hEd]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ m ∈ range (n + 1), (5 / 2) * (P.card : ℝ) / (4 * 2 ^ n) :=
          sum_le_sum fun m hm => (norm_sum_le _ _).trans
            (prod_terms_sum P n ρ hρ m (by have := mem_range.mp hm; omega))
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have hZim : Z.im = ρ * M.re - ρ ^ 2 * E.im := by
    rw [hZ2]
    simp [ip_one_im, Complex.add_im, Complex.mul_im]
    rw [show ((ρ : ℂ)) ^ 2 = ((ρ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im,
      Complex.ofReal_re]
    ring
  have hEim : E.im ≤ ‖E‖ := Complex.im_le_norm E
  have hρ2 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  nlinarith

/-! ## Part D: the discrete theorem -/

lemma norm_f (P : Finset (ℝ × ℝ)) (n k i j : ℕ) : ‖f P n k i j‖ ≤ 1 := by
  rw [f_eq, Complex.norm_real, Real.norm_eq_abs]; exact abs_fR P n k i j

theorem disc_bound (P : Finset (ℝ × ℝ)) (n : ℕ) (hN1 : 2 * (P.card : ℝ) ≤ 2 ^ n)
    (hN2 : (2 : ℝ) ^ n ≤ 4 * P.card) :
    Real.sqrt (n + 1) / 5120 ≤
      ∑ i ∈ range (2 ^ (n + 1)), ∑ j ∈ range (2 ^ (n + 1)), |d P n i j| := by
  set S := ∑ i ∈ range (2 ^ (n + 1)), ∑ j ∈ range (2 ^ (n + 1)), |d P n i j| with hS
  have hX : (0 : ℝ) < 2 ^ n := by positivity
  set Y : ℝ := (P.card : ℝ) / 2 ^ n with hY
  have hY1 : 1 / 4 ≤ Y := by rw [hY, le_div_iff₀ hX]; linarith
  have hY2 : Y ≤ 1 / 2 := by rw [hY, div_le_iff₀ hX]; linarith
  -- the single-function bound
  have h0 : Y / 32 ≤ S := by
    have hm := main_term P n 0 (Nat.zero_le n) hN1
    have hn := norm_ip P n (f P n 0) 1 (fun i j => norm_f P n 0 i j)
    have hre := Complex.re_le_norm (ip P n (f P n 0))
    have e : (P.card : ℝ) / (32 * 2 ^ n) = Y / 32 := by rw [hY]; field_simp
    unfold ip at hn hre
    rw [e] at hm
    linarith
  -- the Riesz product bound
  set q := Real.sqrt (n + 1) with hq
  have hq0 : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hqq : q ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
  have hρ0 : 0 ≤ 1 / q := by positivity
  have hρ : (1 / q) ^ 2 * (n + 1) ≤ 1 := by
    rw [div_pow, hqq]; field_simp; exact le_refl _
  have hR := riesz_lower P n (1 / q) hρ0 hρ hN1
  have e1 : 1 / q * ((n + 1) * ((P.card : ℝ) / (32 * 2 ^ n))) = q * Y / 32 := by
    rw [← hqq, hY]; field_simp
  have e2 : (1 / q) ^ 2 * ((n + 1) * ((5 / 2) * (P.card : ℝ) / (4 * 2 ^ n))) = 5 / 8 * Y := by
    rw [← hqq, hY]; field_simp; ring
  rw [e1, e2] at hR
  by_cases hc : q ≤ 40
  · nlinarith
  · push Not at hc
    nlinarith

/-! ## Part E: the grid lemma (the only measure theory) and the final theorem -/

open MeasureTheory

/-- The anchored-box discrepancy `#(P ∩ (0,u] × (0,v]) - |P| u v` (as in the brief). -/
noncomputable def disc (P : Finset (ℝ × ℝ)) (u v : ℝ) : ℝ :=
  ((P.filter fun p => 0 < p.1 ∧ p.1 ≤ u ∧ 0 < p.2 ∧ p.2 ≤ v).card : ℝ) - P.card * u * v

noncomputable def ind (x v : ℝ) : ℝ := if x ≤ v then 1 else 0

lemma ind_mono (x : ℝ) : Monotone (ind x) := by
  intro a b hab
  unfold ind
  split_ifs with h1 h2 h2 <;> first | exact absurd (h1.trans hab) h2 | norm_num

lemma ind_nonneg (x v : ℝ) : 0 ≤ ind x v := by unfold ind; split_ifs <;> norm_num

lemma mono_sum (P : Finset (ℝ × ℝ)) (w sel : ℝ × ℝ → ℝ) (hw : ∀ p, 0 ≤ w p) :
    Monotone (fun v => ∑ p ∈ P, w p * ind (sel p) v) := by
  intro a b hab
  exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (ind_mono _ hab) (hw p)

lemma F1 (x c e : ℝ) (hce : c ≤ e) : ∫ v in c..e, ind x v = G x e - G x c := by
  unfold G
  rcases le_or_gt x c with h1 | h1
  · rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) (fun v hv => by
      rw [Set.uIcc_of_le hce] at hv
      simp [ind, h1.trans hv.1])]
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    simp
  rcases lt_or_ge e x with h2 | h2
  · rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun v hv => by
      rw [Set.uIcc_of_le hce] at hv
      have : ¬ x ≤ v := by linarith [hv.2]
      simp [ind, this])]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    simp
  · rw [← intervalIntegral.integral_add_adjacent_intervals (b := x)
      ((ind_mono x).intervalIntegrable) ((ind_mono x).intervalIntegrable)]
    have hA : ∫ v in c..x, ind x v = 0 := by
      have hae : ∀ᵐ v ∂(volume : Measure ℝ), v ≠ x := by
        rw [ae_iff]; simp
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) ?_]
      · simp
      filter_upwards [hae] with v hv hvI
      rw [Set.uIoc_of_le h1.le] at hvI
      have : ¬ x ≤ v := by
        intro h; exact hv (le_antisymm hvI.2 h)
      simp [ind, this]
    have hB : ∫ v in x..e, ind x v = e - x := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) (fun v hv => by
        rw [Set.uIcc_of_le h2] at hv
        simp [ind, hv.1])]
      simp
    rw [hA, hB, max_eq_left (by linarith), max_eq_right (by linarith)]
    ring

lemma disc_eq (P : Finset (ℝ × ℝ)) (hP : ∀ p ∈ P, 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 ≤ 1)
    (u v : ℝ) : disc P u v = ∑ p ∈ P, ind p.1 u * ind p.2 v - P.card * u * v := by
  unfold disc
  rw [natCast_card_filter]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h1, -, h3, -⟩ := hP p hp
  unfold ind
  by_cases hu : p.1 ≤ u <;> by_cases hv : p.2 ≤ v <;> simp [hu, hv, h1, h3]

lemma hh_pos (n : ℕ) : 0 < hh n := by unfold hh; positivity

lemma cell_le (n i : ℕ) : (i : ℝ) * hh n ≤ ((i : ℝ) + 1) * hh n := by
  have := hh_pos n; nlinarith

lemma a_nonneg (n j : ℕ) (x : ℝ) : 0 ≤ a n j x := by
  unfold a G
  have := cell_le n j
  have : max ((j : ℝ) * hh n - x) 0 ≤ max (((j : ℝ) + 1) * hh n - x) 0 :=
    max_le_max (by linarith) le_rfl
  linarith

/-- The inner cell integral `∫_{cell j} disc P u v dv`. -/
noncomputable def g (P : Finset (ℝ × ℝ)) (n j : ℕ) (u : ℝ) : ℝ :=
  ∑ p ∈ P, a n j p.2 * ind p.1 u - P.card * u * al n j

lemma int_disc_v (P : Finset (ℝ × ℝ)) (hP : ∀ p ∈ P, 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 ≤ 1)
    (u c e : ℝ) : IntervalIntegrable (fun v => disc P u v) volume c e := by
  simp_rw [disc_eq P hP u]
  have h1 : IntervalIntegrable (fun v => ∑ p ∈ P, ind p.1 u * ind p.2 v) volume c e :=
    (mono_sum P (fun p => ind p.1 u) (fun p => p.2) (fun p => ind_nonneg _ _)).intervalIntegrable
  exact h1.sub (Continuous.intervalIntegrable (by fun_prop) _ _)

lemma int_g (P : Finset (ℝ × ℝ)) (n j : ℕ) (c e : ℝ) :
    IntervalIntegrable (g P n j) volume c e := by
  unfold g
  have h1 : IntervalIntegrable (fun u => ∑ p ∈ P, a n j p.2 * ind p.1 u) volume c e :=
    (mono_sum P (fun p => a n j p.2) (fun p => p.1) (fun p => a_nonneg _ _ _)).intervalIntegrable
  exact h1.sub (Continuous.intervalIntegrable (by fun_prop) _ _)

lemma inner_eq (P : Finset (ℝ × ℝ)) (hP : ∀ p ∈ P, 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 ≤ 1)
    (n j : ℕ) (u : ℝ) :
    ∫ v in ((j : ℝ) * hh n)..(((j : ℝ) + 1) * hh n), disc P u v = g P n j u := by
  simp_rw [disc_eq P hP u]
  have hle := cell_le n j
  have hlin : ∫ v in ((j : ℝ) * hh n)..(((j : ℝ) + 1) * hh n), (P.card : ℝ) * u * v =
      (P.card : ℝ) * u * (((((j : ℝ) + 1) * hh n) ^ 2 - ((j : ℝ) * hh n) ^ 2) / 2) := by
    rw [intervalIntegral.integral_const_mul, integral_id]
  rw [intervalIntegral.integral_sub
    ((mono_sum P (fun p => ind p.1 u) (fun p => p.2) (fun p => ind_nonneg _ _)).intervalIntegrable)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_finsetSum (fun p _ =>
      ((ind_mono p.2).intervalIntegrable).const_mul _)]
  rw [hlin]
  simp only [intervalIntegral.integral_const_mul, F1 _ _ _ hle]
  unfold g a al
  rw [mul_comm]
  congr 1
  exact sum_congr rfl fun p _ => by ring

lemma outer_eq (P : Finset (ℝ × ℝ)) (n i j : ℕ) :
    ∫ u in ((i : ℝ) * hh n)..(((i : ℝ) + 1) * hh n), g P n j u = d P n i j := by
  unfold g
  have hle := cell_le n i
  have hlin : ∫ x in ((i : ℝ) * hh n)..(((i : ℝ) + 1) * hh n), (P.card : ℝ) * x * al n j =
      (P.card : ℝ) * (((((i : ℝ) + 1) * hh n) ^ 2 - ((i : ℝ) * hh n) ^ 2) / 2) * al n j := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_id]
  rw [intervalIntegral.integral_sub
    ((mono_sum P (fun p => a n j p.2) (fun p => p.1) (fun p => a_nonneg _ _ _)).intervalIntegrable)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_finsetSum (fun p _ =>
      ((ind_mono p.1).intervalIntegrable).const_mul _)]
  rw [hlin]
  simp only [intervalIntegral.integral_const_mul, F1 _ _ _ hle]
  unfold d a al
  congr 1
  exact sum_congr rfl fun p _ => by ring

lemma hh_total (n : ℕ) : (2 : ℝ) ^ (n + 1) * hh n = 1 := by
  unfold hh; field_simp

lemma split1 (n : ℕ) (φ : ℝ → ℝ) (hφ : IntervalIntegrable φ volume 0 1) :
    ∑ i ∈ range (2 ^ (n + 1)), |∫ u in ((i : ℝ) * hh n)..(((i : ℝ) + 1) * hh n), φ u| ≤
      ∫ u in (0 : ℝ)..1, |φ u| := by
  have hpt : ∀ k : ℕ, k < 2 ^ (n + 1) → IntervalIntegrable (fun u => |φ u|) volume
      ((k : ℝ) * hh n) (((k : ℝ) + 1) * hh n) := by
    intro k hk
    have h0 : (0 : ℝ) ≤ (k : ℝ) * hh n := by have := hh_pos n; positivity
    have h1 : ((k : ℝ) + 1) * hh n ≤ 1 := by
      have : ((k : ℝ) + 1) ≤ 2 ^ (n + 1) := by exact_mod_cast hk
      have := hh_pos n
      nlinarith [hh_total n]
    refine hφ.abs.mono_set (Set.uIcc_subset_uIcc ?_ ?_)
    · rw [Set.uIcc_of_le zero_le_one]; exact ⟨h0, by linarith [cell_le n k]⟩
    · rw [Set.uIcc_of_le zero_le_one]; exact ⟨by linarith [cell_le n k], h1⟩
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ => (k : ℝ) * hh n) (n := 2 ^ (n + 1)) (f := fun u => |φ u|) (μ := volume)
    (fun k hk => by
      have := hpt k hk
      simpa using this)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, Nat.cast_pow, Nat.cast_ofNat,
    hh_total] at hsum
  rw [← hsum]
  exact sum_le_sum fun i _ => intervalIntegral.abs_integral_le_integral_abs (cell_le n i)

lemma abs_disc_le (P : Finset (ℝ × ℝ)) (u v : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) : |disc P u v| ≤ 2 * P.card := by
  unfold disc
  have h1 : ((P.filter fun p => 0 < p.1 ∧ p.1 ≤ u ∧ 0 < p.2 ∧ p.2 ≤ v).card : ℝ) ≤ P.card := by
    exact_mod_cast card_filter_le _ _
  have h2 : (0 : ℝ) ≤ ((P.filter fun p => 0 < p.1 ∧ p.1 ≤ u ∧ 0 < p.2 ∧ p.2 ≤ v).card : ℝ) :=
    Nat.cast_nonneg _
  have hN : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have h3 : 0 ≤ (P.card : ℝ) * u * v := by
    have := hu.1; have := hv.1; positivity
  have h4 : (P.card : ℝ) * u * v ≤ P.card := by
    have : u * v ≤ 1 := by nlinarith [hu.1, hu.2, hv.1, hv.2]
    nlinarith
  rw [abs_le]; constructor <;> linarith

lemma meas_disc (P : Finset (ℝ × ℝ)) (hP : ∀ p ∈ P, 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 ≤ 1) :
    Measurable fun q : ℝ × ℝ => |disc P q.1 q.2| := by
  have e : (fun q : ℝ × ℝ => |disc P q.1 q.2|) =
      fun q => |∑ p ∈ P, ind p.1 q.1 * ind p.2 q.2 - P.card * q.1 * q.2| := by
    funext q; rw [disc_eq P hP]
  rw [e]
  refine Measurable.abs (Measurable.sub ?_ ((measurable_const.mul measurable_fst).mul measurable_snd))
  refine Finset.measurable_sum _ fun p _ => Measurable.mul ?_ ?_
  · change Measurable fun q : ℝ × ℝ => if p.1 ≤ q.1 then (1 : ℝ) else 0
    exact Measurable.ite (measurableSet_le measurable_const measurable_fst) measurable_const
      measurable_const
  · change Measurable fun q : ℝ × ℝ => if p.2 ≤ q.2 then (1 : ℝ) else 0
    exact Measurable.ite (measurableSet_le measurable_const measurable_snd) measurable_const
      measurable_const

lemma int_F (P : Finset (ℝ × ℝ)) (hP : ∀ p ∈ P, 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 ≤ 1) :
    IntervalIntegrable (fun u => ∫ v in (0 : ℝ)..1, |disc P u v|) volume 0 1 := by
  have e : (fun u => ∫ v in (0 : ℝ)..1, |disc P u v|) =
      fun u => ∫ v, (fun q : ℝ × ℝ => |disc P q.1 q.2|) (u, v) ∂(volume.restrict (Set.Ioc 0 1)) := by
    funext u; exact intervalIntegral.integral_of_le zero_le_one
  have hsm : StronglyMeasurable (fun u => ∫ v in (0 : ℝ)..1, |disc P u v|) := by
    rw [e]; exact (meas_disc P hP).stronglyMeasurable.integral_prod_right'
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine IntegrableOn.of_bound measure_Ioc_lt_top hsm.aestronglyMeasurable (2 * P.card)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_)
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := 2 * P.card) (f := fun v => |disc P u v|) (fun v hv => by
      rw [Set.uIoc_of_le zero_le_one] at hv
      rw [Real.norm_eq_abs, abs_abs]
      exact abs_disc_le P u v ⟨hu.1.le, hu.2⟩ ⟨hv.1.le, hv.2⟩)
  simpa using this

theorem grid (P : Finset (ℝ × ℝ)) (hP : ∀ p ∈ P, 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 ≤ 1) (n : ℕ) :
    ∑ i ∈ range (2 ^ (n + 1)), ∑ j ∈ range (2 ^ (n + 1)), |d P n i j| ≤
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, |disc P u v| := by
  have hin : ∀ u, ∑ j ∈ range (2 ^ (n + 1)), |g P n j u| ≤ ∫ v in (0 : ℝ)..1, |disc P u v| := by
    intro u
    have := split1 n (fun v => disc P u v) (int_disc_v P hP u 0 1)
    simpa only [inner_eq P hP] using this
  have hout : ∀ j, ∑ i ∈ range (2 ^ (n + 1)), |d P n i j| ≤ ∫ u in (0 : ℝ)..1, |g P n j u| := by
    intro j
    have := split1 n (g P n j) (int_g P n j 0 1)
    simpa only [outer_eq P] using this
  have hsumint : IntervalIntegrable (fun u => ∑ j ∈ range (2 ^ (n + 1)), |g P n j u|) volume 0 1 := by
    have := IntervalIntegrable.sum (range (2 ^ (n + 1))) (f := fun j u => |g P n j u|)
      (μ := volume) (a := 0) (b := 1) (fun j _ => (int_g P n j 0 1).abs)
    rw [Finset.sum_fn] at this
    exact this
  rw [sum_comm]
  calc ∑ j ∈ range (2 ^ (n + 1)), ∑ i ∈ range (2 ^ (n + 1)), |d P n i j|
      ≤ ∑ j ∈ range (2 ^ (n + 1)), ∫ u in (0 : ℝ)..1, |g P n j u| := sum_le_sum fun j _ => hout j
    _ = ∫ u in (0 : ℝ)..1, ∑ j ∈ range (2 ^ (n + 1)), |g P n j u| :=
        (intervalIntegral.integral_finsetSum fun j _ => (int_g P n j 0 1).abs).symm
    _ ≤ ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, |disc P u v| :=
        intervalIntegral.integral_mono_on zero_le_one hsumint (int_F P hP) fun u _ => hin u

/-- **Halász's theorem** (hypothesis `H1`): `c √(log |P|) ≤ ∫∫ |disc P|`, with `c = 1/5120`. -/
theorem halasz : ∃ cH : ℝ, 0 < cH ∧ ∀ P : Finset (ℝ × ℝ), 2 ≤ P.card →
    (∀ p ∈ P, 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 ≤ 1) →
    cH * Real.sqrt (Real.log P.card) ≤ ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, |disc P u v| := by
  refine ⟨1 / 5120, by norm_num, fun P hP2 hP => ?_⟩
  set N := P.card with hNd
  have hN0 : N ≠ 0 := by omega
  set l := Nat.log 2 N with hl
  have h1 : 2 ^ l ≤ N := Nat.pow_log_le_self 2 hN0
  have h2 : N < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  set n := l + 2 with hn
  have hA : 2 * (N : ℝ) ≤ 2 ^ n := by
    have : 2 * N ≤ 2 ^ n := by rw [hn, pow_succ]; omega
    exact_mod_cast this
  have hB : (2 : ℝ) ^ n ≤ 4 * N := by
    have : 2 ^ n ≤ 4 * N := by rw [hn, pow_add]; omega
    exact_mod_cast this
  have hD := disc_bound P n hA hB
  have hG := grid P hP n
  have hlog : Real.log N ≤ n + 1 := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
    have hle : (N : ℝ) ≤ 2 ^ n := by linarith
    have h3 : Real.log N ≤ Real.log ((2 : ℝ) ^ n) := Real.log_le_log hNpos hle
    rw [Real.log_pow] at h3
    have h4 := Real.log_two_lt_d9
    have h5 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith
  have hsq : Real.sqrt (Real.log N) ≤ Real.sqrt (n + 1) := Real.sqrt_le_sqrt hlog
  linarith

end Halasz

theorem E1221i_step_H1 : OMA.R_Erdos1221_erdos_1221_parts_i_R1.H1 := Halasz.halasz


end StepH1
section StepH2

/-!
# Korsky's Proposition 6.4 (one-sided bound on `M_n`)

Formalization of S. Korsky, *A Resolution of the de Bruijn–Erdős Consecutive-Gap Problem*,
arXiv:2609.07196 (CC BY 4.0), Section 6: Lemma 6.1 (total displacement of the `kr`-steps from the
zero-sum identity for the `r`-spans), Lemma 6.2 (the `L¹` comparison
`Z_t(D) ≤ ((1+q)D/E) Z_{(1+q)t}(E) + qD + 8kA + O(kr/t)` via the injections `B_s ∘ F_t`),
Lemma 6.3 (`Z_t(r) ≤ A`) and Proposition 6.4 (the dyadic chain from `√(Ar)` to `r`).
The one-sided hypothesis used here is `n M_n^(r) - r ≤ A eventually`.

Implementation notes. All times are integers: the continuous shift average of Lemma 6.2 is
replaced by a finite family of shifts `jδ` (realized at integer intermediate times) together
with an exact discrete convolution identity, followed by a limit in the mesh `δ → 0`.
Constants: `C₂ = 64`, `C₃ = 172 e⁴ + 24`.
-/

open Filter Finset MeasureTheory

namespace E1221P64

-- Part A: analysis of arc indicators

/-- `ind p x l = 1` iff the point `p` lies in the arc `(x, x + l]` of `ℝ/ℤ`. -/
noncomputable def ind (p x l : ℝ) : ℝ :=
  if 0 < Int.fract (p - x) ∧ Int.fract (p - x) ≤ l then 1 else 0

/-- Number of the first `n` points in the arc `(x, x + l]`. -/
noncomputable def N (a : ℕ → ℝ) (n : ℕ) (x l : ℝ) : ℝ := ∑ j ∈ range n, ind (a j) x l

/-- `Z_n(D) = ∫ (N_n((x, x + D/n]) - D)_+ dx`. -/
noncomputable def Z (a : ℕ → ℝ) (n : ℕ) (D : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, max (N a n x (D / n) - D) 0

lemma ind_nonneg (p x l : ℝ) : 0 ≤ ind p x l := by unfold ind; split_ifs <;> norm_num

lemma ind_le_one (p x l : ℝ) : ind p x l ≤ 1 := by unfold ind; split_ifs <;> norm_num

lemma ind_add_int (p x l : ℝ) (z : ℤ) : ind (p + z) x l = ind p x l := by
  unfold ind; rw [show p + z - x = (p - x) + z by ring, Int.fract_add_intCast]

lemma ind_congr {p p' : ℝ} (z : ℤ) (h : p' = p + z) (x l : ℝ) : ind p' x l = ind p x l := by
  rw [h, ind_add_int]

lemma ind_x_add (p x c l : ℝ) : ind p (x + c) l = ind (p - c) x l := by
  unfold ind; rw [show p - (x + c) = p - c - x by ring]

lemma ind_periodic (p l : ℝ) : Function.Periodic (fun x => ind p x l) 1 := by
  intro x
  show ind p (x + 1) l = ind p x l
  unfold ind; rw [show p - (x + 1) = (p - x) - 1 by ring, Int.fract_sub_one]

lemma ind_meas (p l : ℝ) : Measurable (fun x => ind p x l) := by
  unfold ind
  refine Measurable.ite ?_ measurable_const measurable_const
  have hf : Measurable (fun x : ℝ => Int.fract (p - x)) :=
    measurable_fract.comp (measurable_const.sub measurable_id)
  exact measurableSet_Ioc.preimage hf

/-- Measurable and bounded. -/
def Good (f : ℝ → ℝ) : Prop := Measurable f ∧ ∃ M, ∀ x, |f x| ≤ M

lemma Good.ii {f : ℝ → ℝ} (hf : Good f) (a b : ℝ) : IntervalIntegrable f volume a b := by
  obtain ⟨hm, M, hM⟩ := hf
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded (M := M) measure_Ioc_lt_top.ne hm.aestronglyMeasurable
    (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hM x))

lemma good_const (c : ℝ) : Good (fun _ => c) := ⟨measurable_const, |c|, fun _ => le_rfl⟩

lemma good_ind (p l : ℝ) : Good (fun x => ind p x l) :=
  ⟨ind_meas p l, 1, fun x => by
    rw [abs_of_nonneg (ind_nonneg _ _ _)]; exact ind_le_one _ _ _⟩

lemma Good.add {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) : Good (fun x => f x + g x) := by
  obtain ⟨hf, M, hM⟩ := hf; obtain ⟨hg, M', hM'⟩ := hg
  exact ⟨hf.add hg, M + M', fun x => (abs_add_le _ _).trans (add_le_add (hM x) (hM' x))⟩

lemma Good.neg {f : ℝ → ℝ} (hf : Good f) : Good (fun x => - f x) := by
  obtain ⟨hf, M, hM⟩ := hf
  exact ⟨hf.neg, M, fun x => by rw [abs_neg]; exact hM x⟩

lemma Good.sub {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) : Good (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma Good.mul_const {f : ℝ → ℝ} (hf : Good f) (c : ℝ) : Good (fun x => c * f x) := by
  obtain ⟨hf, M, hM⟩ := hf
  exact ⟨measurable_const.mul hf, |c| * M, fun x => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg c)⟩

lemma Good.max0 {f : ℝ → ℝ} (hf : Good f) : Good (fun x => max (f x) 0) := by
  obtain ⟨hf, M, hM⟩ := hf
  refine ⟨hf.max measurable_const, M, fun x => ?_⟩
  have := hM x
  rw [abs_le] at this ⊢
  constructor
  · have : 0 ≤ M := le_trans (abs_nonneg _) (hM x)
    linarith [le_max_right (f x) 0]
  · exact max_le this.2 (le_trans (abs_nonneg _) (hM x))

lemma Good.abs {f : ℝ → ℝ} (hf : Good f) : Good (fun x => |f x|) := by
  obtain ⟨hf, M, hM⟩ := hf
  exact ⟨continuous_abs.measurable.comp hf, M, fun x => by rw [abs_abs]; exact hM x⟩

lemma Good.comp_add {f : ℝ → ℝ} (hf : Good f) (c : ℝ) : Good (fun x => f (x + c)) := by
  obtain ⟨hf, M, hM⟩ := hf
  exact ⟨hf.comp (measurable_id.add_const c), M, fun x => hM _⟩

lemma good_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Good (f i)) :
    Good (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using good_const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (mem_insert_self _ _)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

lemma good_N (a : ℕ → ℝ) (n : ℕ) (l : ℝ) : Good (fun x => N a n x l) :=
  good_sum _ _ (fun j _ => good_ind (a j) l)

lemma N_periodic (a : ℕ → ℝ) (n : ℕ) (l : ℝ) : Function.Periodic (fun x => N a n x l) 1 := by
  intro x
  show ∑ j ∈ range n, ind (a j) (x + 1) l = ∑ j ∈ range n, ind (a j) x l
  exact Finset.sum_congr rfl (fun j _ => ind_periodic (a j) l x)

lemma N_nonneg (a : ℕ → ℝ) (n : ℕ) (x l : ℝ) : 0 ≤ N a n x l :=
  Finset.sum_nonneg (fun j _ => ind_nonneg _ _ _)

/-- Translation invariance of `∫₀¹` for `1`-periodic functions. -/
lemma int_trans (f : ℝ → ℝ) (hf : Function.Periodic f 1) (c : ℝ) :
    ∫ x in (0:ℝ)..1, f (x + c) = ∫ x in (0:ℝ)..1, f x := by
  rw [intervalIntegral.integral_comp_add_right f c, show (0:ℝ) + c = c by ring,
    show (1:ℝ) + c = c + 1 by ring, hf.intervalIntegral_add_eq c 0, zero_add]

/-- `∫₀¹ ind p x l dx = l`. -/
lemma int_ind (p l : ℝ) (hl0 : 0 ≤ l) (hl1 : l < 1) : ∫ x in (0:ℝ)..1, ind p x l = l := by
  set g : ℝ → ℝ := fun w => if 0 < Int.fract w ∧ Int.fract w ≤ l then 1 else 0 with hgdef
  have hgm : Measurable g := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_Ioc.preimage measurable_fract
  have hgG : Good g := ⟨hgm, 1, fun w => by
    simp only [hgdef]; split_ifs <;> norm_num⟩
  have hper : Function.Periodic g 1 := fun w => by simp only [hgdef, Int.fract_add_one]
  calc ∫ x in (0:ℝ)..1, ind p x l = ∫ x in (0:ℝ)..1, g (p - x) := rfl
    _ = ∫ x in p - 1..p - 0, g x := intervalIntegral.integral_comp_sub_left g p
    _ = ∫ x in p - 1..p - 1 + 1, g x := by congr 1 <;> ring
    _ = ∫ x in (0:ℝ)..0 + 1, g x := hper.intervalIntegral_add_eq _ _
    _ = (∫ x in (0:ℝ)..l, g x) + ∫ x in l..1, g x := by
        rw [zero_add, intervalIntegral.integral_add_adjacent_intervals (hgG.ii _ _) (hgG.ii _ _)]
    _ = (∫ x in (0:ℝ)..l, (1:ℝ)) + ∫ x in l..1, (0:ℝ) := by
        congr 1
        · apply intervalIntegral.integral_congr_ae
          refine Eventually.of_forall (fun x hx => ?_)
          rw [Set.uIoc_of_le hl0] at hx
          have : Int.fract x = x := Int.fract_eq_self.2 ⟨hx.1.le, by linarith [hx.2]⟩
          simp only [hgdef, this]; rw [if_pos ⟨hx.1, hx.2⟩]
        · apply intervalIntegral.integral_congr_ae
          refine Eventually.of_forall (fun x hx => ?_)
          rw [Set.uIoc_of_le hl1.le] at hx
          simp only [hgdef]
          rw [if_neg]
          rintro ⟨h0, h1⟩
          rcases hx.2.lt_or_eq with h | h
          · rw [Int.fract_eq_self.2 ⟨by linarith [hx.1], h⟩] at h1; linarith [hx.1]
          · rw [h] at h0; simp at h0
    _ = l := by simp

lemma int_N (a : ℕ → ℝ) (n : ℕ) (l : ℝ) (hl0 : 0 ≤ l) (hl1 : l < 1) :
    ∫ x in (0:ℝ)..1, N a n x l = n * l := by
  unfold N
  rw [intervalIntegral.integral_finsetSum (fun j _ => (good_ind (a j) l).ii 0 1)]
  simp [int_ind _ l hl0 hl1]

/-- `fract (y + c) = fract y + c - z` for some integer `z`. -/
lemma fract_add_eq (y c : ℝ) : ∃ z : ℤ, Int.fract (y + c) = Int.fract y + c - z := by
  refine ⟨⌊Int.fract y + c⌋, ?_⟩
  have e : y + c = (Int.fract y + c) + ((⌊y⌋ : ℤ) : ℝ) := by
    rw [← Int.self_sub_floor y]; ring
  rw [e, Int.fract_add_intCast, ← Int.self_sub_floor]

/-- Pointwise: moving a point by `e ∈ [0,1)` changes the arc indicator only on two short arcs. -/
lemma ind_diff_pt (p x l e : ℝ) (he0 : 0 ≤ e) (he1 : e < 1) (hl0 : 0 ≤ l) (hl1 : l < 1) :
    |ind p x l - ind (p + e) x l| ≤ ind (p + e) x e + ind (p - l + e) x e := by
  have hw0 := Int.fract_nonneg (p - x)
  have hw1 := Int.fract_lt_one (p - x)
  obtain ⟨z1, h1⟩ := fract_add_eq (p - x) e
  obtain ⟨z2, h2⟩ := fract_add_eq (p - x) (e - l)
  rw [show p - x + e = p + e - x by ring] at h1
  rw [show p - x + (e - l) = p - l + e - x by ring] at h2
  have hv1 := Int.fract_nonneg (p + e - x)
  have hv1' := Int.fract_lt_one (p + e - x)
  have hv2 := Int.fract_nonneg (p - l + e - x)
  have hv2' := Int.fract_lt_one (p - l + e - x)
  have hz1a : z1 ≤ 1 := by
    have : (z1 : ℝ) < 2 := by linarith
    exact_mod_cast (show (z1:ℝ) ≤ 1 by
      have : z1 < 2 := by exact_mod_cast this
      exact_mod_cast (by omega : z1 ≤ 1))
  have hz1b : 0 ≤ z1 := by
    have : (-1 : ℝ) < z1 := by linarith
    have : (-1 : ℤ) < z1 := by exact_mod_cast this
    omega
  have hz2a : z2 ≤ 1 := by
    have : (z2 : ℝ) < 2 := by linarith
    have : z2 < 2 := by exact_mod_cast this
    omega
  have hz2b : -1 ≤ z2 := by
    have : (-2 : ℝ) < z2 := by linarith
    have : (-2 : ℤ) < z2 := by exact_mod_cast this
    omega
  set w := Int.fract (p - x) with hw
  set v1 := Int.fract (p + e - x) with hv1d
  set v2 := Int.fract (p - l + e - x) with hv2d
  have key1 : (0 < w ∧ w ≤ l) → ¬(0 < v1 ∧ v1 ≤ l) → (0 < v2 ∧ v2 ≤ e) := by
    rintro ⟨hw0', hwl⟩ hnot
    have hgt : l < w + e := by
      interval_cases z1
      · by_contra hc; push Not at hc; exact hnot ⟨by push_cast at h1; linarith, by push_cast at h1; linarith⟩
      · push_cast at h1; linarith
    have hz : z2 = 0 := by
      have h3 : (-1 : ℝ) < z2 := by linarith
      have h4 : (z2 : ℝ) < 1 := by linarith
      have : (-1 : ℤ) < z2 := by exact_mod_cast h3
      have : z2 < 1 := by exact_mod_cast h4
      omega
    rw [hz] at h2; push_cast at h2
    constructor <;> linarith
  have key2 : ¬(0 < w ∧ w ≤ l) → (0 < v1 ∧ v1 ≤ l) → (0 < v1 ∧ v1 ≤ e) := by
    rintro hnot ⟨hv0, hvl⟩
    refine ⟨hv0, ?_⟩
    interval_cases z1
    · push_cast at h1
      by_contra hc; push Not at hc
      exact hnot ⟨by linarith, by linarith⟩
    · push_cast at h1; linarith
  unfold ind
  by_cases hA : 0 < w ∧ w ≤ l <;> by_cases hB : 0 < v1 ∧ v1 ≤ l
  · rw [if_pos hA, if_pos hB, sub_self, abs_zero]
    split_ifs <;> norm_num
  · rw [if_pos hA, if_neg hB, if_pos (key1 hA hB)]
    split_ifs <;> norm_num
  · rw [if_neg hA, if_pos hB, if_pos (key2 hA hB)]
    split_ifs <;> norm_num
  · rw [if_neg hA, if_neg hB, sub_self, abs_zero]
    split_ifs <;> norm_num

/-- Integrated form of `ind_diff_pt`. -/
lemma int_diff_e (p q l e : ℝ) (he0 : 0 ≤ e) (he1 : e < 1) (hl0 : 0 ≤ l) (hl1 : l < 1)
    (z : ℤ) (hq : q = p + e + z) :
    ∫ x in (0:ℝ)..1, |ind p x l - ind q x l| ≤ 2 * e := by
  have hq' : ∀ x, ind q x l = ind (p + e) x l := fun x => ind_congr z hq x l
  calc ∫ x in (0:ℝ)..1, |ind p x l - ind q x l|
      ≤ ∫ x in (0:ℝ)..1, (ind (p + e) x e + ind (p - l + e) x e) := by
        apply intervalIntegral.integral_mono_on (by norm_num)
        · exact ((good_ind p l).sub (good_ind q l)).abs.ii 0 1
        · exact ((good_ind (p + e) e).add (good_ind (p - l + e) e)).ii 0 1
        · intro x _; rw [hq']; exact ind_diff_pt p x l e he0 he1 hl0 hl1
    _ = 2 * e := by
        rw [intervalIntegral.integral_add ((good_ind _ e).ii 0 1) ((good_ind _ e).ii 0 1),
          int_ind _ e he0 he1, int_ind _ e he0 he1]; ring

lemma int_ind_diff (p η l : ℝ) (hl0 : 0 ≤ l) (hl1 : l < 1) :
    ∫ x in (0:ℝ)..1, |ind p x l - ind (p + η) x l| ≤ 2 * |η| := by
  rcases le_or_gt 0 η with hη | hη
  · have h := int_diff_e p (p + η) l (Int.fract η) (Int.fract_nonneg _) (Int.fract_lt_one _)
      hl0 hl1 ⌊η⌋ (by rw [← Int.self_sub_floor]; ring)
    have : Int.fract η ≤ |η| := by
      rw [abs_of_nonneg hη, ← Int.self_sub_floor]
      have : (0:ℝ) ≤ ⌊η⌋ := by exact_mod_cast Int.floor_nonneg.2 hη
      linarith
    linarith
  · have h := int_diff_e (p + η) p l (Int.fract (-η)) (Int.fract_nonneg _) (Int.fract_lt_one _)
      hl0 hl1 ⌊-η⌋ (by rw [← Int.self_sub_floor]; ring)
    have e1 : ∀ x, |ind p x l - ind (p + η) x l| = |ind (p + η) x l - ind p x l| :=
      fun x => abs_sub_comm _ _
    simp only [e1]
    have : Int.fract (-η) ≤ |η| := by
      rw [abs_of_neg hη, ← Int.self_sub_floor]
      have : (0:ℝ) ≤ ⌊-η⌋ := by exact_mod_cast Int.floor_nonneg.2 (by linarith)
      linarith
    linarith

/-- Additivity of arcs: `(y, y+s+t] = (y, y+s] ⊔ (y+s, y+s+t]`. -/
lemma ind_add (p y s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t < 1) :
    ind p y (s + t) = ind p y s + ind p (y + s) t := by
  have hw0 := Int.fract_nonneg (p - y)
  have hw1 := Int.fract_lt_one (p - y)
  obtain ⟨z, hz⟩ := fract_add_eq (p - y) (-s)
  rw [show p - y + -s = p - (y + s) by ring] at hz
  have hv0 := Int.fract_nonneg (p - (y + s))
  have hv1 := Int.fract_lt_one (p - (y + s))
  have hza : z ≤ 0 := by
    have : (z : ℝ) < 1 := by linarith
    have : z < 1 := by exact_mod_cast this
    omega
  have hzb : -1 ≤ z := by
    have : (-2 : ℝ) < z := by linarith
    have : (-2 : ℤ) < z := by exact_mod_cast this
    omega
  unfold ind
  rw [hz]
  interval_cases z <;> push_cast at hz ⊢ <;> simp only [ite_and] <;> split_ifs <;>
    (try push Not at *) <;> first | linarith | norm_num

lemma ind_prod (p x l L : ℝ) (hL : 0 ≤ L) (hl : 0 ≤ l) (hlL : l + L < 1) :
    ind p x l * ind (p + L) x l ≤ ind p x (l - L) := by
  have hw0 := Int.fract_nonneg (p - x)
  have hw1 := Int.fract_lt_one (p - x)
  obtain ⟨z, hz⟩ := fract_add_eq (p - x) L
  rw [show p - x + L = p + L - x by ring] at hz
  have hv0 := Int.fract_nonneg (p + L - x)
  have hv1 := Int.fract_lt_one (p + L - x)
  have hza : z ≤ 1 := by
    have : (z : ℝ) < 2 := by linarith
    have : z < 2 := by exact_mod_cast this
    omega
  have hzb : 0 ≤ z := by
    have : (-1 : ℝ) < z := by linarith
    have : (-1 : ℤ) < z := by exact_mod_cast this
    omega
  unfold ind
  rw [hz]
  interval_cases z <;> push_cast at hz ⊢ <;> simp only [ite_and] <;> split_ifs <;>
    (try push Not at *) <;> first | linarith | norm_num

lemma int_ind_le (p l : ℝ) (hl1 : l < 1) : ∫ x in (0:ℝ)..1, ind p x l ≤ max l 0 := by
  rcases le_or_gt 0 l with hl | hl
  · rw [int_ind p l hl hl1]; exact le_max_left _ _
  · have : ∀ x, ind p x l = 0 := by
      intro x; unfold ind; rw [if_neg]; rintro ⟨h1, h2⟩; linarith
    simp only [this]; simp

lemma N_add (a : ℕ → ℝ) (n : ℕ) (y s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t < 1) :
    N a n y (s + t) = N a n y s + N a n (y + s) t := by
  unfold N; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => ind_add _ _ _ _ hs ht hst)

lemma N_split (a : ℕ → ℝ) (n : ℕ) (y δ : ℝ) (hδ : 0 ≤ δ) :
    ∀ P : ℕ, (P : ℝ) * δ < 1 → N a n y (P * δ) = ∑ i ∈ range P, N a n (y + i * δ) δ := by
  intro P
  induction P with
  | zero =>
    intro _
    simp only [Nat.cast_zero, zero_mul, range_zero, sum_empty]
    unfold N
    apply Finset.sum_eq_zero
    intro j _; unfold ind; rw [if_neg]; rintro ⟨h1, h2⟩; linarith
  | succ P ih =>
    intro hP
    push_cast at hP
    have hP' : (P : ℝ) * δ < 1 := by nlinarith
    rw [Finset.sum_range_succ, ← ih hP']
    push_cast
    rw [show ((P : ℝ) + 1) * δ = P * δ + δ by ring]
    exact N_add a n y _ _ (by positivity) hδ (by linarith)

/-- Discrete convolution identity. -/
lemma N_conv (a : ℕ → ℝ) (n : ℕ) (x δ : ℝ) (hδ : 0 ≤ δ) (P L : ℕ) (hP : (P : ℝ) * δ < 1)
    (hL : (L : ℝ) * δ < 1) :
    ∑ j ∈ range L, N a n (x + j * δ) (P * δ) = ∑ i ∈ range P, N a n (x + i * δ) (L * δ) := by
  simp_rw [N_split a n _ δ hδ P hP, N_split a n _ δ hδ L hL]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  congr 1; ring

lemma int_N_shift (a : ℕ → ℝ) (n : ℕ) (c l : ℝ) (hl0 : 0 ≤ l) (hl1 : l < 1) :
    ∫ x in (0:ℝ)..1, N a n (x + c) l = n * l := by
  rw [int_trans (fun x => N a n x l) (N_periodic a n l) c, int_N a n l hl0 hl1]

lemma Z_nonneg (a : ℕ → ℝ) (n : ℕ) (D : ℝ) : 0 ≤ Z a n D :=
  intervalIntegral.integral_nonneg (by norm_num) (fun x _ => le_max_right _ _)

/-- Robustness: `Z_m(E) ≤ Z_m(T) + (E - T)` for `T ≤ E`. -/
lemma Z_robust (a : ℕ → ℝ) (m : ℕ) (hm : 0 < m) (T E : ℝ) (hT : 0 < T) (hTE : T ≤ E)
    (hE : E / m < 1) : Z a m E ≤ Z a m T + (E - T) := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hsplit : ∀ x, N a m x (E / m) = N a m x (T / m) + N a m (x + T / m) ((E - T) / m) := by
    intro x
    rw [← N_add a m x _ _ (by positivity) (div_nonneg (by linarith) hmR.le)
      (by rw [← add_div]; ring_nf; ring_nf at hE; linarith)]
    congr 1; field_simp; ring
  unfold Z
  calc ∫ x in (0:ℝ)..1, max (N a m x (E / m) - E) 0
      ≤ ∫ x in (0:ℝ)..1, (max (N a m x (T / m) - T) 0 + N a m (x + T / m) ((E - T) / m)) := by
        apply intervalIntegral.integral_mono_on (by norm_num)
        · exact ((good_N a m _).sub (good_const E)).max0.ii 0 1
        · exact (((good_N a m _).sub (good_const T)).max0.add ((good_N a m _).comp_add _)).ii 0 1
        · intro x _
          rw [hsplit x]
          have := N_nonneg a m (x + T / m) ((E - T) / m)
          apply max_le
          · linarith [le_max_left (N a m x (T / m) - T) 0]
          · linarith [le_max_right (N a m x (T / m) - T) 0]
    _ = (∫ x in (0:ℝ)..1, max (N a m x (T / m) - T) 0) + (E - T) := by
        rw [intervalIntegral.integral_add (((good_N a m _).sub (good_const T)).max0.ii 0 1)
          (((good_N a m _).comp_add _).ii 0 1),
          int_N_shift a m _ _ (div_nonneg (by linarith) hmR.le)
            (by rw [div_lt_one hmR]; rw [div_lt_one hmR] at hE; linarith)]
        field_simp

lemma fract_shift (y w : ℝ) (h0 : 0 ≤ Int.fract y + w) (h1 : Int.fract y + w < 1) :
    Int.fract (y + w) = Int.fract y + w := by
  have e : y + w = (Int.fract y + w) + ((⌊y⌋ : ℤ) : ℝ) := by
    rw [← Int.self_sub_floor]; ring
  rw [e, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨h0, h1⟩]

-- Part B: the sorted structure

section sorted

open Erdos1221

variable {a : ℕ → ℝ} {n r : ℕ}

lemma sp_eq (i : Fin n) :
    sortedPoint a n i = Int.fract (a (Tuple.sort (pts a n) i : ℕ)) := rfl

lemma sp_nonneg (i : Fin n) : 0 ≤ sortedPoint a n i := Int.fract_nonneg _

lemma sp_lt_one (i : Fin n) : sortedPoint a n i < 1 := Int.fract_lt_one _

lemma sp_strictMono (ha : Function.Injective fun k => Int.fract (a k)) :
    StrictMono (sortedPoint a n) := by
  apply (Tuple.monotone_sort (pts a n)).strictMono_of_injective
  intro i j h
  have : ((Tuple.sort (pts a n) i : Fin n) : ℕ) = (Tuple.sort (pts a n) j : ℕ) := ha h
  exact (Tuple.sort (pts a n)).injective (Fin.ext this)

lemma u_eq (hn : 0 < n) (j : ℕ) :
    unrolled a n j = sortedPoint a n ⟨j % n, Nat.mod_lt j hn⟩ + ((j / n : ℕ) : ℝ) := by
  unfold unrolled; rw [dif_pos hn]

lemma u_lt (hn : 0 < n) (i : ℕ) (hi : i < n) : unrolled a n i = sortedPoint a n ⟨i, hi⟩ := by
  rw [u_eq hn]
  have h1 : (⟨i % n, Nat.mod_lt i hn⟩ : Fin n) = ⟨i, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
  rw [h1, Nat.div_eq_of_lt hi]; simp

lemma u_add (hn : 0 < n) (j q : ℕ) : unrolled a n (j + n * q) = unrolled a n j + q := by
  rw [u_eq hn, u_eq hn]
  have h1 : (⟨(j + n * q) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨j % n, Nat.mod_lt j hn⟩ :=
    Fin.ext (by simp [Nat.add_mul_mod_self_left])
  have h2 : (j + n * q) / n = j / n + q := by rw [Nat.add_mul_div_left _ _ hn]
  rw [h1, h2]; push_cast; ring

lemma u_strictMono (hn : 0 < n) (ha : Function.Injective fun k => Int.fract (a k)) :
    StrictMono (unrolled a n) := by
  intro j j' h
  rw [u_eq hn, u_eq hn]
  rcases (Nat.div_le_div_right h.le : j / n ≤ j' / n).lt_or_eq with hlt | heq
  · have h1 := sp_lt_one (a := a) ⟨j % n, Nat.mod_lt j hn⟩
    have h2 := sp_nonneg (a := a) ⟨j' % n, Nat.mod_lt j' hn⟩
    have h3 : ((j / n : ℕ) : ℝ) + 1 ≤ ((j' / n : ℕ) : ℝ) := by exact_mod_cast hlt
    linarith
  · have hmod : j % n < j' % n := by
      have h1 := Nat.div_add_mod j n
      have h2 := Nat.div_add_mod j' n
      rw [heq] at h1
      generalize n * (j' / n) = M at h1 h2
      omega
    rw [heq]
    have := sp_strictMono (n := n) ha (show (⟨j % n, Nat.mod_lt j hn⟩ : Fin n) <
      ⟨j' % n, Nat.mod_lt j' hn⟩ from hmod)
    linarith

lemma rSpan_mod (hn : 0 < n) (i : ℕ) : rSpan a n r i = rSpan a n r (i % n) := by
  unfold rSpan
  have e1 : i + r = (i % n + r) + n * (i / n) := by
    have := Nat.mod_add_div i n
    generalize n * (i / n) = M at this ⊢
    omega
  have e2 : i = i % n + n * (i / n) := (Nat.mod_add_div i n).symm
  rw [e1, u_add hn, show unrolled a n i = unrolled a n (i % n + n * (i / n)) by rw [← e2],
    u_add hn]
  ring

lemma min_le_rSpan (hn : 0 < n) (i : ℕ) : minSpan a n r ≤ rSpan a n r i := by
  rw [rSpan_mod hn]
  exact ciInf_le (f := fun i : Fin n => rSpan a n r i) (Set.finite_range _).bddBelow (⟨i % n, Nat.mod_lt _ hn⟩ : Fin n)

lemma rSpan_le_max (hn : 0 < n) (i : ℕ) : rSpan a n r i ≤ maxSpan a n r := by
  rw [rSpan_mod hn]
  exact le_ciSup (f := fun i : Fin n => rSpan a n r i) (Set.finite_range _).bddAbove (⟨i % n, Nat.mod_lt _ hn⟩ : Fin n)

lemma unrolled_add_n (hn : 0 < n) (j : ℕ) : unrolled a n (j + n) = unrolled a n j + 1 := by
  unfold unrolled
  rw [dif_pos hn, dif_pos hn]
  have h1 : (j + n) % n = j % n := Nat.add_mod_right j n
  have h2 : (j + n) / n = j / n + 1 := by rw [Nat.add_div_right j hn]
  simp only [h1, h2]
  push_cast
  ring

/-- Each one-step shift of the starting index adds exactly `1` to the sum (telescoping). -/
lemma sum_step (hn : 0 < n) (s : ℕ) :
    ∑ i ∈ range n, (unrolled a n (i + s + 1) - unrolled a n (i + s)) = 1 := by
  have h := Finset.sum_range_sub (fun i => unrolled a n (i + s)) n
  have e : ∀ i ∈ range n, unrolled a n (i + s + 1) - unrolled a n (i + s) =
      unrolled a n (i + 1 + s) - unrolled a n (i + s) := by
    intro i _; rw [show i + s + 1 = i + 1 + s by ring]
  rw [Finset.sum_congr rfl e, h, show n + s = s + n by ring, unrolled_add_n hn, zero_add]
  ring

/-- The average-span identity: the `n` cyclic `r`-spans sum to `r`. -/
lemma sum_rSpan (hn : 0 < n) (r : ℕ) : ∑ i ∈ range n, rSpan a n r i = r := by
  induction r with
  | zero => simp [rSpan]
  | succ r ih =>
    have e : ∀ i ∈ range n, rSpan a n (r + 1) i =
        rSpan a n r i + (unrolled a n (i + r + 1) - unrolled a n (i + r)) := by
      intro i _; unfold rSpan; rw [show i + (r + 1) = i + r + 1 by ring]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ih, sum_step hn]
    push_cast; ring

lemma rel_pos (hn : 0 < n) (ha : Function.Injective fun k => Int.fract (a k)) (i l : ℕ)
    (hi : i < n) (hl : l < n) :
    Int.fract (sortedPoint a n ⟨(i + l) % n, Nat.mod_lt _ hn⟩ - sortedPoint a n ⟨i, hi⟩) =
      unrolled a n (i + l) - unrolled a n i := by
  have e1 := u_eq (a := a) hn (i + l)
  have e2 := u_lt (a := a) hn i hi
  have hmono := u_strictMono hn ha
  have h0 : unrolled a n i ≤ unrolled a n (i + l) := hmono.monotone (by omega)
  have h1 : unrolled a n (i + l) < unrolled a n i + 1 := by
    have := hmono (show i + l < i + n * 1 by omega)
    rw [u_add hn] at this; push_cast at this; linarith
  have e3 : sortedPoint a n ⟨(i + l) % n, Nat.mod_lt _ hn⟩ - sortedPoint a n ⟨i, hi⟩ =
      (unrolled a n (i + l) - unrolled a n i) - (((i + l) / n : ℕ) : ℝ) := by
    rw [e1, e2]; ring
  rw [e3, Int.fract_sub_natCast, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]

lemma fract_fract_sub (p x : ℝ) : Int.fract (Int.fract p - x) = Int.fract (p - x) := by
  have : Int.fract p - x = (p - x) - ((⌊p⌋ : ℤ) : ℝ) := by rw [← Int.self_sub_floor]; ring
  rw [this, Int.fract_sub_intCast]


lemma fract_sub_eq (p q : ℝ) : Int.fract (Int.fract p - Int.fract q) = Int.fract (p - q) := by
  rw [fract_fract_sub, show p - Int.fract q = (p - q) + ((⌊q⌋ : ℤ) : ℝ) by
    rw [← Int.self_sub_floor q]; ring, Int.fract_add_intCast]

lemma rSpan_periodic (hn : 0 < n) (i : ℕ) : rSpan a n r (i + n) = rSpan a n r i := by
  unfold rSpan
  rw [show i + n + r = (i + r) + n by ring, unrolled_add_n hn, unrolled_add_n hn]; ring

/-- The forward step length from point `j` (sequence index) by `K` places, at time `N`. -/
noncomputable def Lk (a : ℕ → ℝ) (N K j : ℕ) : ℝ :=
  if h : j < N then unrolled a N (((Tuple.sort (pts a N)).symm ⟨j, h⟩ : ℕ) + K) -
    unrolled a N ((Tuple.sort (pts a N)).symm ⟨j, h⟩ : ℕ) else 0

/-- The forward `K`-step map on sequence indices, at time `N`. -/
noncomputable def Fk (a : ℕ → ℝ) (N K j : ℕ) : ℕ :=
  if h : j < N then ((Tuple.sort (pts a N)) ⟨(((Tuple.sort (pts a N)).symm ⟨j, h⟩ : ℕ) + K) % N,
    Nat.mod_lt _ (by omega)⟩ : ℕ) else 0

lemma Fk_lt {N K j : ℕ} (hj : j < N) : Fk a N K j < N := by
  unfold Fk; rw [dif_pos hj]; exact Fin.is_lt _

lemma Fk_inj {N K j j' : ℕ} (hj : j < N) (hj' : j' < N) (h : Fk a N K j = Fk a N K j') :
    j = j' := by
  unfold Fk at h; rw [dif_pos hj, dif_pos hj'] at h
  set σ := Tuple.sort (pts a N)
  have h1 := σ.injective (Fin.ext h)
  have h2 : (((σ.symm ⟨j, hj⟩ : Fin N) : ℕ) + K) % N = (((σ.symm ⟨j', hj'⟩ : Fin N) : ℕ) + K) % N :=
    congrArg Fin.val h1
  have h3 : ((σ.symm ⟨j, hj⟩ : Fin N) : ℕ) = σ.symm ⟨j', hj'⟩ := by
    have := Nat.ModEq.add_right_cancel' K h2
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt (Fin.is_lt _), Nat.mod_eq_of_lt (Fin.is_lt _)] at this
  have h4 := σ.symm.injective (Fin.ext h3)
  simpa using congrArg Fin.val h4

lemma Fk_pos {N K j : ℕ} (hj : j < N) : ∃ z : ℤ, a (Fk a N K j) = a j + Lk a N K j + z := by
  have hN : 0 < N := by omega
  unfold Fk Lk; rw [dif_pos hj, dif_pos hj]
  set σ := Tuple.sort (pts a N) with hσ
  set i := σ.symm ⟨j, hj⟩ with hi
  have hsi : σ i = ⟨j, hj⟩ := by rw [hi, Equiv.apply_symm_apply]
  have e1 : unrolled a N (i + K) = Int.fract (a (σ ⟨((i : ℕ) + K) % N, Nat.mod_lt _ hN⟩ : ℕ)) +
      (((i : ℕ) + K) / N : ℕ) := by
    rw [u_eq hN]; rfl
  have e2 : unrolled a N i = Int.fract (a j) := by
    rw [u_lt hN i i.is_lt, Fin.eta, sp_eq]
    show Int.fract (a (σ i : ℕ)) = _
    rw [hsi]
  rw [e1, e2]
  show ∃ z : ℤ, a (σ ⟨((i : ℕ) + K) % N, Nat.mod_lt _ hN⟩ : ℕ) = _
  generalize a (σ ⟨((i : ℕ) + K) % N, Nat.mod_lt _ hN⟩ : ℕ) = b
  generalize ((i : ℕ) + K) / N = c
  refine ⟨⌊b⌋ - ⌊a j⌋ - c, ?_⟩
  simp only [← Int.self_sub_floor]
  push_cast; ring

lemma Lk_eq {N K j : ℕ} (hj : j < N) :
    ∃ i < N, Lk a N K j = unrolled a N (i + K) - unrolled a N i :=
  ⟨((Tuple.sort (pts a N)).symm ⟨j, hj⟩ : ℕ), Fin.is_lt _, by unfold Lk; rw [dif_pos hj]⟩

lemma sum_Lk (N K : ℕ) (φ : ℝ → ℝ) :
    ∑ j ∈ range N, φ (Lk a N K j) = ∑ i ∈ range N, φ (unrolled a N (i + K) - unrolled a N i) := by
  rw [Finset.sum_range, Finset.sum_range]
  set σ := Tuple.sort (pts a N)
  have h : ∀ j : Fin N, Lk a N K j =
      unrolled a N ((σ.symm j : ℕ) + K) - unrolled a N (σ.symm j : ℕ) := by
    intro j; unfold Lk; rw [dif_pos j.is_lt]
  simp_rw [h]
  exact Equiv.sum_comp σ.symm (fun i : Fin N => φ (unrolled a N ((i : ℕ) + K) - unrolled a N i))

lemma sum_shift (f : ℕ → ℝ) (hf : ∀ i, f (i + n) = f i) (c : ℕ) :
    ∑ i ∈ range n, f (i + c) = ∑ i ∈ range n, f i := by
  induction c with
  | zero => simp
  | succ c ih =>
    have h1 : ∑ i ∈ range (n + 1), f (i + c) = ∑ i ∈ range n, f (i + c) + f (n + c) :=
      Finset.sum_range_succ _ _
    have h2 : ∑ i ∈ range (n + 1), f (i + c) = ∑ i ∈ range n, f (i + 1 + c) + f (0 + c) :=
      Finset.sum_range_succ' _ _
    rw [← ih]
    have e : ∀ i ∈ range n, f (i + (c + 1)) = f (i + 1 + c) := fun i _ => by
      rw [show i + (c + 1) = i + 1 + c by ring]
    rw [Finset.sum_congr rfl e]
    have : f (n + c) = f (0 + c) := by rw [zero_add, add_comm, hf]
    linarith

/-- Korsky, Lemma 6.1 (integer times): the `kr`-steps deviate in total by at most `k` times
the total deviation of the `r`-spans. -/
lemma L61 (hn : 0 < n) (k : ℕ) :
    ∑ i ∈ range n, |unrolled a n (i + k * r) - unrolled a n i - ((k * r : ℕ) : ℝ) / n| ≤
      k * ∑ i ∈ range n, |rSpan a n r i - r / n| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : ∀ i, unrolled a n (i + (k + 1) * r) - unrolled a n i - (((k + 1) * r : ℕ) : ℝ) / n =
        (unrolled a n (i + k * r) - unrolled a n i - ((k * r : ℕ) : ℝ) / n) +
          (rSpan a n r (i + k * r) - r / n) := by
      intro i; unfold rSpan; rw [show i + k * r + r = i + (k + 1) * r by ring]; push_cast; ring
    have hsh := sum_shift (n := n) (fun i => |rSpan a n r i - r / n|)
      (fun i => by simp only [rSpan_periodic hn]) (k * r)
    calc _ ≤ ∑ i ∈ range n, (|unrolled a n (i + k * r) - unrolled a n i - ((k * r : ℕ) : ℝ) / n| +
            |rSpan a n r (i + k * r) - r / n|) := by
          apply Finset.sum_le_sum; intro i _; rw [e]; exact abs_add_le _ _
      _ = _ := Finset.sum_add_distrib
      _ ≤ k * ∑ i ∈ range n, |rSpan a n r i - r / n| + ∑ i ∈ range n, |rSpan a n r i - r / n| := by
          rw [hsh]; linarith [ih]
      _ = _ := by push_cast; ring

lemma dev_sum_zero (hn : 0 < n) : ∑ i ∈ range n, (rSpan a n r i - r / n) = 0 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Finset.sum_sub_distrib, sum_rSpan hn, Finset.sum_const, card_range, nsmul_eq_mul]
  field_simp; ring

lemma abs_eq_neg (y : ℝ) : |y| = 2 * max (-y) 0 + y := by
  rcases le_or_gt 0 y with h | h
  · rw [abs_of_nonneg h, max_eq_right (by linarith)]; ring
  · rw [abs_of_neg h, max_eq_left (by linarith)]; ring

lemma abs_eq_pos (y : ℝ) : |y| = 2 * max y 0 - y := by
  rcases le_or_gt 0 y with h | h
  · rw [abs_of_nonneg h, max_eq_left h]; ring
  · rw [abs_of_neg h, max_eq_right h.le]; ring

/-- Under `r - n m_n ≤ A`, the total deviation of the spans is at most `2A`. -/
lemma dev_of_min (hn : 0 < n) (A : ℝ) (hA : 0 ≤ A) (h : (r : ℝ) - n * minSpan a n r ≤ A) :
    ∑ i ∈ range n, |rSpan a n r i - r / n| ≤ 2 * A := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : ∀ i ∈ range n, max (-(rSpan a n r i - r / n)) 0 ≤ A / n := by
    intro i _
    have h1 := min_le_rSpan (a := a) (r := r) hn i
    have h2 : (r - A) / n ≤ minSpan a n r := by rw [div_le_iff₀ hnR]; linarith
    apply max_le
    · have : (r : ℝ) / n - (r - A) / n = A / n := by ring
      linarith
    · positivity
  simp_rw [abs_eq_neg (rSpan a n r _ - r / n)]
  rw [Finset.sum_add_distrib, dev_sum_zero hn, ← Finset.mul_sum]
  have := Finset.sum_le_sum hb
  rw [Finset.sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hnR.ne'] at this
  linarith

/-- Under `n M_n - r ≤ A`, the total deviation of the spans is at most `2A`. -/
lemma dev_of_max (hn : 0 < n) (A : ℝ) (hA : 0 ≤ A) (h : (n : ℝ) * maxSpan a n r ≤ r + A) :
    ∑ i ∈ range n, |rSpan a n r i - r / n| ≤ 2 * A := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : ∀ i ∈ range n, max (rSpan a n r i - r / n) 0 ≤ A / n := by
    intro i _
    have h1 := rSpan_le_max (a := a) (r := r) hn i
    have h2 : maxSpan a n r ≤ (r + A) / n := by rw [le_div_iff₀ hnR]; linarith
    apply max_le
    · have : (r + A) / n - (r : ℝ) / n = A / n := by ring
      linarith
    · positivity
  simp_rw [abs_eq_pos (rSpan a n r _ - r / n)]
  rw [Finset.sum_sub_distrib, dev_sum_zero hn, ← Finset.mul_sum]
  have := Finset.sum_le_sum hb
  rw [Finset.sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hnR.ne'] at this
  linarith

/-- Fewer than `r` points lie strictly inside the forward `r`-step arc. -/
lemma O1 (hN : 0 < n) (ha : Function.Injective fun k => Int.fract (a k)) {j : ℕ} (hj : j < n) :
    ((range n).filter (fun j' => 0 < Int.fract (a j' - a j) ∧
      Int.fract (a j' - a j) < Lk a n r j)).card ≤ r - 1 := by
  set σ := Tuple.sort (pts a n) with hσ
  set i := σ.symm ⟨j, hj⟩ with hi
  have hLi : Lk a n r j = unrolled a n (i + r) - unrolled a n i := by unfold Lk; rw [dif_pos hj]
  have hsi : σ i = ⟨j, hj⟩ := by rw [hi, Equiv.apply_symm_apply]
  calc _ ≤ ((Ioo 0 r).image fun l => ((σ ⟨((i : ℕ) + l) % n, Nat.mod_lt _ hN⟩ : Fin n) : ℕ)).card :=
        card_le_card ?_
    _ ≤ (Ioo 0 r).card := card_image_le
    _ = r - 1 := by simp
  intro j' hj'
  rw [mem_filter, mem_range] at hj'
  obtain ⟨hj'N, h0, h1⟩ := hj'
  rw [mem_image]
  set i' := σ.symm ⟨j', hj'N⟩ with hi'
  have hsi' : σ i' = ⟨j', hj'N⟩ := by rw [hi', Equiv.apply_symm_apply]
  set l := ((i' : ℕ) + n - i) % n with hl
  have hln : l < n := Nat.mod_lt _ hN
  have hil : (⟨((i : ℕ) + l) % n, Nat.mod_lt _ hN⟩ : Fin n) = i' := by
    apply Fin.ext
    simp only [hl, Nat.add_mod_mod]
    rw [show (i : ℕ) + ((i' : ℕ) + n - i) = i' + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i'.is_lt]
  have hrel := rel_pos hN ha i l i.is_lt hln
  rw [hil, Fin.eta] at hrel
  have hfr : Int.fract (a j' - a j) = unrolled a n (i + l) - unrolled a n i := by
    rw [← hrel, sp_eq, sp_eq, hsi, hsi', fract_sub_eq]
  rw [hfr] at h0 h1
  rw [hLi] at h1
  refine ⟨l, ?_, by rw [hil, hsi']⟩
  rw [mem_Ioo]
  have hmono := u_strictMono hN ha
  constructor
  · rcases Nat.eq_zero_or_pos l with h | h
    · rw [h, add_zero] at h0; simp at h0
    · exact h
  · have : unrolled a n (i + l) < unrolled a n (i + r) := by linarith
    have := hmono.lt_iff_lt.1 this; omega

lemma Lk_nonneg (hN : 0 < n) (ha : Function.Injective fun k => Int.fract (a k)) {K j : ℕ}
    (hj : j < n) : 0 ≤ Lk a n K j := by
  obtain ⟨i, _, hi⟩ := Lk_eq (a := a) (K := K) hj
  rw [hi]
  have := (u_strictMono hN ha).monotone (show i ≤ i + K by omega); linarith

/-- Combinatorial core of Korsky's Lemma 6.3. -/
lemma L63_comb (hN : 0 < n) (ha : Function.Injective fun k => Int.fract (a k)) (hr : 1 ≤ r)
    (x l : ℝ) (hl : l < 1) :
    max (N a n x l - r) 0 ≤ ∑ j ∈ range n, ind (a j) x (l - Lk a n r j) := by
  classical
  set Q := (range n).filter (fun j => 0 < Int.fract (a j - x) ∧ Int.fract (a j - x) ≤ l) with hQ
  set Q' := (range n).filter (fun j => 0 < Int.fract (a j - x) ∧
    Int.fract (a j - x) ≤ l - Lk a n r j) with hQ'
  have hN1 : N a n x l = Q.card := by
    unfold N ind; rw [Finset.sum_boole]
  have hS : ∑ j ∈ range n, ind (a j) x (l - Lk a n r j) = Q'.card := by
    unfold ind; rw [Finset.sum_boole]
  rw [hN1, hS]
  have hsub : Q' ⊆ Q := by
    intro j hj
    rw [hQ', mem_filter] at hj
    rw [hQ, mem_filter]
    exact ⟨hj.1, hj.2.1, by linarith [hj.2.2, Lk_nonneg hN ha (K := r) (mem_range.1 hj.1)]⟩
  set g : ℕ → ℕ := fun j => (Q.filter (fun j' => Int.fract (a j - x) < Int.fract (a j' - x))).card
    with hg
  have key : ∀ j1 ∈ Q, ∀ j2 ∈ Q, Int.fract (a j1 - x) < Int.fract (a j2 - x) → g j2 < g j1 := by
    intro j1 _ j2 hj2 hlt
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨j2, mem_filter.2 ⟨hj2, hlt⟩, fun h => lt_irrefl _ (mem_filter.1 h).2⟩
    · intro j' hj'
      rw [mem_filter] at hj' ⊢
      exact ⟨hj'.1, lt_trans hlt hj'.2⟩
  have hcard : (Q \ Q').card ≤ r := by
    have hmaps : Set.MapsTo g (Q \ Q' : Finset ℕ) (range r : Finset ℕ) := by
      intro j hj
      rw [coe_sdiff, Set.mem_sdiff, mem_coe, mem_coe] at hj
      obtain ⟨hjQ, hjQ'⟩ := hj
      have hjQ2 := hjQ
      rw [hQ, mem_filter, mem_range] at hjQ2
      obtain ⟨hjn, hw0, hwl⟩ := hjQ2
      have hgt : l < Int.fract (a j - x) + Lk a n r j := by
        by_contra hc; push Not at hc
        exact hjQ' (by rw [hQ', mem_filter]; exact ⟨mem_range.2 hjn, hw0, by linarith⟩)
      rw [mem_coe, mem_range]
      have hle : g j ≤ r - 1 := by
        refine le_trans (card_le_card ?_) (O1 hN ha hjn)
        intro j' hj'
        rw [mem_filter, hQ, mem_filter, mem_range] at hj'
        obtain ⟨⟨hj'n, hw'0, hw'l⟩, hlt⟩ := hj'
        rw [mem_filter, mem_range]
        have hfr : Int.fract (a j' - a j) = Int.fract (a j' - x) - Int.fract (a j - x) := by
          rw [Int.fract_eq_iff]
          have t1 := Int.fract_lt_one (a j' - x)
          have t2 := Int.fract_nonneg (a j - x)
          refine ⟨by linarith, by linarith, ⌊a j' - x⌋ - ⌊a j - x⌋, ?_⟩
          rw [← Int.self_sub_floor (a j' - x), ← Int.self_sub_floor (a j - x)]; push_cast; ring
        rw [hfr]
        exact ⟨hj'n, by linarith, by linarith⟩
      omega
    have hinj : Set.InjOn g (Q \ Q' : Finset ℕ) := by
      intro j1 hj1 j2 hj2 hgg
      rw [coe_sdiff, Set.mem_sdiff, mem_coe] at hj1 hj2
      by_contra hne
      have hneq : Int.fract (a j1 - x) ≠ Int.fract (a j2 - x) := by
        intro heq
        obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 heq
        have : Int.fract (a j1) = Int.fract (a j2) := Int.fract_eq_fract.2 ⟨z, by linarith⟩
        exact hne (ha this)
      rcases lt_or_gt_of_ne hneq with h | h
      · have := key j1 hj1.1 j2 hj2.1 h; omega
      · have := key j2 hj2.1 j1 hj1.1 h; omega
    calc (Q \ Q').card ≤ (range r).card := card_le_card_of_injOn g hmaps hinj
      _ = r := card_range r
  have : Q.card ≤ Q'.card + r := by
    have := card_sdiff_add_card_eq_card hsub; omega
  apply max_le
  · have : (Q.card : ℝ) ≤ Q'.card + r := by exact_mod_cast this
    linarith
  · positivity

/-- Korsky, Lemma 6.3 (integer times): `Z_m(r) ≤ A`. -/
lemma L63 (hN : 0 < n) (ha : Function.Injective fun k => Int.fract (a k)) (hr : 1 ≤ r)
    (hrn : r < n) (A : ℝ) (hdev : ∑ i ∈ range n, |rSpan a n r i - r / n| ≤ 2 * A) :
    Z a n r ≤ A := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hN
  have hl1 : (r : ℝ) / n < 1 := by
    rw [div_lt_one hnR]; exact_mod_cast hrn
  have hgood : ∀ j ∈ range n, Good (fun x => ind (a j) x ((r : ℝ) / n - Lk a n r j)) :=
    fun j _ => good_ind _ _
  unfold Z
  calc ∫ x in (0:ℝ)..1, max (N a n x (r / n) - r) 0
      ≤ ∫ x in (0:ℝ)..1, ∑ j ∈ range n, ind (a j) x ((r : ℝ) / n - Lk a n r j) := by
        apply intervalIntegral.integral_mono_on (by norm_num)
        · exact ((good_N a n _).sub (good_const _)).max0.ii 0 1
        · exact (good_sum _ _ hgood).ii 0 1
        · intro x _; exact L63_comb hN ha hr x _ hl1
    _ = ∑ j ∈ range n, ∫ x in (0:ℝ)..1, ind (a j) x ((r : ℝ) / n - Lk a n r j) :=
        intervalIntegral.integral_finsetSum (fun j hj => (hgood j hj).ii 0 1)
    _ ≤ ∑ j ∈ range n, max ((r : ℝ) / n - Lk a n r j) 0 := by
        apply Finset.sum_le_sum; intro j hj
        exact int_ind_le _ _ (by linarith [Lk_nonneg hN ha (K := r) (mem_range.1 hj)])
    _ = ∑ i ∈ range n, max (-(rSpan a n r i - r / n)) 0 := by
        rw [sum_Lk n r (fun L => max ((r : ℝ) / n - L) 0)]
        apply Finset.sum_congr rfl; intro i _; unfold rSpan; congr 1; ring
    _ ≤ A := by
        have h := hdev
        simp_rw [abs_eq_neg (rSpan a n r _ - r / n)] at h
        rw [Finset.sum_add_distrib, dev_sum_zero hN, ← Finset.mul_sum] at h
        linarith

end sorted


-- Part C: Korsky's Lemma 6.2 (averaged comparison), at integer times

section L62

open Erdos1221

variable {a : ℕ → ℝ} {r : ℕ} {A : ℝ}

/-- The standing hypothesis at all times `N ≥ n₀`: total deviation of spans at most `2A`. -/
def SpanDev (a : ℕ → ℝ) (r : ℕ) (A : ℝ) (n₀ : ℕ) : Prop :=
  0 < n₀ ∧ ∀ N, n₀ ≤ N → ∑ i ∈ range N, |rSpan a N r i - r / N| ≤ 2 * A

lemma sum_Lk_dev {n₀ N : ℕ} (hyp : SpanDev a r A n₀) (hN : n₀ ≤ N) (k : ℕ) :
    ∑ j ∈ range N, |Lk a N (k * r) j - ((k * r : ℕ) : ℝ) / N| ≤ k * (2 * A) := by
  have hN0 : 0 < N := lt_of_lt_of_le hyp.1 hN
  rw [sum_Lk N (k * r) (fun L => |L - ((k * r : ℕ) : ℝ) / N|)]
  exact le_trans (L61 hN0 k) (mul_le_mul_of_nonneg_left (hyp.2 N hN) (Nat.cast_nonneg k))

/-- The injection `B_s ∘ F_n : P_n → P_s` with its displacement. -/
lemma inj_shift {n₀ n s : ℕ} (hyp : SpanDev a r A n₀) (hn : n₀ ≤ n) (hs : n ≤ s) (k : ℕ) :
    ∃ τ : ℕ → ℕ, ∃ η : ℕ → ℝ, (∀ j < n, τ j < s) ∧
      (∀ j < n, ∀ j' < n, τ j = τ j' → j = j') ∧
      (∀ j < n, ∃ z : ℤ, a (τ j) =
        a j + (((k * r : ℕ) : ℝ) / n - ((k * r : ℕ) : ℝ) / s) + η j + z) ∧
      ∑ j ∈ range n, |η j| ≤ 4 * k * A := by
  set K := k * r with hK
  have himg : (range s).image (Fk a s K) = range s := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy; rw [mem_image] at hy; obtain ⟨x, hx, rfl⟩ := hy
      exact mem_range.2 (Fk_lt (mem_range.1 hx))
    · rw [card_image_of_injOn]
      intro x hx y hy h; exact Fk_inj (mem_range.1 hx) (mem_range.1 hy) h
  have hsurj : ∀ y, y < s → ∃ x, x < s ∧ Fk a s K x = y := by
    intro y hy
    have : y ∈ (range s).image (Fk a s K) := by rw [himg]; exact mem_range.2 hy
    obtain ⟨x, hx, h⟩ := mem_image.1 this
    exact ⟨x, mem_range.1 hx, h⟩
  choose! G hG using hsurj
  have hFn : ∀ j < n, Fk a n K j < s := fun j hj => lt_of_lt_of_le (Fk_lt hj) hs
  refine ⟨fun j => G (Fk a n K j),
    fun j => (Lk a n K j - (K : ℝ) / n) - (Lk a s K (G (Fk a n K j)) - (K : ℝ) / s), ?_, ?_, ?_, ?_⟩
  · intro j hj; exact (hG _ (hFn j hj)).1
  · intro j hj j' hj' h
    have h1 := (hG _ (hFn j hj)).2
    have h2 := (hG _ (hFn j' hj')).2
    simp only at h
    rw [h] at h1
    exact Fk_inj hj hj' (h1.symm.trans h2)
  · intro j hj
    obtain ⟨z1, hz1⟩ := Fk_pos (a := a) (K := K) (hG _ (hFn j hj)).1
    obtain ⟨z2, hz2⟩ := Fk_pos (a := a) (N := n) (K := K) hj
    rw [(hG _ (hFn j hj)).2] at hz1
    refine ⟨z2 - z1, ?_⟩
    push_cast
    linarith
  · have e1 := sum_Lk_dev hyp hn k
    have e2 := sum_Lk_dev hyp (le_trans hn hs) k
    have hinjG : ∀ j ∈ range n, ∀ j' ∈ range n, G (Fk a n K j) = G (Fk a n K j') → j = j' := by
      intro j hj j' hj' h
      have h1 := (hG _ (hFn j (mem_range.1 hj))).2
      have h2 := (hG _ (hFn j' (mem_range.1 hj'))).2
      rw [h] at h1
      exact Fk_inj (mem_range.1 hj) (mem_range.1 hj') (h1.symm.trans h2)
    have e3 : ∑ j ∈ range n, |Lk a s K (G (Fk a n K j)) - (K : ℝ) / s| ≤
        ∑ j ∈ range s, |Lk a s K j - (K : ℝ) / s| := by
      rw [← Finset.sum_image (g := fun j => G (Fk a n K j))
        (f := fun y => |Lk a s K y - (K : ℝ) / s|) hinjG]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro y hy; obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
        exact mem_range.2 (hG _ (hFn j (mem_range.1 hj))).1
      · intro _ _ _; exact abs_nonneg _
    calc ∑ j ∈ range n, |(Lk a n K j - (K : ℝ) / n) - (Lk a s K (G (Fk a n K j)) - (K : ℝ) / s)|
        ≤ ∑ j ∈ range n, (|Lk a n K j - (K : ℝ) / n| +
            |Lk a s K (G (Fk a n K j)) - (K : ℝ) / s|) :=
          Finset.sum_le_sum (fun j _ => abs_sub _ _)
      _ = _ := Finset.sum_add_distrib
      _ ≤ k * (2 * A) + k * (2 * A) := add_le_add e1 (le_trans e3 e2)
      _ = 4 * k * A := by ring

/-- Realizing a shift `u` by an integer time `s`. -/
lemma realize (n m : ℕ) (hn : 0 < n) (hnm : n ≤ m) (κ u : ℝ) (hκ : 0 < κ) (hu0 : 0 ≤ u)
    (hu : u ≤ κ / n - κ / m) :
    ∃ s : ℕ, n ≤ s ∧ s ≤ m ∧ 0 ≤ κ / n - κ / s - u ∧ κ / n - κ / s - u ≤ κ / n ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le hn hnm)
  set d := κ / n - u with hd
  have hdm : κ / m ≤ d := by linarith
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hdm
  set X := κ / d with hX
  have hXn : (n : ℝ) ≤ X := by
    rw [hX, le_div_iff₀ hd0, hd, mul_sub, mul_div_cancel₀ _ hnR.ne']
    nlinarith
  have hXm : X ≤ m := by
    rw [hX, div_le_iff₀ hd0]
    have := mul_le_mul_of_nonneg_left hdm hmR.le
    rw [mul_div_cancel₀ _ hmR.ne'] at this; linarith
  have hX0 : 0 < X := lt_of_lt_of_le hnR hXn
  refine ⟨⌈X⌉₊, ?_, Nat.ceil_le.2 hXm, ?_, ?_⟩
  · exact_mod_cast le_trans hXn (Nat.le_ceil X)
  · have hs := Nat.le_ceil X
    have : κ / (⌈X⌉₊ : ℝ) ≤ κ / X := div_le_div_of_nonneg_left hκ.le hX0 hs
    have e : κ / X = d := by rw [hX]; field_simp
    linarith
  · have hs := Nat.le_ceil X
    have hs1 := Nat.ceil_lt_add_one hX0.le
    have hsp : (0 : ℝ) < ⌈X⌉₊ := lt_of_lt_of_le hX0 hs
    have e : κ / n - κ / (⌈X⌉₊ : ℝ) - u = κ * ((⌈X⌉₊ : ℝ) - X) / (X * ⌈X⌉₊) := by
      have : d = κ / X := by rw [hX]; field_simp
      rw [show κ / n - κ / (⌈X⌉₊ : ℝ) - u = d - κ / (⌈X⌉₊ : ℝ) by ring, this]
      field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : κ * ((⌈X⌉₊ : ℝ) - X) ≤ κ := by nlinarith
    have h2 : (n : ℝ) ^ 2 ≤ X * ⌈X⌉₊ := by nlinarith
    nlinarith

lemma inj_u {n₀ n m : ℕ} (hyp : SpanDev a r A n₀) (k : ℕ) (hκ : 1 ≤ k * r) (hn : n₀ ≤ n)
    (hnm : n ≤ m) (u : ℝ) (hu0 : 0 ≤ u)
    (hu : u ≤ ((k * r : ℕ) : ℝ) / n - ((k * r : ℕ) : ℝ) / m) :
    ∃ τ : ℕ → ℕ, ∃ η : ℕ → ℝ, (∀ j < n, τ j < m) ∧
      (∀ j < n, ∀ j' < n, τ j = τ j' → j = j') ∧
      (∀ j < n, ∃ z : ℤ, a (τ j) = a j + u + η j + z) ∧
      ∑ j ∈ range n, |η j| ≤ 4 * k * A + ((k * r : ℕ) : ℝ) / n := by
  have hn0 : 0 < n := lt_of_lt_of_le hyp.1 hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hκR : (0 : ℝ) < ((k * r : ℕ) : ℝ) := by exact_mod_cast hκ
  obtain ⟨s, hns, hsm, he0, he1⟩ := realize n m hn0 hnm _ u hκR hu0 hu
  obtain ⟨τ, η, h1, h2, h3, h4⟩ := inj_shift hyp hn hns k
  set e := ((k * r : ℕ) : ℝ) / n - ((k * r : ℕ) : ℝ) / s - u with he
  refine ⟨τ, fun j => η j + e, fun j hj => lt_of_lt_of_le (h1 j hj) hsm, h2, ?_, ?_⟩
  · intro j hj
    obtain ⟨z, hz⟩ := h3 j hj
    exact ⟨z, by rw [hz, he]; ring⟩
  · calc ∑ j ∈ range n, |η j + e| ≤ ∑ j ∈ range n, (|η j| + e) :=
          Finset.sum_le_sum (fun j _ => by
            have := abs_add_le (η j) e; rw [abs_of_nonneg he0] at this; exact this)
      _ = ∑ j ∈ range n, |η j| + n * e := by
          rw [Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul]
      _ ≤ 4 * k * A + n * (((k * r : ℕ) : ℝ) / n ^ 2) :=
          (add_le_add h4 (mul_le_mul_of_nonneg_left he1 hnR.le))
      _ = 4 * k * A + ((k * r : ℕ) : ℝ) / n := by field_simp

lemma count_cmp {n m : ℕ} (τ : ℕ → ℕ) (η : ℕ → ℝ) (u : ℝ) (hτ : ∀ j < n, τ j < m)
    (hinj : ∀ j < n, ∀ j' < n, τ j = τ j' → j = j')
    (hpos : ∀ j < n, ∃ z : ℤ, a (τ j) = a j + u + η j + z) (x l : ℝ) :
    N a n x l ≤ N a m (x + u) l + ∑ j ∈ range n, |ind (a j) x l - ind (a j + η j) x l| := by
  have h1 : ∀ j ∈ range n, ind (a j) x l ≤
      ind (a (τ j)) (x + u) l + |ind (a j) x l - ind (a j + η j) x l| := by
    intro j hj
    obtain ⟨z, hz⟩ := hpos j (mem_range.1 hj)
    have : ind (a (τ j)) (x + u) l = ind (a j + η j) x l := by
      rw [ind_x_add, ind_congr z (show a (τ j) - u = (a j + η j) + z by rw [hz]; ring)]
    rw [this]; linarith [le_abs_self (ind (a j) x l - ind (a j + η j) x l)]
  have h2 : ∑ j ∈ range n, ind (a (τ j)) (x + u) l ≤ N a m (x + u) l := by
    rw [← Finset.sum_image (g := τ) (f := fun y => ind (a y) (x + u) l)
      (fun j hj j' hj' h => hinj j (mem_range.1 hj) j' (mem_range.1 hj') h)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro y hy; obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
      exact mem_range.2 (hτ j (mem_range.1 hj))
    · intro _ _ _; exact ind_nonneg _ _ _
  unfold N
  calc ∑ j ∈ range n, ind (a j) x l
      ≤ ∑ j ∈ range n, (ind (a (τ j)) (x + u) l + |ind (a j) x l - ind (a j + η j) x l|) :=
        Finset.sum_le_sum h1
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := by unfold N at h2; linarith

lemma int_R (n : ℕ) (η : ℕ → ℝ) (l : ℝ) (hl0 : 0 ≤ l) (hl1 : l < 1) :
    ∫ x in (0:ℝ)..1, ∑ j ∈ range n, |ind (a j) x l - ind (a j + η j) x l| ≤
      2 * ∑ j ∈ range n, |η j| := by
  rw [intervalIntegral.integral_finsetSum
    (fun j _ => ((good_ind _ l).sub (good_ind _ l)).abs.ii 0 1), Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => int_ind_diff _ _ l hl0 hl1)

lemma good_R (n : ℕ) (η : ℕ → ℝ) (l : ℝ) :
    Good (fun x => ∑ j ∈ range n, |ind (a j) x l - ind (a j + η j) x l|) :=
  good_sum _ _ (fun j _ => ((good_ind _ l).sub (good_ind _ l)).abs)

lemma Zshift_periodic (m : ℕ) (l E : ℝ) :
    Function.Periodic (fun x => max (N a m x l - E) 0) 1 := by
  intro x; show max (N a m (x + 1) l - E) 0 = max (N a m x l - E) 0
  have h := N_periodic a m l x
  simp only at h
  rw [h]

/-- Lemma 6.2 before the limit in the mesh `P`. -/
lemma L62_PL {n₀ n m : ℕ} (hyp : SpanDev a r A n₀) (k : ℕ) (hκ : 1 ≤ k * r) (hn : n₀ ≤ n)
    (hnm : n ≤ m) (D : ℝ) (hD : 0 < D) (hDn : D / n < 1) (P L : ℕ) (hP : 1 ≤ P) (hL : 1 ≤ L)
    (hLδ : (L : ℝ) * (D / n / P) ≤ ((k * r : ℕ) : ℝ) / n - ((k * r : ℕ) : ℝ) / m)
    (hLδ1 : (L : ℝ) * (D / n / P) < 1) :
    Z a n D ≤ ((P : ℝ) / L) * Z a m (m * (L * (D / n / P))) + (m - n) * D / n +
      (8 * k * A + 2 * ((k * r : ℕ) : ℝ) / n) := by
  have hn0 : 0 < n := lt_of_lt_of_le hyp.1 hn
  have hm0 : 0 < m := lt_of_lt_of_le hn0 hnm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hnmR : (n : ℝ) ≤ m := by exact_mod_cast hnm
  set lam := D / n with hlam
  set δ := lam / P with hδ
  set ℓ := (L : ℝ) * δ with hℓ
  set E := (m : ℝ) * ℓ with hE
  set κ := ((k * r : ℕ) : ℝ) with hκdef
  have hlam0 : 0 < lam := by positivity
  have hδ0 : 0 < δ := by positivity
  have hPδ : (P : ℝ) * δ = lam := by rw [hδ]; field_simp
  have hex : ∀ j : ℕ, j < L → ∃ τ : ℕ → ℕ, ∃ η : ℕ → ℝ, (∀ i < n, τ i < m) ∧
      (∀ i < n, ∀ i' < n, τ i = τ i' → i = i') ∧
      (∀ i < n, ∃ z : ℤ, a (τ i) = a i + j * δ + η i + z) ∧
      ∑ i ∈ range n, |η i| ≤ 4 * k * A + κ / n := by
    intro j hj
    have hjL : (j : ℝ) ≤ L := by exact_mod_cast hj.le
    exact inj_u hyp k hκ hn hnm (j * δ) (by positivity)
      (le_trans (mul_le_mul_of_nonneg_right hjL hδ0.le) hLδ)
  choose! τ η hτ hinj hpos hsum using hex
  set R : ℕ → ℝ → ℝ := fun j x => ∑ i ∈ range n, |ind (a i) x lam - ind (a i + η j i) x lam|
    with hR
  have hpt : ∀ x, max (N a n x lam - D) 0 ≤
      (1 / (L : ℝ)) * ∑ i ∈ range P, max (N a m (x + i * δ) ℓ - E) 0 + (m - n) * D / n +
        (1 / (L : ℝ)) * ∑ j ∈ range L, R j x := by
    intro x
    have h1 : ∀ j ∈ range L, N a n x lam ≤ N a m (x + j * δ) lam + R j x := fun j hj =>
      count_cmp (τ j) (η j) (j * δ) (hτ j (mem_range.1 hj)) (hinj j (mem_range.1 hj))
        (hpos j (mem_range.1 hj)) x lam
    have h2 : (L : ℝ) * N a n x lam ≤
        ∑ j ∈ range L, N a m (x + j * δ) lam + ∑ j ∈ range L, R j x := by
      rw [← Finset.sum_add_distrib]
      have := Finset.sum_le_sum h1
      rw [Finset.sum_const, card_range, nsmul_eq_mul] at this
      exact this
    have hconv := N_conv a m x δ hδ0.le P L (by rw [hPδ]; exact hDn) hLδ1
    rw [hPδ] at hconv
    rw [hconv] at h2
    have h3 : ∑ i ∈ range P, (N a m (x + i * δ) ℓ - E) ≤
        ∑ i ∈ range P, max (N a m (x + i * δ) ℓ - E) 0 :=
      Finset.sum_le_sum (fun i _ => le_max_left _ _)
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_range, nsmul_eq_mul] at h3
    have hPE : (P : ℝ) * E = L * (m * D / n) := by
      rw [hE, hℓ, hδ, hlam]; field_simp
    have hRnn : 0 ≤ ∑ j ∈ range L, R j x :=
      Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun i _ => abs_nonneg _))
    have hMnn : 0 ≤ ∑ i ∈ range P, max (N a m (x + i * δ) ℓ - E) 0 :=
      Finset.sum_nonneg (fun i _ => le_max_right _ _)
    have hc : 0 ≤ (m - n) * D / n := by
      apply div_nonneg _ hnR.le; exact mul_nonneg (by linarith) hD.le
    set M := ∑ i ∈ range P, max (N a m (x + i * δ) ℓ - E) 0 with hM
    set Rs := ∑ j ∈ range L, R j x with hRs
    rw [← hℓ] at h2
    have h4 : (L : ℝ) * N a n x lam ≤ M + L * (m * D / n) + Rs := by linarith
    have h5 : N a n x lam ≤ (1 / (L : ℝ)) * M + m * D / n + (1 / (L : ℝ)) * Rs := by
      rw [show (1 / (L : ℝ)) * M + m * D / n + (1 / (L : ℝ)) * Rs =
        (M + L * (m * D / n) + Rs) / L by field_simp]
      rw [le_div_iff₀ hLR]; linarith
    have h6 : (m - n) * D / n = m * D / n - D := by field_simp
    apply max_le
    · rw [h6]; linarith
    · positivity
  have hgR : ∀ j, Good (R j) := fun j => good_R n (η j) lam
  have hg1 : Good (fun x => (1 / (L : ℝ)) * ∑ i ∈ range P, max (N a m (x + i * δ) ℓ - E) 0) :=
    (good_sum _ _ (fun i _ => (((good_N a m ℓ).sub (good_const E)).max0).comp_add _)).mul_const _
  have hg3 : Good (fun x => (1 / (L : ℝ)) * ∑ j ∈ range L, R j x) :=
    (good_sum _ _ (fun j _ => hgR j)).mul_const _
  have hint1 : ∫ x in (0:ℝ)..1, (1 / (L : ℝ)) * ∑ i ∈ range P, max (N a m (x + i * δ) ℓ - E) 0 =
      ((P : ℝ) / L) * Z a m E := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
      (fun i _ => ((((good_N a m ℓ).sub (good_const E)).max0).comp_add _).ii 0 1)]
    have : ∀ i ∈ range P, ∫ x in (0:ℝ)..1, max (N a m (x + i * δ) ℓ - E) 0 = Z a m E := by
      intro i _
      rw [int_trans (fun x => max (N a m x ℓ - E) 0) (Zshift_periodic m ℓ E)]
      unfold Z
      rw [show E / m = ℓ by rw [hE]; field_simp]
    rw [Finset.sum_congr rfl this, Finset.sum_const, card_range, nsmul_eq_mul]
    ring
  have hint3 : ∫ x in (0:ℝ)..1, (1 / (L : ℝ)) * ∑ j ∈ range L, R j x ≤
      8 * k * A + 2 * κ / n := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
      (fun j _ => (hgR j).ii 0 1)]
    have : ∀ j ∈ range L, ∫ x in (0:ℝ)..1, R j x ≤ 8 * k * A + 2 * κ / n := by
      intro j hj
      have := int_R (a := a) n (η j) lam hlam0.le hDn
      have h2 := hsum j (mem_range.1 hj)
      simp only [hR]
      have : 2 * (4 * k * A + κ / n) = 8 * k * A + 2 * κ / n := by ring
      linarith
    have hs := Finset.sum_le_sum this
    rw [Finset.sum_const, card_range, nsmul_eq_mul] at hs
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hLR]
    linarith
  unfold Z
  calc ∫ x in (0:ℝ)..1, max (N a n x (D / n) - D) 0
      ≤ ∫ x in (0:ℝ)..1, ((1 / (L : ℝ)) * ∑ i ∈ range P, max (N a m (x + i * δ) ℓ - E) 0 +
          (m - n) * D / n + (1 / (L : ℝ)) * ∑ j ∈ range L, R j x) := by
        apply intervalIntegral.integral_mono_on (by norm_num)
        · exact ((good_N a n _).sub (good_const D)).max0.ii 0 1
        · exact ((hg1.add (good_const _)).add hg3).ii 0 1
        · intro x _; exact hpt x
    _ = ((P : ℝ) / L) * Z a m E + (m - n) * D / n +
          ∫ x in (0:ℝ)..1, (1 / (L : ℝ)) * ∑ j ∈ range L, R j x := by
        rw [intervalIntegral.integral_add ((hg1.add (good_const _)).ii 0 1) (hg3.ii 0 1),
          intervalIntegral.integral_add (hg1.ii 0 1) ((good_const _).ii 0 1), hint1]
        simp
    _ ≤ _ := by
        unfold Z
        linarith

/-- Korsky, Lemma 6.2 (integer times, exact target scale `T`). -/
lemma L62 {n₀ n m : ℕ} (hyp : SpanDev a r A n₀) (k : ℕ) (hκ : 1 ≤ k * r) (hn : n₀ ≤ n)
    (hnm : n ≤ m) (D T : ℝ) (hD : 0 < D) (hDn : D / n < 1) (hT : 0 < T)
    (hTn : T * n < ((k * r : ℕ) : ℝ) * (m - n)) (hκn : ((k * r : ℕ) : ℝ) / n < 1) :
    Z a n D ≤ (m * D / (n * T)) * Z a m T + (m - n) * D / n +
      (8 * k * A + 2 * ((k * r : ℕ) : ℝ) / n) := by
  have hn0 : 0 < n := lt_of_lt_of_le hyp.1 hn
  have hm0 : 0 < m := lt_of_lt_of_le hn0 hnm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  set κ := ((k * r : ℕ) : ℝ) with hκdef
  set lam := D / n with hlam
  have hlam0 : 0 < lam := by positivity
  set gap := κ / n - κ / m - T / m with hgap
  have hgap0 : 0 < gap := by
    have : gap = (κ * (m - n) - T * n) / (n * m) := by rw [hgap]; field_simp; try ring
    rw [this]; apply div_pos (by linarith) (by positivity)
  set B := (m * D / (n * T)) * Z a m T + (m - n) * D / n + (8 * k * A + 2 * κ / n) with hB
  by_contra hcon
  push Not at hcon
  set ε := Z a n D - B with hε
  have hε0 : 0 < ε := by linarith
  obtain ⟨P, hP⟩ := exists_nat_gt (1 + lam / gap + (m * lam) ^ 2 / (T * ε))
  have hP1 : 1 ≤ P := by
    have : (1 : ℝ) < P := by
      have : 0 ≤ lam / gap + (m * lam) ^ 2 / (T * ε) := by positivity
      linarith
    exact_mod_cast this.le
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP1
  set δ := lam / P with hδ
  have hδ0 : 0 < δ := by positivity
  have hδgap : δ < gap := by
    rw [hδ, div_lt_iff₀ hPR]
    have : lam / gap < P := by
      have : 0 ≤ (m * lam) ^ 2 / (T * ε) := by positivity
      linarith
    rw [div_lt_iff₀ hgap0] at this; linarith
  set L := ⌈T / (m * δ)⌉₊ with hLdef
  have hq0 : 0 < T / (m * δ) := by positivity
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hq0).ne'
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL1
  have hLge : T / (m * δ) ≤ L := Nat.le_ceil _
  have hLlt : (L : ℝ) < T / (m * δ) + 1 := Nat.ceil_lt_add_one hq0.le
  have hEge : T ≤ m * (L * δ) := by
    rw [div_le_iff₀ (by positivity)] at hLge; linarith
  have hElt : m * (L * δ) < T + m * δ := by
    have := mul_lt_mul_of_pos_right hLlt (show (0:ℝ) < m * δ by positivity)
    rw [add_mul, div_mul_cancel₀ _ (by positivity), one_mul] at this; linarith
  have hLδ : (L : ℝ) * δ ≤ κ / n - κ / m := by
    have : (L : ℝ) * δ < T / m + δ := by
      rw [div_add' _ _ _ hmR.ne', lt_div_iff₀ hmR]; linarith
    linarith
  have hκm : 0 ≤ κ / m := by positivity
  have hLδ1 : (L : ℝ) * δ < 1 := by linarith
  have h1 := L62_PL hyp k hκ hn hnm D hD hDn P L hP1 hL1 hLδ hLδ1
  have h2 := Z_robust a m hm0 T (m * (L * δ)) hT hEge
    (by rw [show (m : ℝ) * (L * δ) / m = L * δ by field_simp]; exact hLδ1)
  have hPL : (P : ℝ) / L = m * lam / (m * (L * δ)) := by
    rw [hδ]; field_simp
  have hPL2 : (P : ℝ) / L ≤ m * lam / T := by
    rw [hPL]; exact div_le_div_of_nonneg_left (by positivity) hT hEge
  have hZT := Z_nonneg a m T
  have h3 : ((P : ℝ) / L) * Z a m (m * (L * δ)) ≤ (m * lam / T) * (Z a m T + m * δ) := by
    calc ((P : ℝ) / L) * Z a m (m * (L * δ)) ≤ ((P : ℝ) / L) * (Z a m T + m * δ) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (m * lam / T) * (Z a m T + m * δ) :=
          mul_le_mul_of_nonneg_right hPL2 (by positivity)
  have h4 : (m * lam / T) * (m * δ) < ε := by
    have e : (m * lam / T) * (m * δ) = (m * lam) ^ 2 / (T * P) := by rw [hδ]; field_simp
    rw [e, div_lt_iff₀ (by positivity)]
    have : (m * lam) ^ 2 / (T * ε) < P := by
      have : 0 ≤ lam / gap := by positivity
      linarith
    rw [div_lt_iff₀ (by positivity)] at this
    linarith [show ε * (T * P) = P * (T * ε) by ring]
  have e5 : m * D / (n * T) = m * lam / T := by rw [hlam]; field_simp
  have : Z a n D ≤ B + (m * lam / T) * (m * δ) := by
    have expand : (m * lam / T) * (Z a m T + m * δ) =
        (m * lam / T) * Z a m T + (m * lam / T) * (m * δ) := by ring
    rw [hB, e5]; linarith
  linarith

end L62


-- Part D: Korsky's Proposition 6.4 (the dyadic chain)

section P64

open Erdos1221

variable {a : ℕ → ℝ} {r : ℕ} {A : ℝ}

/-- The chain of times: `t₀ = ⌈n(1+2θ)⌉`, `t_{i+1} = ⌈t_i (1+3θ)⌉`. -/
noncomputable def tseq (θ : ℝ) (n : ℕ) : ℕ → ℕ
  | 0 => ⌈(n : ℝ) * (1 + 2 * θ)⌉₊
  | i + 1 => ⌈(tseq θ n i : ℝ) * (1 + 3 * θ)⌉₊

lemma tseq_zero_bounds (θ : ℝ) (hθ : 0 ≤ θ) (n : ℕ) :
    (n : ℝ) * (1 + 2 * θ) ≤ tseq θ n 0 ∧ (tseq θ n 0 : ℝ) < n * (1 + 2 * θ) + 1 :=
  ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩

lemma tseq_succ_bounds (θ : ℝ) (hθ : 0 ≤ θ) (n i : ℕ) :
    (tseq θ n i : ℝ) * (1 + 3 * θ) ≤ tseq θ n (i + 1) ∧
      (tseq θ n (i + 1) : ℝ) < tseq θ n i * (1 + 3 * θ) + 1 :=
  ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩

lemma tseq_ge (θ : ℝ) (hθ : 0 ≤ θ) (n : ℕ) : ∀ i, (n : ℝ) ≤ tseq θ n i := by
  intro i
  induction i with
  | zero =>
    have := (tseq_zero_bounds θ hθ n).1
    have : (n : ℝ) ≤ n * (1 + 2 * θ) := by nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    linarith
  | succ i ih =>
    have := (tseq_succ_bounds θ hθ n i).1
    have : (tseq θ n i : ℝ) ≤ tseq θ n i * (1 + 3 * θ) := by
      nlinarith [(Nat.cast_nonneg (tseq θ n i) : (0:ℝ) ≤ tseq θ n i)]
    linarith

lemma tseq_mono (θ : ℝ) (hθ : 0 ≤ θ) (n i : ℕ) : tseq θ n i ≤ tseq θ n (i + 1) := by
  have := (tseq_succ_bounds θ hθ n i).1
  have : (tseq θ n i : ℝ) ≤ tseq θ n i * (1 + 3 * θ) := by
    nlinarith [(Nat.cast_nonneg (tseq θ n i) : (0:ℝ) ≤ tseq θ n i)]
  exact_mod_cast (by linarith : (tseq θ n i : ℝ) ≤ tseq θ n (i + 1))

set_option maxHeartbeats 1000000 in
/-- The dyadic chain, by backward induction from the terminal scale `r` (Lemma 6.3). -/
lemma chain {n₀ : ℕ} (hyp : SpanDev a r A n₀) (ha : Function.Injective fun k => Int.fract (a k))
    (hr : 1 ≤ r) (θ T0 : ℝ) (h : ℕ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 8)
    (hT0 : T0 * 2 ^ h = r) (hT0K : T0 ≤ r * θ) (hT0K2 : r * θ < 2 * T0) (hAθ : A = r * θ ^ 2)
    (n : ℕ) (hn₀ : n₀ ≤ n) (hn1 : (2 : ℝ) ^ h * r < n) (hn2 : 4 / θ ^ 2 ≤ n) :
    ∀ d, d ≤ h → Z a (tseq θ n (h - d)) (T0 * 2 ^ (h - d)) ≤
      T0 * 2 ^ (h - d) * ((1 + 4 * θ) ^ d * (θ ^ 2 + 21 * θ * d)) := by
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hT0pos : 0 < T0 := by nlinarith
  have hge : ∀ i, (n : ℝ) ≤ tseq θ n i := tseq_ge θ hθ0.le n
  have hnpos : (0 : ℝ) < n := by
    have : (0 : ℝ) < 2 ^ h * r := by positivity
    linarith
  have hθt : ∀ i, 4 / θ ^ 2 ≤ (tseq θ n i : ℝ) := fun i => le_trans hn2 (hge i)
  intro d
  induction d with
  | zero =>
    intro _
    simp only [Nat.sub_zero, pow_zero, Nat.cast_zero, mul_zero, add_zero, one_mul]
    rw [hT0]
    have htn : n₀ ≤ tseq θ n h := by
      have := hge h
      exact le_trans hn₀ (by exact_mod_cast this)
    have hrt : r < tseq θ n h := by
      have h2 : (r : ℝ) ≤ 2 ^ h * r := by
        have : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
        nlinarith
      have := hge h
      exact_mod_cast (by linarith : (r : ℝ) < tseq θ n h)
    have := L63 (lt_of_lt_of_le hyp.1 htn) ha hr hrt A (hyp.2 _ htn)
    rw [hAθ] at this; exact this
  | succ d ih =>
    intro hd
    have ih' := ih (by omega)
    set i := h - (d + 1) with hi
    have hi1 : h - d = i + 1 := by omega
    rw [hi1] at ih'
    set t := tseq θ n i with ht
    set t' := tseq θ n (i + 1) with ht'
    have htR : (n : ℝ) ≤ t := hge i
    have htpos : (0 : ℝ) < t := lt_of_lt_of_le hnpos htR
    have hθt1 : 1 ≤ θ * t := by
      have h1 := hθt i
      have h2 : 4 / θ ^ 2 * θ = 4 / θ := by field_simp
      have h3 : (1 : ℝ) ≤ 4 / θ := by rw [le_div_iff₀ hθ0]; linarith
      nlinarith
    have hθt2 : 2 * r ≤ θ * T0 * t := by
      have h1 := hθt i
      have : θ * T0 * (4 / θ ^ 2) = 4 * T0 / θ := by field_simp
      have h4 : 2 * (r : ℝ) ≤ 4 * T0 / θ := by rw [le_div_iff₀ hθ0]; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ θ * T0)]
    obtain ⟨hs1, hs2⟩ := tseq_succ_bounds θ hθ0.le n i
    rw [← ht, ← ht'] at hs1 hs2
    have htt : t ≤ t' := tseq_mono θ hθ0.le n i
    have htn₀ : n₀ ≤ t := le_trans hn₀ (by exact_mod_cast htR)
    set w : ℝ := 2 ^ i with hw
    have hwpos : 0 < w := by positivity
    have hwh : w ≤ 2 ^ h := pow_le_pow_right₀ (by norm_num) (by omega)
    have hκ : 1 ≤ 2 ^ i * r := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hκR : ((2 ^ i * r : ℕ) : ℝ) = w * r := by rw [hw]; push_cast; ring
    have hTi : T0 * w ≤ r := by
      rw [← hT0]; exact mul_le_mul_of_nonneg_left hwh hT0pos.le
    have hpow : T0 * 2 ^ (i + 1) = 2 * (T0 * w) := by rw [hw, pow_succ]; ring
    have hDn : T0 * w / t < 1 := by
      rw [div_lt_one htpos]
      have : (r : ℝ) ≤ 2 ^ h * r := by
        have : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
        nlinarith
      linarith
    have hTn : T0 * 2 ^ (i + 1) * t < ((2 ^ i * r : ℕ) : ℝ) * (t' - t) := by
      rw [hκR, hpow]
      have h1 : 3 * θ * t ≤ t' - t := by linarith
      have h2 : 2 * T0 < 3 * θ * r := by linarith
      have h3 : 2 * (T0 * w) * t = (2 * T0) * (w * t) := by ring
      have h4 : (2 * T0) * (w * t) < (3 * θ * r) * (w * t) :=
        mul_lt_mul_of_pos_right h2 (by positivity)
      have h5 : (3 * θ * r) * (w * t) = (w * r) * (3 * θ * t) := by ring
      have h6 : (w * r) * (3 * θ * t) ≤ (w * r) * (t' - t) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    have hκn : ((2 ^ i * r : ℕ) : ℝ) / t < 1 := by
      rw [hκR, div_lt_one htpos]
      have : w * r ≤ 2 ^ h * r := mul_le_mul_of_nonneg_right hwh (by positivity)
      linarith
    have hL := L62 hyp (2 ^ i) hκ htn₀ htt (T0 * w) (T0 * 2 ^ (i + 1)) (by positivity) hDn
      (by positivity) hTn hκn
    rw [hκR] at hL
    push_cast at hL
    rw [← hw] at hL
    -- bounds on the pieces
    set Bd := (1 + 4 * θ) ^ d * (θ ^ 2 + 21 * θ * d) with hBd
    have hBd0 : 0 ≤ Bd := by positivity
    have hratio : (t' : ℝ) ≤ t * (1 + 4 * θ) := by linarith
    have hc1 : (t' : ℝ) * (T0 * w) / (t * (T0 * 2 ^ (i + 1))) ≤ (1 + 4 * θ) / 2 := by
      rw [hpow, div_le_div_iff₀ (by positivity) (by norm_num)]
      have := mul_le_mul_of_nonneg_right hratio (by positivity : (0:ℝ) ≤ 2 * (T0 * w))
      linarith
    have hZ1 : Z a t' (T0 * 2 ^ (i + 1)) ≤ 2 * (T0 * w) * Bd := by rw [← hpow]; exact ih'
    have hterm1 : (t' : ℝ) * (T0 * w) / (t * (T0 * 2 ^ (i + 1))) * Z a t' (T0 * 2 ^ (i + 1)) ≤
        (1 + 4 * θ) * (T0 * w) * Bd := by
      have hZ0 := Z_nonneg a t' (T0 * 2 ^ (i + 1))
      calc _ ≤ (1 + 4 * θ) / 2 * Z a t' (T0 * 2 ^ (i + 1)) :=
            mul_le_mul_of_nonneg_right hc1 hZ0
        _ ≤ (1 + 4 * θ) / 2 * (2 * (T0 * w) * Bd) :=
            mul_le_mul_of_nonneg_left hZ1 (by positivity)
        _ = _ := by ring
    have hterm2 : ((t' : ℝ) - t) * (T0 * w) / t ≤ 4 * θ * (T0 * w) := by
      rw [div_le_iff₀ htpos]
      have : (t' : ℝ) - t ≤ 4 * θ * t := by linarith
      have := mul_le_mul_of_nonneg_right this (by positivity : (0:ℝ) ≤ T0 * w)
      linarith
    have hterm3 : 8 * w * A ≤ 16 * θ * (T0 * w) := by
      rw [hAθ]
      have h1 := mul_lt_mul_of_pos_left hT0K2 hθ0
      have : r * θ ^ 2 ≤ 2 * θ * T0 := by nlinarith
      have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 8 * w)
      linarith
    have hterm4 : 2 * (w * r) / t ≤ θ * (T0 * w) := by
      rw [div_le_iff₀ htpos]
      have := mul_le_mul_of_nonneg_left hθt2 hwpos.le
      linarith only [this]
    have hstep : (1 + 4 * θ) * Bd + 21 * θ ≤ (1 + 4 * θ) ^ (d + 1) * (θ ^ 2 + 21 * θ * (d + 1)) := by
      have hp : 1 ≤ (1 + 4 * θ) ^ (d + 1) := one_le_pow₀ (by linarith only [hθ0])
      have h2 := mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ 21 * θ)
      have e : (1 + 4 * θ) ^ (d + 1) * (θ ^ 2 + 21 * θ * (d + 1)) =
          (1 + 4 * θ) * Bd + 21 * θ * (1 + 4 * θ) ^ (d + 1) := by rw [hBd, pow_succ]; ring
      rw [e]; linarith
    have hfin : Z a t (T0 * w) ≤ (T0 * w) * ((1 + 4 * θ) * Bd + 21 * θ) := by
      linarith only [hL, hterm1, hterm2, hterm3, hterm4]
    push_cast
    calc Z a t (T0 * w) ≤ (T0 * w) * ((1 + 4 * θ) * Bd + 21 * θ) := hfin
      _ ≤ (T0 * w) * ((1 + 4 * θ) ^ (d + 1) * (θ ^ 2 + 21 * θ * (d + 1))) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)

end P64


-- Part E: Proposition 6.4, final form

section final

open Erdos1221

variable {a : ℕ → ℝ} {r : ℕ} {A : ℝ}

lemma N_zero_len (a : ℕ → ℝ) (n : ℕ) (x : ℝ) : N a n x 0 = 0 := by
  unfold N; apply Finset.sum_eq_zero; intro j _; unfold ind; rw [if_neg]
  rintro ⟨h1, h2⟩; linarith

/-- At integer times `∫ Δ = 0`, so `∫ |Δ| = 2 Z`. -/
lemma int_abs_eq (a : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (D : ℝ) (hD : 0 ≤ D) (hDn : D / n < 1) :
    ∫ x in (0:ℝ)..1, |N a n x (D / n) - D| = 2 * Z a n D := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hg := (good_N a n (D / n)).sub (good_const D)
  simp_rw [abs_eq_pos (N a n _ (D / n) - D)]
  rw [intervalIntegral.integral_sub ((hg.max0.mul_const 2).ii 0 1) (hg.ii 0 1),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((good_N a n _).ii 0 1) ((good_const D).ii 0 1),
    int_N a n _ (div_nonneg hD hnR.le) hDn]
  unfold Z
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  rw [mul_div_cancel₀ _ hnR.ne']; ring

set_option maxHeartbeats 2000000 in
/-- Korsky, Proposition 6.4: under the span hypothesis at all times `≥ n₀`, for all large `n`
and all `0 ≤ D ≤ √(Ar)/log²(r/A)`, `∫ |N_n(x, D/n) - D| dx ≤ C₃ A`. -/
theorem core (r : ℕ) (A : ℝ) (hA : 1 ≤ A) (hrA : 64 * A ≤ r) (a : ℕ → ℝ)
    (ha : Function.Injective fun k => Int.fract (a k)) (n₀ : ℕ) (hyp : SpanDev a r A n₀) :
    ∃ N₁ : ℕ, ∀ n, N₁ ≤ n → ∀ D : ℝ, 0 ≤ D → D ≤ √(A * r) / Real.log (r / A) ^ 2 →
      ∫ x in (0:ℝ)..1, |N a n x (D / n) - D| ≤ (172 * Real.exp 4 + 24) * A := by
  have hrR : (64 : ℝ) ≤ r := by linarith
  have hr : 1 ≤ r := by exact_mod_cast (show (1 : ℝ) ≤ r by linarith)
  have hrpos : (0 : ℝ) < r := by linarith
  have hApos : (0 : ℝ) < A := by linarith
  set θ := √(A / r) with hθ
  have hθsq : θ ^ 2 = A / r := Real.sq_sqrt (by positivity)
  have hθ0 : 0 < θ := Real.sqrt_pos.2 (by positivity)
  have hAθ : A = r * θ ^ 2 := by rw [hθsq]; field_simp
  have hθ1 : θ ≤ 1 / 8 := by
    have : θ ^ 2 ≤ 1 / 64 := by rw [hθsq, div_le_iff₀ hrpos]; linarith
    nlinarith
  have hsqrt : √(A * r) = r * θ := by
    rw [show A * r = (r * θ) ^ 2 by rw [mul_pow, hθsq]; field_simp]
    exact Real.sqrt_sq (by positivity)
  set Λ := Real.log (r / A) with hΛ
  have hΛ1 : 1 ≤ Λ := by
    rw [hΛ, Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hApos]
    have := Real.exp_one_lt_d9
    nlinarith
  -- the dyadic exponent `h`
  have hex : ∃ h : ℕ, (r : ℝ) / 2 ^ h ≤ r * θ := by
    obtain ⟨h, hh⟩ := pow_unbounded_of_one_lt (1 / θ) (by norm_num : (1 : ℝ) < 2)
    refine ⟨h, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hθ0] at hh
    nlinarith
  classical
  set h := Nat.find hex with hhdef
  have hspec : (r : ℝ) / 2 ^ h ≤ r * θ := Nat.find_spec hex
  have hh0 : h ≠ 0 := by
    intro h0
    rw [h0, pow_zero, div_one] at hspec
    nlinarith
  have hmin : ¬ ((r : ℝ) / 2 ^ (h - 1) ≤ r * θ) := Nat.find_min hex (by omega)
  push Not at hmin
  have h2h : (2 : ℝ) ^ h = 2 * 2 ^ (h - 1) := by
    rw [← pow_succ']; congr 1; omega
  set T0 := (r : ℝ) / 2 ^ h with hT0def
  have hT0 : T0 * 2 ^ h = r := by rw [hT0def]; field_simp
  have hT0K2 : r * θ < 2 * T0 := by
    rw [hT0def, h2h]
    have : (r : ℝ) / (2 * 2 ^ (h - 1)) * 2 = r / 2 ^ (h - 1) := by field_simp
    linarith
  have hT0pos : 0 < T0 := by positivity
  have hpθ : θ * 2 ^ (h - 1) < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hmin
    nlinarith
  have hθh : θ * h ≤ 1 := by
    have h1 : h - 1 < 2 ^ (h - 1) := Nat.lt_two_pow_self
    have h2 : (h : ℝ) ≤ 2 ^ (h - 1) := by
      have : h ≤ 2 ^ (h - 1) := by omega
      exact_mod_cast this
    nlinarith
  have hhΛ : (h : ℝ) ≤ 2 * Λ := by
    have h1 : ((2 : ℝ) ^ (h - 1)) ^ 2 < r / A := by
      have hX : (θ * 2 ^ (h - 1)) ^ 2 < 1 := by
        have h0 : 0 ≤ θ * 2 ^ (h - 1) := by positivity
        nlinarith
      rw [mul_pow, hθsq, div_mul_eq_mul_div, div_lt_one hrpos] at hX
      rw [lt_div_iff₀ hApos]; linarith
    have h2 := Real.log_lt_log (by positivity) h1
    rw [← pow_mul, Real.log_pow] at h2
    have hl2 := Real.log_two_gt_d9
    have h3 : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    push_cast at h2
    rw [h3] at h2
    have : ((h : ℝ) - 1) * 1 ≤ ((h : ℝ) - 1) * (2 * Real.log 2) := by
      rcases le_or_gt (h : ℝ) 1 with hle | hlt
      · have : (h : ℝ) = 1 := by
          have : (1 : ℝ) ≤ h := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hh0
          linarith
        rw [this]; simp
      · exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have : ((h : ℝ) - 1) * (2 * Real.log 2) = (2 * ((h : ℝ) - 1)) * Real.log 2 := by ring
    linarith
  -- the time threshold
  set S := √(A * r) / Λ ^ 2 with hS
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((n₀ : ℝ) + S + 2 ^ h * r + 4 / θ ^ 2 + 2 * r / A + 1)
  refine ⟨N₁, fun n hn D hD0 hDS => ?_⟩
  have hnR : (N₁ : ℝ) ≤ n := by exact_mod_cast hn
  have hS0 : 0 ≤ S := by positivity
  have hpos1 : (0 : ℝ) ≤ 2 ^ h * r := by positivity
  have hpos2 : (0 : ℝ) ≤ 4 / θ ^ 2 := by positivity
  have hpos3 : (0 : ℝ) ≤ 2 * r / A := by positivity
  have hn₀ : n₀ ≤ n := by exact_mod_cast (show (n₀ : ℝ) ≤ n by linarith)
  have hnS : S < n := by linarith
  have hn1 : (2 : ℝ) ^ h * r < n := by linarith
  have hn2 : 4 / θ ^ 2 ≤ n := by linarith
  have hn3 : 2 * r / A ≤ n := by linarith
  have hnpos : (0 : ℝ) < n := by linarith
  have hn0 : 0 < n := by exact_mod_cast hnpos
  have hDn : D / n < 1 := by rw [div_lt_one hnpos]; linarith
  rw [int_abs_eq a n hn0 D hD0 hDn]
  have hC : 0 ≤ (172 * Real.exp 4 + 24) * A := by positivity
  rcases hD0.lt_or_eq with hDpos | hD0'
  swap
  · rw [← hD0']
    unfold Z
    simp only [zero_div, N_zero_len, sub_zero, max_self, intervalIntegral.integral_const,
      smul_eq_mul, mul_zero]
    exact hC
  -- the chain at `d = h`
  have hθn : 1 ≤ θ * n := by
    have h3 : (1 : ℝ) ≤ 4 / θ := by rw [le_div_iff₀ hθ0]; linarith
    have : 4 / θ ^ 2 * θ = 4 / θ := by field_simp
    nlinarith
  have hch := chain hyp ha hr θ T0 h hθ0 hθ1 hT0 hspec hT0K2 hAθ n hn₀ hn1 hn2 h le_rfl
  rw [Nat.sub_self, pow_zero, mul_one] at hch
  set B := (1 + 4 * θ) ^ h * (θ ^ 2 + 21 * θ * h) with hB
  obtain ⟨ht1, ht2⟩ := tseq_zero_bounds θ hθ0.le n
  set t0 := tseq θ n 0 with ht0
  have hnt : n ≤ t0 := by
    have : (0 : ℝ) ≤ n * θ := by positivity
    have : (n : ℝ) ≤ t0 := by linarith only [ht1, this]
    exact_mod_cast this
  have hTn : T0 * n < ((1 * r : ℕ) : ℝ) * (t0 - n) := by
    push_cast
    have h1 : 2 * θ * n ≤ t0 - n := by linarith
    have h2 : T0 ≤ r * θ := hspec
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ r)
    have h4 := mul_le_mul_of_nonneg_right h2 hnpos.le
    have h5 : 0 < (r : ℝ) * θ * n := by positivity
    linarith only [h3, h4, h5]
  have hκn : ((1 * r : ℕ) : ℝ) / n < 1 := by
    push_cast; rw [div_lt_one hnpos]
    have : (r : ℝ) ≤ 2 ^ h * r := by
      have : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
      nlinarith
    linarith
  have hL := L62 hyp 1 (by simpa using hr) hn₀ hnt D T0 hDpos hDn hT0pos hTn hκn
  push_cast at hL
  -- numerical bounds
  have hcoef : (t0 : ℝ) / n ≤ 2 := by
    rw [div_le_iff₀ hnpos]
    have := mul_le_mul_of_nonneg_right hθ1 hnpos.le
    linarith only [ht2, hθn, this]
  have hB0 : 0 ≤ B := by positivity
  have hexp : (1 + 4 * θ) ^ h ≤ Real.exp 4 := by
    calc (1 + 4 * θ) ^ h ≤ (Real.exp (4 * θ)) ^ h :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (4 * θ)]) h
      _ = Real.exp (h * (4 * θ)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp 4 := Real.exp_le_exp.2 (by linarith only [hθh])
  have hDS' : D * Λ ^ 2 ≤ r * θ := by
    rw [hS, hsqrt, le_div_iff₀ (by positivity)] at hDS; exact hDS
  have hDθ0 : 0 ≤ D * θ := by positivity
  have hDθ : D * θ * Λ ^ 2 ≤ A := by
    have := mul_le_mul_of_nonneg_right hDS' hθ0.le
    rw [hAθ]; linarith only [this]
  have hΛ2 : 1 ≤ Λ ^ 2 := by nlinarith only [hΛ1]
  have hDθ1 : D * θ ≤ A := by
    have := mul_le_mul_of_nonneg_left hΛ2 hDθ0
    linarith only [this, hDθ]
  have hDθΛ : D * θ * Λ ≤ A := by
    have := mul_le_mul_of_nonneg_left hΛ1 (by positivity : (0:ℝ) ≤ D * θ * Λ)
    linarith only [this, hDθ]
  have hDB : D * (θ ^ 2 + 21 * θ * h) ≤ 43 * A := by
    have e1 : D * θ ^ 2 ≤ A := by
      have := mul_le_mul_of_nonneg_left (show θ ≤ 1 by linarith only [hθ1]) hDθ0
      linarith only [this, hDθ1]
    have e2 : D * θ * h ≤ 2 * A := by
      have := mul_le_mul_of_nonneg_left hhΛ hDθ0
      linarith only [this, hDθΛ]
    linarith only [e1, e2]
  have hterm1 : (t0 : ℝ) * D / (n * T0) * Z a t0 T0 ≤ 86 * Real.exp 4 * A := by
    have hZ0 := Z_nonneg a t0 T0
    have e : (t0 : ℝ) * D / (n * T0) * Z a t0 T0 ≤ (t0 : ℝ) * D / (n * T0) * (T0 * B) :=
      mul_le_mul_of_nonneg_left hch (by positivity)
    have e2 : (t0 : ℝ) * D / (n * T0) * (T0 * B) = ((t0 : ℝ) / n) * (D * B) := by
      field_simp
    have e3 : D * B ≤ Real.exp 4 * (43 * A) := by
      rw [hB, show D * ((1 + 4 * θ) ^ h * (θ ^ 2 + 21 * θ * h)) =
        (1 + 4 * θ) ^ h * (D * (θ ^ 2 + 21 * θ * h)) by ring]
      exact mul_le_mul hexp hDB (by positivity) (by positivity)
    have e4 : ((t0 : ℝ) / n) * (D * B) ≤ 2 * (Real.exp 4 * (43 * A)) :=
      mul_le_mul hcoef e3 (by positivity) (by norm_num)
    linarith
  have hterm2 : ((t0 : ℝ) - n) * D / n ≤ 3 * A := by
    rw [div_le_iff₀ hnpos]
    have h1 : (t0 : ℝ) - n ≤ 3 * θ * n := by linarith only [ht2, hθn]
    have h2 := mul_le_mul_of_nonneg_right h1 hD0
    have h3 := mul_le_mul_of_nonneg_left hDθ1 (by positivity : (0:ℝ) ≤ 3 * n)
    linarith only [h2, h3]
  have hterm3 : 2 * (r : ℝ) / n ≤ A := by
    rw [div_le_iff₀ hnpos]; rw [div_le_iff₀ hApos] at hn3; linarith
  have hZ : Z a n D ≤ (86 * Real.exp 4 + 12) * A := by
    simp only [one_mul, mul_one] at hL
    linarith only [hL, hterm1, hterm2, hterm3]
  linarith

end final

end E1221P64

namespace E1221P64

lemma card_eq_N_and (a : ℕ → ℝ) (n : ℕ) (x l : ℝ) :
    (((Finset.range n).filter fun j => 0 < Int.fract (a j - x) ∧ Int.fract (a j - x) ≤ l).card
      : ℝ) = N a n x l := by
  rw [Finset.natCast_card_filter]; unfold N
  apply Finset.sum_congr rfl; intro j _; unfold ind
  by_cases hc : 0 < Int.fract (a j - x) ∧ Int.fract (a j - x) ≤ l
  · rw [if_pos hc]
  · rw [if_neg hc]

end E1221P64

open Filter E1221P64 in
theorem E1221i_step_H2 : OMA.R_Erdos1221_erdos_1221_parts_i_R1.H2 := by
  refine ⟨64, 172 * Real.exp 4 + 24, ?_⟩
  intro r A hA hrA a ha hev
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 hev
  have hyp : SpanDev a r A (max n₁ 1) :=
    ⟨by omega, fun N hN => dev_of_max (by omega) A (by linarith)
      (hn₁ N (le_trans (le_max_left _ _) hN))⟩
  obtain ⟨N₁, hN⟩ := core r A hA hrA a ha _ hyp
  refine eventually_atTop.2 ⟨N₁, fun n hn D hD0 hDS => ?_⟩
  simp only [card_eq_N_and]
  exact hN n hn D hD0 hDS


end StepH2
section
namespace OMA.R_Erdos1221_erdos_1221_parts_ii_R1

open Filter Real

 

def H1 : Prop :=
  ∃ C₂ C₃ : ℝ, ∀ (r : ℕ) (A : ℝ), 1 ≤ A → C₂ * A ≤ r →
    ∀ a : ℕ → ℝ, Function.Injective (fun k => Int.fract (a k)) →
    (∀ᶠ n : ℕ in atTop, (r : ℝ) - n * Erdos1221.minSpan a n r ≤ A) →
    ∀ᶠ n : ℕ in atTop, ∀ D : ℝ, 0 ≤ D → D ≤ √(A * r) / Real.log (r / A) ^ 2 →
      ∫ x in (0 : ℝ)..1,
        |(((Finset.range n).filter
          (fun j => Int.fract (a j - x) ∈ Set.Ioc (0 : ℝ) (D / n))).card : ℝ) - D| ≤ C₃ * A

 

def H2 : Prop :=
  ∃ c₄ : ℝ, 0 < c₄ ∧ ∃ S₀ : ℝ, ∀ S : ℝ, S₀ ≤ S → ∀ B : ℝ, 1 ≤ B →
    ∀ a : ℕ → ℝ, Function.Injective (fun k => Int.fract (a k)) →
    (∀ᶠ n : ℕ in atTop, ∀ D : ℝ, 0 ≤ D → D ≤ S →
      ∫ x in (0 : ℝ)..1,
        |(((Finset.range n).filter
          (fun j => Int.fract (a j - x) ∈ Set.Ioc (0 : ℝ) (D / n))).card : ℝ) - D| ≤ B) →
    c₄ * √(Real.log S) ≤ B

 
lemma scale_large (A T r : ℝ) (hA : 1 ≤ A) (hT : 0 ≤ T) (hr : A * (64 * T + 1) ^ 8 ≤ r) :
    T ≤ √(A * r) / Real.log (r / A) ^ 2 := by
  have hA0 : 0 < A := by linarith
  set x := r / A with hxdef
  have hx : (64 * T + 1) ^ 8 ≤ x := by
    rw [hxdef, le_div_iff₀ hA0]; linarith
  have hM1 : 1 ≤ 64 * T + 1 := by linarith
  have hx1' : 1 ≤ x := le_trans (one_le_pow₀ hM1) hx
  have hx0 : 0 ≤ x := by linarith
  have hrx : x ≤ A * r := by
    have hr0 : 0 ≤ r := le_trans (by positivity) hr
    have : x ≤ r := by
      rw [hxdef, div_le_iff₀ hA0]; nlinarith
    nlinarith
  set y := x ^ ((8 : ℕ) : ℝ)⁻¹ with hydef
  have hy0 : 0 ≤ y := Real.rpow_nonneg hx0 _
  have hy8 : y ^ 8 = x := Real.rpow_inv_natCast_pow hx0 (by norm_num)
  have hyM : 64 * T + 1 ≤ y := by
    have h := Real.rpow_le_rpow (by positivity) hx (by positivity : (0 : ℝ) ≤ ((8 : ℕ) : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (by positivity) (by norm_num)] at h
  have hlog : Real.log x ≤ y * 8 := by
    have h := Real.log_le_rpow_div hx0 (by positivity : (0 : ℝ) < ((8 : ℕ) : ℝ)⁻¹)
    rw [← hydef, div_inv_eq_mul] at h
    simpa using h
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1'
  have hsqrt : √x = y ^ 4 := by
    rw [← hy8, show y ^ 8 = (y ^ 4) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hlog2 : Real.log x ^ 2 ≤ 64 * y ^ 2 := by nlinarith
  have hstep : T ≤ y ^ 4 / Real.log x ^ 2 := by
    rcases eq_or_lt_of_le hT with hT0 | hTpos
    · rw [← hT0]; positivity
    · have hx1 : 1 < x := lt_of_lt_of_le (one_lt_pow₀ (by linarith) (by norm_num)) hx
      have hpos := Real.log_pos hx1
      rw [le_div_iff₀ (by positivity)]
      have hy1 : 1 ≤ y := le_trans hM1 hyM
      have : 64 * T ≤ y ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hlog2 hT, sq_nonneg y]
  calc T ≤ y ^ 4 / Real.log x ^ 2 := hstep
    _ = √x / Real.log x ^ 2 := by rw [hsqrt]
    _ ≤ √(A * r) / Real.log (r / A) ^ 2 := by
        rw [← hxdef]
        gcongr

theorem main : H1 → H2 → (∀ K : ℝ, ∀ᶠ r : ℕ in Filter.atTop, Erdos1221.smallLambda r < ENNReal.ofReal ((r : ℝ) - K)) := by
  intro h1 h2 K
  obtain ⟨C₂, C₃, h1⟩ := h1
  obtain ⟨c₄, hc₄, S₀, h2⟩ := h2
  set A : ℝ := max K 0 + 1 with hAdef
  have hA1 : 1 ≤ A := by have := le_max_right K 0; linarith
  have hAK : K < A := by have := le_max_left K 0; linarith
  set B : ℝ := max (C₃ * A) 1 with hBdef
  set T : ℝ := max S₀ (Real.exp (((B + 1) / c₄) ^ 2)) with hTdef
  have hT0 : 0 ≤ T := le_trans (Real.exp_pos _).le (le_max_right _ _)
  
  have hbig : ∀ S : ℝ, T ≤ S → B < c₄ * √(Real.log S) := by
    intro S hS
    have hSexp : Real.exp (((B + 1) / c₄) ^ 2) ≤ S := le_trans (le_max_right _ _) hS
    have hlogS : ((B + 1) / c₄) ^ 2 ≤ Real.log S := by
      rw [← Real.log_exp (((B + 1) / c₄) ^ 2)]
      exact Real.log_le_log (Real.exp_pos _) hSexp
    have hB1 : 1 ≤ B := le_max_right _ _
    have hq : (B + 1) / c₄ ≤ √(Real.log S) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (B + 1) / c₄)]
      exact Real.sqrt_le_sqrt hlogS
    have : B + 1 ≤ c₄ * √(Real.log S) := by
      rw [div_le_iff₀ hc₄] at hq; linarith
    linarith
  obtain ⟨R, hR⟩ := exists_nat_ge (max (max (C₂ * A) (K + 1)) (A * (64 * T + 1) ^ 8))
  refine eventually_atTop.2 ⟨R, fun r hr => ?_⟩
  have hrR : (R : ℝ) ≤ r := by exact_mod_cast hr
  have hrC : C₂ * A ≤ r := by
    have := le_trans (le_max_left _ _) (le_max_left _ _ |>.trans hR); linarith
  have hrK : K + 1 ≤ (r : ℝ) := by
    have := le_trans (le_max_right _ _) (le_max_left _ _ |>.trans hR); linarith
  have hrS : A * (64 * T + 1) ^ 8 ≤ (r : ℝ) := by
    have := le_trans (le_max_right _ _) hR; linarith
  have hscale := scale_large A T r hA1 hT0 hrS
  have hle : Erdos1221.smallLambda r ≤ ENNReal.ofReal ((r : ℝ) - A) := by
    unfold Erdos1221.smallLambda
    refine iSup₂_le fun a ha => ?_
    by_contra hlt
    rw [not_le] at hlt
    have hev := eventually_lt_of_lt_liminf hlt
    have hspan : ∀ᶠ n : ℕ in atTop, (r : ℝ) - n * Erdos1221.minSpan a n r ≤ A := by
      filter_upwards [hev] with n hn
      have := ((ENNReal.ofReal_lt_ofReal_iff').1 hn).1
      linarith
    have hdisc := h1 r A hA1 hrC a ha hspan
    have hdisc' : ∀ᶠ n : ℕ in atTop, ∀ D : ℝ, 0 ≤ D →
        D ≤ √(A * r) / Real.log (r / A) ^ 2 →
        ∫ x in (0 : ℝ)..1,
          |(((Finset.range n).filter
            (fun j => Int.fract (a j - x) ∈ Set.Ioc (0 : ℝ) (D / n))).card : ℝ) - D| ≤ B := by
      filter_upwards [hdisc] with n hn D hD0 hDS
      exact le_trans (hn D hD0 hDS) (le_max_left _ _)
    have hS0 : S₀ ≤ √(A * r) / Real.log (r / A) ^ 2 := le_trans (le_max_left _ _) hscale
    have hc := h2 _ hS0 B (le_max_right _ _) a ha hdisc'
    have := hbig _ hscale
    linarith
  refine lt_of_le_of_lt hle ?_
  exact (ENNReal.ofReal_lt_ofReal_iff').2 ⟨by linarith, by linarith⟩

end OMA.R_Erdos1221_erdos_1221_parts_ii_R1
end
section
namespace E1221P64

lemma card_eq_N_Ioc (a : ℕ → ℝ) (n : ℕ) (x l : ℝ) :
    (((Finset.range n).filter (fun j => Int.fract (a j - x) ∈ Set.Ioc (0:ℝ) l)).card : ℝ) =
      N a n x l := by
  rw [Finset.natCast_card_filter]; unfold N
  apply Finset.sum_congr rfl; intro j _; unfold ind
  by_cases hc : 0 < Int.fract (a j - x) ∧ Int.fract (a j - x) ≤ l
  · rw [if_pos (show Int.fract (a j - x) ∈ Set.Ioc (0:ℝ) l from hc), if_pos hc]
  · rw [if_neg (show Int.fract (a j - x) ∉ Set.Ioc (0:ℝ) l from hc), if_neg hc]

end E1221P64

open Filter E1221P64 in
theorem E1221ii_closed_H1 : OMA.R_Erdos1221_erdos_1221_parts_ii_R1.H1 := by
  refine ⟨64, 172 * Real.exp 4 + 24, ?_⟩
  intro r A hA hrA a ha hev
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 hev
  have hyp : SpanDev a r A (max n₁ 1) :=
    ⟨by omega, fun N hN => dev_of_min (by omega) A (by linarith)
      (hn₁ N (le_trans (le_max_left _ _) hN))⟩
  obtain ⟨N₁, hN⟩ := core r A hA hrA a ha _ hyp
  refine eventually_atTop.2 ⟨N₁, fun n hn D hD0 hDS => ?_⟩
  simp only [card_eq_N_Ioc]
  exact hN n hn D hD0 hDS
end
section
namespace E1221L72

open Filter MeasureTheory Set
open scoped ENNReal

 
noncomputable def cnt (a : ℕ → ℝ) (n : ℕ) (x len : ℝ) : ℕ :=
  ((Finset.range n).filter fun j => 0 < Int.fract (a j - x) ∧ Int.fract (a j - x) ≤ len).card

 
noncomputable def disc (P : Finset (ℝ × ℝ)) (u v : ℝ) : ℝ :=
  ((P.filter fun p => 0 < p.1 ∧ p.1 ≤ u ∧ 0 < p.2 ∧ p.2 ≤ v).card : ℝ) - P.card * u * v

 
def H1 : Prop :=
  ∃ cH : ℝ, 0 < cH ∧ ∀ P : Finset (ℝ × ℝ), 2 ≤ P.card →
    (∀ p ∈ P, 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 ≤ 1) →
    cH * Real.sqrt (Real.log P.card) ≤ ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, |disc P u v|

 
def L72 : Prop :=
  ∀ a : ℕ → ℝ, Function.Injective (fun k ↦ Int.fract (a k)) → ∀ B S : ℝ, 1 ≤ B → 8 ≤ S →
    4 * B ≤ ⌊S⌋₊ →
    (∀ᶠ n : ℕ in atTop, ∀ D : ℝ, 0 ≤ D → D ≤ S →
      ∫ x in (0 : ℝ)..1, |(cnt a n x (D / n) : ℝ) - D| ≤ B) →
    ∃ P : Finset (ℝ × ℝ), (∀ p ∈ P, 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 ≤ 1) ∧
      (⌊S⌋₊ : ℝ) / 2 ≤ P.card ∧
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, |disc P u v| ≤ 3 * B

namespace Lemma72
open scoped ENNReal

lemma meas_card {X : Type*} [MeasurableSpace X] (N : ℕ) (P : ℕ → X → Prop)
    [∀ i x, Decidable (P i x)] (hP : ∀ i, MeasurableSet {x | P i x}) :
    Measurable fun x => ((((Finset.range N).filter fun i => P i x).card : ℕ) : ℝ) := by
  simp_rw [Finset.card_filter]
  push_cast
  exact Finset.measurable_sum _ fun i _ => Measurable.ite (hP i) measurable_const measurable_const

lemma meas_fract (c : ℝ) {X : Type*} [MeasurableSpace X] {f : X → ℝ} (hf : Measurable f) :
    Measurable fun x => Int.fract (c - f x) :=
  measurable_fract.comp (measurable_const.sub hf)

lemma meas_cnt (a : ℕ → ℝ) (n : ℕ) (len : ℝ) : Measurable fun x => (cnt a n x len : ℝ) := by
  unfold cnt
  refine meas_card n (fun i x => 0 < Int.fract (a i - x) ∧ Int.fract (a i - x) ≤ len) fun i => ?_
  change MeasurableSet ({x | (0 : ℝ) < Int.fract (a i - x)} ∩ {x | Int.fract (a i - x) ≤ len})
  exact (measurableSet_lt measurable_const (meas_fract (a i) measurable_id')).inter
    (measurableSet_le (meas_fract (a i) measurable_id') measurable_const)

lemma cnt_le (a : ℕ → ℝ) (n : ℕ) (x len : ℝ) : (cnt a n x len : ℝ) ≤ n := by
  unfold cnt
  exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range n).le

lemma vol1 : volume (Ioc (0 : ℝ) 1) = 1 := by simp [Real.volume_Ioc]

lemma hyp_lint (a : ℕ → ℝ) (n : ℕ) (len D B : ℝ)
    (h : ∫ x in (0 : ℝ)..1, |(cnt a n x len : ℝ) - D| ≤ B) :
    ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal |(cnt a n x len : ℝ) - D| ≤ ENNReal.ofReal B := by
  rw [intervalIntegral.integral_of_le zero_le_one] at h
  have hi : IntegrableOn (fun x => |(cnt a n x len : ℝ) - D|) (Ioc (0 : ℝ) 1) := by
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      ((meas_cnt a n len).sub measurable_const).abs.aestronglyMeasurable (n + |D|)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    have h0 : (0 : ℝ) ≤ cnt a n x len := Nat.cast_nonneg _
    have h1 := cnt_le a n x len
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith [neg_abs_le D, neg_le_abs D, le_abs_self D]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

lemma int_le_lint (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∫ x in (0 : ℝ)..1, f x ≤ (∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (f x)).toReal := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  by_cases hi : Integrable f (volume.restrict (Ioc (0 : ℝ) 1))
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf) hi.aestronglyMeasurable]
  · rw [integral_undef hi]; exact ENNReal.toReal_nonneg

 
noncomputable def ct (a : ℕ → ℝ) (N : ℕ) (w x u v : ℝ) : ℕ :=
  ((Finset.range N).filter fun i =>
    0 < Int.fract (a i - x) ∧ Int.fract (a i - x) ≤ u * w ∧ (i : ℝ) + 1 ≤ N * v).card

 
noncomputable def PP (a : ℕ → ℝ) (N : ℕ) (w x : ℝ) : Finset (ℝ × ℝ) :=
  ((Finset.range N).filter fun i => 0 < Int.fract (a i - x) ∧ Int.fract (a i - x) ≤ w).image
    fun i => (Int.fract (a i - x) / w, ((i : ℝ) + 1) / N)

lemma PP_inj (a : ℕ → ℝ) (N : ℕ) (w x : ℝ) (hN : 0 < N) :
    Function.Injective fun i : ℕ => (Int.fract (a i - x) / w, ((i : ℝ) + 1) / N) := by
  intro i j h
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h2 : ((i : ℝ) + 1) / N = ((j : ℝ) + 1) / N := congrArg Prod.snd h
  rw [div_left_inj' hN'] at h2
  exact_mod_cast (by linarith : (i : ℝ) = j)

lemma PP_card (a : ℕ → ℝ) (N : ℕ) (w x : ℝ) (hN : 0 < N) :
    (PP a N w x).card = cnt a N x w := by
  unfold PP cnt
  rw [Finset.card_image_of_injective _ (PP_inj a N w x hN)]

lemma PP_mem (a : ℕ → ℝ) (N : ℕ) (w x : ℝ) (hN : 0 < N) (hw : 0 < w) :
    ∀ p ∈ PP a N w x, 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 ≤ 1 := by
  intro p hp
  unfold PP at hp
  rw [Finset.mem_image] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  rw [Finset.mem_filter, Finset.mem_range] at hi
  obtain ⟨hiN, h1, h2⟩ := hi
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hiN' : (i : ℝ) + 1 ≤ N := by exact_mod_cast hiN
  refine ⟨div_pos h1 hw, (div_le_one hw).mpr h2, by positivity, (div_le_one hNr).mpr hiN'⟩

lemma disc_card (a : ℕ → ℝ) (N : ℕ) (w x u v : ℝ) (hN : 0 < N) (hw : 0 < w) (hu1 : u ≤ 1) :
    ((PP a N w x).filter fun p => 0 < p.1 ∧ p.1 ≤ u ∧ 0 < p.2 ∧ p.2 ≤ v).card =
      ct a N w x u v := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  unfold PP ct
  rw [Finset.filter_image, Finset.card_image_of_injective _ (PP_inj a N w x hN),
    Finset.filter_filter]
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  simp only
  rw [div_le_iff₀ hw, div_le_iff₀ hNr]
  constructor
  · rintro ⟨⟨h1, -⟩, -, h3, -, h4⟩
    exact ⟨h1, h3, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, by nlinarith⟩, div_pos h1 hw, h2, by positivity, by linarith⟩

lemma disc_eq (a : ℕ → ℝ) (N : ℕ) (w x u v : ℝ) (hN : 0 < N) (hw : 0 < w) (hu1 : u ≤ 1) :
    disc (PP a N w x) u v = (ct a N w x u v : ℝ) - cnt a N x w * u * v := by
  unfold disc
  rw [disc_card a N w x u v hN hw hu1, PP_card a N w x hN]

lemma ct_eq_cnt (a : ℕ → ℝ) (N : ℕ) (w x u v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ct a N w x u v = cnt a ⌊(N : ℝ) * v⌋₊ x (u * w) := by
  unfold ct cnt
  have hfl : ⌊(N : ℝ) * v⌋₊ ≤ N := Nat.floor_le_of_le (by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith)
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  have key : (i : ℝ) + 1 ≤ N * v ↔ i < ⌊(N : ℝ) * v⌋₊ := by
    rw [Nat.lt_iff_add_one_le, Nat.le_floor_iff (by positivity)]
    push_cast
    rfl
  constructor
  · rintro ⟨-, h1, h2, h3⟩
    exact ⟨key.mp h3, h1, h2⟩
  · rintro ⟨hin, h1, h2⟩
    exact ⟨by omega, h1, h2, key.mpr hin⟩

lemma meas_ct (a : ℕ → ℝ) (N : ℕ) (w : ℝ) :
    Measurable fun p : (ℝ × ℝ) × ℝ => (ct a N w p.1.1 p.1.2 p.2 : ℝ) := by
  have hS : ∀ i : ℕ, MeasurableSet {p : (ℝ × ℝ) × ℝ | 0 < Int.fract (a i - p.1.1) ∧
      Int.fract (a i - p.1.1) ≤ p.1.2 * w ∧ (i : ℝ) + 1 ≤ N * p.2} := by
    intro i
    have hf : Measurable fun p : (ℝ × ℝ) × ℝ => Int.fract (a i - p.1.1) :=
      meas_fract _ measurable_fst.fst
    have hg : Measurable fun p : (ℝ × ℝ) × ℝ => p.1.2 * w := measurable_fst.snd.mul_const w
    have hh : Measurable fun p : (ℝ × ℝ) × ℝ => (N : ℝ) * p.2 := measurable_snd.const_mul _
    change MeasurableSet ({p : (ℝ × ℝ) × ℝ | (0 : ℝ) < Int.fract (a i - p.1.1)} ∩
      ({p : (ℝ × ℝ) × ℝ | Int.fract (a i - p.1.1) ≤ p.1.2 * w} ∩
        {p : (ℝ × ℝ) × ℝ | (i : ℝ) + 1 ≤ (N : ℝ) * p.2}))
    exact (measurableSet_lt measurable_const hf).inter
      ((measurableSet_le hf hg).inter (measurableSet_le measurable_const hh))
  exact meas_card (X := (ℝ × ℝ) × ℝ) N (fun i p => 0 < Int.fract (a i - p.1.1) ∧
    Int.fract (a i - p.1.1) ≤ p.1.2 * w ∧ (i : ℝ) + 1 ≤ N * p.2) hS

lemma swap3 (k : (ℝ × ℝ) × ℝ → ℝ≥0∞) (hk : Measurable k) (μ : Measure ℝ) [SFinite μ] :
    ∫⁻ x, ∫⁻ u, ∫⁻ v, k ((x, u), v) ∂μ ∂μ ∂μ = ∫⁻ u, ∫⁻ v, ∫⁻ x, k ((x, u), v) ∂μ ∂μ ∂μ := by
  rw [lintegral_lintegral_swap (f := fun x u => ∫⁻ v, k ((x, u), v) ∂μ)
    (hk.lintegral_prod_right').aemeasurable]
  refine lintegral_congr fun u => ?_
  exact lintegral_lintegral_swap (f := fun x v => k ((x, u), v))
    ((hk.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable)

lemma inner_bound (a : ℕ → ℝ) (N L n0 : ℕ) (B S : ℝ) (hN : 0 < N) (hn0 : 1 ≤ n0) (hB : 0 ≤ B)
    (hLS : (L : ℝ) ≤ S)
    (hreg : ∀ n ≥ n0, ∀ D : ℝ, 0 ≤ D → D ≤ S →
      ∫ x in (0 : ℝ)..1, |(cnt a n x (D / n) : ℝ) - D| ≤ B)
    (u v : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Ioc (0 : ℝ) 1) :
    ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal |(ct a N ((L : ℝ) / N) x u v : ℝ) - L * u * v| ≤
      ENNReal.ofReal (B + L / N) +
        (Iio ((n0 : ℝ) / N)).indicator (fun _ => ENNReal.ofReal (n0 + L)) v := by
  obtain ⟨hu0, hu1⟩ := hu
  obtain ⟨hv0, hv1⟩ := hv
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set w : ℝ := L / N with hw
  have hwN : w * N = L := by rw [hw]; field_simp
  have hw0 : 0 ≤ w := by positivity
  set n := ⌊(N : ℝ) * v⌋₊ with hn
  have hnv : (n : ℝ) ≤ N * v := Nat.floor_le (by positivity)
  have hnv' : (N : ℝ) * v < n + 1 := Nat.lt_floor_add_one _
  have hct : ∀ x, ct a N w x u v = cnt a n x (u * w) := fun x =>
    ct_eq_cnt a N w x u v hv0.le hv1
  by_cases hnn : n0 ≤ n
  · have hnpos : (0 : ℝ) < n := by
      have : 1 ≤ n := hn0.trans hnn
      exact_mod_cast this
    have hD := hreg n hnn (n * u * w) (by positivity) (by
      have h1 : (n : ℝ) ≤ N := by nlinarith
      have h2 : (n : ℝ) * u ≤ N := by nlinarith
      have h3 : (n : ℝ) * u * w ≤ N * w := mul_le_mul_of_nonneg_right h2 hw0
      linarith)
    have hDn : (n : ℝ) * u * w / n = u * w := by field_simp
    rw [hDn] at hD
    have hL := hyp_lint a n (u * w) _ B hD
    calc ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal |(ct a N w x u v : ℝ) - L * u * v|
        ≤ ∫⁻ x in Ioc (0 : ℝ) 1, (ENNReal.ofReal |(cnt a n x (u * w) : ℝ) - n * u * w| +
            ENNReal.ofReal w) := by
          refine lintegral_mono fun x => ?_
          rw [hct x, ← ENNReal.ofReal_add (abs_nonneg _) hw0]
          refine ENNReal.ofReal_le_ofReal ?_
          have e : (cnt a n x (u * w) : ℝ) - L * u * v =
              ((cnt a n x (u * w) : ℝ) - n * u * w) + u * w * (n - N * v) := by
            rw [← hwN]; ring
          rw [e]
          refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
          have h1 : 0 ≤ u * w := by positivity
          rw [abs_le]
          constructor
          · nlinarith [mul_le_mul_of_nonneg_left (le_of_lt (by linarith : (N : ℝ) * v - n < 1)) h1,
              mul_le_mul_of_nonneg_right hu1 hw0]
          · nlinarith [mul_nonneg h1 (by linarith : (0 : ℝ) ≤ N * v - n)]
      _ = (∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal |(cnt a n x (u * w) : ℝ) - n * u * w|) +
            ENNReal.ofReal w := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, vol1, mul_one]
      _ ≤ ENNReal.ofReal B + ENNReal.ofReal w := add_le_add hL le_rfl
      _ = ENNReal.ofReal (B + w) := (ENNReal.ofReal_add hB hw0).symm
      _ ≤ _ := le_self_add
  · push Not at hnn
    have hvn : v ∈ Iio ((n0 : ℝ) / N) := by
      rw [mem_Iio, lt_div_iff₀ hNr]
      have : (n : ℝ) + 1 ≤ n0 := by exact_mod_cast hnn
      linarith
    rw [indicator_of_mem hvn]
    refine le_trans ?_ le_add_self
    calc ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal |(ct a N w x u v : ℝ) - L * u * v|
        ≤ ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (n0 + L) := by
          refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
          rw [hct x]
          have h0 : (0 : ℝ) ≤ cnt a n x (u * w) := Nat.cast_nonneg _
          have h1 := cnt_le a n x (u * w)
          have h2 : (n : ℝ) ≤ n0 := by exact_mod_cast hnn.le
          have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
          have h3 : 0 ≤ (L : ℝ) * u * v := by positivity
          have h4 : (L : ℝ) * u * v ≤ L := by
            have : u * v ≤ 1 := by nlinarith
            nlinarith
          rw [abs_le]
          constructor <;> linarith
      _ = ENNReal.ofReal (n0 + L) := by rw [setLIntegral_const, vol1, mul_one]

lemma outer_bound (a : ℕ → ℝ) (N L n0 : ℕ) (B S : ℝ) (hN : 0 < N) (hn0 : 1 ≤ n0) (hB : 0 ≤ B)
    (hLS : (L : ℝ) ≤ S)
    (hreg : ∀ n ≥ n0, ∀ D : ℝ, 0 ≤ D → D ≤ S →
      ∫ x in (0 : ℝ)..1, |(cnt a n x (D / n) : ℝ) - D| ≤ B) :
    ∫⁻ u in Ioc (0 : ℝ) 1, ∫⁻ v in Ioc (0 : ℝ) 1, ∫⁻ x in Ioc (0 : ℝ) 1,
        ENNReal.ofReal |(ct a N ((L : ℝ) / N) x u v : ℝ) - L * u * v| ≤
      ENNReal.ofReal (B + L / N) + ENNReal.ofReal (n0 + L) * ENNReal.ofReal (n0 / N) := by
  have hc : ∀ u : ℝ, ∫⁻ v in Ioc (0 : ℝ) 1, (ENNReal.ofReal (B + L / N) +
      (Iio ((n0 : ℝ) / N)).indicator (fun _ => ENNReal.ofReal (n0 + L)) v) =
      ENNReal.ofReal (B + L / N) +
        ENNReal.ofReal (n0 + L) * volume.restrict (Ioc (0 : ℝ) 1) (Iio ((n0 : ℝ) / N)) := by
    intro u
    rw [lintegral_add_left measurable_const, setLIntegral_const, vol1, mul_one,
      lintegral_indicator_const measurableSet_Iio]
  have hm : volume.restrict (Ioc (0 : ℝ) 1) (Iio ((n0 : ℝ) / N)) ≤ ENNReal.ofReal (n0 / N) := by
    rw [Measure.restrict_apply measurableSet_Iio]
    calc volume (Iio ((n0 : ℝ) / N) ∩ Ioc 0 1) ≤ volume (Ioc (0 : ℝ) (n0 / N)) :=
          measure_mono fun y hy => ⟨hy.2.1, le_of_lt hy.1⟩
      _ = ENNReal.ofReal (n0 / N) := by rw [Real.volume_Ioc, sub_zero]
  calc ∫⁻ u in Ioc (0 : ℝ) 1, ∫⁻ v in Ioc (0 : ℝ) 1, ∫⁻ x in Ioc (0 : ℝ) 1,
        ENNReal.ofReal |(ct a N ((L : ℝ) / N) x u v : ℝ) - L * u * v|
      ≤ ∫⁻ u in Ioc (0 : ℝ) 1, ∫⁻ v in Ioc (0 : ℝ) 1, (ENNReal.ofReal (B + L / N) +
          (Iio ((n0 : ℝ) / N)).indicator (fun _ => ENNReal.ofReal (n0 + L)) v) :=
        setLIntegral_mono' measurableSet_Ioc fun u hu => setLIntegral_mono' measurableSet_Ioc
          fun v hv => inner_bound a N L n0 B S hN hn0 hB hLS hreg u v hu hv
    _ = ENNReal.ofReal (B + L / N) +
          ENNReal.ofReal (n0 + L) * volume.restrict (Ioc (0 : ℝ) 1) (Iio ((n0 : ℝ) / N)) := by
        rw [lintegral_congr fun u => hc u, setLIntegral_const, vol1, mul_one]
    _ ≤ _ := by gcongr

theorem solution : L72 := by
  intro a ha B S hB hS hBL hev
  obtain ⟨n1, hn1⟩ := eventually_atTop.mp hev
  set n0 := n1 + 1 with hn0d
  have hn0 : 1 ≤ n0 := by omega
  have hreg : ∀ n ≥ n0, ∀ D : ℝ, 0 ≤ D → D ≤ S →
      ∫ x in (0 : ℝ)..1, |(cnt a n x (D / n) : ℝ) - D| ≤ B := fun n hn => hn1 n (by omega)
  set L := ⌊S⌋₊ with hLd
  have hLS : (L : ℝ) ≤ S := Nat.floor_le (by linarith)
  have hB0 : 0 ≤ B := by linarith
  set K := L + (n0 + L) * n0 with hKd
  set N := n0 + 4 * K + 1 with hNd
  have hN : 0 < N := by omega
  have hNn0 : n0 ≤ N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hLpos : (0 : ℝ) < L := by linarith
  set w : ℝ := L / N with hw
  have hw0 : 0 < w := by positivity
  have hsmall : (L : ℝ) / N + (n0 + L) * (n0 / N) < 1 / 2 := by
    have h4 : (4 * K : ℝ) < N := by exact_mod_cast (by omega : 4 * K < N)
    have hK : (K : ℝ) = L + (n0 + L) * n0 := by rw [hKd]; push_cast; ring
    have e : (L : ℝ) / N + (n0 + L) * (n0 / N) = K / N := by rw [hK]; field_simp
    rw [e, div_lt_iff₀ hNr]
    linarith
  
  have hM : ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal |(cnt a N x w : ℝ) - L| ≤ ENNReal.ofReal B :=
    hyp_lint a N w L B (hreg N hNn0 L (Nat.cast_nonneg _) hLS)
  have hMmeas : Measurable fun x => ENNReal.ofReal (3 / 2 * |(cnt a N x w : ℝ) - L|) :=
    ENNReal.measurable_ofReal.comp
      ((((meas_cnt a N w).sub measurable_const).abs).const_mul _)
  have hk : Measurable fun p : (ℝ × ℝ) × ℝ =>
      ENNReal.ofReal |(ct a N w p.1.1 p.1.2 p.2 : ℝ) - L * p.1.2 * p.2| :=
    ENNReal.measurable_ofReal.comp
      (((meas_ct a N w).sub ((measurable_const.mul measurable_fst.snd).mul measurable_snd)).abs)
  have hswap : (∫⁻ x in Ioc (0 : ℝ) 1, ∫⁻ u in Ioc (0 : ℝ) 1, ∫⁻ v in Ioc (0 : ℝ) 1,
      ENNReal.ofReal |(ct a N w x u v : ℝ) - L * u * v|) =
      ∫⁻ u in Ioc (0 : ℝ) 1, ∫⁻ v in Ioc (0 : ℝ) 1, ∫⁻ x in Ioc (0 : ℝ) 1,
      ENNReal.ofReal |(ct a N w x u v : ℝ) - L * u * v| := swap3 _ hk _
  have hH : (∫⁻ x in Ioc (0 : ℝ) 1, ∫⁻ u in Ioc (0 : ℝ) 1, ∫⁻ v in Ioc (0 : ℝ) 1,
      ENNReal.ofReal |(ct a N w x u v : ℝ) - L * u * v|) ≤
      ENNReal.ofReal (B + L / N) + ENNReal.ofReal (n0 + L) * ENNReal.ofReal (n0 / N) := by
    rw [hswap]; exact outer_bound a N L n0 B S hN hn0 hB0 hLS hreg
  have htotal : ∫⁻ x in Ioc (0 : ℝ) 1, ((∫⁻ u in Ioc (0 : ℝ) 1, ∫⁻ v in Ioc (0 : ℝ) 1,
      ENNReal.ofReal |(ct a N w x u v : ℝ) - L * u * v|) +
      ENNReal.ofReal (3 / 2 * |(cnt a N x w : ℝ) - L|)) < ENNReal.ofReal (3 * B) := by
    rw [lintegral_add_right _ hMmeas]
    have e2 : ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (3 / 2 * |(cnt a N x w : ℝ) - L|) =
        ENNReal.ofReal (3 / 2) *
          ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal |(cnt a N x w : ℝ) - L| := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun x => ENNReal.ofReal_mul (by norm_num)
    rw [e2]
    calc _ ≤ ENNReal.ofReal (B + L / N) + ENNReal.ofReal (n0 + L) * ENNReal.ofReal (n0 / N) +
          ENNReal.ofReal (3 / 2) * ENNReal.ofReal B := add_le_add hH (by gcongr)
      _ = ENNReal.ofReal (B + L / N + (n0 + L) * (n0 / N) + 3 / 2 * B) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ < ENNReal.ofReal (3 * B) := by
          rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
          linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, (∫⁻ u in Ioc (0 : ℝ) 1, ∫⁻ v in Ioc (0 : ℝ) 1,
      ENNReal.ofReal |(ct a N w x u v : ℝ) - L * u * v|) +
      ENNReal.ofReal (3 / 2 * |(cnt a N x w : ℝ) - L|) < ENNReal.ofReal (3 * B) := by
    by_contra hcon
    push Not at hcon
    have : ENNReal.ofReal (3 * B) ≤ ∫⁻ x in Ioc (0 : ℝ) 1, ((∫⁻ u in Ioc (0 : ℝ) 1,
        ∫⁻ v in Ioc (0 : ℝ) 1, ENNReal.ofReal |(ct a N w x u v : ℝ) - L * u * v|) +
        ENNReal.ofReal (3 / 2 * |(cnt a N x w : ℝ) - L|)) := by
      calc ENNReal.ofReal (3 * B) = ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (3 * B) := by
            rw [setLIntegral_const, vol1, mul_one]
        _ ≤ _ := lintegral_mono hcon
    exact absurd (this.trans_lt htotal) (lt_irrefl _)
  
  have h1 : ENNReal.ofReal (3 / 2 * |(cnt a N x w : ℝ) - L|) < ENNReal.ofReal (3 * B) :=
    lt_of_le_of_lt le_add_self hx
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h1
  have hF : ∫⁻ u in Ioc (0 : ℝ) 1, ∫⁻ v in Ioc (0 : ℝ) 1,
      ENNReal.ofReal |disc (PP a N w x) u v| ≤
      (∫⁻ u in Ioc (0 : ℝ) 1, ∫⁻ v in Ioc (0 : ℝ) 1,
        ENNReal.ofReal |(ct a N w x u v : ℝ) - L * u * v|) +
        ENNReal.ofReal |(cnt a N x w : ℝ) - L| := by
    calc _ ≤ ∫⁻ u in Ioc (0 : ℝ) 1, ∫⁻ v in Ioc (0 : ℝ) 1,
          (ENNReal.ofReal |(ct a N w x u v : ℝ) - L * u * v| +
            ENNReal.ofReal |(cnt a N x w : ℝ) - L|) := by
          refine setLIntegral_mono' measurableSet_Ioc fun u hu => setLIntegral_mono'
            measurableSet_Ioc fun v hv => ?_
          rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
            disc_eq a N w x u v hN hw0 hu.2]
          refine ENNReal.ofReal_le_ofReal ?_
          have e : (ct a N w x u v : ℝ) - cnt a N x w * u * v =
              ((ct a N w x u v : ℝ) - L * u * v) + (L - cnt a N x w) * (u * v) := by ring
          rw [e]
          refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
          rw [abs_mul, abs_sub_comm]
          have huv0 : 0 ≤ u * v := mul_nonneg hu.1.le hv.1.le
          have huv : |u * v| ≤ 1 := by
            rw [abs_of_nonneg huv0]; nlinarith [hu.1, hu.2, hv.1, hv.2]
          calc |(cnt a N x w : ℝ) - L| * |u * v| ≤ |(cnt a N x w : ℝ) - L| * 1 :=
                mul_le_mul_of_nonneg_left huv (abs_nonneg _)
            _ = _ := mul_one _
      _ = _ := by
          have hin : ∀ u : ℝ, ∫⁻ v in Ioc (0 : ℝ) 1,
              (ENNReal.ofReal |(ct a N w x u v : ℝ) - L * u * v| +
                ENNReal.ofReal |(cnt a N x w : ℝ) - L|) =
              (∫⁻ v in Ioc (0 : ℝ) 1, ENNReal.ofReal |(ct a N w x u v : ℝ) - L * u * v|) +
                ENNReal.ofReal |(cnt a N x w : ℝ) - L| := by
            intro u
            rw [lintegral_add_right _ measurable_const, setLIntegral_const, vol1, mul_one]
          simp_rw [hin]
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, vol1, mul_one]
  have hF2 : ∫⁻ u in Ioc (0 : ℝ) 1, ∫⁻ v in Ioc (0 : ℝ) 1,
      ENNReal.ofReal |disc (PP a N w x) u v| < ENNReal.ofReal (3 * B) := by
    refine lt_of_le_of_lt (hF.trans ?_) hx
    gcongr
    linarith [abs_nonneg ((cnt a N x w : ℝ) - L)]
  refine ⟨PP a N w x, PP_mem a N w x hN hw0, ?_, ?_⟩
  · rw [PP_card a N w x hN]
    have := (abs_lt.mp (by linarith : |(cnt a N x w : ℝ) - L| < 2 * B)).1
    have h4 : 4 * B ≤ (L : ℝ) := hBL
    linarith
  · have hne : ∫⁻ u in Ioc (0 : ℝ) 1, ∫⁻ v in Ioc (0 : ℝ) 1,
        ENNReal.ofReal |disc (PP a N w x) u v| ≠ ⊤ := (hF2.trans ENNReal.ofReal_lt_top).ne
    calc ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, |disc (PP a N w x) u v|
        ≤ (∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal
            (∫ v in (0 : ℝ)..1, |disc (PP a N w x) u v|)).toReal :=
          int_le_lint _ fun u =>
            intervalIntegral.integral_nonneg zero_le_one fun v _ => abs_nonneg _
      _ ≤ (∫⁻ u in Ioc (0 : ℝ) 1, ∫⁻ v in Ioc (0 : ℝ) 1,
            ENNReal.ofReal |disc (PP a N w x) u v|).toReal := by
          refine ENNReal.toReal_mono hne (lintegral_mono fun u => ?_)
          exact (ENNReal.ofReal_le_ofReal (int_le_lint _ fun v => abs_nonneg _)).trans
            ENNReal.ofReal_toReal_le
      _ ≤ 3 * B := ENNReal.toReal_le_of_le_ofReal (by positivity) hF2.le

end Lemma72

theorem reduce : H1 → OMA.R_Erdos1221_erdos_1221_parts_ii_R1.H2 := by
  rintro ⟨cH, hcH, hH⟩
  unfold OMA.R_Erdos1221_erdos_1221_parts_ii_R1.H2
  refine ⟨min (cH / 6) (1 / 8), lt_min (by positivity) (by norm_num), 16, ?_⟩
  intro S hS B hB a ha hreg
  have e : ∀ (n : ℕ) (x D : ℝ), (cnt a n x (D / n) : ℝ) =
      (((Finset.range n).filter
        (fun j => Int.fract (a j - x) ∈ Set.Ioc (0 : ℝ) (D / n))).card : ℝ) := by
    intro n x D
    simp only [cnt, Set.mem_Ioc]
  have hreg' : ∀ᶠ n : ℕ in atTop, ∀ D : ℝ, 0 ≤ D → D ≤ S →
      ∫ x in (0 : ℝ)..1, |(cnt a n x (D / n) : ℝ) - D| ≤ B := by
    filter_upwards [hreg] with n hn D h0 h1
    simp_rw [e]
    exact hn D h0 h1
  have hS0 : (0 : ℝ) < S := by linarith
  have hfl : S - 1 < (⌊S⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one S; linarith
  have hlogS : Real.log S ≤ S := (Real.log_le_sub_one_of_pos hS0).trans (by linarith)
  by_cases hc : 4 * B ≤ ⌊S⌋₊
  · obtain ⟨P, hP, hcard, hint⟩ := Lemma72.solution a ha B S hB (by linarith) hc hreg'
    have hS4 : S / 4 ≤ (P.card : ℝ) := by linarith
    have h2 : 2 ≤ P.card := by
      have : (2 : ℝ) ≤ P.card := by linarith
      exact_mod_cast this
    have hH' := hH P h2 hP
    have hlog : Real.log S / 2 ≤ Real.log P.card := by
      have h1 : Real.log (S / 4) ≤ Real.log P.card :=
        Real.log_le_log (by positivity) hS4
      have h3 : Real.log (S / 4) = Real.log S - Real.log 4 := Real.log_div hS0.ne' (by norm_num)
      have h4 : 2 * Real.log 4 ≤ Real.log S := by
        have h5 : Real.log (4 * 4) ≤ Real.log S := Real.log_le_log (by norm_num) (by linarith)
        rw [Real.log_mul (by norm_num) (by norm_num)] at h5
        linarith
      linarith
    have hsq : Real.sqrt (Real.log S) / 2 ≤ Real.sqrt (Real.log P.card) := by
      have hl0 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
      have e : Real.sqrt (Real.log S) / 2 = Real.sqrt (Real.log S / 4) := by
        rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4), show (4:ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [e]; exact Real.sqrt_le_sqrt (by linarith)
    have hsq0 : 0 ≤ Real.sqrt (Real.log S) := Real.sqrt_nonneg _
    calc min (cH / 6) (1 / 8) * Real.sqrt (Real.log S)
        ≤ cH / 6 * Real.sqrt (Real.log S) := mul_le_mul_of_nonneg_right (min_le_left _ _) hsq0
      _ = (cH / 3) * (Real.sqrt (Real.log S) / 2) := by ring
      _ ≤ (cH / 3) * Real.sqrt (Real.log P.card) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ ≤ (3 * B) / 3 := by linarith
      _ = B := by ring
  · push_neg at hc
    have hsq0 : 0 ≤ Real.sqrt (Real.log S) := Real.sqrt_nonneg _
    have hsqS : Real.sqrt (Real.log S) ≤ Real.sqrt S := Real.sqrt_le_sqrt hlogS
    have hsS : Real.sqrt S ≤ S / 2 := by
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    calc min (cH / 6) (1 / 8) * Real.sqrt (Real.log S)
        ≤ 1 / 8 * Real.sqrt (Real.log S) := mul_le_mul_of_nonneg_right (min_le_right _ _) hsq0
      _ ≤ B := by linarith
end E1221L72

theorem E1221ii_closed_H2 : OMA.R_Erdos1221_erdos_1221_parts_ii_R1.H2 := E1221L72.reduce Halasz.halasz
end

theorem E1221i_step_H3 : OMA.R_Erdos1221_erdos_1221_parts_i_R1.H3 :=
  E1221L72.Lemma72.solution

theorem Erdos1221.part_i :
    ∀ K : ℝ, ∀ᶠ r : ℕ in Filter.atTop, ENNReal.ofReal ((r : ℝ) + K) < Erdos1221.bigLambda r :=
  OMA.R_Erdos1221_erdos_1221_parts_i_R1.main E1221i_step_H1 E1221i_step_H2 E1221i_step_H3

theorem Erdos1221.part_ii :
    ∀ K : ℝ, ∀ᶠ r : ℕ in Filter.atTop, Erdos1221.smallLambda r < ENNReal.ofReal ((r : ℝ) - K) :=
  OMA.R_Erdos1221_erdos_1221_parts_ii_R1.main E1221ii_closed_H1 E1221ii_closed_H2

section

/-!
# Erdős Problem 1221, part iii: `r (μ_r - 1) → ∞`

The proof follows S. Korsky, A Resolution of the de Bruijn-Erdős Consecutive-Gap Problem (arXiv:2609.07196),
Theorem 1.1 (the ratio bound), Sections 2-5, specialised to one fixed constant `A`: with `A` fixed, two
applications of Korsky's Lemma 2.1 replace the scale chain of his Proposition 3.1, and the initial-segment
discrepancy input (his Theorem 4.1, after G. Larcher, arXiv:1407.2094) is replaced by the crude bound
`crude_discrepancy`, proved with Larcher's max-min splitting (his Lemma 2.1, after P. Liardet and
R. Tijdeman and G. Wagner) and a level-set count.

Formalization, November 27, 2026, for sobrien032: Gemini 4 Neon (extra-high effort) proved the crude
discrepancy bound, the localization (Korsky's Lemma 4.2) and the transfer; Claude Opus 5.5 proved the facts
about sorted points and their lifts, the passage from the ratio to span control, the terminal bounds, the
discrete averaging and Korsky's Lemma 2.1; Claude Fable 5.2 wrote the pen-and-paper proof of the route, which
Grok 4.7 and Claude Opus 5.5 refereed; the Lane B lead (Claude Opus 5.5) wrote the skeleton and the assembly.
-/

open Filter

namespace Erdos1221Ratio

/- ## Definitions -/

/-- The counting error of the first `j` points of the list `z` at `x`:
`#{i < j : z i ≤ x} - j * x`. -/
noncomputable def prefixErr {N : ℕ} (z : Fin N → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  ((Finset.univ.filter (fun i : Fin N => (i : ℕ) < j ∧ z i ≤ x)).card : ℝ) - (j : ℝ) * x

/-- The lifted sorted points on the line: `liftPt a n j = sortedPoint a n (j mod n) + ⌊j / n⌋` for
`j : ℤ` (junk value `0` when `n = 0`). On natural numbers it agrees with `Erdos1221.unrolled`. -/
noncomputable def liftPt (a : ℕ → ℝ) (n : ℕ) (j : ℤ) : ℝ :=
  if h : 0 < n then
    Erdos1221.sortedPoint a n ⟨(j % (n : ℤ)).toNat % n, Nat.mod_lt _ h⟩ + ((j / (n : ℤ) : ℤ) : ℝ)
  else 0

/-- The number of the first `n` points of `a` in the arc `(x, x + lam]` of the circle
(meaningful for `0 ≤ lam < 1`). -/
noncomputable def arcCount (a : ℕ → ℝ) (n : ℕ) (x lam : ℝ) : ℕ :=
  ((Finset.range n).filter (fun k => Int.fract (a k - x) ∈ Set.Ioc (0 : ℝ) lam)).card

/-- Korsky's hypothesis (2.1) at the real time `t`: with `n = ⌊t⌋`, every `r`-span of the first `n`
points lies in `[(r - α) / t, (r + β) / t]` for some `α, β ≥ 0` with `α + β ≤ A`. -/
def SpanControl (a : ℕ → ℝ) (r : ℕ) (A t : ℝ) : Prop :=
  ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β ≤ A ∧
    ∀ i < ⌊t⌋₊, ((r : ℝ) - α) / t ≤ Erdos1221.rSpan a ⌊t⌋₊ r i ∧
      Erdos1221.rSpan a ⌊t⌋₊ r i ≤ ((r : ℝ) + β) / t

/-- Short-interval counting control (Korsky (4.1)) at the integer time `n`: every arc of length
`D / n` with `0 ≤ D ≤ S` holds `D` of the first `n` points, up to an error `B`. -/
def CountControl (a : ℕ → ℝ) (B S : ℝ) (n : ℕ) : Prop :=
  ∀ x D : ℝ, 0 ≤ D → D ≤ S → |(arcCount a n x (D / n) : ℝ) - D| ≤ B

/- ## P: lifted points, arcs and spans (builder: infrastructure) -/

section Infrastructure

variable (a : ℕ → ℝ)

/- Helpers for P1: the sorted points, and the decomposition `j = i + q * n`. -/

theorem sortedPoint_apply (n : ℕ) (i : Fin n) :
    Erdos1221.sortedPoint a n i =
      Int.fract (a ((Tuple.sort (Erdos1221.pts a n) i : Fin n) : ℕ)) := rfl

theorem sortedPoint_mem_Ico (n : ℕ) (i : Fin n) :
    Erdos1221.sortedPoint a n i ∈ Set.Ico (0 : ℝ) 1 := by
  rw [sortedPoint_apply]
  exact Set.mem_Ico.2 ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem sortedPoint_strictMono (ha : Function.Injective fun k => Int.fract (a k)) (n : ℕ) :
    StrictMono (Erdos1221.sortedPoint a n) := by
  refine (Tuple.monotone_sort (Erdos1221.pts a n)).strictMono_of_injective ?_
  intro i j hij
  have h1 : ((Tuple.sort (Erdos1221.pts a n) i : Fin n) : ℕ) =
      ((Tuple.sort (Erdos1221.pts a n) j : Fin n) : ℕ) := ha hij
  exact (Tuple.sort (Erdos1221.pts a n)).injective (Fin.ext h1)

theorem sortedPoint_symm {n : ℕ} (k : ℕ) (hk : k < n) :
    Erdos1221.sortedPoint a n ((Tuple.sort (Erdos1221.pts a n)).symm ⟨k, hk⟩) =
      Int.fract (a k) := by
  rw [sortedPoint_apply, Equiv.apply_symm_apply]

theorem liftPt_of_pos {n : ℕ} (hn : 0 < n) (j : ℤ) :
    liftPt a n j = Erdos1221.sortedPoint a n ⟨(j % (n : ℤ)).toNat % n, Nat.mod_lt _ hn⟩ +
      ((j / (n : ℤ) : ℤ) : ℝ) := by
  unfold liftPt
  rw [dif_pos hn]

theorem liftPt_decomp {n : ℕ} (hn : 0 < n) (i : ℕ) (hi : i < n) (q : ℤ) :
    liftPt a n ((i : ℤ) + q * n) = Erdos1221.sortedPoint a n ⟨i, hi⟩ + q := by
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have h0 : (0 : ℤ) ≤ i := by omega
  have h1 : (i : ℤ) < n := by exact_mod_cast hi
  have hmod : ((i : ℤ) + q * n) % (n : ℤ) = i := by
    rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 h1]
  have hdiv : ((i : ℤ) + q * n) / (n : ℤ) = q := by
    rw [Int.add_mul_ediv_right _ _ hn', Int.ediv_eq_zero_of_lt h0 h1, zero_add]
  have hidx : (⟨(((i : ℤ) + q * n) % (n : ℤ)).toNat % n, Nat.mod_lt _ hn⟩ : Fin n) =
      ⟨i, hi⟩ := by
    apply Fin.ext
    show (((i : ℤ) + q * n) % (n : ℤ)).toNat % n = i
    rw [hmod, Int.toNat_natCast, Nat.mod_eq_of_lt hi]
  rw [liftPt_of_pos a hn, hidx, hdiv]

theorem exists_nat_lt_add_mul {n : ℕ} (hn : 0 < n) (j : ℤ) :
    ∃ i : ℕ, ∃ _ : i < n, ∃ q : ℤ, j = (i : ℤ) + q * n := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have h0 : 0 ≤ j % (n : ℤ) := Int.emod_nonneg j hn'.ne'
  have h1 : j % (n : ℤ) < n := Int.emod_lt_of_pos j hn'
  refine ⟨(j % (n : ℤ)).toNat, (Int.toNat_lt h0).2 h1, j / n, ?_⟩
  rw [Int.toNat_of_nonneg h0, Int.emod_add_ediv_mul]

theorem liftPt_add_mul {n : ℕ} (hn : 0 < n) (j q : ℤ) :
    liftPt a n (j + q * n) = liftPt a n j + q := by
  obtain ⟨i, hi, p, rfl⟩ := exists_nat_lt_add_mul hn j
  have e : (i : ℤ) + p * n + q * n = i + (p + q) * n := by ring
  rw [e, liftPt_decomp a hn i hi, liftPt_decomp a hn i hi]
  push_cast
  ring

/-- P1a. -/
theorem liftPt_natCast (n j : ℕ) : liftPt a n (j : ℤ) = Erdos1221.unrolled a n j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [liftPt, Erdos1221.unrolled]
  · have e : (j : ℤ) = ((j % n : ℕ) : ℤ) + ((j / n : ℕ) : ℤ) * n := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div']
    rw [e, liftPt_decomp a hn _ (Nat.mod_lt j hn), Erdos1221.unrolled, dif_pos hn,
      Int.cast_natCast]

/-- P1b. -/
theorem liftPt_add_period {n : ℕ} (hn : 0 < n) (j : ℤ) :
    liftPt a n (j + n) = liftPt a n j + 1 := by
  have h := liftPt_add_mul a hn j 1
  rwa [one_mul, Int.cast_one] at h

/-- P1c. -/
theorem liftPt_strictMono (ha : Function.Injective fun k => Int.fract (a k)) {n : ℕ}
    (hn : 0 < n) : StrictMono (liftPt a n) := by
  apply strictMono_int_of_lt_succ
  intro j
  obtain ⟨i, hi, q, rfl⟩ := exists_nat_lt_add_mul hn j
  rcases Nat.lt_or_ge (i + 1) n with h | h
  · have e : (i : ℤ) + q * n + 1 = ((i + 1 : ℕ) : ℤ) + q * n := by push_cast; ring
    rw [e, liftPt_decomp a hn i hi, liftPt_decomp a hn (i + 1) h]
    have hlt : Erdos1221.sortedPoint a n ⟨i, hi⟩ < Erdos1221.sortedPoint a n ⟨i + 1, h⟩ :=
      sortedPoint_strictMono a ha n (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))
    linarith
  · have hi' : (i : ℤ) + 1 = n := by exact_mod_cast (show i + 1 = n by omega)
    have e : (i : ℤ) + q * n + 1 = ((0 : ℕ) : ℤ) + (q + 1) * n := by
      push_cast
      linear_combination hi'
    rw [e, liftPt_decomp a hn i hi, liftPt_decomp a hn 0 hn]
    have h1 := (sortedPoint_mem_Ico a n ⟨i, hi⟩).2
    have h2 := (sortedPoint_mem_Ico a n ⟨0, hn⟩).1
    push_cast
    linarith

/-- P1d: the integer part of a lifted point. -/
theorem floor_liftPt {n : ℕ} (hn : 0 < n) (j : ℤ) : ⌊liftPt a n j⌋ = j / (n : ℤ) := by
  rw [liftPt_of_pos a hn, Int.floor_add_intCast,
    Int.floor_eq_zero_iff.2 (sortedPoint_mem_Ico a n _), zero_add]

/-- P1e: every lifted point is a point of the sequence, read modulo `1`. -/
theorem exists_fract_liftPt {n : ℕ} (hn : 0 < n) (j : ℤ) :
    ∃ k < n, Int.fract (liftPt a n j) = Int.fract (a k) := by
  rw [liftPt_of_pos a hn, Int.fract_add_intCast, sortedPoint_apply, Int.fract_fract]
  exact ⟨_, Fin.is_lt _, rfl⟩

/-- P1f: every one of the first `n` points is a lifted point with index in `[0, n)`. -/
theorem exists_liftPt_eq_fract {n : ℕ} (k : ℕ) (hk : k < n) :
    ∃ j : ℤ, 0 ≤ j ∧ j < n ∧ liftPt a n j = Int.fract (a k) := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le k) hk
  obtain ⟨i, hi⟩ : ∃ i : Fin n, Erdos1221.sortedPoint a n i = Int.fract (a k) :=
    ⟨_, sortedPoint_symm a k hk⟩
  refine ⟨((i : ℕ) : ℤ), by omega, by exact_mod_cast i.is_lt, ?_⟩
  have e := liftPt_decomp a hn (i : ℕ) i.is_lt 0
  simp only [zero_mul, add_zero, Int.cast_zero, Fin.eta] at e
  rw [e, hi]

theorem exists_liftPt_eq_of_fract {n : ℕ} (k : ℕ) (hk : k < n) (y : ℝ)
    (hy : Int.fract y = Int.fract (a k)) : ∃ j : ℤ, liftPt a n j = y := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le k) hk
  obtain ⟨j₀, -, -, hj₀⟩ := exists_liftPt_eq_fract a k hk
  exact ⟨j₀ + ⌊y⌋ * n, by rw [liftPt_add_mul a hn, hj₀, ← hy, Int.fract_add_floor]⟩

/-- P2: arc counts are counts of lifted points. -/
theorem arcCount_eq_ncard (ha : Function.Injective fun k => Int.fract (a k)) {n : ℕ}
    (hn : 0 < n) (x lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    arcCount a n x lam = Set.ncard {j : ℤ | x < liftPt a n j ∧ liftPt a n j ≤ x + lam} := by
  have hS : arcCount a n x lam =
      Set.ncard {k : ℕ | k < n ∧ Int.fract (a k - x) ∈ Set.Ioc (0 : ℝ) lam} := by
    rw [arcCount, ← Set.ncard_coe_finset]
    congr 1
    ext k
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
  have hex : ∀ k ∈ {k : ℕ | k < n ∧ Int.fract (a k - x) ∈ Set.Ioc (0 : ℝ) lam},
      ∃ j : ℤ, liftPt a n j = x + Int.fract (a k - x) := by
    intro k hk
    refine exists_liftPt_eq_of_fract a k hk.1 _ ?_
    rw [Int.fract_eq_fract]
    refine ⟨-⌊a k - x⌋, ?_⟩
    have h1 := Int.floor_add_fract (a k - x)
    push_cast
    linarith
  rw [hS]
  refine Set.ncard_congr (fun k hk => Classical.choose (hex k hk)) ?_ ?_ ?_
  · intro k hk
    have hspec := Classical.choose_spec (hex k hk)
    have h2 : Int.fract (a k - x) ∈ Set.Ioc (0 : ℝ) lam := hk.2
    show x < liftPt a n (Classical.choose (hex k hk)) ∧
      liftPt a n (Classical.choose (hex k hk)) ≤ x + lam
    rw [hspec]
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  · intro k k' hk hk' hkk'
    have hkk'' : Classical.choose (hex k hk) = Classical.choose (hex k' hk') := hkk'
    have e1 := Classical.choose_spec (hex k hk)
    have e2 := Classical.choose_spec (hex k' hk')
    rw [hkk''] at e1
    have h3 : Int.fract (a k - x) = Int.fract (a k' - x) := by linarith
    rw [Int.fract_eq_fract] at h3
    obtain ⟨z, hz⟩ := h3
    have h4 : Int.fract (a k) = Int.fract (a k') := Int.fract_eq_fract.2 ⟨z, by linarith⟩
    exact ha h4
  · intro j hj
    have hj' : x < liftPt a n j ∧ liftPt a n j ≤ x + lam := hj
    obtain ⟨k, hk, hfr⟩ := exists_fract_liftPt a hn j
    have hfx : Int.fract (a k - x) = liftPt a n j - x := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith [hj'.1], by linarith [hj'.2], ?_⟩
      rw [Int.fract_eq_fract] at hfr
      obtain ⟨z, hz⟩ := hfr
      exact ⟨-z, by push_cast; linarith⟩
    have hkS : k ∈ {k : ℕ | k < n ∧ Int.fract (a k - x) ∈ Set.Ioc (0 : ℝ) lam} :=
      ⟨hk, by rw [hfx]; exact ⟨by linarith [hj'.1], by linarith [hj'.2]⟩⟩
    refine ⟨k, hkS, ?_⟩
    show Classical.choose (hex k hkS) = j
    have e1 := Classical.choose_spec (hex k hkS)
    apply (liftPt_strictMono a ha hn).injective
    rw [e1, hfx]
    ring

/-- P3a. -/
theorem rSpan_eq_liftPt (n r i : ℕ) :
    Erdos1221.rSpan a n r i = liftPt a n ((i + r : ℕ) : ℤ) - liftPt a n (i : ℤ) := by
  rw [Erdos1221.rSpan, liftPt_natCast, liftPt_natCast]

/-- P3b: the spans of any length `L` sum to `L` over one period. -/
theorem sum_liftPt_span {n : ℕ} (hn : 0 < n) (j₀ : ℤ) (L : ℕ) :
    ∑ i ∈ Finset.range n, (liftPt a n (j₀ + i + L) - liftPt a n (j₀ + i)) = L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have step : ∀ i : ℕ, liftPt a n (j₀ + i + ((L + 1 : ℕ) : ℤ)) - liftPt a n (j₀ + i) =
        (liftPt a n (j₀ + L + ((i + 1 : ℕ) : ℤ)) - liftPt a n (j₀ + L + (i : ℤ))) +
        (liftPt a n (j₀ + i + L) - liftPt a n (j₀ + i)) := by
      intro i
      have e1 : j₀ + (i : ℤ) + ((L + 1 : ℕ) : ℤ) = j₀ + L + ((i + 1 : ℕ) : ℤ) := by
        push_cast
        ring
      have e2 : j₀ + (i : ℤ) + (L : ℤ) = j₀ + L + (i : ℤ) := by ring
      rw [e1, e2]
      ring
    have tel : ∑ i ∈ Finset.range n, (liftPt a n (j₀ + L + ((i + 1 : ℕ) : ℤ)) -
        liftPt a n (j₀ + L + (i : ℤ))) =
        liftPt a n (j₀ + L + (n : ℤ)) - liftPt a n (j₀ + L + ((0 : ℕ) : ℤ)) :=
      Finset.sum_range_sub (fun i : ℕ => liftPt a n (j₀ + L + (i : ℤ))) n
    rw [Finset.sum_congr rfl (fun i _ => step i), Finset.sum_add_distrib, ih, tel,
      Nat.cast_zero, add_zero, liftPt_add_period a hn]
    push_cast
    ring

/-- P3c. -/
theorem rSpan_le_maxSpan {n : ℕ} (r : ℕ) {i : ℕ} (hi : i < n) :
    Erdos1221.rSpan a n r i ≤ Erdos1221.maxSpan a n r := by
  exact le_ciSup (f := fun j : Fin n => Erdos1221.rSpan a n r j) (Set.finite_range _).bddAbove
    ⟨i, hi⟩

/-- P3c'. -/
theorem minSpan_le_rSpan {n : ℕ} (r : ℕ) {i : ℕ} (hi : i < n) :
    Erdos1221.minSpan a n r ≤ Erdos1221.rSpan a n r i := by
  exact ciInf_le (f := fun j : Fin n => Erdos1221.rSpan a n r j) (Set.finite_range _).bddBelow
    ⟨i, hi⟩

/-- P3c''. -/
theorem exists_rSpan_eq_maxSpan {n : ℕ} (hn : 0 < n) (r : ℕ) :
    ∃ i < n, Erdos1221.rSpan a n r i = Erdos1221.maxSpan a n r := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun j : Fin n => Erdos1221.rSpan a n r j)
  exact ⟨i, i.is_lt, hi⟩

/-- P3c'''. -/
theorem exists_rSpan_eq_minSpan {n : ℕ} (hn : 0 < n) (r : ℕ) :
    ∃ i < n, Erdos1221.rSpan a n r i = Erdos1221.minSpan a n r := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun j : Fin n => Erdos1221.rSpan a n r j)
  exact ⟨i, i.is_lt, hi⟩

theorem sum_rSpan {n : ℕ} (hn : 0 < n) (r : ℕ) :
    ∑ i ∈ Finset.range n, Erdos1221.rSpan a n r i = r := by
  rw [← sum_liftPt_span a hn 0 r]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [rSpan_eq_liftPt, zero_add, Nat.cast_add]

/-- P3d: the average-span identity, lower half. -/
theorem mul_minSpan_le {n : ℕ} (hn : 0 < n) (r : ℕ) :
    (n : ℝ) * Erdos1221.minSpan a n r ≤ r := by
  have h := Finset.card_nsmul_le_sum (Finset.range n) (fun i => Erdos1221.rSpan a n r i)
    (Erdos1221.minSpan a n r) (fun i hi => minSpan_le_rSpan a r (Finset.mem_range.1 hi))
  rw [Finset.card_range, nsmul_eq_mul, sum_rSpan a hn r] at h
  exact h

/-- P3d': the average-span identity, upper half. -/
theorem le_mul_maxSpan {n : ℕ} (hn : 0 < n) (r : ℕ) :
    (r : ℝ) ≤ n * Erdos1221.maxSpan a n r := by
  have h := Finset.sum_le_card_nsmul (Finset.range n) (fun i => Erdos1221.rSpan a n r i)
    (Erdos1221.maxSpan a n r) (fun i hi => rSpan_le_maxSpan a r (Finset.mem_range.1 hi))
  rw [Finset.card_range, nsmul_eq_mul, sum_rSpan a hn r] at h
  exact h

/-- P3e. -/
theorem minSpan_pos (ha : Function.Injective fun k => Int.fract (a k)) {n r : ℕ} (hn : 0 < n)
    (hr : 0 < r) : 0 < Erdos1221.minSpan a n r := by
  obtain ⟨i, -, he⟩ := exists_rSpan_eq_minSpan a hn r
  rw [← he, rSpan_eq_liftPt, sub_pos]
  apply liftPt_strictMono a ha hn
  push_cast
  omega

/-- P4: nestedness of the point sets. -/
theorem exists_liftPt_eq_of_le {n n' : ℕ} (hn : 0 < n) (hnn' : n ≤ n') (j : ℤ) :
    ∃ j' : ℤ, liftPt a n' j' = liftPt a n j := by
  obtain ⟨k, hk, hfr⟩ := exists_fract_liftPt a hn j
  exact exists_liftPt_eq_of_fract a k (lt_of_lt_of_le hk hnn') _ hfr

/-- P5a: span bounds at the `n` base indices hold at every integer index. -/
theorem liftPt_span_bounds {n : ℕ} (hn : 0 < n) (r : ℕ) (lo hi : ℝ)
    (h : ∀ i < n, lo ≤ Erdos1221.rSpan a n r i ∧ Erdos1221.rSpan a n r i ≤ hi) (j : ℤ) :
    lo ≤ liftPt a n (j + r) - liftPt a n j ∧ liftPt a n (j + r) - liftPt a n j ≤ hi := by
  obtain ⟨i, hi', q, rfl⟩ := exists_nat_lt_add_mul hn j
  have e1 : (i : ℤ) + q * n + r = ((i + r : ℕ) : ℤ) + q * n := by push_cast; ring
  have e2 : liftPt a n ((i : ℤ) + q * n + r) - liftPt a n ((i : ℤ) + q * n) =
      Erdos1221.rSpan a n r i := by
    rw [e1, liftPt_add_mul a hn, liftPt_add_mul a hn, rSpan_eq_liftPt]
    ring
  rw [e2]
  exact h i hi'

/-- P5b: `k` consecutive `r`-spans. -/
theorem liftPt_mul_span_bounds {n : ℕ} (hn : 0 < n) (r k : ℕ) (lo hi : ℝ)
    (h : ∀ i < n, lo ≤ Erdos1221.rSpan a n r i ∧ Erdos1221.rSpan a n r i ≤ hi) (j : ℤ) :
    (k : ℝ) * lo ≤ liftPt a n (j + ((k * r : ℕ) : ℤ)) - liftPt a n j ∧
      liftPt a n (j + ((k * r : ℕ) : ℤ)) - liftPt a n j ≤ (k : ℝ) * hi := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hb := liftPt_span_bounds a hn r lo hi h (j + ((k * r : ℕ) : ℤ))
    have e : j + (((k + 1) * r : ℕ) : ℤ) = j + ((k * r : ℕ) : ℤ) + r := by
      push_cast
      ring
    rw [e, Nat.cast_succ]
    constructor
    · linarith [ih.1, hb.1]
    · linarith [ih.2, hb.2]

end Infrastructure

/- ## P6: lifted counts (gate proof, section 2.6) -/

section Counting

variable (a : ℕ → ℝ)

/-- P1g: every integer translate of one of the first `n` points is a lifted point. -/
theorem exists_liftPt_eq_fract_add {n : ℕ} (k : ℕ) (hk : k < n) (e : ℤ) :
    ∃ j : ℤ, liftPt a n j = Int.fract (a k) + e := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le k) hk
  obtain ⟨j₁, -, -, hj₁⟩ := exists_liftPt_eq_fract a k hk
  exact ⟨j₁ + e * n, by rw [liftPt_add_mul a hn, hj₁]⟩

/-- P6a: the lifted points in a bounded interval are finitely many. -/
theorem finite_liftPt_Ioc {n : ℕ} (hn : 0 < n) (x y : ℝ) :
    {j : ℤ | x < liftPt a n j ∧ liftPt a n j ≤ y}.Finite := by
  refine (Set.finite_Icc (⌊x⌋ * (n : ℤ)) ((⌊y⌋ + 1) * (n : ℤ))).subset ?_
  intro j hj
  obtain ⟨h1, h2⟩ := hj
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have e1 : ⌊x⌋ ≤ j / (n : ℤ) := by
    rw [← floor_liftPt a hn j]
    exact Int.floor_mono h1.le
  have e2 : j / (n : ℤ) ≤ ⌊y⌋ := by
    rw [← floor_liftPt a hn j]
    exact Int.floor_mono h2
  have hdiv := Int.emod_add_ediv_mul j n
  have h0 := Int.emod_nonneg j hn'.ne'
  have h3 := Int.emod_lt_of_pos j hn'
  have e3 : ⌊x⌋ * (n : ℤ) ≤ j / n * n := mul_le_mul_of_nonneg_right e1 hn'.le
  have e4 : j / (n : ℤ) * n ≤ ⌊y⌋ * n := mul_le_mul_of_nonneg_right e2 hn'.le
  rw [Set.mem_Icc]
  constructor
  · linarith
  · linarith

/-- P6b: lifted counts are additive over adjacent intervals. -/
theorem ncard_liftPt_Ioc_add {n : ℕ} (hn : 0 < n) {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    Set.ncard {j : ℤ | x < liftPt a n j ∧ liftPt a n j ≤ z} =
      Set.ncard {j : ℤ | x < liftPt a n j ∧ liftPt a n j ≤ y} +
        Set.ncard {j : ℤ | y < liftPt a n j ∧ liftPt a n j ≤ z} := by
  have hdisj : Disjoint {j : ℤ | x < liftPt a n j ∧ liftPt a n j ≤ y}
      {j : ℤ | y < liftPt a n j ∧ liftPt a n j ≤ z} := by
    rw [Set.disjoint_left]
    intro _ h1 h2
    exact absurd (lt_of_lt_of_le h2.1 h1.2) (lt_irrefl _)
  rw [← Set.ncard_union_eq hdisj (finite_liftPt_Ioc a hn x y) (finite_liftPt_Ioc a hn y z)]
  congr 1
  ext j
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h : liftPt a n j ≤ y
    · exact Or.inl ⟨h1, h⟩
    · exact Or.inr ⟨not_le.1 h, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, le_trans h2 hyz⟩
    · exact ⟨lt_of_le_of_lt hxy h1, h2⟩

/-- P6c: the last lifted point at or before `x`. -/
theorem exists_liftPt_le_lt {n : ℕ} (hn : 0 < n) (x : ℝ) :
    ∃ j : ℤ, liftPt a n j ≤ x ∧ x < liftPt a n (j + 1) := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hbdd : ∃ b : ℤ, ∀ z : ℤ, liftPt a n z ≤ x → z ≤ b := by
    refine ⟨(⌊x⌋ + 1) * n, fun z hz => ?_⟩
    have e1 : z / (n : ℤ) ≤ ⌊x⌋ := by
      rw [← floor_liftPt a hn z]
      exact Int.floor_mono hz
    have hdiv := Int.emod_add_ediv_mul z n
    have h3 := Int.emod_lt_of_pos z hn'
    have e2 : z / (n : ℤ) * n ≤ ⌊x⌋ * n := mul_le_mul_of_nonneg_right e1 hn'.le
    linarith
  have hinh : ∃ z : ℤ, liftPt a n z ≤ x := by
    refine ⟨(⌊x⌋ - 1) * n, ?_⟩
    have e := liftPt_decomp a hn 0 hn (⌊x⌋ - 1)
    rw [Nat.cast_zero, zero_add] at e
    rw [e]
    have h1 := (sortedPoint_mem_Ico a n ⟨0, hn⟩).2
    have h2 := Int.floor_le x
    push_cast
    linarith
  obtain ⟨j, hj, hmax⟩ := Int.exists_greatest_of_bdd hbdd hinh
  refine ⟨j, hj, ?_⟩
  by_contra hcon
  have := hmax (j + 1) (not_lt.1 hcon)
  omega

/-- The integers in `(j, j + m]` are `m` in number. -/
theorem ncard_Ioc_int (j : ℤ) (m : ℕ) : Set.ncard (Set.Ioc j (j + m)) = m := by
  rw [← Finset.coe_Ioc, Set.ncard_coe_finset, Int.card_Ioc]
  simp

/-- Lifted counts are monotone in the interval. -/
theorem ncard_liftPt_mono {n : ℕ} (hn : 0 < n) {x x' y y' : ℝ} (hx : x' ≤ x) (hy : y ≤ y') :
    Set.ncard {j : ℤ | x < liftPt a n j ∧ liftPt a n j ≤ y} ≤
      Set.ncard {j : ℤ | x' < liftPt a n j ∧ liftPt a n j ≤ y'} :=
  Set.ncard_le_ncard (fun j hj => ⟨lt_of_le_of_lt hx hj.1, le_trans hj.2 hy⟩)
    (finite_liftPt_Ioc a hn x' y')

end Counting

/- ## R0: from the ratio to span control -/

/-- R0 (Korsky, Section 5, first half): an eventual ratio bound `1 + C / r` with `C < A` gives
the span control (2.1) with constant `A` at every large real time. -/
theorem span_control_of_ratio (a : ℕ → ℝ) (ha : Function.Injective fun k => Int.fract (a k))
    (r : ℕ) (hr : 1 ≤ r) (A C : ℝ) (hC : 0 ≤ C) (hCA : C < A)
    (h : ∀ᶠ n : ℕ in atTop, Erdos1221.maxSpan a n r ≤ (1 + C / r) * Erdos1221.minSpan a n r) :
    ∀ᶠ t : ℝ in atTop, SpanControl a r A t := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 h
  have hAC : 0 < A - C := by linarith
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge ((r + C) / (A - C))
  refine Filter.eventually_atTop.2 ⟨((max (max N₀ N₂) 1 : ℕ) : ℝ), fun t ht => ?_⟩
  have ht0 : (0 : ℝ) ≤ t := le_trans (Nat.cast_nonneg _) ht
  have hNn : max (max N₀ N₂) 1 ≤ ⌊t⌋₊ := Nat.le_floor ht
  have hnt : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
  have htn : t < ⌊t⌋₊ + 1 := Nat.lt_floor_add_one t
  unfold SpanControl
  generalize ⌊t⌋₊ = n at hNn hnt htn ⊢
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hNn
  have hnN₀ : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNn
  have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNn
  have hnpos : 0 < n := by omega
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have htpos : 0 < t := by linarith
  have hratio := hN₀ n hnN₀
  have hm := minSpan_pos a ha hnpos (by omega : 0 < r)
  have hlo := mul_minSpan_le a hnpos r
  have hmM : Erdos1221.minSpan a n r ≤ Erdos1221.maxSpan a n r :=
    le_trans (minSpan_le_rSpan a r hnpos) (rSpan_le_maxSpan a r hnpos)
  have hM0 : 0 ≤ Erdos1221.maxSpan a n r := by linarith
  have h1 : (n : ℝ) * Erdos1221.maxSpan a n r ≤ n * Erdos1221.minSpan a n r + C := by
    have e1 : (n : ℝ) * Erdos1221.maxSpan a n r ≤
        n * ((1 + C / r) * Erdos1221.minSpan a n r) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    have e2 : C / r * (n * Erdos1221.minSpan a n r) ≤ C / r * r :=
      mul_le_mul_of_nonneg_left hlo (by positivity)
    have e3 : C / r * r = C := div_mul_cancel₀ C hr'.ne'
    have e4 : (n : ℝ) * ((1 + C / r) * Erdos1221.minSpan a n r) =
        n * Erdos1221.minSpan a n r + C / r * (n * Erdos1221.minSpan a n r) := by ring
    linarith
  have h2 : (r : ℝ) + C ≤ n * (A - C) := by
    have hN₂' : ((N₂ : ℕ) : ℝ) ≤ n := by exact_mod_cast hnN₂
    exact (div_le_iff₀ hAC).1 (le_trans hN₂ hN₂')
  have h3 : Erdos1221.maxSpan a n r ≤ A - C := by
    have e1 : (n : ℝ) * Erdos1221.maxSpan a n r ≤ n * (A - C) := by linarith
    exact le_of_mul_le_mul_left e1 (by positivity)
  have h4 : t * Erdos1221.maxSpan a n r ≤ (n + 1) * Erdos1221.maxSpan a n r :=
    mul_le_mul_of_nonneg_right htn.le hM0
  have h5 : (n : ℝ) * Erdos1221.maxSpan a n r ≤ t * Erdos1221.maxSpan a n r :=
    mul_le_mul_of_nonneg_right hnt hM0
  refine ⟨r - n * Erdos1221.minSpan a n r, t * Erdos1221.maxSpan a n r - r, by linarith,
    by linarith [le_mul_maxSpan a hnpos r], by linarith, fun i hi => ⟨?_, ?_⟩⟩
  · rw [div_le_iff₀ htpos]
    have hmi := minSpan_le_rSpan a r hi
    have e1 : (n : ℝ) * Erdos1221.minSpan a n r ≤ t * Erdos1221.minSpan a n r :=
      mul_le_mul_of_nonneg_right hnt hm.le
    have e2 : t * Erdos1221.minSpan a n r ≤ t * Erdos1221.rSpan a n r i :=
      mul_le_mul_of_nonneg_left hmi htpos.le
    linarith
  · rw [le_div_iff₀ htpos]
    have hiM := rSpan_le_maxSpan a r hi
    have e1 : Erdos1221.rSpan a n r i * t ≤ Erdos1221.maxSpan a n r * t :=
      mul_le_mul_of_nonneg_right hiM htpos.le
    linarith

/-- R0': the eventual ratio bound in `ℝ≥0∞` of hypothesis H2 (Korsky, Section 5, steps (b) and (c))
gives span control at every large real time. -/
theorem exists_spanControl_of_ennreal (a : ℕ → ℝ) (ha : Function.Injective fun k => Int.fract (a k))
    (r : ℕ) (hr : 1 ≤ r) (A C : ℝ) (hC : 0 ≤ C) (hCA : C < A)
    (h : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (Erdos1221.maxSpan a n r) /
        ENNReal.ofReal (Erdos1221.minSpan a n r) ≤ ENNReal.ofReal (1 + C / r)) :
    ∃ T : ℝ, ∀ s ≥ T, SpanControl a r A s := by
  have h' : ∀ᶠ n : ℕ in atTop,
      Erdos1221.maxSpan a n r ≤ (1 + C / r) * Erdos1221.minSpan a n r := by
    filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
    have hm := minSpan_pos a ha (n := n) (r := r) (by omega) (by omega)
    have hm0 : ENNReal.ofReal (Erdos1221.minSpan a n r) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      exact hm
    have hle := (ENNReal.div_le_iff hm0 ENNReal.ofReal_ne_top).1 hn
    have hpos : (0 : ℝ) ≤ 1 + C / r := by positivity
    rw [← ENNReal.ofReal_mul hpos, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hpos hm.le)] at hle
    exact hle
  exact Filter.eventually_atTop.1 (span_control_of_ratio a ha r hr A C hC hCA h')

/- ## T1: the terminal bounds (Korsky (3.2); gate proof, section 5.1) -/

/-- T1a (Korsky (3.2), upper half): under span control at the real time `t`, every arc of length
`(r - A) / t` holds at most `r` of the first `⌊t⌋₊` points. -/
theorem arcCount_le_of_spanControl (a : ℕ → ℝ) (ha : Function.Injective fun k => Int.fract (a k))
    (r : ℕ) (hr : 1 ≤ r) (A t : ℝ) (hAr : A ≤ r) (ht : (r : ℝ) + A < t)
    (h : SpanControl a r A t) (x : ℝ) :
    (arcCount a ⌊t⌋₊ x (((r : ℝ) - A) / t) : ℝ) ≤ r := by
  obtain ⟨α, β, hα, hβ, hαβ, hsp⟩ := h
  have hA0 : 0 ≤ A := by linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hn : 0 < ⌊t⌋₊ := Nat.floor_pos.2 ht1
  have hl0 : 0 ≤ ((r : ℝ) - A) / t := div_nonneg (by linarith) ht0.le
  have hl1 : ((r : ℝ) - A) / t < 1 := by
    rw [div_lt_one ht0]
    linarith
  have hgap : ∀ j : ℤ, ((r : ℝ) - A) / t ≤ liftPt a ⌊t⌋₊ (j + r) - liftPt a ⌊t⌋₊ j := by
    intro j
    have e := (liftPt_span_bounds a hn r _ _ hsp j).1
    have e2 : ((r : ℝ) - A) / t ≤ ((r : ℝ) - α) / t :=
      div_le_div_of_nonneg_right (by linarith) ht0.le
    linarith
  rw [arcCount_eq_ncard a ha hn x _ hl0 hl1]
  obtain ⟨j₀, hj₀, hj₁⟩ := exists_liftPt_le_lt a hn x
  have hsub : {j : ℤ | x < liftPt a ⌊t⌋₊ j ∧ liftPt a ⌊t⌋₊ j ≤ x + ((r : ℝ) - A) / t} ⊆
      Set.Ioc j₀ (j₀ + r) := by
    intro j hj
    obtain ⟨h1, h2⟩ := hj
    rw [Set.mem_Ioc]
    constructor
    · by_contra hcon
      have : liftPt a ⌊t⌋₊ j ≤ liftPt a ⌊t⌋₊ j₀ :=
        (liftPt_strictMono a ha hn).monotone (not_lt.1 hcon)
      linarith
    · by_contra hcon
      have e1 : liftPt a ⌊t⌋₊ (j₀ + 1 + r) ≤ liftPt a ⌊t⌋₊ j :=
        (liftPt_strictMono a ha hn).monotone (by omega)
      have e2 := hgap (j₀ + 1)
      linarith
  have := Set.ncard_le_ncard hsub (Set.finite_Ioc _ _)
  rw [ncard_Ioc_int] at this
  exact_mod_cast this

/-- T1b (Korsky (3.2), lower half): under span control at the real time `t`, every arc of length
`(r + A) / t` holds at least `r` of the first `⌊t⌋₊` points. -/
theorem le_arcCount_of_spanControl (a : ℕ → ℝ) (ha : Function.Injective fun k => Int.fract (a k))
    (r : ℕ) (hr : 1 ≤ r) (A t : ℝ) (ht : (r : ℝ) + A < t)
    (h : SpanControl a r A t) (x : ℝ) :
    (r : ℝ) ≤ arcCount a ⌊t⌋₊ x (((r : ℝ) + A) / t) := by
  obtain ⟨α, β, hα, hβ, hαβ, hsp⟩ := h
  have hA0 : 0 ≤ A := by linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hn : 0 < ⌊t⌋₊ := Nat.floor_pos.2 ht1
  have hl0 : 0 ≤ ((r : ℝ) + A) / t := div_nonneg (by linarith) ht0.le
  have hl1 : ((r : ℝ) + A) / t < 1 := by
    rw [div_lt_one ht0]
    exact ht
  have hgap : ∀ j : ℤ, liftPt a ⌊t⌋₊ (j + r) - liftPt a ⌊t⌋₊ j ≤ ((r : ℝ) + A) / t := by
    intro j
    have e := (liftPt_span_bounds a hn r _ _ hsp j).2
    have e2 : ((r : ℝ) + β) / t ≤ ((r : ℝ) + A) / t :=
      div_le_div_of_nonneg_right (by linarith) ht0.le
    linarith
  rw [arcCount_eq_ncard a ha hn x _ hl0 hl1]
  obtain ⟨j₀, hj₀, hj₁⟩ := exists_liftPt_le_lt a hn x
  have hsub : Set.Ioc j₀ (j₀ + r) ⊆
      {j : ℤ | x < liftPt a ⌊t⌋₊ j ∧ liftPt a ⌊t⌋₊ j ≤ x + ((r : ℝ) + A) / t} := by
    intro j hj
    rw [Set.mem_Ioc] at hj
    have e1 : liftPt a ⌊t⌋₊ (j₀ + 1) ≤ liftPt a ⌊t⌋₊ j :=
      (liftPt_strictMono a ha hn).monotone (by omega)
    have e2 : liftPt a ⌊t⌋₊ j ≤ liftPt a ⌊t⌋₊ (j₀ + r) :=
      (liftPt_strictMono a ha hn).monotone hj.2
    have e3 := hgap j₀
    exact ⟨by linarith, by linarith⟩
  have := Set.ncard_le_ncard hsub (finite_liftPt_Ioc a hn _ _)
  rw [ncard_Ioc_int] at this
  exact_mod_cast this

/- ## C0: discrete averaging over translations (gate proof, section 5.2) -/

/-- The regrouping identity behind C0: shifting by `H` over `m` windows equals shifting by `m`
over `H` windows. -/
theorem sum_range_shift_sub (φ : ℕ → ℝ) (m H : ℕ) :
    ∑ i ∈ Finset.range m, (φ (i + H) - φ i) = ∑ g ∈ Finset.range H, (φ (g + m) - φ g) := by
  have h1 := Finset.sum_range_add φ H m
  have h2 := Finset.sum_range_add φ m H
  rw [add_comm H m] at h1
  have e1 : ∑ i ∈ Finset.range m, φ (i + H) = ∑ i ∈ Finset.range m, φ (H + i) :=
    Finset.sum_congr rfl (fun i _ => by rw [add_comm])
  have e2 : ∑ g ∈ Finset.range H, φ (g + m) = ∑ g ∈ Finset.range H, φ (m + g) :=
    Finset.sum_congr rfl (fun g _ => by rw [add_comm])
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, e1, e2]
  linarith

/-- An Archimedean limit: a bound with an error `Y / m` for every `m ≥ 1` holds without it. -/
theorem le_of_forall_le_add_div (K X Y : ℝ) (h : ∀ m : ℕ, 0 < m → K ≤ X + Y / m) : K ≤ X := by
  by_contra hcon
  have hKX : 0 < K - X := by linarith [not_le.1 hcon]
  obtain ⟨m, hm⟩ := exists_nat_gt (|Y| / (K - X))
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (div_nonneg (abs_nonneg Y) hKX.le) hm
  have h1 := h m (by exact_mod_cast hm0)
  have h2 : |Y| < m * (K - X) := by rwa [div_lt_iff₀ hKX] at hm
  have h3 : Y / m ≤ |Y| / m := div_le_div_of_nonneg_right (le_abs_self Y) hm0.le
  have h4 : |Y| / m < K - X := by
    rw [div_lt_iff₀ hm0]
    linarith
  linarith

/-- C0a: discrete averaging over translations, upper form. `N x y` is a nonnegative additive
function of the interval `(x, y]`. -/
theorem avg_translates_le (N : ℝ → ℝ → ℝ) (h0 : ∀ x y, 0 ≤ N x y)
    (hadd : ∀ x y z, x ≤ y → y ≤ z → N x z = N x y + N y z)
    (c d l K Y : ℝ) (hcd : c ≤ d) (hl : 0 < l)
    (hK : ∀ u, 0 ≤ u → u < l → K ≤ N (c + u) (d + u))
    (hY : ∀ v, c ≤ v → N v (v + l) ≤ Y) :
    K ≤ (d - c) / l * Y := by
  have hY0 : 0 ≤ Y := le_trans (h0 c (c + l)) (hY c le_rfl)
  refine le_of_forall_le_add_div K ((d - c) / l * Y) Y (fun m hm => ?_)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := hm'.ne'
  have hl0 : l ≠ 0 := hl.ne'
  have hh : 0 < l / m := div_pos hl hm'
  have hmh : (m : ℝ) * (l / m) = l := by field_simp
  have hH1 : d - c ≤ (⌈(d - c) / (l / m)⌉₊ : ℝ) * (l / m) := by
    have := Nat.le_ceil ((d - c) / (l / m))
    rwa [div_le_iff₀ hh] at this
  have hH2 : (⌈(d - c) / (l / m)⌉₊ : ℝ) < (d - c) / (l / m) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith) hh.le)
  set h := l / m with hh_def
  set H := ⌈(d - c) / h⌉₊ with hH_def
  have step1 : ∀ i ∈ Finset.range m,
      K ≤ N c (c + ((i + H : ℕ) : ℝ) * h) - N c (c + (i : ℝ) * h) := by
    intro i hi
    have hi' : (i : ℝ) < m := by exact_mod_cast Finset.mem_range.1 hi
    have hu0 : 0 ≤ (i : ℝ) * h := by positivity
    have hul : (i : ℝ) * h < l := by
      rw [← hmh]
      exact mul_lt_mul_of_pos_right hi' hh
    have e1 := hK _ hu0 hul
    have hcast : ((i + H : ℕ) : ℝ) * h = (i : ℝ) * h + (H : ℝ) * h := by
      push_cast
      ring
    have e2 := hadd (c + (i : ℝ) * h) (d + (i : ℝ) * h) (c + ((i + H : ℕ) : ℝ) * h)
      (by linarith) (by rw [hcast]; linarith)
    have e3 := hadd c (c + (i : ℝ) * h) (c + ((i + H : ℕ) : ℝ) * h)
      (by linarith) (by rw [hcast]; linarith)
    have e4 := h0 (d + (i : ℝ) * h) (c + ((i + H : ℕ) : ℝ) * h)
    linarith
  have step2 : ∀ g ∈ Finset.range H,
      N c (c + ((g + m : ℕ) : ℝ) * h) - N c (c + (g : ℝ) * h) ≤ Y := by
    intro g _
    have hcast : c + ((g + m : ℕ) : ℝ) * h = c + (g : ℝ) * h + l := by
      rw [← hmh]
      push_cast
      ring
    have hg0 : 0 ≤ (g : ℝ) * h := by positivity
    have e1 := hadd c (c + (g : ℝ) * h) (c + ((g + m : ℕ) : ℝ) * h) (by linarith)
      (by rw [hcast]; linarith)
    have e2 := hY (c + (g : ℝ) * h) (by linarith)
    rw [hcast] at e1 ⊢
    linarith
  have hsum1 := Finset.sum_le_sum step1
  have hsum2 := Finset.sum_le_sum step2
  have hreg : ∑ i ∈ Finset.range m,
      (N c (c + ((i + H : ℕ) : ℝ) * h) - N c (c + (i : ℝ) * h)) =
      ∑ g ∈ Finset.range H, (N c (c + ((g + m : ℕ) : ℝ) * h) - N c (c + (g : ℝ) * h)) :=
    sum_range_shift_sub (fun i : ℕ => N c (c + (i : ℝ) * h)) m H
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum1 hsum2
  have h3 : (m : ℝ) * K ≤ H * Y := by linarith
  have h4 : (H : ℝ) * Y ≤ ((d - c) / h + 1) * Y := mul_le_mul_of_nonneg_right hH2.le hY0
  have h5 : (m : ℝ) * ((d - c) / l * Y + Y / m) = ((d - c) / h + 1) * Y := by
    rw [hh_def]
    field_simp
  have h6 : (m : ℝ) * K ≤ (m : ℝ) * ((d - c) / l * Y + Y / m) := by
    rw [h5]
    linarith
  exact le_of_mul_le_mul_left h6 hm'

/-- C0b: discrete averaging over translations, lower form. -/
theorem le_avg_translates (N : ℝ → ℝ → ℝ) (h0 : ∀ x y, 0 ≤ N x y)
    (hadd : ∀ x y z, x ≤ y → y ≤ z → N x z = N x y + N y z)
    (c d l K Y : ℝ) (hcd : c ≤ d) (hl : 0 < l) (hY0 : 0 ≤ Y)
    (hK : ∀ u, 0 ≤ u → u < l → N (c + u) (d + u) ≤ K)
    (hY : ∀ v, c ≤ v → Y ≤ N v (v + l)) :
    (d - c) / l * Y ≤ K := by
  refine le_of_forall_le_add_div ((d - c) / l * Y) K Y (fun m hm => ?_)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := hm'.ne'
  have hl0 : l ≠ 0 := hl.ne'
  have hh : 0 < l / m := div_pos hl hm'
  have hmh : (m : ℝ) * (l / m) = l := by field_simp
  have hH1 : (⌊(d - c) / (l / m)⌋₊ : ℝ) * (l / m) ≤ d - c := by
    have := Nat.floor_le (div_nonneg (by linarith : (0 : ℝ) ≤ d - c) hh.le)
    rwa [le_div_iff₀ hh] at this
  have hH2 : (d - c) / (l / m) < (⌊(d - c) / (l / m)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  set h := l / m with hh_def
  set H := ⌊(d - c) / h⌋₊ with hH_def
  have step1 : ∀ i ∈ Finset.range m,
      N c (c + ((i + H : ℕ) : ℝ) * h) - N c (c + (i : ℝ) * h) ≤ K := by
    intro i hi
    have hi' : (i : ℝ) < m := by exact_mod_cast Finset.mem_range.1 hi
    have hu0 : 0 ≤ (i : ℝ) * h := by positivity
    have hul : (i : ℝ) * h < l := by
      rw [← hmh]
      exact mul_lt_mul_of_pos_right hi' hh
    have e1 := hK _ hu0 hul
    have hcast : ((i + H : ℕ) : ℝ) * h = (i : ℝ) * h + (H : ℝ) * h := by
      push_cast
      ring
    have hH0 : 0 ≤ (H : ℝ) * h := by positivity
    have e2 := hadd (c + (i : ℝ) * h) (c + ((i + H : ℕ) : ℝ) * h) (d + (i : ℝ) * h)
      (by rw [hcast]; linarith) (by rw [hcast]; linarith)
    have e3 := hadd c (c + (i : ℝ) * h) (c + ((i + H : ℕ) : ℝ) * h)
      (by linarith) (by rw [hcast]; linarith)
    have e4 := h0 (c + ((i + H : ℕ) : ℝ) * h) (d + (i : ℝ) * h)
    linarith
  have step2 : ∀ g ∈ Finset.range H,
      Y ≤ N c (c + ((g + m : ℕ) : ℝ) * h) - N c (c + (g : ℝ) * h) := by
    intro g _
    have hcast : c + ((g + m : ℕ) : ℝ) * h = c + (g : ℝ) * h + l := by
      rw [← hmh]
      push_cast
      ring
    have hg0 : 0 ≤ (g : ℝ) * h := by positivity
    have e1 := hadd c (c + (g : ℝ) * h) (c + ((g + m : ℕ) : ℝ) * h) (by linarith)
      (by rw [hcast]; linarith)
    have e2 := hY (c + (g : ℝ) * h) (by linarith)
    rw [hcast] at e1 ⊢
    linarith
  have hsum1 := Finset.sum_le_sum step1
  have hsum2 := Finset.sum_le_sum step2
  have hreg : ∑ i ∈ Finset.range m,
      (N c (c + ((i + H : ℕ) : ℝ) * h) - N c (c + (i : ℝ) * h)) =
      ∑ g ∈ Finset.range H, (N c (c + ((g + m : ℕ) : ℝ) * h) - N c (c + (g : ℝ) * h)) :=
    sum_range_shift_sub (fun i : ℕ => N c (c + (i : ℝ) * h)) m H
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum1 hsum2
  have h3 : (H : ℝ) * Y ≤ m * K := by linarith
  have h4 : ((d - c) / h - 1) * Y ≤ (H : ℝ) * Y := mul_le_mul_of_nonneg_right (by linarith) hY0
  have h5 : (m : ℝ) * ((d - c) / l * Y) = (d - c) / h * Y := by
    rw [hh_def]
    field_simp
  have h6 : (m : ℝ) * ((d - c) / l * Y) ≤ (m : ℝ) * (K + Y / m) := by
    have e : (m : ℝ) * (K + Y / m) = m * K + Y := by
      field_simp
    rw [h5, e]
    nlinarith
  exact le_of_mul_le_mul_left h6 hm'

/- ## C1: the two injective compositions (gate proof, section 5.3) -/

/-- C1a: forward `m` places at time `n`, include into time `n'`, backward `m` places at time `n'`,
include into time `n''`. -/
theorem ncard_liftPt_le_fwd_bwd (a : ℕ → ℝ) (ha : Function.Injective fun k => Int.fract (a k))
    {n n' n'' : ℕ} (hn : 0 < n) (hnn' : n ≤ n') (hn'n'' : n' ≤ n'') (m : ℕ)
    (lo₁ hi₁ lo₂ hi₂ : ℝ)
    (h₁ : ∀ j : ℤ, lo₁ ≤ liftPt a n (j + m) - liftPt a n j ∧
      liftPt a n (j + m) - liftPt a n j ≤ hi₁)
    (h₂ : ∀ j : ℤ, lo₂ ≤ liftPt a n' (j + m) - liftPt a n' j ∧
      liftPt a n' (j + m) - liftPt a n' j ≤ hi₂)
    (x y : ℝ) :
    Set.ncard {j : ℤ | x < liftPt a n j ∧ liftPt a n j ≤ y} ≤
      Set.ncard {j : ℤ | x + lo₁ - hi₂ < liftPt a n'' j ∧ liftPt a n'' j ≤ y + hi₁ - lo₂} := by
  have hn' : 0 < n' := lt_of_lt_of_le hn hnn'
  have hn'' : 0 < n'' := lt_of_lt_of_le hn' hn'n''
  choose f hf using fun j : ℤ => exists_liftPt_eq_of_le a hn hnn' (j + m)
  choose g hg using fun j : ℤ => exists_liftPt_eq_of_le a hn' hn'n'' (f j - m)
  refine Set.ncard_le_ncard_of_injOn g ?_ ?_ (finite_liftPt_Ioc a hn'' _ _)
  · intro j hj
    obtain ⟨hx, hy⟩ := hj
    have e1 := h₁ j
    have e2 := h₂ (f j - m)
    rw [sub_add_cancel, hf j] at e2
    show x + lo₁ - hi₂ < liftPt a n'' (g j) ∧ liftPt a n'' (g j) ≤ y + hi₁ - lo₂
    rw [hg j]
    constructor
    · linarith [e1.1, e2.2]
    · linarith [e1.2, e2.1]
  · intro j₁ _ j₂ _ heq
    have e1 : liftPt a n' (f j₁ - m) = liftPt a n' (f j₂ - m) := by
      rw [← hg j₁, ← hg j₂, heq]
    have e2 : f j₁ - m = f j₂ - m := (liftPt_strictMono a ha hn').injective e1
    have e3 : liftPt a n (j₁ + m) = liftPt a n (j₂ + m) := by
      rw [← hf j₁, ← hf j₂, show f j₁ = f j₂ by linarith]
    have e4 := (liftPt_strictMono a ha hn).injective e3
    linarith

/-- C1b: include into time `n'`, backward `m` places at time `n'`, include into time `n''`,
forward `m` places at time `n''`. -/
theorem ncard_liftPt_le_bwd_fwd (a : ℕ → ℝ) (ha : Function.Injective fun k => Int.fract (a k))
    {n n' n'' : ℕ} (hn : 0 < n) (hnn' : n ≤ n') (hn'n'' : n' ≤ n'') (m : ℕ)
    (lo₂ hi₂ lo₃ hi₃ : ℝ)
    (h₂ : ∀ j : ℤ, lo₂ ≤ liftPt a n' (j + m) - liftPt a n' j ∧
      liftPt a n' (j + m) - liftPt a n' j ≤ hi₂)
    (h₃ : ∀ j : ℤ, lo₃ ≤ liftPt a n'' (j + m) - liftPt a n'' j ∧
      liftPt a n'' (j + m) - liftPt a n'' j ≤ hi₃)
    (x y : ℝ) :
    Set.ncard {j : ℤ | x < liftPt a n j ∧ liftPt a n j ≤ y} ≤
      Set.ncard {j : ℤ | x - hi₂ + lo₃ < liftPt a n'' j ∧ liftPt a n'' j ≤ y - lo₂ + hi₃} := by
  have hn' : 0 < n' := lt_of_lt_of_le hn hnn'
  have hn'' : 0 < n'' := lt_of_lt_of_le hn' hn'n''
  choose f hf using fun j : ℤ => exists_liftPt_eq_of_le a hn hnn' j
  choose g hg using fun j : ℤ => exists_liftPt_eq_of_le a hn' hn'n'' (f j - m)
  refine Set.ncard_le_ncard_of_injOn (fun j => g j + m) ?_ ?_ (finite_liftPt_Ioc a hn'' _ _)
  · intro j hj
    obtain ⟨hx, hy⟩ := hj
    have e2 := h₂ (f j - m)
    rw [sub_add_cancel, hf j] at e2
    have e3 := h₃ (g j)
    rw [hg j] at e3
    show x - hi₂ + lo₃ < liftPt a n'' (g j + m) ∧ liftPt a n'' (g j + m) ≤ y - lo₂ + hi₃
    constructor
    · linarith [e2.2, e3.1]
    · linarith [e2.1, e3.2]
  · intro j₁ _ j₂ _ heq
    have heq' : g j₁ = g j₂ := by
      have h' : g j₁ + (m : ℤ) = g j₂ + m := heq
      linarith
    have e1 : liftPt a n' (f j₁ - m) = liftPt a n' (f j₂ - m) := by
      rw [← hg j₁, ← hg j₂, heq']
    have e2 : f j₁ - m = f j₂ - m := (liftPt_strictMono a ha hn').injective e1
    have e3 : liftPt a n j₁ = liftPt a n j₂ := by
      rw [← hf j₁, ← hf j₂, show f j₁ = f j₂ by linarith]
    exact (liftPt_strictMono a ha hn).injective e3

/- ## C2: Korsky's Lemma 2.1, before division by `D` (gate proof, section 5.4) -/

/-- The comparison time `s(u)` of the upper comparison: `κ / t - κ / s = u` with `t ≤ s ≤ (1 + q) t`. -/
theorem exists_time_later (t q κ u : ℝ) (ht : 0 < t) (hκ : 0 < κ) (hq : 0 ≤ q) (hu0 : 0 ≤ u)
    (hu : u * ((1 + q) * t) < q * κ) :
    ∃ s : ℝ, t ≤ s ∧ s ≤ (1 + q) * t ∧ κ / t - κ / s = u := by
  have hut : u * t < κ := by nlinarith
  have hw : 0 < 1 / t - u / κ := by
    rw [sub_pos, div_lt_div_iff₀ hκ ht]
    linarith
  refine ⟨1 / (1 / t - u / κ), ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hw]
    have e : t * (1 / t - u / κ) = 1 - u * t / κ := by
      field_simp
    rw [e]
    have : 0 ≤ u * t / κ := by positivity
    linarith
  · rw [div_le_iff₀ hw]
    have e : (1 + q) * t * (1 / t - u / κ) = (1 + q) - (1 + q) * (u * t) / κ := by
      field_simp
    rw [e]
    have : (1 + q) * (u * t) / κ ≤ q := by
      rw [div_le_iff₀ hκ]
      nlinarith
    linarith
  · rw [div_div_eq_mul_div, div_one]
    field_simp
    ring

/-- The comparison time `s(u)` of the lower comparison: `κ / s - κ / t = u` with
`(1 - q) t ≤ s ≤ t`. -/
theorem exists_time_earlier (t q κ u : ℝ) (ht : 0 < t) (hκ : 0 < κ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hu0 : 0 ≤ u) (hu : u * ((1 - q) * t) < q * κ) :
    ∃ s : ℝ, (1 - q) * t ≤ s ∧ s ≤ t ∧ κ / s - κ / t = u := by
  have hw : 0 < 1 / t + u / κ := by positivity
  refine ⟨1 / (1 / t + u / κ), ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hw]
    have e : (1 - q) * t * (1 / t + u / κ) = (1 - q) + (1 - q) * (u * t) / κ := by
      field_simp
    rw [e]
    have : (1 - q) * (u * t) / κ ≤ q := by
      rw [div_le_iff₀ hκ]
      nlinarith
    linarith
  · rw [div_le_iff₀ hw]
    have e : t * (1 / t + u / κ) = 1 + u * t / κ := by
      field_simp
    rw [e]
    have : 0 ≤ u * t / κ := by positivity
    linarith
  · rw [div_div_eq_mul_div, div_one]
    field_simp
    ring

/-- C2a (Korsky (2.2), before division by `D`): counts at time `t` on arcs of length `D / t`,
from a uniform upper bound `c` at the later time `(1 + q) * t` on arcs of length `E / ((1 + q) * t)`. -/
theorem arcCount_le_of_later (a : ℕ → ℝ) (ha : Function.Injective fun k => Int.fract (a k))
    (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) (A D E q c t : ℝ) (hD : 0 ≤ D) (hE : 0 < E)
    (hq : q = E / ((k : ℝ) * r)) (hq1 : q < 1) (ht : 1 ≤ t) (hDt : D < t)
    (hEt : E < (1 + q) * t)
    (hspan : ∀ s : ℝ, t ≤ s → s ≤ (1 + q) * t → SpanControl a r A s)
    (hc : ∀ v : ℝ, (arcCount a ⌊(1 + q) * t⌋₊ v (E / ((1 + q) * t)) : ℝ) ≤ c) (x : ℝ) :
    (arcCount a ⌊t⌋₊ x (D / t) : ℝ) ≤ (D + 3 * (k : ℝ) * A) * (1 + q) / E * c := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hκ : (1 : ℝ) ≤ (k : ℝ) * r := by nlinarith
  have hq0 : 0 < q := by
    rw [hq]
    exact div_pos hE (by linarith)
  have ht0 : 0 < t := by linarith
  have htp : t ≤ (1 + q) * t := by nlinarith
  have htp0 : 0 < (1 + q) * t := by positivity
  have hq1' : (1 : ℝ) + q ≠ 0 := by positivity
  have ht0' : t ≠ 0 := ht0.ne'
  have hn : 0 < ⌊t⌋₊ := Nat.floor_pos.2 ht
  have hnp : ⌊t⌋₊ ≤ ⌊(1 + q) * t⌋₊ := Nat.floor_mono htp
  have hnp0 : 0 < ⌊(1 + q) * t⌋₊ := lt_of_lt_of_le hn hnp
  have hℓ0 : 0 < E / ((1 + q) * t) := div_pos hE htp0
  have hℓ1 : E / ((1 + q) * t) < 1 := by
    rw [div_lt_one htp0]
    exact hEt
  have hc0 : 0 ≤ c := le_trans (Nat.cast_nonneg _) (hc 0)
  obtain ⟨α, β, hα, hβ, hαβ, hsp⟩ := hspan t le_rfl htp
  have hA0 : 0 ≤ A := by linarith
  have hb1 := liftPt_mul_span_bounds a hn r k _ _ hsp
  have hDt1 : D / t < 1 := by
    rw [div_lt_one ht0]
    exact hDt
  rw [arcCount_eq_ncard a ha hn x _ (div_nonneg hD ht0.le) hDt1]
  have hE' : E = q * ((k : ℝ) * r) := by
    rw [hq]
    field_simp
  have hK : ∀ u, 0 ≤ u → u < E / ((1 + q) * t) →
      (Set.ncard {j : ℤ | x < liftPt a ⌊t⌋₊ j ∧ liftPt a ⌊t⌋₊ j ≤ x + D / t} : ℝ) ≤
        (Set.ncard {j : ℤ | x - k * (α + A) / t + u < liftPt a ⌊(1 + q) * t⌋₊ j ∧
          liftPt a ⌊(1 + q) * t⌋₊ j ≤ x + D / t + k * (β + A) / t + u} : ℝ) := by
    intro u hu0 hul
    have hul' : u * ((1 + q) * t) < q * ((k : ℝ) * r) := by
      have : u * ((1 + q) * t) < E := by rwa [lt_div_iff₀ htp0] at hul
      linarith
    obtain ⟨s, hts, hst, hsu⟩ :=
      exists_time_later t q ((k : ℝ) * r) u ht0 (by linarith) hq0.le hu0 hul'
    obtain ⟨α', β', hα', hβ', hαβ', hsp'⟩ := hspan s hts hst
    have hns : 0 < ⌊s⌋₊ := Nat.floor_pos.2 (le_trans ht hts)
    have hb2 := liftPt_mul_span_bounds a hns r k _ _ hsp'
    have hC1 := ncard_liftPt_le_fwd_bwd a ha hn (Nat.floor_mono hts) (Nat.floor_mono hst) (k * r)
      _ _ _ _ hb1 hb2 x (x + D / t)
    refine le_trans (Nat.cast_le.2 hC1) (Nat.cast_le.2 (ncard_liftPt_mono a hnp0 ?_ ?_))
    · have e1 : (k : ℝ) * ((r - α) / t) = k * r / t - k * α / t := by ring
      have e2 : (k : ℝ) * ((r + β') / s) = k * r / s + k * β' / s := by ring
      have e3 : (k : ℝ) * β' / s ≤ k * A / t :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          ht0 hts
      have e4 : (k : ℝ) * (α + A) / t = k * α / t + k * A / t := by ring
      rw [e1, e2, e4]
      linarith
    · have e1 : (k : ℝ) * ((r + β) / t) = k * r / t + k * β / t := by ring
      have e2 : (k : ℝ) * ((r - α') / s) = k * r / s - k * α' / s := by ring
      have e3 : (k : ℝ) * α' / s ≤ k * A / t :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          ht0 hts
      have e4 : (k : ℝ) * (β + A) / t = k * β / t + k * A / t := by ring
      rw [e1, e2, e4]
      linarith
  have hY : ∀ v, x - k * (α + A) / t ≤ v →
      (Set.ncard {j : ℤ | v < liftPt a ⌊(1 + q) * t⌋₊ j ∧
        liftPt a ⌊(1 + q) * t⌋₊ j ≤ v + E / ((1 + q) * t)} : ℝ) ≤ c := by
    intro v _
    rw [← arcCount_eq_ncard a ha hnp0 v _ hℓ0.le hℓ1]
    exact hc v
  have hcd : x - k * (α + A) / t ≤ x + D / t + k * (β + A) / t := by
    have e1 : 0 ≤ (k : ℝ) * (α + A) / t := by positivity
    have e2 : 0 ≤ (k : ℝ) * (β + A) / t := by positivity
    have e3 : 0 ≤ D / t := by positivity
    linarith
  have key := avg_translates_le
    (fun v w => (Set.ncard {j : ℤ | v < liftPt a ⌊(1 + q) * t⌋₊ j ∧
      liftPt a ⌊(1 + q) * t⌋₊ j ≤ w} : ℝ))
    (fun _ _ => Nat.cast_nonneg _)
    (fun v w z hvw hwz => by
      rw [ncard_liftPt_Ioc_add a hnp0 hvw hwz, Nat.cast_add])
    (x - k * (α + A) / t) (x + D / t + k * (β + A) / t) (E / ((1 + q) * t))
    _ c hcd hℓ0 hK hY
  have hdc : (x + D / t + k * (β + A) / t - (x - k * (α + A) / t)) / (E / ((1 + q) * t)) ≤
      (D + 3 * (k : ℝ) * A) * (1 + q) / E := by
    rw [div_le_div_iff₀ hℓ0 hE]
    have e : (D + 3 * (k : ℝ) * A) * (1 + q) * (E / ((1 + q) * t)) = (D + 3 * k * A) / t * E := by
      field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_right _ hE.le
    have e2 : x + D / t + k * (β + A) / t - (x - k * (α + A) / t) =
        (D + k * (α + β) + 2 * k * A) / t := by ring
    rw [e2]
    apply div_le_div_of_nonneg_right _ ht0.le
    nlinarith [mul_le_mul_of_nonneg_left hαβ (show (0 : ℝ) ≤ k by positivity)]
  exact le_trans key (mul_le_mul_of_nonneg_right hdc hc0)

/-- C2b (Korsky (2.3), before division by `D`): counts at time `t` on arcs of length `D / t`,
from a uniform lower bound `c` at the earlier time `(1 - q) * t` on arcs of length
`E / ((1 - q) * t)`. -/
theorem le_arcCount_of_earlier (a : ℕ → ℝ) (ha : Function.Injective fun k => Int.fract (a k))
    (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) (A D E q c t : ℝ) (hD : 0 ≤ D) (hE : 0 < E)
    (hq : q = E / ((k : ℝ) * r)) (hq1 : q < 1) (ht : 1 ≤ (1 - q) * t) (hDt : D < t)
    (hEt : E < (1 - q) * t)
    (hspan : ∀ s : ℝ, (1 - q) * t ≤ s → s ≤ t → SpanControl a r A s) (hc0 : 0 ≤ c)
    (hc : ∀ v : ℝ, c ≤ (arcCount a ⌊(1 - q) * t⌋₊ v (E / ((1 - q) * t)) : ℝ)) (x : ℝ) :
    (D * (1 - q) - (k : ℝ) * A * (3 - q)) / E * c ≤ (arcCount a ⌊t⌋₊ x (D / t) : ℝ) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hκ : (1 : ℝ) ≤ (k : ℝ) * r := by nlinarith
  have hq0 : 0 < q := by
    rw [hq]
    exact div_pos hE (by linarith)
  have h1q : 0 < 1 - q := by linarith
  have htm0 : 0 < (1 - q) * t := by linarith
  have ht0 : 0 < t := pos_of_mul_pos_right htm0 h1q.le
  have htm : (1 - q) * t ≤ t := by nlinarith
  have h1q' : (1 : ℝ) - q ≠ 0 := h1q.ne'
  have ht0' : t ≠ 0 := ht0.ne'
  have hE0 : E ≠ 0 := hE.ne'
  have hnm : 0 < ⌊(1 - q) * t⌋₊ := Nat.floor_pos.2 ht
  have hnn : ⌊(1 - q) * t⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono htm
  have hn : 0 < ⌊t⌋₊ := lt_of_lt_of_le hnm hnn
  have hℓ0 : 0 < E / ((1 - q) * t) := div_pos hE htm0
  have hℓ1 : E / ((1 - q) * t) < 1 := by
    rw [div_lt_one htm0]
    exact hEt
  obtain ⟨α, β, hα, hβ, hαβ, hsp⟩ := hspan t htm le_rfl
  have hA0 : 0 ≤ A := by linarith
  have hb1 := liftPt_mul_span_bounds a hn r k _ _ hsp
  have hDt1 : D / t < 1 := by
    rw [div_lt_one ht0]
    exact hDt
  rw [arcCount_eq_ncard a ha hn x _ (div_nonneg hD ht0.le) hDt1]
  have hE' : E = q * ((k : ℝ) * r) := by
    rw [hq]
    field_simp
  have hW : (D * (1 - q) - (k : ℝ) * A * (3 - q)) / E =
      (D / t - k * A / t - 2 * (k * A / ((1 - q) * t))) / (E / ((1 - q) * t)) := by
    field_simp
    ring
  have hdc : D / t - k * A / t - 2 * (k * A / ((1 - q) * t)) ≤
      (x + D / t - k * β / t - k * A / ((1 - q) * t)) -
        (x + k * α / t + k * A / ((1 - q) * t)) := by
    have e1 : (k : ℝ) * (α + β) / t ≤ k * A / t :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hαβ (by positivity)) ht0.le
    have e2 : (k : ℝ) * (α + β) / t = k * α / t + k * β / t := by ring
    linarith
  by_cases hcase : x + D / t - k * β / t - k * A / ((1 - q) * t) <
      x + k * α / t + k * A / ((1 - q) * t)
  · have hneg : D * (1 - q) - (k : ℝ) * A * (3 - q) ≤ 0 := by
      have h1 : D / t - k * A / t - 2 * (k * A / ((1 - q) * t)) < 0 := by linarith
      have h2 : D * (1 - q) - (k : ℝ) * A * (3 - q) =
          (D / t - k * A / t - 2 * (k * A / ((1 - q) * t))) * ((1 - q) * t) := by
        field_simp
        ring
      rw [h2]
      exact mul_nonpos_of_nonpos_of_nonneg h1.le htm0.le
    have h3 : (D * (1 - q) - (k : ℝ) * A * (3 - q)) / E * c ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hneg hE.le) hc0
    exact le_trans h3 (Nat.cast_nonneg _)
  · have hcd := not_lt.1 hcase
    have hK : ∀ u, 0 ≤ u → u < E / ((1 - q) * t) →
        (Set.ncard {j : ℤ | x + k * α / t + k * A / ((1 - q) * t) + u <
          liftPt a ⌊(1 - q) * t⌋₊ j ∧
          liftPt a ⌊(1 - q) * t⌋₊ j ≤ x + D / t - k * β / t - k * A / ((1 - q) * t) + u} : ℝ) ≤
        (Set.ncard {j : ℤ | x < liftPt a ⌊t⌋₊ j ∧ liftPt a ⌊t⌋₊ j ≤ x + D / t} : ℝ) := by
      intro u hu0 hul
      have hul' : u * ((1 - q) * t) < q * ((k : ℝ) * r) := by
        have : u * ((1 - q) * t) < E := by rwa [lt_div_iff₀ htm0] at hul
        linarith
      obtain ⟨s, hts, hst, hsu⟩ :=
        exists_time_earlier t q ((k : ℝ) * r) u ht0 (by linarith) hq0.le hq1 hu0 hul'
      have hs0 : 0 < s := lt_of_lt_of_le htm0 hts
      obtain ⟨α', β', hα', hβ', hαβ', hsp'⟩ := hspan s hts hst
      have hns : 0 < ⌊s⌋₊ := Nat.floor_pos.2 (le_trans ht hts)
      have hb2 := liftPt_mul_span_bounds a hns r k _ _ hsp'
      have hC1 := ncard_liftPt_le_bwd_fwd a ha hnm (Nat.floor_mono hts) (Nat.floor_mono hst)
        (k * r) _ _ _ _ hb2 hb1 (x + k * α / t + k * A / ((1 - q) * t) + u)
        (x + D / t - k * β / t - k * A / ((1 - q) * t) + u)
      refine le_trans (Nat.cast_le.2 hC1) (Nat.cast_le.2 (ncard_liftPt_mono a hn ?_ ?_))
      · have e1 : (k : ℝ) * ((r + β') / s) = k * r / s + k * β' / s := by ring
        have e2 : (k : ℝ) * ((r - α) / t) = k * r / t - k * α / t := by ring
        have e3 : (k : ℝ) * β' / s ≤ k * A / ((1 - q) * t) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            htm0 hts
        rw [e1, e2]
        linarith
      · have e1 : (k : ℝ) * ((r - α') / s) = k * r / s - k * α' / s := by ring
        have e2 : (k : ℝ) * ((r + β) / t) = k * r / t + k * β / t := by ring
        have e3 : (k : ℝ) * α' / s ≤ k * A / ((1 - q) * t) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            htm0 hts
        rw [e1, e2]
        linarith
    have hY : ∀ v, x + k * α / t + k * A / ((1 - q) * t) ≤ v →
        c ≤ (Set.ncard {j : ℤ | v < liftPt a ⌊(1 - q) * t⌋₊ j ∧
          liftPt a ⌊(1 - q) * t⌋₊ j ≤ v + E / ((1 - q) * t)} : ℝ) := by
      intro v _
      rw [← arcCount_eq_ncard a ha hnm v _ hℓ0.le hℓ1]
      exact hc v
    have key := le_avg_translates
      (fun v w => (Set.ncard {j : ℤ | v < liftPt a ⌊(1 - q) * t⌋₊ j ∧
        liftPt a ⌊(1 - q) * t⌋₊ j ≤ w} : ℝ))
      (fun _ _ => Nat.cast_nonneg _)
      (fun v w z hvw hwz => by
        rw [ncard_liftPt_Ioc_add a hnm hvw hwz, Nat.cast_add])
      (x + k * α / t + k * A / ((1 - q) * t)) (x + D / t - k * β / t - k * A / ((1 - q) * t))
      (E / ((1 - q) * t)) _ c hcd hℓ0 hc0 hK hY
    rw [hW]
    refine le_trans ?_ key
    apply mul_le_mul_of_nonneg_right _ hc0
    exact div_le_div_of_nonneg_right hdc hℓ0.le

/-- C2a for all large times, uniformly for `D` in a bounded range. -/
theorem eventually_arcCount_le_of_later (a : ℕ → ℝ)
    (ha : Function.Injective fun k => Int.fract (a k))
    (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) (A E c Dmax : ℝ) (hE : 0 < E)
    (hq1 : E / ((k : ℝ) * r) < 1) (hSC : ∃ T : ℝ, ∀ s ≥ T, SpanControl a r A s)
    (h : ∀ᶠ t : ℝ in atTop, ∀ v : ℝ, (arcCount a ⌊t⌋₊ v (E / t) : ℝ) ≤ c) :
    ∀ᶠ t : ℝ in atTop, ∀ D x : ℝ, 0 ≤ D → D ≤ Dmax →
      (arcCount a ⌊t⌋₊ x (D / t) : ℝ) ≤
        (D + 3 * (k : ℝ) * A) * (1 + E / ((k : ℝ) * r)) / E * c := by
  obtain ⟨T, hT⟩ := hSC
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hq0 : 0 < E / ((k : ℝ) * r) := div_pos hE (mul_pos (by linarith) (by linarith))
  have hmul : Tendsto (fun t : ℝ => (1 + E / ((k : ℝ) * r)) * t) atTop atTop :=
    tendsto_id.const_mul_atTop (by linarith)
  have h' := hmul.eventually h
  filter_upwards [h', eventually_ge_atTop T, eventually_ge_atTop 1, eventually_gt_atTop Dmax,
    eventually_gt_atTop E] with t ht1 ht2 ht3 ht4 ht5
  intro D x hD hDm
  have htp : t ≤ (1 + E / ((k : ℝ) * r)) * t := by nlinarith
  exact arcCount_le_of_later a ha r k hr hk A D E _ c t hD hE rfl hq1 ht3 (by linarith)
    (by linarith) (fun s hs1 _ => hT s (by linarith)) ht1 x

/-- C2b for all large times, uniformly for `D` in a bounded range. -/
theorem eventually_le_arcCount_of_earlier (a : ℕ → ℝ)
    (ha : Function.Injective fun k => Int.fract (a k))
    (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) (A E c Dmax : ℝ) (hE : 0 < E)
    (hq1 : E / ((k : ℝ) * r) < 1) (hc0 : 0 ≤ c) (hSC : ∃ T : ℝ, ∀ s ≥ T, SpanControl a r A s)
    (h : ∀ᶠ t : ℝ in atTop, ∀ v : ℝ, c ≤ (arcCount a ⌊t⌋₊ v (E / t) : ℝ)) :
    ∀ᶠ t : ℝ in atTop, ∀ D x : ℝ, 0 ≤ D → D ≤ Dmax →
      (D * (1 - E / ((k : ℝ) * r)) - (k : ℝ) * A * (3 - E / ((k : ℝ) * r))) / E * c ≤
        (arcCount a ⌊t⌋₊ x (D / t) : ℝ) := by
  obtain ⟨T, hT⟩ := hSC
  have hmul : Tendsto (fun t : ℝ => (1 - E / ((k : ℝ) * r)) * t) atTop atTop :=
    tendsto_id.const_mul_atTop (by linarith)
  have h' := hmul.eventually h
  have h'' := hmul.eventually (eventually_ge_atTop (max T (max 1 (E + 1))))
  filter_upwards [h', h'', eventually_gt_atTop Dmax, eventually_gt_atTop 0] with t ht1 ht2 ht3 ht4
  intro D x hD hDm
  have ht2' : max T (max 1 (E + 1)) ≤ (1 - E / ((k : ℝ) * r)) * t := ht2
  have e1 : T ≤ (1 - E / ((k : ℝ) * r)) * t := le_trans (le_max_left _ _) ht2'
  have e2 : 1 ≤ (1 - E / ((k : ℝ) * r)) * t :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht2'
  have e3 : E + 1 ≤ (1 - E / ((k : ℝ) * r)) * t :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht2'
  exact le_arcCount_of_earlier a ha r k hr hk A D E _ c t hD hE rfl hq1 e2 (by linarith)
    (by linarith) (fun s hs1 _ => hT s (by linarith)) hc0 ht1 x

/- ## W: the crude initial-segment discrepancy bound (builder: Neon) -/

noncomputable def blockMax {N : ℕ} (z : Fin N → ℝ) (a b : ℕ) (h : a ≤ b) (x : ℝ) : ℝ :=
  (Finset.Icc a b).sup' (Finset.nonempty_Icc.mpr h) (fun n => prefixErr z n x)

noncomputable def blockMin {N : ℕ} (z : Fin N → ℝ) (a b : ℕ) (h : a ≤ b) (x : ℝ) : ℝ :=
  (Finset.Icc a b).inf' (Finset.nonempty_Icc.mpr h) (fun n => prefixErr z n x)

noncomputable def blockOsc {N : ℕ} (z : Fin N → ℝ) (a b : ℕ) (h : a ≤ b) (x : ℝ) : ℝ :=
  blockMax z a b h x - blockMin z a b h x

noncomputable def fullOsc {N : ℕ} (z : Fin N → ℝ) (x : ℝ) : ℝ :=
  blockOsc z 0 N (Nat.zero_le N) x

lemma blockOsc_nonneg {N : ℕ} (z : Fin N → ℝ) (a b : ℕ) (h : a ≤ b) (x : ℝ) :
    0 ≤ blockOsc z a b h x := by
  have ha : a ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨le_rfl, h⟩
  have h1 : blockMin z a b h x ≤ prefixErr z a x :=
    Finset.inf'_le (f := fun n => prefixErr z n x) ha
  have h2 : prefixErr z a x ≤ blockMax z a b h x :=
    Finset.le_sup' (f := fun n => prefixErr z n x) ha
  unfold blockOsc
  linarith

lemma fullOsc_nonneg {N : ℕ} (z : Fin N → ℝ) (x : ℝ) : 0 ≤ fullOsc z x :=
  blockOsc_nonneg z 0 N (Nat.zero_le N) x

lemma blockMax_le_of_subset {N : ℕ} (z : Fin N → ℝ) {a₁ b₁ a₂ b₂ : ℕ}
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) (x : ℝ) :
    blockMax z a₁ b₁ h₁ x ≤ blockMax z a₂ b₂ h₂ x := by
  unfold blockMax
  refine Finset.sup'_le _ _ fun n hn => ?_
  have hmem : n ∈ Finset.Icc a₂ b₂ := by
    have h' := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨le_trans ha h'.1, le_trans h'.2 hb⟩
  exact Finset.le_sup' (f := fun n => prefixErr z n x) hmem

lemma blockMin_le_of_subset {N : ℕ} (z : Fin N → ℝ) {a₁ b₁ a₂ b₂ : ℕ}
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) (x : ℝ) :
    blockMin z a₂ b₂ h₂ x ≤ blockMin z a₁ b₁ h₁ x := by
  unfold blockMin
  refine Finset.le_inf' _ _ fun n hn => ?_
  have hmem : n ∈ Finset.Icc a₂ b₂ := by
    have h' := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨le_trans ha h'.1, le_trans h'.2 hb⟩
  exact Finset.inf'_le (f := fun n => prefixErr z n x) hmem

lemma real_max_min_split {U U₀ U₂ L L₀ L₂ : ℝ}
    (hU₀ : U₀ ≤ U) (hU₂ : U₂ ≤ U) (hL₀ : L ≤ L₀) (hL₂ : L ≤ L₂) :
    (U₀ - L₀) + (U₂ - L₂) + |U₂ - U₀| + |L₂ - L₀| ≤ 2 * (U - L) := by
  rcases le_total U₀ U₂ with hU | hU <;> rcases le_total L₀ L₂ with hL | hL
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

lemma fullOsc_split {M N : ℕ} (hN : 3 * M = N) (w : Fin N → ℝ) (x : ℝ) :
    blockOsc w 0 M (Nat.zero_le M) x + blockOsc w (2 * M) N (by omega) x +
      |blockMax w (2 * M) N (by omega) x - blockMax w 0 M (Nat.zero_le M) x| +
      |blockMin w (2 * M) N (by omega) x - blockMin w 0 M (Nat.zero_le M) x| ≤
    2 * fullOsc w x := by
  unfold fullOsc blockOsc
  exact real_max_min_split
    (blockMax_le_of_subset w (Nat.zero_le M) (Nat.zero_le N) le_rfl (by omega) x)
    (blockMax_le_of_subset w (by omega) (Nat.zero_le N) (Nat.zero_le _) le_rfl x)
    (blockMin_le_of_subset w (Nat.zero_le M) (Nat.zero_le N) le_rfl (by omega) x)
    (blockMin_le_of_subset w (by omega) (Nat.zero_le N) (Nat.zero_le _) le_rfl x)

def headList {M N : ℕ} (hN : 3 * M = N) (w : Fin N → ℝ) : Fin M → ℝ :=
  fun i => w ⟨i.1, by omega⟩

def tailList {M N : ℕ} (hN : 3 * M = N) (w : Fin N → ℝ) : Fin M → ℝ :=
  fun i => w ⟨2 * M + i.1, by omega⟩

lemma err_headList {M N : ℕ} (hN : 3 * M = N) (w : Fin N → ℝ) {k : ℕ} (hk : k ≤ M) (x : ℝ) :
    prefixErr w k x = prefixErr (headList hN w) k x := by
  unfold prefixErr
  have hcard :
      (Finset.univ.filter (fun i : Fin N => (i : ℕ) < k ∧ w i ≤ x)).card =
      (Finset.univ.filter (fun j : Fin M => (j : ℕ) < k ∧ headList hN w j ≤ x)).card := by
    symm
    refine Finset.card_bij (fun j _ => (⟨j.1, by omega⟩ : Fin N)) ?_ ?_ ?_
    · intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩
    · intro j₁ _ j₂ _ heq
      exact Fin.ext (Fin.mk.inj heq)
    · intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      have hilt : (i : ℕ) < k := hi'.1
      refine ⟨⟨i.1, by omega⟩, ?_, Fin.ext rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilt, hi'.2⟩
  rw [hcard]

lemma blockMax_headList {M N : ℕ} (hN : 3 * M = N) (w : Fin N → ℝ) (x : ℝ) :
    blockMax w 0 M (Nat.zero_le M) x = blockMax (headList hN w) 0 M (Nat.zero_le M) x := by
  unfold blockMax
  refine Finset.sup'_congr _ rfl fun k hk => ?_
  exact err_headList hN w (Finset.mem_Icc.mp hk).2 x

lemma blockMin_headList {M N : ℕ} (hN : 3 * M = N) (w : Fin N → ℝ) (x : ℝ) :
    blockMin w 0 M (Nat.zero_le M) x = blockMin (headList hN w) 0 M (Nat.zero_le M) x := by
  unfold blockMin
  refine Finset.inf'_congr _ rfl fun k hk => ?_
  exact err_headList hN w (Finset.mem_Icc.mp hk).2 x

lemma blockOsc_headList {M N : ℕ} (hN : 3 * M = N) (w : Fin N → ℝ) (x : ℝ) :
    blockOsc w 0 M (Nat.zero_le M) x = fullOsc (headList hN w) x := by
  unfold fullOsc blockOsc
  rw [blockMax_headList hN w x, blockMin_headList hN w x]

lemma err_tailList {M N : ℕ} (hN : 3 * M = N) (w : Fin N → ℝ) (k : ℕ) (x : ℝ) :
    prefixErr w (2 * M + k) x = prefixErr w (2 * M) x + prefixErr (tailList hN w) k x := by
  unfold prefixErr
  let sAll := Finset.univ.filter (fun i : Fin N => (i : ℕ) < 2 * M + k ∧ w i ≤ x)
  let sLo := Finset.univ.filter (fun i : Fin N => (i : ℕ) < 2 * M ∧ w i ≤ x)
  let sHi := Finset.univ.filter (fun i : Fin N => 2 * M ≤ (i : ℕ) ∧ (i : ℕ) < 2 * M + k ∧ w i ≤ x)
  let sTail := Finset.univ.filter (fun j : Fin M => (j : ℕ) < k ∧ tailList hN w j ≤ x)
  have hunion : sAll = sLo ∪ sHi := by
    ext i
    simp only [sAll, sLo, sHi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨h1, h2⟩
      by_cases hlt : (i : ℕ) < 2 * M
      · exact Or.inl ⟨hlt, h2⟩
      · exact Or.inr ⟨by omega, h1, h2⟩
    · intro h
      rcases h with ⟨h1, h2⟩ | ⟨_, h1, h2⟩
      · exact ⟨by omega, h2⟩
      · exact ⟨h1, h2⟩
  have hdisj : Disjoint sLo sHi := by
    refine Finset.disjoint_filter.mpr fun i _ h1 h2 => ?_
    omega
  have hbij : sTail.card = sHi.card := by
    refine Finset.card_bij (fun j _ => (⟨2 * M + j.1, by omega⟩ : Fin N)) ?_ ?_ ?_
    · intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      have hjlt : (j : ℕ) < k := hj'.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega, hj'.2⟩
    · intro j₁ _ j₂ _ heq
      have hval : 2 * M + j₁.1 = 2 * M + j₂.1 := Fin.mk.inj heq
      exact Fin.ext (by omega)
    · intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      have hge : 2 * M ≤ (i : ℕ) := hi'.1
      have hlt : (i : ℕ) < 2 * M + k := hi'.2.1
      refine ⟨⟨i.1 - 2 * M, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, ?_⟩
      change w ⟨2 * M + (i.1 - 2 * M), _⟩ ≤ x
      have hidx : (⟨2 * M + (i.1 - 2 * M), by omega⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
      rw [hidx]
      exact hi'.2.2
  have hcard : sAll.card = sLo.card + sTail.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, hbij]
  change (sAll.card : ℝ) - ((2 * M + k : ℕ) : ℝ) * x =
    ((sLo.card : ℝ) - ((2 * M : ℕ) : ℝ) * x) + ((sTail.card : ℝ) - (k : ℝ) * x)
  rw [hcard]
  push_cast
  ring

lemma blockMax_tailList {M N : ℕ} (hN : 3 * M = N) (w : Fin N → ℝ) (x : ℝ) :
    blockMax w (2 * M) N (by omega) x =
      prefixErr w (2 * M) x + blockMax (tailList hN w) 0 M (Nat.zero_le M) x := by
  apply le_antisymm
  · unfold blockMax
    refine Finset.sup'_le _ _ fun n hn => ?_
    have hn' := Finset.mem_Icc.mp hn
    have hk : n - 2 * M ≤ M := by omega
    have hnk : 2 * M + (n - 2 * M) = n := by omega
    have heq : prefixErr w n x =
        prefixErr w (2 * M) x + prefixErr (tailList hN w) (n - 2 * M) x := by
      have h := err_tailList hN w (n - 2 * M) x
      rwa [hnk] at h
    have hle : prefixErr (tailList hN w) (n - 2 * M) x ≤
        (Finset.Icc 0 M).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le M))
          (fun k => prefixErr (tailList hN w) k x) :=
      Finset.le_sup' (f := fun k => prefixErr (tailList hN w) k x)
        (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hk⟩)
    linarith
  · suffices h : blockMax (tailList hN w) 0 M (Nat.zero_le M) x ≤
        blockMax w (2 * M) N (by omega) x - prefixErr w (2 * M) x by linarith
    unfold blockMax
    refine Finset.sup'_le _ _ fun k hk => ?_
    have hk' := Finset.mem_Icc.mp hk
    have heq := err_tailList hN w k x
    have hle : prefixErr w (2 * M + k) x ≤
        (Finset.Icc (2 * M) N).sup' (Finset.nonempty_Icc.mpr (by omega))
          (fun n => prefixErr w n x) :=
      Finset.le_sup' (f := fun n => prefixErr w n x)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    linarith

lemma blockMin_tailList {M N : ℕ} (hN : 3 * M = N) (w : Fin N → ℝ) (x : ℝ) :
    blockMin w (2 * M) N (by omega) x =
      prefixErr w (2 * M) x + blockMin (tailList hN w) 0 M (Nat.zero_le M) x := by
  apply le_antisymm
  · suffices h : blockMin w (2 * M) N (by omega) x - prefixErr w (2 * M) x ≤
        blockMin (tailList hN w) 0 M (Nat.zero_le M) x by linarith
    unfold blockMin
    refine Finset.le_inf' _ _ fun k hk => ?_
    have hk' := Finset.mem_Icc.mp hk
    have heq := err_tailList hN w k x
    have hle :
        (Finset.Icc (2 * M) N).inf' (Finset.nonempty_Icc.mpr (by omega))
          (fun n => prefixErr w n x) ≤ prefixErr w (2 * M + k) x :=
      Finset.inf'_le (f := fun n => prefixErr w n x)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    linarith
  · unfold blockMin
    refine Finset.le_inf' _ _ fun n hn => ?_
    have hn' := Finset.mem_Icc.mp hn
    have hk : n - 2 * M ≤ M := by omega
    have hnk : 2 * M + (n - 2 * M) = n := by omega
    have heq : prefixErr w n x =
        prefixErr w (2 * M) x + prefixErr (tailList hN w) (n - 2 * M) x := by
      have h := err_tailList hN w (n - 2 * M) x
      rwa [hnk] at h
    have hle :
        (Finset.Icc 0 M).inf' (Finset.nonempty_Icc.mpr (Nat.zero_le M))
          (fun k => prefixErr (tailList hN w) k x) ≤
        prefixErr (tailList hN w) (n - 2 * M) x :=
      Finset.inf'_le (f := fun k => prefixErr (tailList hN w) k x)
        (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hk⟩)
    linarith

lemma blockOsc_tailList {M N : ℕ} (hN : 3 * M = N) (w : Fin N → ℝ) (x : ℝ) :
    blockOsc w (2 * M) N (by omega) x = fullOsc (tailList hN w) x := by
  unfold fullOsc blockOsc
  rw [blockMax_tailList hN w x, blockMin_tailList hN w x]
  ring

noncomputable def countLe {N : ℕ} (w : Fin N → ℝ) (x : ℝ) : ℕ :=
  (Finset.univ.filter (fun i : Fin N => w i ≤ x)).card

lemma countLe_lt {N : ℕ} (w : Fin N → ℝ) (x : ℝ) : countLe w x < N + 1 := by
  unfold countLe
  have hle : (Finset.univ.filter (fun i : Fin N => w i ≤ x)).card ≤ (Finset.univ : Finset (Fin N)).card :=
    Finset.card_filter_le _ _
  rw [Finset.card_univ, Fintype.card_fin] at hle
  omega

lemma err_sub_of_countLe_eq {N : ℕ} (w : Fin N → ℝ) {x y : ℝ}
    (hxy : x ≤ y) (hk : countLe w x = countLe w y) (n : ℕ) :
    prefixErr w n y = prefixErr w n x - (n : ℝ) * (y - x) := by
  have hsub :
      Finset.univ.filter (fun i : Fin N => w i ≤ x) ⊆
      Finset.univ.filter (fun i : Fin N => w i ≤ y) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact le_trans hi hxy
  have heqSet :
      Finset.univ.filter (fun i : Fin N => w i ≤ x) =
      Finset.univ.filter (fun i : Fin N => w i ≤ y) :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hk.symm)
  have hiff : ∀ i : Fin N, w i ≤ x ↔ w i ≤ y := by
    intro i
    have h := Finset.ext_iff.mp heqSet i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h
  have hfilt :
      Finset.univ.filter (fun i : Fin N => (i : ℕ) < n ∧ w i ≤ y) =
      Finset.univ.filter (fun i : Fin N => (i : ℕ) < n ∧ w i ≤ x) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff i]
  unfold prefixErr
  rw [hfilt]
  ring

lemma blockMax_le_of_countLe_eq {N : ℕ} (w : Fin N → ℝ) {a b : ℕ} (hab : a ≤ b)
    {x y : ℝ} (hxy : x ≤ y) (hk : countLe w x = countLe w y) :
    blockMax w a b hab y ≤ blockMax w a b hab x - (a : ℝ) * (y - x) := by
  unfold blockMax
  refine Finset.sup'_le _ _ fun n hn => ?_
  have hn' := Finset.mem_Icc.mp hn
  have heq := err_sub_of_countLe_eq w hxy hk n
  have hmul : (a : ℝ) * (y - x) ≤ (n : ℝ) * (y - x) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn'.1) (sub_nonneg.mpr hxy)
  have hle : prefixErr w n x ≤
      (Finset.Icc a b).sup' (Finset.nonempty_Icc.mpr hab) (fun m => prefixErr w m x) :=
    Finset.le_sup' (f := fun m => prefixErr w m x) hn
  linarith

lemma blockMax_ge_of_countLe_eq {N : ℕ} (w : Fin N → ℝ) {a b : ℕ} (hab : a ≤ b)
    {x y : ℝ} (hxy : x ≤ y) (hk : countLe w x = countLe w y) :
    blockMax w a b hab x - (b : ℝ) * (y - x) ≤ blockMax w a b hab y := by
  suffices h : blockMax w a b hab x ≤ blockMax w a b hab y + (b : ℝ) * (y - x) by linarith
  unfold blockMax
  refine Finset.sup'_le _ _ fun n hn => ?_
  have hn' := Finset.mem_Icc.mp hn
  have heq := err_sub_of_countLe_eq w hxy hk n
  have hmul : (n : ℝ) * (y - x) ≤ (b : ℝ) * (y - x) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn'.2) (sub_nonneg.mpr hxy)
  have hle : prefixErr w n y ≤
      (Finset.Icc a b).sup' (Finset.nonempty_Icc.mpr hab) (fun m => prefixErr w m y) :=
    Finset.le_sup' (f := fun m => prefixErr w m y) hn
  linarith

lemma blockMin_le_of_countLe_eq {N : ℕ} (w : Fin N → ℝ) {a b : ℕ} (hab : a ≤ b)
    {x y : ℝ} (hxy : x ≤ y) (hk : countLe w x = countLe w y) :
    blockMin w a b hab y ≤ blockMin w a b hab x - (a : ℝ) * (y - x) := by
  suffices h : blockMin w a b hab y + (a : ℝ) * (y - x) ≤ blockMin w a b hab x by linarith
  unfold blockMin
  refine Finset.le_inf' _ _ fun n hn => ?_
  have hn' := Finset.mem_Icc.mp hn
  have heq := err_sub_of_countLe_eq w hxy hk n
  have hmul : (a : ℝ) * (y - x) ≤ (n : ℝ) * (y - x) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn'.1) (sub_nonneg.mpr hxy)
  have hle :
      (Finset.Icc a b).inf' (Finset.nonempty_Icc.mpr hab) (fun m => prefixErr w m y) ≤
      prefixErr w n y :=
    Finset.inf'_le (f := fun m => prefixErr w m y) hn
  linarith

lemma blockMin_ge_of_countLe_eq {N : ℕ} (w : Fin N → ℝ) {a b : ℕ} (hab : a ≤ b)
    {x y : ℝ} (hxy : x ≤ y) (hk : countLe w x = countLe w y) :
    blockMin w a b hab x - (b : ℝ) * (y - x) ≤ blockMin w a b hab y := by
  unfold blockMin
  refine Finset.le_inf' _ _ fun n hn => ?_
  have hn' := Finset.mem_Icc.mp hn
  have heq := err_sub_of_countLe_eq w hxy hk n
  have hmul : (n : ℝ) * (y - x) ≤ (b : ℝ) * (y - x) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn'.2) (sub_nonneg.mpr hxy)
  have hle :
      (Finset.Icc a b).inf' (Finset.nonempty_Icc.mpr hab) (fun m => prefixErr w m x) ≤
      prefixErr w n x :=
    Finset.inf'_le (f := fun m => prefixErr w m x) hn
  linarith

lemma maxDiff_slope {M N : ℕ} (hN : 3 * M = N) (w : Fin N → ℝ) {x y : ℝ}
    (hxy : x ≤ y) (hk : countLe w x = countLe w y) :
    (M : ℝ) * (y - x) ≤
      (blockMax w (2 * M) N (by omega) x - blockMax w 0 M (Nat.zero_le M) x) -
      (blockMax w (2 * M) N (by omega) y - blockMax w 0 M (Nat.zero_le M) y) := by
  have h2 := blockMax_le_of_countLe_eq w (a := 2 * M) (b := N) (by omega) hxy hk
  have h0 := blockMax_ge_of_countLe_eq w (a := 0) (b := M) (Nat.zero_le M) hxy hk
  push_cast at h2
  linarith

lemma minDiff_slope {M N : ℕ} (hN : 3 * M = N) (w : Fin N → ℝ) {x y : ℝ}
    (hxy : x ≤ y) (hk : countLe w x = countLe w y) :
    (M : ℝ) * (y - x) ≤
      (blockMin w (2 * M) N (by omega) x - blockMin w 0 M (Nat.zero_le M) x) -
      (blockMin w (2 * M) N (by omega) y - blockMin w 0 M (Nat.zero_le M) y) := by
  have h2 := blockMin_le_of_countLe_eq w (a := 2 * M) (b := N) (by omega) hxy hk
  have h0 := blockMin_ge_of_countLe_eq w (a := 0) (b := M) (Nat.zero_le M) hxy hk
  push_cast at h2
  linarith

lemma sum_abs_ge_of_fiber_slope
    {M N G : ℕ} (hM : 1 ≤ M) (hN : 3 * M = N) (hG : 4 * (N + 1) ≤ G)
    (κ : ℕ → ℕ) (hκ : ∀ m < G, κ m < N + 1)
    (h : ℕ → ℝ)
    (hslope : ∀ m₁ m₂, m₁ ≤ m₂ → m₂ < G → κ m₁ = κ m₂ →
      (M : ℝ) * (((m₂ : ℝ) - (m₁ : ℝ)) / (G : ℝ)) ≤ h m₁ - h m₂) :
    (G : ℝ) / 64 ≤ ∑ m ∈ Finset.range G, |h m| := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hG_pos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast (by omega : 0 < G)
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let ρ : ℝ := (M : ℝ) / (4 * ((N : ℝ) + 1))
  have hρ_pos : 0 < ρ := by positivity
  let bad := (Finset.range G).filter (fun m => |h m| < ρ)
  let good := (Finset.range G).filter (fun m => ¬ |h m| < ρ)
  have hfiber : ∀ k : ℕ,
      ((bad.filter (fun m => κ m = k)).card : ℝ) ≤ (G : ℝ) / (2 * ((N : ℝ) + 1)) + 1 := by
    intro k
    let fib := bad.filter (fun m => κ m = k)
    change (fib.card : ℝ) ≤ (G : ℝ) / (2 * ((N : ℝ) + 1)) + 1
    by_cases hne : fib.Nonempty
    · let a := fib.min' hne
      let b := fib.max' hne
      have ha : a ∈ fib := Finset.min'_mem fib hne
      have hb : b ∈ fib := Finset.max'_mem fib hne
      have hab : a ≤ b := Finset.min'_le fib b hb
      have hsub : fib ⊆ Finset.Icc a b := by
        intro m hm
        exact Finset.mem_Icc.mpr ⟨Finset.min'_le fib m hm, Finset.le_max' fib m hm⟩
      have hcard_nat : fib.card ≤ b + 1 - a := by
        have h1 := Finset.card_le_card hsub
        rwa [Nat.card_Icc] at h1
      have hcard_real : (fib.card : ℝ) ≤ (b : ℝ) - (a : ℝ) + 1 := by
        have hcast : (fib.card : ℝ) ≤ ((b + 1 - a : ℕ) : ℝ) := Nat.cast_le.mpr hcard_nat
        have hnat : b + 1 - a + a = b + 1 := by omega
        have hreal : ((b + 1 - a : ℕ) : ℝ) + (a : ℝ) = (b : ℝ) + 1 := by
          exact_mod_cast hnat
        linarith
      have ha_mem := Finset.mem_filter.mp ha
      have hb_mem := Finset.mem_filter.mp hb
      have ha_bad := Finset.mem_filter.mp ha_mem.1
      have hb_bad := Finset.mem_filter.mp hb_mem.1
      have hbG : b < G := Finset.mem_range.mp hb_bad.1
      have hκab : κ a = κ b := ha_mem.2.trans hb_mem.2.symm
      have hha : h a < ρ := (abs_lt.mp ha_bad.2).2
      have hhb : -ρ < h b := (abs_lt.mp hb_bad.2).1
      have hsl := hslope a b hab hbG hκab
      have hdiff_le : (M : ℝ) * (((b : ℝ) - (a : ℝ)) / (G : ℝ)) ≤
          (M : ℝ) / (2 * ((N : ℝ) + 1)) := by
        have h2ρ : 2 * ρ = (M : ℝ) / (2 * ((N : ℝ) + 1)) := by
          dsimp [ρ]
          rw [show (4 * ((N : ℝ) + 1)) = 2 * (2 * ((N : ℝ) + 1)) by ring, ← mul_div_assoc,
            mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
        linarith
      have hdiv : ((M : ℝ) * ((b : ℝ) - (a : ℝ))) / (G : ℝ) ≤
          (M : ℝ) / (2 * ((N : ℝ) + 1)) := by
        rwa [mul_div_assoc]
      have hcross : (M : ℝ) * ((b : ℝ) - (a : ℝ)) * (2 * ((N : ℝ) + 1)) ≤ (M : ℝ) * (G : ℝ) :=
        (div_le_div_iff₀ hG_pos (by positivity)).mp hdiv
      have hba_mul : ((b : ℝ) - (a : ℝ)) * (2 * ((N : ℝ) + 1)) ≤ (G : ℝ) := by
        nlinarith
      have hba : (b : ℝ) - (a : ℝ) ≤ (G : ℝ) / (2 * ((N : ℝ) + 1)) :=
        (le_div_iff₀ (by positivity)).mpr hba_mul
      linarith
    · have hempty : fib = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
  have hmaps : ∀ m ∈ bad, κ m ∈ Finset.range (N + 1) := by
    intro m hm
    exact Finset.mem_range.mpr (hκ m (Finset.mem_range.mp (Finset.mem_filter.mp hm).1))
  have hbad_eq : bad.card = ∑ k ∈ Finset.range (N + 1), (bad.filter (fun m => κ m = k)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hbad_le : (bad.card : ℝ) ≤ (G : ℝ) / 2 + ((N : ℝ) + 1) := by
    rw [hbad_eq, Nat.cast_sum]
    calc
      ∑ k ∈ Finset.range (N + 1), ((bad.filter (fun m => κ m = k)).card : ℝ)
          ≤ ∑ _k ∈ Finset.range (N + 1), ((G : ℝ) / (2 * ((N : ℝ) + 1)) + 1) :=
        Finset.sum_le_sum fun k _ => hfiber k
      _ = ((N + 1 : ℕ) : ℝ) * ((G : ℝ) / (2 * ((N : ℝ) + 1)) + 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (G : ℝ) / 2 + ((N : ℝ) + 1) := by
        have hne0 : (N : ℝ) + 1 ≠ 0 := ne_of_gt hN1_pos
        push_cast
        field_simp [hne0]
  have hG_real : 4 * ((N : ℝ) + 1) ≤ (G : ℝ) := by exact_mod_cast hG
  have hbad_34 : (bad.card : ℝ) ≤ 3 * (G : ℝ) / 4 := by linarith
  have hpart : bad.card + good.card = G := by
    have hun : bad ∪ good = Finset.range G := by
      ext m
      simp only [bad, good, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdj : Disjoint bad good :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    rw [← Finset.card_union_of_disjoint hdj, hun, Finset.card_range]
  have hpart_real : (bad.card : ℝ) + (good.card : ℝ) = (G : ℝ) := by exact_mod_cast hpart
  have hgood_ge : (G : ℝ) / 4 ≤ (good.card : ℝ) := by linarith
  have hsum_ge : (good.card : ℝ) * ρ ≤ ∑ m ∈ Finset.range G, |h m| := by
    calc
      (good.card : ℝ) * ρ = ∑ _m ∈ good, ρ := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ good, |h m| := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hnot : ¬ |h m| < ρ := (Finset.mem_filter.mp hm).2
        exact le_of_not_gt hnot
      _ ≤ ∑ m ∈ Finset.range G, |h m| := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
        intro m _ _
        exact abs_nonneg _
  have hprod_ge : ((G : ℝ) / 4) * ρ ≤ (good.card : ℝ) * ρ :=
    mul_le_mul_of_nonneg_right hgood_ge (le_of_lt hρ_pos)
  have hN_le_4M : (N : ℝ) + 1 ≤ 4 * (M : ℝ) := by
    have h1 : N + 1 ≤ 4 * M := by omega
    exact_mod_cast h1
  have hfinal : (G : ℝ) / 64 ≤ ((G : ℝ) / 4) * ρ := by
    have heq : ((G : ℝ) / 4) * ρ = ((G : ℝ) * (M : ℝ)) / (16 * ((N : ℝ) + 1)) := by
      dsimp [ρ]
      rw [div_mul_div_comm]
      congr 1
      ring
    rw [heq]
    refine (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 64) (by positivity)).mpr ?_
    nlinarith
  linarith

lemma sum_fullOsc_ge (G : ℕ) :
    ∀ (s : ℕ), 4 * (3 ^ s + 1) ≤ G → ∀ (w : Fin (3 ^ s) → ℝ),
      (s : ℝ) * (G : ℝ) / 64 ≤ ∑ m ∈ Finset.range G, fullOsc w ((m : ℝ) / (G : ℝ)) := by
  intro s
  induction s with
  | zero =>
    intro _ w
    simp only [Nat.cast_zero, zero_mul, zero_div]
    exact Finset.sum_nonneg fun m _ => fullOsc_nonneg w _
  | succ s ih =>
    intro hG w
    let M : ℕ := 3 ^ s
    let N : ℕ := 3 ^ (s + 1)
    have hN : 3 * M = N := by dsimp [M, N]; ring
    have hM : 1 ≤ M := Nat.one_le_pow s 3 (by norm_num)
    have hGs : 4 * (3 ^ s + 1) ≤ G := by
      have : 3 ^ s ≤ 3 ^ (s + 1) := by dsimp [M, N] at hN; omega
      omega
    have hHead := ih hGs (headList hN w)
    have hTail := ih hGs (tailList hN w)
    have hMaxDiff : (G : ℝ) / 64 ≤ ∑ m ∈ Finset.range G,
        |blockMax w (2 * M) N (by omega) ((m : ℝ) / (G : ℝ)) -
         blockMax w 0 M (Nat.zero_le M) ((m : ℝ) / (G : ℝ))| := by
      refine sum_abs_ge_of_fiber_slope hM hN hG
        (fun m => countLe w ((m : ℝ) / (G : ℝ)))
        (fun m _ => countLe_lt w _)
        (fun m => blockMax w (2 * M) N (by omega) ((m : ℝ) / (G : ℝ)) -
          blockMax w 0 M (Nat.zero_le M) ((m : ℝ) / (G : ℝ))) ?_
      intro m₁ m₂ hm _ hk
      have hxy : (m₁ : ℝ) / (G : ℝ) ≤ (m₂ : ℝ) / (G : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (Nat.cast_nonneg G)
      have hsub : (m₂ : ℝ) / (G : ℝ) - (m₁ : ℝ) / (G : ℝ) = ((m₂ : ℝ) - (m₁ : ℝ)) / (G : ℝ) :=
        (sub_div _ _ _).symm
      rw [← hsub]
      exact maxDiff_slope hN w hxy hk
    have hMinDiff : (G : ℝ) / 64 ≤ ∑ m ∈ Finset.range G,
        |blockMin w (2 * M) N (by omega) ((m : ℝ) / (G : ℝ)) -
         blockMin w 0 M (Nat.zero_le M) ((m : ℝ) / (G : ℝ))| := by
      refine sum_abs_ge_of_fiber_slope hM hN hG
        (fun m => countLe w ((m : ℝ) / (G : ℝ)))
        (fun m _ => countLe_lt w _)
        (fun m => blockMin w (2 * M) N (by omega) ((m : ℝ) / (G : ℝ)) -
          blockMin w 0 M (Nat.zero_le M) ((m : ℝ) / (G : ℝ))) ?_
      intro m₁ m₂ hm _ hk
      have hxy : (m₁ : ℝ) / (G : ℝ) ≤ (m₂ : ℝ) / (G : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (Nat.cast_nonneg G)
      have hsub : (m₂ : ℝ) / (G : ℝ) - (m₁ : ℝ) / (G : ℝ) = ((m₂ : ℝ) - (m₁ : ℝ)) / (G : ℝ) :=
        (sub_div _ _ _).symm
      rw [← hsub]
      exact minDiff_slope hN w hxy hk
    have hSplitSum :
        (∑ m ∈ Finset.range G, fullOsc (headList hN w) ((m : ℝ) / (G : ℝ))) +
        (∑ m ∈ Finset.range G, fullOsc (tailList hN w) ((m : ℝ) / (G : ℝ))) +
        (∑ m ∈ Finset.range G,
          |blockMax w (2 * M) N (by omega) ((m : ℝ) / (G : ℝ)) -
           blockMax w 0 M (Nat.zero_le M) ((m : ℝ) / (G : ℝ))|) +
        (∑ m ∈ Finset.range G,
          |blockMin w (2 * M) N (by omega) ((m : ℝ) / (G : ℝ)) -
           blockMin w 0 M (Nat.zero_le M) ((m : ℝ) / (G : ℝ))|) ≤
        2 * ∑ m ∈ Finset.range G, fullOsc w ((m : ℝ) / (G : ℝ)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      have hpt := fullOsc_split hN w ((m : ℝ) / (G : ℝ))
      rw [blockOsc_headList hN w, blockOsc_tailList hN w] at hpt
      exact hpt
    push_cast
    linarith

/-- W (crude initial-segment discrepancy bound): every list of `3 ^ t` points of `[0, 1)` has a
initial segment and a point of `[0, 1)` where the counting error is at least `t / 128`. -/
theorem crude_discrepancy (t : ℕ) (z : Fin (3 ^ t) → ℝ) (hz : ∀ i, z i ∈ Set.Ico (0 : ℝ) 1) :
    ∃ j ≤ 3 ^ t, ∃ x ∈ Set.Ico (0 : ℝ) 1, (t : ℝ) / 128 ≤ |prefixErr z j x| := by
  have _ := hz
  let G : ℕ := 4 * (3 ^ t + 1)
  have hG_pos : 0 < G := Nat.mul_pos (by norm_num) (Nat.succ_pos _)
  have hsum := sum_fullOsc_ge G t le_rfl z
  have hex : ∃ m ∈ Finset.range G, (t : ℝ) / 64 ≤ fullOsc z ((m : ℝ) / (G : ℝ)) := by
    by_contra hnone
    push Not at hnone
    have hlt :
        ∑ m ∈ Finset.range G, fullOsc z ((m : ℝ) / (G : ℝ)) <
        ∑ _m ∈ Finset.range G, ((t : ℝ) / 64) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hnone
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
    linarith
  obtain ⟨m, hm, hosc⟩ := hex
  let x : ℝ := (m : ℝ) / (G : ℝ)
  have hx : x ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    exact (div_lt_one (by exact_mod_cast hG_pos)).mpr (by exact_mod_cast (Finset.mem_range.mp hm))
  have hne : (Finset.Icc 0 (3 ^ t)).Nonempty := Finset.nonempty_Icc.mpr (Nat.zero_le (3 ^ t))
  obtain ⟨j₁, hj₁, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun n => prefixErr z n x)
  obtain ⟨j₂, hj₂, hmin⟩ := Finset.exists_mem_eq_inf' hne (fun n => prefixErr z n x)
  have hdiff : (t : ℝ) / 64 ≤ prefixErr z j₁ x - prefixErr z j₂ x := by
    change (t : ℝ) / 64 ≤ fullOsc z x at hosc
    unfold fullOsc blockOsc blockMax blockMin at hosc
    rw [hmax, hmin] at hosc
    exact hosc
  have h1 : prefixErr z j₁ x ≤ |prefixErr z j₁ x| := le_abs_self _
  have h2 : -prefixErr z j₂ x ≤ |prefixErr z j₂ x| := neg_le_abs _
  by_cases hcase : (t : ℝ) / 128 ≤ |prefixErr z j₁ x|
  · exact ⟨j₁, (Finset.mem_Icc.mp hj₁).2, x, hx, hcase⟩
  · exact ⟨j₂, (Finset.mem_Icc.mp hj₂).2, x, hx, by linarith⟩

/- ## G0 -/

/-- G0: a limsup of the ratio below `1 + A / r` gives an eventual real ratio bound `1 + C / r`. -/
theorem eventually_ratio_le_of_limsup_lt (a : ℕ → ℝ)
    (ha : Function.Injective fun k => Int.fract (a k)) (r : ℕ) (hr : 1 ≤ r) (A : ℝ) (hA : 0 < A)
    (h : limsup (fun n : ℕ => ENNReal.ofReal (Erdos1221.maxSpan a n r) /
        ENNReal.ofReal (Erdos1221.minSpan a n r)) atTop < ENNReal.ofReal (1 + A / r)) :
    ∃ C : ℝ, 0 ≤ C ∧ C < A ∧
      ∀ᶠ n : ℕ in atTop, Erdos1221.maxSpan a n r ≤ (1 + C / r) * Erdos1221.minSpan a n r := by
  obtain ⟨c, hc0, hLc, hcA⟩ := ENNReal.lt_iff_exists_real_btwn.1 h
  have hcA' : c < 1 + A / r := (ENNReal.ofReal_lt_ofReal_iff'.1 hcA).1
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hev := eventually_lt_of_limsup_lt hLc
  have hcC : c ≤ 1 + max (r * (c - 1)) 0 / r := by
    have h1 : c - 1 ≤ max (r * (c - 1)) 0 / r := by
      rw [le_div_iff₀ hr']
      linarith [le_max_left ((r : ℝ) * (c - 1)) 0]
    linarith
  refine ⟨max (r * (c - 1)) 0, le_max_right _ _, ?_, ?_⟩
  · refine max_lt ?_ hA
    have h1 : c - 1 < A / r := by linarith
    have h2 : (r : ℝ) * (c - 1) < r * (A / r) := mul_lt_mul_of_pos_left h1 hr'
    have h3 : (r : ℝ) * (A / r) = A := mul_div_cancel₀ A hr'.ne'
    linarith
  · filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have hm := minSpan_pos a ha (n := n) (r := r) (by omega) (by omega)
    have hm0 : ENNReal.ofReal (Erdos1221.minSpan a n r) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      exact hm
    have hle : ENNReal.ofReal (Erdos1221.maxSpan a n r) ≤
        ENNReal.ofReal c * ENNReal.ofReal (Erdos1221.minSpan a n r) :=
      (ENNReal.div_le_iff hm0 ENNReal.ofReal_ne_top).1 hn.le
    rw [← ENNReal.ofReal_mul hc0, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
    calc Erdos1221.maxSpan a n r ≤ c * Erdos1221.minSpan a n r := hle
      _ ≤ (1 + max (r * (c - 1)) 0 / r) * Erdos1221.minSpan a n r :=
        mul_le_mul_of_nonneg_right hcC hm.le

/- ## F: the transfer (Korsky, Lemma 2.1 applied twice; gate proof, sections 5.5-5.7) -/

lemma one_le_of_one_le_mul {k : ℕ} {ε : ℝ} (hkε : 1 ≤ (k : ℝ) * ε) : 1 ≤ k := by
  by_contra hk0
  have hk0' : k = 0 := by omega
  subst hk0'
  norm_num at hkε

lemma pos_of_mul_eq_three_mul {k : ℕ} {A ε D₁ : ℝ} (hA : 1 ≤ A) (hε : 0 < ε)
    (hkε : 1 ≤ (k : ℝ) * ε) (hD₁ : D₁ * ε = 3 * (k : ℝ) * A) : 0 < D₁ := by
  have hk : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast one_le_of_one_le_mul hkε
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hA_pos : 0 < A := by linarith
  have hD₁_eq : D₁ = 3 * (k : ℝ) * A / ε := eq_div_of_mul_eq hε.ne' hD₁
  rw [hD₁_eq]
  positivity

/-- F1a (GATE-PROOF.md, referee-cleared statement). -/
theorem first_transfer_upper (a : ℕ → ℝ) (ha : Function.Injective fun k => Int.fract (a k))
    (r k : ℕ) (A ε D₁ T₀ : ℝ) (hA : 1 ≤ A) (hAr : A < r) (hε : 0 < ε)
    (hkε : 1 ≤ (k : ℝ) * ε) (hD₁ : D₁ * ε = 3 * (k : ℝ) * A)
    (hspan : ∀ s : ℝ, T₀ ≤ s → SpanControl a r A s)
    (t : ℝ) (htT : T₀ ≤ t) (ht : D₁ + r + A < t) (x : ℝ) :
    (arcCount a ⌊t⌋₊ x (D₁ / t) : ℝ) ≤ D₁ * (1 + ε) ^ 2 * ((r : ℝ) / ((r : ℝ) - A)) := by
  have hk : 1 ≤ k := one_le_of_one_le_mul hkε
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hr : 1 ≤ r := by
    have : (1 : ℝ) ≤ (r : ℝ) := by linarith
    exact_mod_cast this
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hD₁_pos : 0 < D₁ := pos_of_mul_eq_three_mul hA hε hkε hD₁
  let E : ℝ := (r : ℝ) - A
  let q : ℝ := E / ((k : ℝ) * (r : ℝ))
  have hE : 0 < E := by dsimp [E]; linarith
  have hkr_pos : 0 < (k : ℝ) * (r : ℝ) := mul_pos (by linarith) hr_pos
  have hq_pos : 0 < q := div_pos hE hkr_pos
  have hq1 : q < 1 := by
    dsimp [q]
    rw [div_lt_one hkr_pos]
    have hr_le_kr : (r : ℝ) ≤ (k : ℝ) * (r : ℝ) := le_mul_of_one_le_left hr_pos.le hkR
    dsimp [E]
    linarith
  have hqε : q ≤ ε := by
    dsimp [q]
    rw [div_le_iff₀ hkr_pos]
    have hr_le : (r : ℝ) ≤ (k : ℝ) * ε * (r : ℝ) := le_mul_of_one_le_left hr_pos.le hkε
    have heq : ε * ((k : ℝ) * (r : ℝ)) = (k : ℝ) * ε * (r : ℝ) := by ring
    dsimp [E]
    linarith
  have ht_pos : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hDt : D₁ < t := by linarith
  have hqt_pos : 0 < q * t := mul_pos hq_pos ht_pos
  have ht_le : t ≤ (1 + q) * t := by linarith
  have hEt : E < (1 + q) * t := by dsimp [E]; linarith
  have hspan' : ∀ s : ℝ, t ≤ s → s ≤ (1 + q) * t → SpanControl a r A s :=
    fun s hts _ => hspan s (le_trans htT hts)
  have hc : ∀ v : ℝ,
      (arcCount a ⌊(1 + q) * t⌋₊ v (E / ((1 + q) * t)) : ℝ) ≤ (r : ℝ) := fun v =>
    arcCount_le_of_spanControl a ha r hr A ((1 + q) * t) hAr.le (by linarith)
      (hspan _ (le_trans htT ht_le)) v
  have hC2 := arcCount_le_of_later a ha r k hr hk A D₁ E q (r : ℝ) t hD₁_pos.le hE rfl hq1
    ht1 hDt hEt hspan' hc x
  have hrhs_eq : (D₁ + 3 * (k : ℝ) * A) * (1 + q) / E * (r : ℝ) =
      (D₁ * (1 + ε)) * (1 + q) * ((r : ℝ) / ((r : ℝ) - A)) := by
    rw [← hD₁]
    dsimp [E]
    ring
  have hrhs_le : (D₁ * (1 + ε)) * (1 + q) * ((r : ℝ) / ((r : ℝ) - A)) ≤
      (D₁ * (1 + ε)) * (1 + ε) * ((r : ℝ) / ((r : ℝ) - A)) := by
    have h1 : (D₁ * (1 + ε)) * (1 + q) ≤ (D₁ * (1 + ε)) * (1 + ε) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hD₁_pos.le (by linarith))
    exact mul_le_mul_of_nonneg_right h1 (div_nonneg hr_pos.le (by linarith))
  have hfin : (D₁ * (1 + ε)) * (1 + ε) * ((r : ℝ) / ((r : ℝ) - A)) =
      D₁ * (1 + ε) ^ 2 * ((r : ℝ) / ((r : ℝ) - A)) := by ring
  linarith

/-- F1b (GATE-PROOF.md, referee-cleared statement). -/
theorem first_transfer_lower (a : ℕ → ℝ) (ha : Function.Injective fun k => Int.fract (a k))
    (r k : ℕ) (A ε D₁ T₀ : ℝ) (hA : 1 ≤ A) (hAr : A < r) (hε : 0 < ε) (hε3 : ε ≤ 1 / 3)
    (hkε : 1 ≤ (k : ℝ) * ε) (hD₁ : D₁ * ε = 3 * (k : ℝ) * A)
    (hspan : ∀ s : ℝ, T₀ ≤ s → SpanControl a r A s)
    (t : ℝ) (htT : T₀ ≤ (1 - 2 * ε) * t) (ht : D₁ + r + A < (1 - 2 * ε) * t) (x : ℝ) :
    D₁ * (1 - 3 * ε) * ((r : ℝ) / ((r : ℝ) + A)) ≤ (arcCount a ⌊t⌋₊ x (D₁ / t) : ℝ) := by
  have hk : 1 ≤ k := one_le_of_one_le_mul hkε
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hr : 1 ≤ r := by
    have : (1 : ℝ) ≤ (r : ℝ) := by linarith
    exact_mod_cast this
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hD₁_pos : 0 < D₁ := pos_of_mul_eq_three_mul hA hε hkε hD₁
  let E : ℝ := (r : ℝ) + A
  let q : ℝ := E / ((k : ℝ) * (r : ℝ))
  have hE : 0 < E := by dsimp [E]; linarith
  have hkr_pos : 0 < (k : ℝ) * (r : ℝ) := mul_pos (by linarith) hr_pos
  have hq_pos : 0 < q := div_pos hE hkr_pos
  have hq2ε : q ≤ 2 * ε := by
    dsimp [q]
    rw [div_le_iff₀ hkr_pos]
    have hr_le : (r : ℝ) ≤ (k : ℝ) * ε * (r : ℝ) := le_mul_of_one_le_left hr_pos.le hkε
    have heq : 2 * ε * ((k : ℝ) * (r : ℝ)) = 2 * ((k : ℝ) * ε * (r : ℝ)) := by ring
    dsimp [E]
    linarith
  have hq1 : q < 1 := by linarith
  have h12ε_pos : 0 < 1 - 2 * ε := by linarith
  have ht_prod_pos : 0 < (1 - 2 * ε) * t := by linarith
  have ht_pos : 0 < t := pos_of_mul_pos_right ht_prod_pos h12ε_pos.le
  have h2ε_le_q : (1 - 2 * ε) * t ≤ (1 - q) * t :=
    mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
  have hqt_pos : 0 < q * t := mul_pos hq_pos ht_pos
  have hq_le_t : (1 - q) * t ≤ t := by linarith
  have ht1 : 1 ≤ (1 - q) * t := by linarith
  have hDt : D₁ < t := by linarith
  have hEt : E < (1 - q) * t := by dsimp [E]; linarith
  have hspan' : ∀ s : ℝ, (1 - q) * t ≤ s → s ≤ t → SpanControl a r A s :=
    fun s hs _ => hspan s (le_trans htT (le_trans h2ε_le_q hs))
  have hc : ∀ v : ℝ,
      (r : ℝ) ≤ (arcCount a ⌊(1 - q) * t⌋₊ v (E / ((1 - q) * t)) : ℝ) := fun v =>
    le_arcCount_of_spanControl a ha r hr A ((1 - q) * t) hEt
      (hspan _ (le_trans htT h2ε_le_q)) v
  have hC2 := le_arcCount_of_earlier a ha r k hr hk A D₁ E q (r : ℝ) t hD₁_pos.le hE rfl hq1
    ht1 hDt hEt hspan' hr_pos.le hc x
  have hnum : D₁ * (1 - 3 * ε) ≤ D₁ * (1 - q) - (k : ℝ) * A * (3 - q) := by
    have hqD₁ : q * D₁ ≤ 2 * (D₁ * ε) := by
      have h1 : q * D₁ ≤ (2 * ε) * D₁ := mul_le_mul_of_nonneg_right hq2ε hD₁_pos.le
      have e : 2 * (D₁ * ε) = (2 * ε) * D₁ := by ring
      linarith
    have hqkA : 0 ≤ q * ((k : ℝ) * A) :=
      mul_nonneg hq_pos.le (mul_nonneg (by linarith) (by linarith))
    have hid : D₁ * (1 - q) - (k : ℝ) * A * (3 - q) =
        D₁ - 3 * (k : ℝ) * A - q * D₁ + q * ((k : ℝ) * A) := by ring
    have hgoal_id : D₁ * (1 - 3 * ε) = D₁ - 3 * (D₁ * ε) := by ring
    linarith
  have hlhs_le : D₁ * (1 - 3 * ε) * ((r : ℝ) / ((r : ℝ) + A)) ≤
      (D₁ * (1 - q) - (k : ℝ) * A * (3 - q)) * ((r : ℝ) / ((r : ℝ) + A)) :=
    mul_le_mul_of_nonneg_right hnum (div_nonneg hr_pos.le (by linarith))
  have hlhs_eq : (D₁ * (1 - q) - (k : ℝ) * A * (3 - q)) / E * (r : ℝ) =
      (D₁ * (1 - q) - (k : ℝ) * A * (3 - q)) * ((r : ℝ) / ((r : ℝ) + A)) := by
    dsimp [E]
    ring
  linarith

lemma cube_one_add_le {ε : ℝ} (hε0 : 0 < ε) (hε30 : ε ≤ 1 / 30) :
    (1 + ε) ^ 3 ≤ 1 + 4 * ε := by
  have hε2 : ε * ε ≤ (1 / 30) * (1 / 30) :=
    mul_le_mul hε30 hε30 hε0.le (by norm_num)
  have hdiff : (1 + 4 * ε) - (1 + ε) ^ 3 = ε * (1 - 3 * ε - ε * ε) := by ring
  have hfac : 0 ≤ 1 - 3 * ε - ε * ε := by linarith
  have hprod : 0 ≤ ε * (1 - 3 * ε - ε * ε) := mul_nonneg hε0.le hfac
  linarith

/-- F2 (GATE-PROOF.md, referee-cleared statement). -/
theorem second_transfer (a : ℕ → ℝ) (ha : Function.Injective fun k => Int.fract (a k))
    (r k : ℕ) (A S ε D₁ T₀ : ℝ) (hA : 1 ≤ A) (hS : 0 ≤ S)
    (hε : ε = 1 / (10 * (S + 3 * A))) (hkε : 1 ≤ (k : ℝ) * ε)
    (hD₁ : D₁ * ε = 3 * (k : ℝ) * A) (hr : D₁ + 2 * A ≤ ε * r)
    (hspan : ∀ s : ℝ, T₀ ≤ s → SpanControl a r A s)
    (t : ℝ) (htT : T₀ ≤ (1 - 2 * ε) * ((1 - ε) * t))
    (ht : S + D₁ + r + A < (1 - 2 * ε) * ((1 - ε) * t))
    (x D : ℝ) (hD0 : 0 ≤ D) (hDS : D ≤ S) :
    |(arcCount a ⌊t⌋₊ x (D / t) : ℝ) - D| ≤ 3 * A + 1 / 2 := by
  have hS3A : 3 ≤ S + 3 * A := by linarith
  have hε_pos : 0 < ε := by rw [hε]; exact div_pos one_pos (by linarith)
  have hε_mul : 10 * ε * (S + 3 * A) = 1 := by
    rw [hε]
    have heq : 10 * (1 / (10 * (S + 3 * A))) * (S + 3 * A) =
        (10 * (S + 3 * A)) / (10 * (S + 3 * A)) := by ring
    rw [heq, div_self (by linarith)]
  have hε_le : ε ≤ 1 / 30 := by
    have h1 : 10 * ε * 3 ≤ 10 * ε * (S + 3 * A) :=
      mul_le_mul_of_nonneg_left hS3A (by linarith)
    linarith
  have hD₁_pos : 0 < D₁ := pos_of_mul_eq_three_mul hA hε_pos hkε hD₁
  have hAr : A < (r : ℝ) := by
    have hεr : ε * (r : ℝ) ≤ (1 / 30) * (r : ℝ) :=
      mul_le_mul_of_nonneg_right hε_le (Nat.cast_nonneg r)
    linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ (r : ℝ) := by linarith
    exact_mod_cast this
  let q₃ : ℝ := D₁ / (r : ℝ)
  have hq₃_pos : 0 < q₃ := div_pos hD₁_pos hr_pos
  have hq₃_le_ε : q₃ ≤ ε := by
    dsimp [q₃]
    rw [div_le_iff₀ hr_pos]
    linarith
  have hq₃_lt_1 : q₃ < 1 := by linarith
  have hq₃_eq : q₃ = D₁ / (((1 : ℕ) : ℝ) * (r : ℝ)) := by simp [q₃]
  have hrA_pos : 0 < (r : ℝ) - A := by linarith
  have hr3 : (1 + q₃) * ((r : ℝ) / ((r : ℝ) - A)) ≤ 1 + ε := by
    have h1q₃r : (1 + q₃) * (r : ℝ) = (r : ℝ) + D₁ := by
      dsimp [q₃]
      rw [add_mul, one_mul, div_mul_cancel₀ _ hr_pos.ne']
    rw [← mul_div_assoc, h1q₃r, div_le_iff₀ hrA_pos]
    have hεA : ε * A ≤ A := mul_le_of_le_one_left (by linarith) (by linarith)
    have hexp : (1 + ε) * ((r : ℝ) - A) = (r : ℝ) - A + ε * (r : ℝ) - ε * A := by ring
    linarith
  have hrA_add_pos : 0 < (r : ℝ) + A := by linarith
  have hr4 : 1 - ε ≤ (r : ℝ) / ((r : ℝ) + A) := by
    rw [le_div_iff₀ hrA_add_pos]
    have hεA : 0 ≤ ε * A := mul_nonneg hε_pos.le (by linarith)
    have hexp : (1 - ε) * ((r : ℝ) + A) = (r : ℝ) + A - ε * (r : ℝ) - ε * A := by ring
    linarith
  have h1ε_pos : 0 < 1 - ε := by linarith
  have h12ε_pos : 0 < 1 - 2 * ε := by linarith
  have hϑt_pos : 0 < (1 - 2 * ε) * ((1 - ε) * t) := by linarith
  have h1εt_pos : 0 < (1 - ε) * t := pos_of_mul_pos_right hϑt_pos h12ε_pos.le
  have ht_pos : 0 < t := pos_of_mul_pos_right h1εt_pos h1ε_pos.le
  have hϑt_le_1εt : (1 - 2 * ε) * ((1 - ε) * t) ≤ (1 - ε) * t :=
    mul_le_of_le_one_left h1εt_pos.le (by linarith)
  have h1εt_le_t : (1 - ε) * t ≤ t :=
    mul_le_of_le_one_left ht_pos.le (by linarith)
  have hq₃t_pos : 0 < q₃ * t := mul_pos hq₃_pos ht_pos
  have ht_le_1q₃t : t ≤ (1 + q₃) * t := by linarith
  have h1εt_le_1q₃t : (1 - ε) * t ≤ (1 - q₃) * t :=
    mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
  have h1q₃t_le_t : (1 - q₃) * t ≤ t := by linarith
  have hup : (arcCount a ⌊t⌋₊ x (D / t) : ℝ) - D ≤ 3 * A + 1 / 2 := by
    let c₁ : ℝ := D₁ * (1 + ε) ^ 2 * ((r : ℝ) / ((r : ℝ) - A))
    have hspan1 : ∀ s : ℝ, t ≤ s → s ≤ (1 + q₃) * t → SpanControl a r A s :=
      fun s hts _ => hspan s (by linarith)
    have hc1 : ∀ v : ℝ,
        (arcCount a ⌊(1 + q₃) * t⌋₊ v (D₁ / ((1 + q₃) * t)) : ℝ) ≤ c₁ := fun v =>
      first_transfer_upper a ha r k A ε D₁ T₀ hA hAr hε_pos hkε hD₁ hspan
        ((1 + q₃) * t) (by linarith) (by linarith) v
    have hC2a := arcCount_le_of_later a ha r 1 hr1 (le_refl 1) A D D₁ q₃ c₁ t hD0 hD₁_pos
      hq₃_eq hq₃_lt_1 (by linarith) (by linarith) (by linarith) hspan1 hc1 x
    have hrew : (D + 3 * ((1 : ℕ) : ℝ) * A) * (1 + q₃) / D₁ * c₁ =
        (D + 3 * A) * (1 + ε) ^ 2 * ((1 + q₃) * ((r : ℝ) / ((r : ℝ) - A))) := by
      dsimp [c₁]
      rw [Nat.cast_one]
      have e : (D + 3 * 1 * A) * (1 + q₃) / D₁ *
          (D₁ * (1 + ε) ^ 2 * ((r : ℝ) / ((r : ℝ) - A))) =
          (D + 3 * A) * (1 + ε) ^ 2 * ((1 + q₃) * ((r : ℝ) / ((r : ℝ) - A))) * (D₁ / D₁) := by
        ring
      rw [e, div_self hD₁_pos.ne', mul_one]
    have hstep1 : (D + 3 * A) * (1 + ε) ^ 2 * ((1 + q₃) * ((r : ℝ) / ((r : ℝ) - A))) ≤
        (D + 3 * A) * (1 + ε) ^ 3 := by
      have hnonneg : 0 ≤ (D + 3 * A) * (1 + ε) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg (1 + ε))
      have h1 := mul_le_mul_of_nonneg_left hr3 hnonneg
      have e : (D + 3 * A) * (1 + ε) ^ 2 * (1 + ε) = (D + 3 * A) * (1 + ε) ^ 3 := by ring
      linarith
    have hstep2 : (D + 3 * A) * (1 + ε) ^ 3 ≤ (D + 3 * A) * (1 + 4 * ε) :=
      mul_le_mul_of_nonneg_left (cube_one_add_le hε_pos hε_le) (by linarith)
    have hstep3 : 4 * ε * (D + 3 * A) ≤ 4 * ε * (S + 3 * A) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hexp : (D + 3 * A) * (1 + 4 * ε) = D + 3 * A + 4 * ε * (D + 3 * A) := by ring
    have h4ε : 4 * ε * (S + 3 * A) = 2 / 5 := by
      have e : 4 * ε * (S + 3 * A) = (2 / 5) * (10 * ε * (S + 3 * A)) := by ring
      linarith
    linarith
  have hlo : -(3 * A + 1 / 2) ≤ (arcCount a ⌊t⌋₊ x (D / t) : ℝ) - D := by
    let c₁' : ℝ := D₁ * (1 - 3 * ε) * ((r : ℝ) / ((r : ℝ) + A))
    have hc₁'_nonneg : 0 ≤ c₁' :=
      mul_nonneg (mul_nonneg hD₁_pos.le (by linarith)) (div_nonneg hr_pos.le hrA_add_pos.le)
    have hspan2 : ∀ s : ℝ, (1 - q₃) * t ≤ s → s ≤ t → SpanControl a r A s :=
      fun s hs _ => hspan s (by linarith)
    have hϑ_le_t2 : (1 - 2 * ε) * ((1 - ε) * t) ≤ (1 - 2 * ε) * ((1 - q₃) * t) :=
      mul_le_mul_of_nonneg_left h1εt_le_1q₃t h12ε_pos.le
    have hc2 : ∀ v : ℝ,
        c₁' ≤ (arcCount a ⌊(1 - q₃) * t⌋₊ v (D₁ / ((1 - q₃) * t)) : ℝ) := fun v =>
      first_transfer_lower a ha r k A ε D₁ T₀ hA hAr hε_pos (by linarith) hkε hD₁ hspan
        ((1 - q₃) * t) (by linarith) (by linarith) v
    have hC2b := le_arcCount_of_earlier a ha r 1 hr1 (le_refl 1) A D D₁ q₃ c₁' t hD0 hD₁_pos
      hq₃_eq hq₃_lt_1 (by linarith) (by linarith) (by linarith) hspan2 hc₁'_nonneg hc2 x
    let X : ℝ := D * (1 - q₃) - A * (3 - q₃)
    let Z : ℝ := (1 - 3 * ε) * ((r : ℝ) / ((r : ℝ) + A))
    have hrew : (D * (1 - q₃) - ((1 : ℕ) : ℝ) * A * (3 - q₃)) / D₁ * c₁' = X * Z := by
      dsimp [X, Z, c₁']
      rw [Nat.cast_one]
      have e : (D * (1 - q₃) - 1 * A * (3 - q₃)) / D₁ *
          (D₁ * (1 - 3 * ε) * ((r : ℝ) / ((r : ℝ) + A))) =
          (D * (1 - q₃) - A * (3 - q₃)) * ((1 - 3 * ε) * ((r : ℝ) / ((r : ℝ) + A))) *
          (D₁ / D₁) := by ring
      rw [e, div_self hD₁_pos.ne', mul_one]
    have hZ : 1 - 4 * ε ≤ Z := by
      have h1 : (1 - 3 * ε) * (1 - ε) ≤ Z := mul_le_mul_of_nonneg_left hr4 (by linarith)
      have h2 : (1 - 3 * ε) * (1 - ε) - (1 - 4 * ε) = 3 * ε ^ 2 := by ring
      have h3 : 0 ≤ 3 * ε ^ 2 := by positivity
      linarith
    let X' : ℝ := D - ε * D - 3 * A
    have hX'_le_X : X' ≤ X := by
      have hdiff : X - X' = (ε - q₃) * D + q₃ * A := by dsimp [X, X']; ring
      have h1 : 0 ≤ (ε - q₃) * D := mul_nonneg (by linarith) hD0
      have h2 : 0 ≤ q₃ * A := mul_nonneg hq₃_pos.le (by linarith)
      linarith
    have hX'_le_D : X' ≤ D := by
      have hεD : 0 ≤ ε * D := mul_nonneg hε_pos.le hD0
      dsimp [X']
      linarith
    have hεD_le_εS : ε * D ≤ ε * S := mul_le_mul_of_nonneg_left hDS hε_pos.le
    have hεS : 10 * (ε * S) ≤ 1 := by
      have h1 : 10 * ε * S ≤ 10 * ε * (S + 3 * A) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have e : 10 * (ε * S) = 10 * ε * S := by ring
      linarith
    rcases le_or_gt X' 0 with hX'0 | hX'0
    · have hcnt0 : (0 : ℝ) ≤ (arcCount a ⌊t⌋₊ x (D / t) : ℝ) := Nat.cast_nonneg _
      dsimp [X'] at hX'0
      linarith
    · have hX_pos : 0 < X := lt_of_lt_of_le hX'0 hX'_le_X
      have h1 : X * (1 - 4 * ε) ≤ X * Z := mul_le_mul_of_nonneg_left hZ hX_pos.le
      have h2 : X' * (1 - 4 * ε) ≤ X * (1 - 4 * ε) :=
        mul_le_mul_of_nonneg_right hX'_le_X (by linarith)
      have h3 : 4 * (ε * X') ≤ 4 * (ε * D) := by
        have h3' : (4 * ε) * X' ≤ (4 * ε) * D :=
          mul_le_mul_of_nonneg_left hX'_le_D (by linarith)
        have e1 : 4 * (ε * X') = (4 * ε) * X' := by ring
        have e2 : 4 * (ε * D) = (4 * ε) * D := by ring
        linarith
      have h4 : X' * (1 - 4 * ε) = X' - 4 * (ε * X') := by ring
      have h5 : X' = D - ε * D - 3 * A := rfl
      linarith
  exact abs_le.2 ⟨hlo, hup⟩

/-- F (Korsky, Lemma 2.1 and (3.2), applied twice): span control with a fixed `A` gives counting
control with error `3 A + 1 / 2` on all arcs of length `D / n` with `0 ≤ D ≤ S`, once `r` is
large. -/
theorem count_control_of_span_control (A S : ℝ) (hA : 1 ≤ A) (hS : 0 ≤ S) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ a : ℕ → ℝ, Function.Injective (fun k => Int.fract (a k)) →
      (∀ᶠ t : ℝ in atTop, SpanControl a r A t) →
      ∀ᶠ n : ℕ in atTop, CountControl a (3 * A + 1 / 2) S n := by
  let ε : ℝ := 1 / (10 * (S + 3 * A))
  have hS3A : 3 ≤ S + 3 * A := by linarith
  have hε_pos : 0 < ε := div_pos one_pos (by linarith)
  have hε_mul : 10 * ε * (S + 3 * A) = 1 := by
    dsimp [ε]
    have heq : 10 * (1 / (10 * (S + 3 * A))) * (S + 3 * A) =
        (10 * (S + 3 * A)) / (10 * (S + 3 * A)) := by ring
    rw [heq, div_self (by linarith)]
  have hε_le : ε ≤ 1 / 30 := by
    have h1 : 10 * ε * 3 ≤ 10 * ε * (S + 3 * A) :=
      mul_le_mul_of_nonneg_left hS3A (by linarith)
    linarith
  let k : ℕ := ⌈1 / ε⌉₊
  have hkε : 1 ≤ (k : ℝ) * ε := by
    have hk_ge : 1 / ε ≤ (k : ℝ) := Nat.le_ceil (1 / ε)
    have h1 : (1 / ε) * ε ≤ (k : ℝ) * ε := mul_le_mul_of_nonneg_right hk_ge hε_pos.le
    rwa [one_div_mul_cancel hε_pos.ne'] at h1
  let D₁ : ℝ := 3 * (k : ℝ) * A / ε
  have hD₁ : D₁ * ε = 3 * (k : ℝ) * A := div_mul_cancel₀ _ hε_pos.ne'
  let r₀ : ℕ := ⌈(D₁ + 2 * A) / ε⌉₊
  refine ⟨r₀, fun r hr a ha hspan_ev => ?_⟩
  have hr_ge : D₁ + 2 * A ≤ ε * (r : ℝ) := by
    have h1 : (D₁ + 2 * A) / ε ≤ (r : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.2 hr)
    have h2 : D₁ + 2 * A ≤ (r : ℝ) * ε := (div_le_iff₀ hε_pos).1 h1
    linarith
  rw [Filter.eventually_atTop] at hspan_ev ⊢
  obtain ⟨T₀, hT₀⟩ := hspan_ev
  let ϑ : ℝ := (1 - 2 * ε) * (1 - ε)
  have hϑ_pos : 0 < ϑ := mul_pos (by linarith) (by linarith)
  let Θ : ℝ := max T₀ (S + D₁ + (r : ℝ) + A + 1)
  refine ⟨⌈Θ / ϑ⌉₊, fun n hn x D hD0 hDS => ?_⟩
  have hn_ge : Θ / ϑ ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.2 hn)
  have hϑn : Θ ≤ ϑ * (n : ℝ) := by
    have h1 : Θ ≤ (n : ℝ) * ϑ := (div_le_iff₀ hϑ_pos).1 hn_ge
    linarith
  have hϑn_eq : ϑ * (n : ℝ) = (1 - 2 * ε) * ((1 - ε) * (n : ℝ)) := by dsimp [ϑ]; ring
  have htT : T₀ ≤ (1 - 2 * ε) * ((1 - ε) * (n : ℝ)) := by
    have h1 : T₀ ≤ Θ := le_max_left _ _
    linarith
  have ht : S + D₁ + (r : ℝ) + A < (1 - 2 * ε) * ((1 - ε) * (n : ℝ)) := by
    have h1 : S + D₁ + (r : ℝ) + A + 1 ≤ Θ := le_max_right _ _
    linarith
  simpa only [Nat.floor_natCast] using
    second_transfer a ha r k A S ε D₁ T₀ hA hS rfl hkε hD₁ hr_ge hT₀ (n : ℝ) htT ht x D hD0 hDS

/- ## L: localization to a finite list (builder: localization) -/

lemma liftPt_add_nat_mul_period (a : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (j : ℤ) (k : ℕ) :
    liftPt a n (j + (k : ℤ) * (n : ℤ)) = liftPt a n j + (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hidx : j + ((k + 1 : ℕ) : ℤ) * (n : ℤ) = (j + (k : ℤ) * (n : ℤ)) + (n : ℤ) := by
      push_cast
      ring
    rw [hidx, liftPt_add_period a hn, ih]
    push_cast
    ring

lemma liftPt_add_int_mul_period (a : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (j m : ℤ) :
    liftPt a n (j + m * (n : ℤ)) = liftPt a n j + (m : ℝ) := by
  cases m with
  | ofNat k =>
    simpa using liftPt_add_nat_mul_period a hn j k
  | negSucc k =>
    have h := liftPt_add_nat_mul_period a hn (j + Int.negSucc k * (n : ℤ)) (k + 1)
    have hidx : j + Int.negSucc k * (n : ℤ) + ((k + 1 : ℕ) : ℤ) * (n : ℤ) = j := by
      rw [Int.negSucc_eq]
      push_cast
      ring
    rw [hidx] at h
    have hcast : ((Int.negSucc k : ℤ) : ℝ) = -((k + 1 : ℕ) : ℝ) := by
      rw [Int.cast_negSucc]
    linarith

lemma liftPt_gap_ge_minSpan (a : ℕ → ℝ) (ha : Function.Injective fun k => Int.fract (a k))
    {n : ℕ} (hn : 0 < n) {j₁ j₂ : ℤ} (h : j₁ < j₂) :
    Erdos1221.minSpan a n 1 ≤ liftPt a n j₂ - liftPt a n j₁ := by
  have h1 := (liftPt_span_bounds a hn 1 (Erdos1221.minSpan a n 1) (Erdos1221.maxSpan a n 1)
    (fun i hi => ⟨minSpan_le_rSpan a 1 hi, rSpan_le_maxSpan a 1 hi⟩) j₁).1
  have h2 : liftPt a n (j₁ + 1) ≤ liftPt a n j₂ :=
    (liftPt_strictMono a ha hn).monotone (by omega)
  have h1' : Erdos1221.minSpan a n 1 ≤ liftPt a n (j₁ + 1) - liftPt a n j₁ := by
    simpa using h1
  linarith

lemma arcCount_le_one_of_lt_minSpan (a : ℕ → ℝ) (ha : Function.Injective fun k => Int.fract (a k))
    {n : ℕ} (hn : 0 < n) (c lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1)
    (hgap : lam < Erdos1221.minSpan a n 1) :
    arcCount a n c lam ≤ 1 := by
  rw [arcCount_eq_ncard a ha hn c lam h0 h1]
  have hsub : {j : ℤ | c < liftPt a n j ∧ liftPt a n j ≤ c + lam}.Subsingleton := by
    intro j₁ hj₁ j₂ hj₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hsep := liftPt_gap_ge_minSpan a ha hn hlt
      linarith [hj₁.1, hj₂.2]
    · have hsep := liftPt_gap_ge_minSpan a ha hn hlt
      linarith [hj₂.1, hj₁.2]
  rcases hsub.eq_empty_or_singleton with hEq | ⟨j, hEq⟩
  · rw [hEq, Set.ncard_empty]
    exact Nat.zero_le 1
  · rw [hEq, Set.ncard_singleton]

lemma arcCount_mono_n (a : ℕ → ℝ) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (c lam : ℝ) :
    arcCount a n₁ c lam ≤ arcCount a n₂ c lam := by
  unfold arcCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

lemma fract_sub_eq_fract_fract_sub (y μ : ℝ) :
    Int.fract (y - μ) = Int.fract (Int.fract y - μ) := by
  have h : y - μ = (Int.fract y - μ) + (⌊y⌋ : ℝ) := by
    linarith [Int.fract_add_floor y]
  rw [h, Int.fract_add_intCast]

lemma fract_eq_fract_fract_sub_add (y μ : ℝ) :
    Int.fract y = Int.fract (Int.fract (y - μ) + μ) := by
  have h : y = (Int.fract (y - μ) + μ) + (⌊y - μ⌋ : ℝ) := by
    linarith [Int.fract_add_floor (y - μ)]
  conv_lhs => rw [h]
  rw [Int.fract_add_intCast]

lemma arcCount_add (a : ℕ → ℝ) (n : ℕ) (c μ lam : ℝ)
    (hμ : 0 ≤ μ) (hμlam : μ ≤ lam) (hlam : lam < 1) :
    arcCount a n c lam = arcCount a n c μ + arcCount a n (c + μ) (lam - μ) := by
  unfold arcCount
  set s := (Finset.range n).filter (fun k => Int.fract (a k - c) ∈ Set.Ioc (0 : ℝ) lam)
  set s₁ := (Finset.range n).filter (fun k => Int.fract (a k - c) ∈ Set.Ioc (0 : ℝ) μ)
  set s₂ := (Finset.range n).filter (fun k => Int.fract (a k - (c + μ)) ∈ Set.Ioc (0 : ℝ) (lam - μ))
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_filter]
    intro k _ h1 h2
    have hsub : a k - (c + μ) = (a k - c) - μ := by ring
    rw [hsub] at h2
    have hfr := fract_sub_eq_fract_fract_sub (a k - c) μ
    rw [hfr] at h2
    rcases lt_or_eq_of_le h1.2 with hlt | heq
    · have hshift : Int.fract (a k - c) - μ =
          (Int.fract (a k - c) - μ + 1) + ((-1 : ℤ) : ℝ) := by
        push_cast
        ring
      have hself : Int.fract (Int.fract (a k - c) - μ + 1) =
          Int.fract (a k - c) - μ + 1 :=
        Int.fract_eq_self.mpr ⟨by linarith [h1.1], by linarith⟩
      rw [hshift, Int.fract_add_intCast, hself] at h2
      linarith [h1.1, h2.2]
    · rw [heq, sub_self, Int.fract_zero] at h2
      linarith [h2.1]
  have hunion : s = s₁ ∪ s₂ := by
    ext k
    simp only [s, s₁, s₂, Finset.mem_filter, Finset.mem_union, Set.mem_Ioc]
    have hsub : a k - (c + μ) = (a k - c) - μ := by ring
    rw [hsub]
    constructor
    · rintro ⟨hk, h0, hle⟩
      by_cases hleμ : Int.fract (a k - c) ≤ μ
      · exact Or.inl ⟨hk, h0, hleμ⟩
      · right
        push Not at hleμ
        have hself : Int.fract (Int.fract (a k - c) - μ) = Int.fract (a k - c) - μ :=
          Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        rw [fract_sub_eq_fract_fract_sub, hself]
        exact ⟨hk, by linarith, by linarith⟩
    · rintro (⟨hk, h0, hle⟩ | ⟨hk, h0, hle⟩)
      · exact ⟨hk, h0, le_trans hle hμlam⟩
      · have hself : Int.fract (Int.fract ((a k - c) - μ) + μ) =
            Int.fract ((a k - c) - μ) + μ :=
          Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        rw [fract_eq_fract_fract_sub_add (a k - c) μ, hself]
        exact ⟨hk, by linarith, by linarith⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]

lemma exists_liftPt_eq_add_fract (a : ℕ → ℝ) {N : ℕ} (hN : 0 < N) (c : ℝ) {k : ℕ} (hk : k < N) :
    ∃ j : ℤ, liftPt a N j = c + Int.fract (a k - c) := by
  obtain ⟨j₀, _, _, hj₀⟩ := exists_liftPt_eq_fract a k hk
  refine ⟨j₀ + (-⌊liftPt a N j₀ - c⌋) * (N : ℤ), ?_⟩
  rw [liftPt_add_int_mul_period a hN j₀ (-⌊liftPt a N j₀ - c⌋)]
  have hfr : Int.fract (a k - c) = Int.fract (liftPt a N j₀ - c) := by
    rw [hj₀]
    exact fract_sub_eq_fract_fract_sub (a k) c
  rw [hfr]
  have hfl := Int.fract_add_floor (liftPt a N j₀ - c)
  push_cast
  linarith

/-- L (Korsky, Lemma 4.2): eventual counting control with error `B` on arcs of length up to
`L / n` gives a list of `L` points in `(0, 1)` all of whose prefixes have counting error at
most `B`. -/
theorem localize (a : ℕ → ℝ) (ha : Function.Injective fun k => Int.fract (a k))
    (B : ℝ) (hB : 1 ≤ B) (L : ℕ) (hL : 2 ≤ L)
    (h : ∀ᶠ n : ℕ in atTop, CountControl a B L n) :
    ∃ z : Fin L → ℝ, (∀ i, z i ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ j ≤ L, ∀ x ∈ Set.Icc (0 : ℝ) 1, |prefixErr z j x| ≤ B := by
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.mp h
  set n₀ : ℕ := max n₁ 1
  have hn₀_pos : 0 < n₀ := lt_of_lt_of_le Nat.one_pos (le_max_right n₁ 1)
  have hcc : ∀ n ≥ n₀, CountControl a B L n :=
    fun n hn => hn₁ n (le_trans (le_max_left n₁ 1) hn)
  set δ : ℝ := Erdos1221.minSpan a n₀ 1
  have hδ_pos : 0 < δ := minSpan_pos a ha hn₀_pos Nat.one_pos
  obtain ⟨M, hM⟩ := exists_nat_gt ((L : ℝ) / δ)
  set N : ℕ := max (max L n₀ + 1) M
  have hL_lt_N : L < N := by
    have h1 : L < max L n₀ + 1 := Nat.lt_succ_of_le (le_max_left L n₀)
    exact lt_of_lt_of_le h1 (le_max_left _ _)
  have hN_pos : 0 < N := lt_trans (by omega : 0 < L) hL_lt_N
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hLN_lt_δ : (L : ℝ) / (N : ℝ) < δ := by
    have hMN : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right (max L n₀ + 1) M
    have hLδN : (L : ℝ) / δ < (N : ℝ) := lt_of_lt_of_le hM hMN
    rw [div_lt_iff₀ hN_pos_r]
    have := (div_lt_iff₀ hδ_pos).mp hLδN
    linarith
  have hLN_lt_1 : (L : ℝ) / (N : ℝ) < 1 := by
    rw [div_lt_one hN_pos_r]
    exact_mod_cast hL_lt_N
  obtain ⟨i₀, _, hi₀⟩ := exists_rSpan_eq_minSpan a hN_pos L
  set ℓ : ℝ := liftPt a N ((i₀ : ℤ) + (L : ℤ)) - liftPt a N (i₀ : ℤ)
  have hℓ_eq : ℓ = Erdos1221.minSpan a N L := by
    have hsp := rSpan_eq_liftPt a N L i₀
    rw [Nat.cast_add] at hsp
    linarith [hi₀, hsp]
  have hℓ_pos : 0 < ℓ := by
    rw [hℓ_eq]
    exact minSpan_pos a ha hN_pos (by omega)
  have hNℓ_le_L : (N : ℝ) * ℓ ≤ (L : ℝ) := by
    rw [hℓ_eq]
    exact mul_minSpan_le a hN_pos L
  have hℓ_le_LN : ℓ ≤ (L : ℝ) / (N : ℝ) := by
    rw [le_div_iff₀ hN_pos_r]
    linarith
  have hℓ_lt_δ : ℓ < δ := lt_of_le_of_lt hℓ_le_LN hLN_lt_δ
  have hℓ_lt_1 : ℓ < 1 := lt_of_le_of_lt hℓ_le_LN hLN_lt_1
  set δN : ℝ := Erdos1221.minSpan a N 1
  have hδN_pos : 0 < δN := minSpan_pos a ha hN_pos Nat.one_pos
  set η : ℝ := δN / 2
  have hη_pos : 0 < η := by positivity
  have hη_lt : η < δN := half_lt_self hδN_pos
  set c : ℝ := liftPt a N (i₀ : ℤ) + η
  have hIoc_iff : ∀ j : ℤ, (c < liftPt a N j ∧ liftPt a N j ≤ c + ℓ) ↔
      ((i₀ : ℤ) < j ∧ j ≤ (i₀ : ℤ) + (L : ℤ)) := by
    intro j
    constructor
    · rintro ⟨hlo, hhi⟩
      constructor
      · by_contra hle
        push Not at hle
        have := (liftPt_strictMono a ha hN_pos).monotone hle
        linarith
      · by_contra hgt
        push Not at hgt
        have hsep := liftPt_gap_ge_minSpan a ha hN_pos hgt
        linarith
    · rintro ⟨hlo, hhi⟩
      have hsep := liftPt_gap_ge_minSpan a ha hN_pos hlo
      have hmono := (liftPt_strictMono a ha hN_pos).monotone hhi
      exact ⟨by linarith, by linarith⟩
  have hIoc_lt : ∀ j : ℤ, c < liftPt a N j → liftPt a N j ≤ c + ℓ → liftPt a N j < c + ℓ := by
    intro j hlo hhi
    have hmem := (hIoc_iff j).mp ⟨hlo, hhi⟩
    have hmono := (liftPt_strictMono a ha hN_pos).monotone hmem.2
    linarith
  set S : Finset ℕ := (Finset.range N).filter (fun k => Int.fract (a k - c) ∈ Set.Ioc (0 : ℝ) ℓ)
  have hScard : S.card = L := by
    have h1 : S.card = arcCount a N c ℓ := rfl
    rw [h1, arcCount_eq_ncard a ha hN_pos c ℓ hℓ_pos.le hℓ_lt_1]
    have hset : {j : ℤ | c < liftPt a N j ∧ liftPt a N j ≤ c + ℓ} =
        ((Finset.Ioc (i₀ : ℤ) ((i₀ : ℤ) + (L : ℤ)) : Finset ℤ) : Set ℤ) := by
      ext j
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Ioc]
      exact hIoc_iff j
    rw [hset, Set.ncard_coe_finset, Int.card_Ioc]
    have hsub : ((i₀ : ℤ) + (L : ℤ)) - (i₀ : ℤ) = (L : ℤ) := by ring
    rw [hsub]
    exact Int.toNat_natCast L
  set e : Fin L ↪o ℕ := S.orderEmbOfFin hScard
  have he_mem : ∀ i : Fin L, e i ∈ S := Finset.orderEmbOfFin_mem S hScard
  have he_range : Set.range e = (S : Set ℕ) := Finset.range_orderEmbOfFin S hScard
  let z : Fin L → ℝ := fun i => Int.fract (a (e i) - c) / ℓ
  have hz_mem : ∀ i : Fin L, z i ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i
    have hiS := he_mem i
    simp only [S, Finset.mem_filter, Finset.mem_range] at hiS
    obtain ⟨hj, hjeq⟩ := exists_liftPt_eq_add_fract a hN_pos c hiS.1
    have hlt : liftPt a N hj < c + ℓ :=
      hIoc_lt hj (by linarith [hiS.2.1]) (by linarith [hiS.2.2])
    have hfr_lt : Int.fract (a (e i) - c) < ℓ := by linarith
    exact ⟨div_pos hiS.2.1 hℓ_pos, (div_lt_one hℓ_pos).mpr hfr_lt⟩
  refine ⟨z, hz_mem, fun j hj x hx => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · have hemp : Finset.univ.filter (fun i : Fin L => (i : ℕ) < 0 ∧ z i ≤ x) = ∅ := by
      ext i
      simp
    unfold prefixErr
    rw [hemp, Finset.card_empty]
    simp only [Nat.cast_zero, zero_mul, sub_zero, abs_zero]
    linarith
  · set iLast : Fin L := ⟨j - 1, by omega⟩
    set n : ℕ := e iLast + 1
    have hn_pos : 0 < n := Nat.succ_pos _
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hn_le_N : n ≤ N := by
      have hmem := he_mem iLast
      simp only [S, Finset.mem_filter, Finset.mem_range] at hmem
      exact Nat.succ_le_of_lt hmem.1
    have he_lt_n_iff : ∀ i : Fin L, e i < n ↔ (i : ℕ) < j := by
      intro i
      have h1 : e i < n ↔ e i ≤ e iLast := Nat.lt_succ_iff
      rw [h1, e.le_iff_le]
      change (i : ℕ) ≤ j - 1 ↔ (i : ℕ) < j
      omega
    have hcard_eq : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        (Finset.univ.filter (fun i : Fin L => (i : ℕ) < j ∧ z i ≤ u)).card =
          arcCount a n c (u * ℓ) := by
      intro u hu
      unfold arcCount
      refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hiS := he_mem i
        simp only [S, Finset.mem_filter, Finset.mem_range] at hiS
        simp only [Finset.mem_filter, Finset.mem_range, Set.mem_Ioc]
        refine ⟨(he_lt_n_iff i).mpr hi.1, hiS.2.1, ?_⟩
        exact (div_le_iff₀ hℓ_pos).mp hi.2
      · intro i₁ _ i₂ _ hEq
        exact e.injective hEq
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range, Set.mem_Ioc] at hk
        have hkS : k ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_range, Set.mem_Ioc]
          refine ⟨lt_of_lt_of_le hk.1 hn_le_N, hk.2.1, ?_⟩
          have : u * ℓ ≤ 1 * ℓ := mul_le_mul_of_nonneg_right hu.2 hℓ_pos.le
          linarith [hk.2.2]
        have hk_ran : k ∈ Set.range e := by
          rw [he_range]
          exact hkS
        obtain ⟨i, hiEq⟩ := hk_ran
        refine ⟨i, ?_, hiEq⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨(he_lt_n_iff i).mp (hiEq.symm ▸ hk.1), ?_⟩
        rw [div_le_iff₀ hℓ_pos]
        exact hiEq.symm ▸ hk.2.2
    have hcard_j : (Finset.univ.filter (fun i : Fin L => (i : ℕ) < j)).card = j := by
      have hbij : (Finset.univ.filter (fun i : Fin L => (i : ℕ) < j)).card =
          (Finset.range j).card := by
        refine Finset.card_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr hi
        · intro i₁ _ i₂ _ hEq
          exact Fin.ext hEq
        · intro m hm
          have hm' : m < j := Finset.mem_range.mp hm
          refine ⟨⟨m, lt_of_lt_of_le hm' hj⟩, ?_, rfl⟩
          simp [hm']
      rw [hbij, Finset.card_range]
    have harc_j : arcCount a n c ℓ = j := by
      have h1 := hcard_eq 1 ⟨by norm_num, le_rfl⟩
      rw [one_mul] at h1
      have hfilt : (Finset.univ.filter (fun i : Fin L => (i : ℕ) < j ∧ z i ≤ 1)) =
          Finset.univ.filter (fun i : Fin L => (i : ℕ) < j) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.1, fun hlt => ⟨hlt, (hz_mem i).2.le⟩⟩
      rw [← h1, hfilt, hcard_j]
    rcases le_or_gt n n₀ with hn_le_n₀ | hn₀_lt_n
    · have hj_le_1 : j ≤ 1 := by
        calc j = arcCount a n c ℓ := harc_j.symm
          _ ≤ arcCount a n₀ c ℓ := arcCount_mono_n a hn_le_n₀ c ℓ
          _ ≤ 1 := arcCount_le_one_of_lt_minSpan a ha hn₀_pos c ℓ hℓ_pos.le hℓ_lt_1 hℓ_lt_δ
      have hj_eq_1 : j = 1 := by omega
      have hcx_le : (Finset.univ.filter (fun i : Fin L => (i : ℕ) < j ∧ z i ≤ x)).card ≤ 1 := by
        calc (Finset.univ.filter (fun i : Fin L => (i : ℕ) < j ∧ z i ≤ x)).card
            ≤ (Finset.univ.filter (fun i : Fin L => (i : ℕ) < j)).card := by
              refine Finset.card_le_card fun i hi => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              exact hi.1
          _ = j := hcard_j
          _ = 1 := hj_eq_1
      have hcx_le_r :
          ((Finset.univ.filter (fun i : Fin L => (i : ℕ) < j ∧ z i ≤ x)).card : ℝ) ≤ 1 := by
        exact_mod_cast hcx_le
      have hcx_nonneg :
          (0 : ℝ) ≤ ((Finset.univ.filter (fun i : Fin L => (i : ℕ) < j ∧ z i ≤ x)).card : ℝ) :=
        Nat.cast_nonneg _
      unfold prefixErr
      rw [hj_eq_1] at hcx_le_r hcx_nonneg ⊢
      rw [Nat.cast_one, one_mul, abs_le]
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · have hcn : CountControl a B L n := hcc n (le_of_lt hn₀_lt_n)
      have hn_le_N_r : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn_le_N
      have hnℓ_le_L : (n : ℝ) * ℓ ≤ (L : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right hn_le_N_r hℓ_pos.le) hNℓ_le_L
      set f : ℝ → ℝ := fun u => (arcCount a n c (u * ℓ) : ℝ) - (n : ℝ) * ℓ * u
      have hfx : |f x| ≤ B := by
        have hD0 : 0 ≤ (n : ℝ) * (x * ℓ) := mul_nonneg hn_pos_r.le (mul_nonneg hx.1 hℓ_pos.le)
        have hDL : (n : ℝ) * (x * ℓ) ≤ (L : ℝ) := by
          have hxℓ : x * ℓ ≤ ℓ := by nlinarith [hx.2]
          exact le_trans (mul_le_mul_of_nonneg_left hxℓ hn_pos_r.le) hnℓ_le_L
        have h1 := hcn c ((n : ℝ) * (x * ℓ)) hD0 hDL
        rw [mul_div_cancel_left₀ _ hn_pos_r.ne'] at h1
        have hfeq : f x = (arcCount a n c (x * ℓ) : ℝ) - (n : ℝ) * (x * ℓ) := by
          simp only [f]
          ring
        rw [hfeq]
        exact h1
      have hf1x : |f 1 - f x| ≤ B := by
        have hD0 : 0 ≤ (n : ℝ) * ((1 - x) * ℓ) :=
          mul_nonneg hn_pos_r.le (mul_nonneg (by linarith [hx.2]) hℓ_pos.le)
        have hDL : (n : ℝ) * ((1 - x) * ℓ) ≤ (L : ℝ) := by
          have h1xℓ : (1 - x) * ℓ ≤ ℓ := by nlinarith [hx.1]
          exact le_trans (mul_le_mul_of_nonneg_left h1xℓ hn_pos_r.le) hnℓ_le_L
        have h1 := hcn (c + x * ℓ) ((n : ℝ) * ((1 - x) * ℓ)) hD0 hDL
        rw [mul_div_cancel_left₀ _ hn_pos_r.ne'] at h1
        have hadd := arcCount_add a n c (x * ℓ) ℓ (mul_nonneg hx.1 hℓ_pos.le)
          (by nlinarith [hx.2]) hℓ_lt_1
        have hsub_len : (1 - x) * ℓ = ℓ - x * ℓ := by ring
        rw [hsub_len] at h1
        have hadd_r : (arcCount a n c ℓ : ℝ) =
            (arcCount a n c (x * ℓ) : ℝ) + (arcCount a n (c + x * ℓ) (ℓ - x * ℓ) : ℝ) := by
          exact_mod_cast hadd
        have hdiff : f 1 - f x =
            (arcCount a n (c + x * ℓ) (ℓ - x * ℓ) : ℝ) - (n : ℝ) * (ℓ - x * ℓ) := by
          simp only [f, one_mul]
          rw [hadd_r]
          ring
        rw [hdiff]
        exact h1
      have herr_eq : prefixErr z j x = (1 - x) * f x - x * (f 1 - f x) := by
        unfold prefixErr
        rw [hcard_eq x hx]
        have hj_r : (j : ℝ) = (arcCount a n c ℓ : ℝ) := by exact_mod_cast harc_j.symm
        rw [hj_r]
        simp only [f, one_mul]
        ring
      rw [herr_eq]
      have htri : |(1 - x) * f x - x * (f 1 - f x)| ≤
          |(1 - x) * f x| + |x * (f 1 - f x)| := abs_sub _ _
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hx.2), abs_of_nonneg hx.1] at htri
      have hmul1 : (1 - x) * |f x| ≤ (1 - x) * B :=
        mul_le_mul_of_nonneg_left hfx (sub_nonneg.mpr hx.2)
      have hmul2 : x * |f 1 - f x| ≤ x * B :=
        mul_le_mul_of_nonneg_left hf1x hx.1
      linarith

/- ## G: assembly (lead) -/

/-- G1 (Theorem R): for every fixed `A ≥ 1`, once `r` is large, every sequence of distinct points
has `limsup M / m ≥ 1 + A / r`. -/
theorem ratio_lower_bound (A : ℝ) (hA : 1 ≤ A) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ a : ℕ → ℝ, Function.Injective (fun k => Int.fract (a k)) →
      ENNReal.ofReal (1 + A / r) ≤
        limsup (fun n : ℕ => ENNReal.ofReal (Erdos1221.maxSpan a n r) /
          ENNReal.ofReal (Erdos1221.minSpan a n r)) atTop := by
  obtain ⟨t, ht⟩ := exists_nat_gt (128 * (3 * A + 1))
  obtain ⟨r₁, hr₁⟩ := count_control_of_span_control A ((3 ^ t : ℕ) : ℝ) hA (by positivity)
  refine ⟨max r₁ 1, fun r hr a ha => ?_⟩
  have hr1 : 1 ≤ r := le_trans (le_max_right _ _) hr
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨C, hC0, hCA, hev⟩ :=
    eventually_ratio_le_of_limsup_lt a ha r hr1 A (by linarith) hlt
  have hspan := span_control_of_ratio a ha r hr1 A C hC0 hCA hev
  have hcount := hr₁ r (le_trans (le_max_left _ _) hr) a ha hspan
  have ht1 : 1 ≤ t := by
    have h1 : (1 : ℝ) < t := by linarith
    exact_mod_cast h1.le
  have hL : 2 ≤ 3 ^ t :=
    calc 2 ≤ 3 ^ 1 := by norm_num
      _ ≤ 3 ^ t := Nat.pow_le_pow_right (by norm_num) ht1
  obtain ⟨z, hz01, hzB⟩ := localize a ha (3 * A + 1 / 2) (by linarith) (3 ^ t) hL hcount
  obtain ⟨j, hj, x, hx, hW⟩ :=
    crude_discrepancy t z (fun i => ⟨(hz01 i).1.le, (hz01 i).2⟩)
  have hB := hzB j hj x ⟨hx.1, hx.2.le⟩
  have hlt' : 3 * A + 1 / 2 < (t : ℝ) / 128 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 128)]
    linarith
  linarith

end Erdos1221Ratio

/-- Erdős 1221 part iii: `r (μ_r - 1) → ∞`. -/
theorem Erdos1221.part_iii :
    ∀ K : ℝ, ∀ᶠ r : ℕ in Filter.atTop, ENNReal.ofReal (1 + K / r) < Erdos1221.mu r := by
  intro K
  have hA1 : (1 : ℝ) ≤ max K 0 + 1 := by
    have := le_max_right K 0
    linarith
  obtain ⟨r₀, hr₀⟩ := Erdos1221Ratio.ratio_lower_bound (max K 0 + 1) hA1
  filter_upwards [Filter.eventually_ge_atTop (max r₀ 1)] with r hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast le_trans (le_max_right _ _) hr
  have hrpos : (0 : ℝ) < r := by linarith
  have hle : ENNReal.ofReal (1 + (max K 0 + 1) / r) ≤ Erdos1221.mu r := by
    unfold Erdos1221.mu
    exact le_iInf₂ fun a ha => hr₀ r (le_trans (le_max_left _ _) hr) a ha
  refine lt_of_lt_of_le ?_ hle
  have hdiv : K / r < (max K 0 + 1) / r := by
    have := le_max_left K 0
    exact (div_lt_div_iff_of_pos_right hrpos).2 (by linarith)
  have hpos : 0 < 1 + (max K 0 + 1) / r := by
    have : 0 ≤ (max K 0 + 1) / r := div_nonneg (by linarith) hrpos.le
    linarith
  exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 (by linarith)
end


section ExtraBounds

open Filter

theorem Erdos1221.part_big_gt_one_add : ∀ K : ℝ,
    ∀ᶠ r : ℕ in Filter.atTop, ENNReal.ofReal (1 + K / r) < Erdos1221.bigLambda r := by
  intro K
  have h1 : ∀ᶠ r : ℕ in Filter.atTop, ENNReal.ofReal ((r : ℝ) + 0) < Erdos1221.bigLambda r :=
    Erdos1221.part_i 0
  have h2 : ∀ᶠ r : ℕ in Filter.atTop, 2 ≤ r := Filter.eventually_ge_atTop 2
  obtain ⟨N, hN⟩ := exists_nat_ge |K|
  have h3 : ∀ᶠ r : ℕ in Filter.atTop, N + 2 ≤ r := Filter.eventually_ge_atTop (N + 2)
  filter_upwards [h1, h2, h3] with r hr1 hr2 hr3
  have hrpos : (0 : ℝ) < r := by positivity
  have hK : K / r ≤ 1 := by
    rw [div_le_one hrpos]
    have hKabs : K ≤ |K| := le_abs_self K
    have hN' : |K| ≤ (N : ℝ) := by exact_mod_cast hN
    have hr' : (N : ℝ) + 2 ≤ r := by exact_mod_cast hr3
    linarith
  have hr2' : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  have hle : ENNReal.ofReal (1 + K / r) ≤ ENNReal.ofReal ((r : ℝ) + 0) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  exact lt_of_le_of_lt hle hr1

private lemma sqrt2_seq_lt_ne {k₁ k₂ : ℕ} (hlt : k₁ < k₂) :
    Int.fract ((k₁ : ℝ) * Real.sqrt 2) ≠ Int.fract ((k₂ : ℝ) * Real.sqrt 2) := by
  intro h
  have hkpos : (0 : ℝ) < ((k₂ - k₁ : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hlt
  have hsub : Int.fract ((k₂ : ℝ) * Real.sqrt 2) - Int.fract ((k₁ : ℝ) * Real.sqrt 2) = 0 := by
    rw [h, sub_self]
  rw [Int.fract, Int.fract] at hsub
  have hcast : ((k₂ : ℝ) * Real.sqrt 2 - (k₁ : ℝ) * Real.sqrt 2) =
      ((k₂ - k₁ : ℕ) : ℝ) * Real.sqrt 2 := by
    rw [Nat.cast_sub hlt.le]; ring
  have hint : ((k₂ - k₁ : ℕ) : ℝ) * Real.sqrt 2 =
      ((⌊(k₂ : ℝ) * Real.sqrt 2⌋ - ⌊(k₁ : ℝ) * Real.sqrt 2⌋ : ℤ) : ℝ) := by
    rw [← hcast]
    push_cast
    linarith
  have hrat : Real.sqrt 2 =
      ((((⌊(k₂ : ℝ) * Real.sqrt 2⌋ - ⌊(k₁ : ℝ) * Real.sqrt 2⌋ : ℤ) : ℚ) /
        ((k₂ - k₁ : ℕ) : ℚ) : ℚ) : ℝ) := by
    push_cast
    rw [eq_div_iff hkpos.ne', mul_comm]
    push_cast at hint
    exact hint
  exact irrational_sqrt_two ⟨_, hrat.symm⟩

private lemma sqrt2_seq_injective :
    Function.Injective (fun k : ℕ => Int.fract ((k : ℝ) * Real.sqrt 2)) := by
  intro k₁ k₂ h
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd h (sqrt2_seq_lt_ne hlt)
  · rfl
  · exact absurd h.symm (sqrt2_seq_lt_ne hgt)

private lemma sqrt2_diophantine {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (m : ℤ)
    (hlt : |(k : ℝ) * Real.sqrt 2 - (m : ℝ)| < 1) :
    1 / (4 * (n : ℝ)) ≤ |(k : ℝ) * Real.sqrt 2 - (m : ℝ)| := by
  have hn2 : 2 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by positivity
  have hsq2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hprod : |((k : ℝ) * Real.sqrt 2 - (m : ℝ))| * |((k : ℝ) * Real.sqrt 2 + (m : ℝ))| =
      |((2 * (k : ℤ) ^ 2 - m ^ 2 : ℤ) : ℝ)| := by
    rw [← abs_mul]
    congr 1
    push_cast
    calc ((k : ℝ) * Real.sqrt 2 - (m : ℝ)) * ((k : ℝ) * Real.sqrt 2 + (m : ℝ))
        = (k : ℝ) ^ 2 * Real.sqrt 2 ^ 2 - (m : ℝ) ^ 2 := by ring
      _ = 2 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2 := by rw [h2]; ring
  have hne0 : (2 * (k : ℤ) ^ 2 - m ^ 2 : ℤ) ≠ 0 := by
    intro heq
    have heqR : (2 : ℝ) * (k : ℝ) ^ 2 - (m : ℝ) ^ 2 = 0 := by exact_mod_cast heq
    have hdiff : ((k : ℝ) * Real.sqrt 2 - (m : ℝ)) * ((k : ℝ) * Real.sqrt 2 + (m : ℝ)) = 0 := by
      calc ((k : ℝ) * Real.sqrt 2 - (m : ℝ)) * ((k : ℝ) * Real.sqrt 2 + (m : ℝ))
          = (k : ℝ) ^ 2 * Real.sqrt 2 ^ 2 - (m : ℝ) ^ 2 := by ring
        _ = 2 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2 := by rw [h2]; ring
        _ = 0 := heqR
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    rcases mul_eq_zero.mp hdiff with h0 | h0
    · have : Real.sqrt 2 = (((m : ℚ) / (k : ℚ) : ℚ) : ℝ) := by
        push_cast; field_simp [hkpos.ne']; linarith
      exact irrational_sqrt_two ⟨(m : ℚ) / (k : ℚ), this.symm⟩
    · have : Real.sqrt 2 = (((-m : ℚ) / (k : ℚ) : ℚ) : ℝ) := by
        push_cast; field_simp [hkpos.ne']; linarith
      exact irrational_sqrt_two ⟨(-m : ℚ) / (k : ℚ), this.symm⟩
  have hge1 : (1 : ℝ) ≤ |((2 * (k : ℤ) ^ 2 - m ^ 2 : ℤ) : ℝ)| := by
    have : (1 : ℤ) ≤ |2 * (k : ℤ) ^ 2 - m ^ 2| := Int.one_le_abs hne0
    exact_mod_cast this
  have hsum : |(k : ℝ) * Real.sqrt 2 + (m : ℝ)| < 4 * (n : ℝ) := by
    have h1 : |(k : ℝ) * Real.sqrt 2 + (m : ℝ)| =
        |2 * ((k : ℝ) * Real.sqrt 2) - ((k : ℝ) * Real.sqrt 2 - (m : ℝ))| := by ring_nf
    rw [h1]
    have htri := abs_sub (2 * ((k : ℝ) * Real.sqrt 2)) ((k : ℝ) * Real.sqrt 2 - (m : ℝ))
    have hk_le : (k : ℝ) ≤ (n : ℝ) - 1 := by
      have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
      linarith
    have h2k : |2 * ((k : ℝ) * Real.sqrt 2)| < 4 * ((n : ℝ) - 1) := by
      rw [abs_of_nonneg (by positivity)]
      have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      nlinarith [Real.sqrt_nonneg 2]
    linarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * n)]
  calc (1 : ℝ) ≤ |((2 * (k : ℤ) ^ 2 - m ^ 2 : ℤ) : ℝ)| := hge1
    _ = |(k : ℝ) * Real.sqrt 2 - (m : ℝ)| * |(k : ℝ) * Real.sqrt 2 + (m : ℝ)| := hprod.symm
    _ ≤ |(k : ℝ) * Real.sqrt 2 - (m : ℝ)| * (4 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum.le (abs_nonneg _)

private lemma sqrt2_step_lb {n : ℕ} (hn : 0 < n) (j : ℕ) :
    1 / (4 * (n : ℝ)) ≤
      Erdos1221.unrolled (fun k : ℕ => (k : ℝ) * Real.sqrt 2) n (j + 1) -
        Erdos1221.unrolled (fun k : ℕ => (k : ℝ) * Real.sqrt 2) n j := by
  let a : ℕ → ℝ := fun k => (k : ℝ) * Real.sqrt 2
  have ha : Function.Injective fun k => Int.fract (a k) := sqrt2_seq_injective
  have hmono : StrictMono (Erdos1221.sortedPoint a n) := by
    apply (Tuple.monotone_sort (Erdos1221.pts a n)).strictMono_of_injective
    intro i₁ i₂ h
    have : ((Tuple.sort (Erdos1221.pts a n) i₁ : Fin n) : ℕ) =
        (Tuple.sort (Erdos1221.pts a n) i₂ : Fin n) := ha h
    exact (Tuple.sort (Erdos1221.pts a n)).injective (Fin.ext this)
  have hmod_lt : j % n < n := Nat.mod_lt j hn
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hmod_lt) with hi1 | hi1
  · have hm1 : (j + 1) % n = j % n + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n)]
      exact Nat.mod_eq_of_lt hi1
    have hd1 : (j + 1) / n = j / n := by
      have hdiv := Nat.div_add_mod j n
      have : j + 1 = n * (j / n) + (j % n + 1) := by omega
      rw [this, Nat.mul_add_div hn, Nat.div_eq_of_lt hi1, add_zero]
    have hgap : Erdos1221.unrolled a n (j + 1) - Erdos1221.unrolled a n j =
        Erdos1221.sortedPoint a n ⟨j % n + 1, hi1⟩ -
          Erdos1221.sortedPoint a n ⟨j % n, hmod_lt⟩ := by
      unfold Erdos1221.unrolled
      rw [dif_pos hn, dif_pos hn]
      simp only [hm1, hd1]
      ring
    rw [hgap]
    let u₁ := (Tuple.sort (Erdos1221.pts a n) ⟨j % n, hmod_lt⟩ : Fin n)
    let u₂ := (Tuple.sort (Erdos1221.pts a n) ⟨j % n + 1, hi1⟩ : Fin n)
    have hu_ne : u₁ ≠ u₂ := by
      intro heq
      have hfin : (⟨j % n, hmod_lt⟩ : Fin n) = ⟨j % n + 1, hi1⟩ :=
        (Tuple.sort (Erdos1221.pts a n)).injective heq
      have : j % n = j % n + 1 := congrArg Fin.val hfin
      omega
    have hpos_gap : 0 < Int.fract (a u₂.val) - Int.fract (a u₁.val) := by
      have hlt_sp : Erdos1221.sortedPoint a n ⟨j % n, hmod_lt⟩ <
          Erdos1221.sortedPoint a n ⟨j % n + 1, hi1⟩ :=
        hmono (show (⟨j % n, hmod_lt⟩ : Fin n) < ⟨j % n + 1, hi1⟩ by simp)
      dsimp only [Erdos1221.sortedPoint, Erdos1221.pts] at hlt_sp
      linarith
    have hlt1 : Int.fract (a u₂.val) - Int.fract (a u₁.val) < 1 := by
      linarith [Int.fract_nonneg (a u₁.val), Int.fract_lt_one (a u₂.val)]
    have heq_sp : Erdos1221.sortedPoint a n ⟨j % n + 1, hi1⟩ -
        Erdos1221.sortedPoint a n ⟨j % n, hmod_lt⟩ =
        Int.fract (a u₂.val) - Int.fract (a u₁.val) := rfl
    rw [heq_sp]
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hu_ne) with hlt | hgt
    · let k := u₂.val - u₁.val
      let m : ℤ := ⌊a u₂.val⌋ - ⌊a u₁.val⌋
      have hval : Int.fract (a u₂.val) - Int.fract (a u₁.val) =
          |(k : ℝ) * Real.sqrt 2 - (m : ℝ)| := by
        have hk : (k : ℝ) = (u₂.val : ℝ) - (u₁.val : ℝ) := Nat.cast_sub hlt.le
        have hm : (m : ℝ) = (⌊a u₂.val⌋ : ℝ) - (⌊a u₁.val⌋ : ℝ) := by
          simp only [m, Int.cast_sub]
        have hdiff : Int.fract (a u₂.val) - Int.fract (a u₁.val) =
            (k : ℝ) * Real.sqrt 2 - (m : ℝ) := by
          rw [Int.fract, Int.fract, hk, hm]; simp only [a]; ring
        rw [hdiff, abs_of_pos (by linarith)]
      rw [hval]
      exact sqrt2_diophantine (by omega) (by omega) m (by rw [← hval]; linarith)
    · let k := u₁.val - u₂.val
      let m : ℤ := ⌊a u₁.val⌋ - ⌊a u₂.val⌋
      have hval : Int.fract (a u₂.val) - Int.fract (a u₁.val) =
          |(k : ℝ) * Real.sqrt 2 - (m : ℝ)| := by
        have hk : (k : ℝ) = (u₁.val : ℝ) - (u₂.val : ℝ) := Nat.cast_sub hgt.le
        have hm : (m : ℝ) = (⌊a u₁.val⌋ : ℝ) - (⌊a u₂.val⌋ : ℝ) := by
          simp only [m, Int.cast_sub]
        have hdiff : Int.fract (a u₂.val) - Int.fract (a u₁.val) =
            -((k : ℝ) * Real.sqrt 2 - (m : ℝ)) := by
          rw [Int.fract, Int.fract, hk, hm]; simp only [a]; ring
        rw [hdiff, abs_of_neg (by linarith)]
      rw [hval]
      exact sqrt2_diophantine (by omega) (by omega) m (by rw [← hval]; linarith)
  · rcases Nat.eq_or_lt_of_le hn with rfl | hn2
    · have h1 : Erdos1221.unrolled a 1 (j + 1) - Erdos1221.unrolled a 1 j = 1 := by
        unfold Erdos1221.unrolled
        rw [dif_pos (by norm_num), dif_pos (by norm_num)]
        have hf0 : (⟨(j + 1) % 1, Nat.mod_lt (j + 1) (by norm_num)⟩ : Fin 1) =
            ⟨j % 1, Nat.mod_lt j (by norm_num)⟩ := by apply Fin.ext; simp
        simp only [hf0, Nat.div_one, Nat.cast_add, Nat.cast_one]
        ring
      rw [h1]
      norm_num
    · have hj1 : j + 1 = n * (j / n + 1) := by
        have hdiv := Nat.div_add_mod j n
        have : j % n + 1 = n := hi1
        nlinarith
      have hm1 : (j + 1) % n = 0 := by
        rw [hj1, Nat.mul_mod_right]
      have hd1 : (j + 1) / n = j / n + 1 := by
        rw [hj1, Nat.mul_div_right _ hn]
      have hgap : Erdos1221.unrolled a n (j + 1) - Erdos1221.unrolled a n j =
          1 - (Erdos1221.sortedPoint a n ⟨j % n, hmod_lt⟩ -
            Erdos1221.sortedPoint a n ⟨0, hn⟩) := by
        unfold Erdos1221.unrolled
        rw [dif_pos hn, dif_pos hn]
        simp only [hm1, hd1, Nat.cast_add, Nat.cast_one]
        ring
      rw [hgap]
      let u₁ := (Tuple.sort (Erdos1221.pts a n) ⟨0, hn⟩ : Fin n)
      let u₂ := (Tuple.sort (Erdos1221.pts a n) ⟨j % n, hmod_lt⟩ : Fin n)
      have h0_lt : 0 < j % n := by omega
      have hu_ne : u₁ ≠ u₂ := by
        intro heq
        have hfin : (⟨0, hn⟩ : Fin n) = ⟨j % n, hmod_lt⟩ :=
          (Tuple.sort (Erdos1221.pts a n)).injective heq
        have : 0 = j % n := congrArg Fin.val hfin
        omega
      have hpos_diff : 0 < Int.fract (a u₂.val) - Int.fract (a u₁.val) := by
        have hlt_sp : Erdos1221.sortedPoint a n ⟨0, hn⟩ <
            Erdos1221.sortedPoint a n ⟨j % n, hmod_lt⟩ :=
          hmono (show (⟨0, hn⟩ : Fin n) < ⟨j % n, hmod_lt⟩ by exact h0_lt)
        dsimp only [Erdos1221.sortedPoint, Erdos1221.pts] at hlt_sp
        linarith
      have hlt1 : Int.fract (a u₂.val) - Int.fract (a u₁.val) < 1 := by
        linarith [Int.fract_nonneg (a u₁.val), Int.fract_lt_one (a u₂.val)]
      have heq_sp : 1 - (Erdos1221.sortedPoint a n ⟨j % n, hmod_lt⟩ -
          Erdos1221.sortedPoint a n ⟨0, hn⟩) =
          1 - (Int.fract (a u₂.val) - Int.fract (a u₁.val)) := rfl
      rw [heq_sp]
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hu_ne) with hlt | hgt
      · let k := u₂.val - u₁.val
        let m : ℤ := ⌊a u₂.val⌋ - ⌊a u₁.val⌋ + 1
        have hval : 1 - (Int.fract (a u₂.val) - Int.fract (a u₁.val)) =
            |(k : ℝ) * Real.sqrt 2 - (m : ℝ)| := by
          have hk : (k : ℝ) = (u₂.val : ℝ) - (u₁.val : ℝ) := Nat.cast_sub hlt.le
          have hm : (m : ℝ) = (⌊a u₂.val⌋ : ℝ) - (⌊a u₁.val⌋ : ℝ) + 1 := by
            simp only [m, Int.cast_add, Int.cast_sub, Int.cast_one]
          have hdiff : 1 - (Int.fract (a u₂.val) - Int.fract (a u₁.val)) =
              -((k : ℝ) * Real.sqrt 2 - (m : ℝ)) := by
            rw [Int.fract, Int.fract, hk, hm]; simp only [a]; ring
          rw [hdiff, abs_of_neg (by linarith)]
        rw [hval]
        exact sqrt2_diophantine (by omega) (by omega) m (by rw [← hval]; linarith)
      · let k := u₁.val - u₂.val
        let m : ℤ := ⌊a u₁.val⌋ - ⌊a u₂.val⌋ - 1
        have hval : 1 - (Int.fract (a u₂.val) - Int.fract (a u₁.val)) =
            |(k : ℝ) * Real.sqrt 2 - (m : ℝ)| := by
          have hk : (k : ℝ) = (u₁.val : ℝ) - (u₂.val : ℝ) := Nat.cast_sub hgt.le
          have hm : (m : ℝ) = (⌊a u₁.val⌋ : ℝ) - (⌊a u₂.val⌋ : ℝ) - 1 := by
            simp only [m, Int.cast_sub, Int.cast_one]
          have hdiff : 1 - (Int.fract (a u₂.val) - Int.fract (a u₁.val)) =
              (k : ℝ) * Real.sqrt 2 - (m : ℝ) := by
            rw [Int.fract, Int.fract, hk, hm]; simp only [a]; ring
          rw [hdiff, abs_of_pos (by linarith)]
        rw [hval]
        exact sqrt2_diophantine (by omega) (by omega) m (by rw [← hval]; linarith)

theorem Erdos1221.part_small_gt_one_add : ∀ K : ℝ,
    ∀ᶠ r : ℕ in Filter.atTop, ENNReal.ofReal (1 + K / r) < Erdos1221.smallLambda r := by
  intro K
  let a : ℕ → ℝ := fun k => (k : ℝ) * Real.sqrt 2
  have ha : Function.Injective fun k => Int.fract (a k) := sqrt2_seq_injective
  obtain ⟨N, hN⟩ := exists_nat_ge |K|
  have h1 : ∀ᶠ r : ℕ in Filter.atTop, max (N + 1) 9 ≤ r := Filter.eventually_ge_atTop (max (N + 1) 9)
  filter_upwards [h1] with r hr
  have hrN : N + 1 ≤ r := le_trans (le_max_left _ _) hr
  have hr9 : 9 ≤ r := le_trans (le_max_right _ _) hr
  have hrpos : (0 : ℝ) < r := by positivity
  have hK : K / r ≤ 1 := by
    rw [div_le_one hrpos]
    have hKabs : K ≤ |K| := le_abs_self K
    have hN' : |K| ≤ (N : ℝ) := by exact_mod_cast hN
    have hr' : (N : ℝ) + 1 ≤ r := by exact_mod_cast hrN
    linarith
  have hr9' : (9 : ℝ) ≤ r := by exact_mod_cast hr9
  have hlt_r4 : 1 + K / r < (r : ℝ) / 4 := by linarith
  have hsmall_ge : ENNReal.ofReal ((r : ℝ) / 4) ≤ Erdos1221.smallLambda r := by
    unfold Erdos1221.smallLambda
    refine le_iSup₂_of_le a ha ?_
    refine Filter.le_liminf_of_le (h := ?_)
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hmin : (r : ℝ) / (4 * (n : ℝ)) ≤ Erdos1221.minSpan a n r := by
      unfold Erdos1221.minSpan
      refine le_ciInf fun i => ?_
      unfold Erdos1221.rSpan
      have htel : Erdos1221.unrolled a n (i.val + r) - Erdos1221.unrolled a n i.val =
          ∑ t ∈ Finset.range r, (Erdos1221.unrolled a n (i.val + t + 1) -
            Erdos1221.unrolled a n (i.val + t)) := by
        have h := Finset.sum_range_sub (fun t => Erdos1221.unrolled a n (i.val + t)) r
        simp only [add_zero] at h
        rw [← h]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [show i.val + (t + 1) = i.val + t + 1 by ring]
      rw [htel]
      have hsum := Finset.sum_le_sum (s := Finset.range r)
        (f := fun _ => (1 : ℝ) / (4 * (n : ℝ)))
        (g := fun t => Erdos1221.unrolled a n (i.val + t + 1) -
          Erdos1221.unrolled a n (i.val + t))
        (fun t _ => sqrt2_step_lb hn (i.val + t))
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      calc (r : ℝ) / (4 * (n : ℝ)) = (r : ℝ) * (1 / (4 * (n : ℝ))) := by ring
        _ ≤ _ := hsum
    have hmul : (r : ℝ) / 4 ≤ (n : ℝ) * Erdos1221.minSpan a n r := by
      calc (r : ℝ) / 4 = (n : ℝ) * ((r : ℝ) / (4 * (n : ℝ))) := by field_simp [hnpos.ne']
        _ ≤ (n : ℝ) * Erdos1221.minSpan a n r := mul_le_mul_of_nonneg_left hmin hnpos.le
    exact ENNReal.ofReal_le_ofReal hmul
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hlt_r4) hsmall_ge

end ExtraBounds


theorem Conjectures.Erdos.P1221 : (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let pos (a : ℕ → ℝ) (n i : ℕ) : ℝ := if h : 0 < n then
  let pts (j : Fin n) := Int.fract (a j.val);
  pts ((Tuple.sort pts) ⟨i % n, Nat.mod_lt i h⟩) + ((i/n : ℕ) : ℝ) else 0;
let span (a : ℕ → ℝ) (n r i : ℕ) := pos a n (i+r) - pos a n i;
let high (a : ℕ → ℝ) (n r : ℕ) := ⨆ i : Fin n, span a n r i.val;
let low (a : ℕ → ℝ) (n r : ℕ) := ⨅ i : Fin n, span a n r i.val;
let distinct (a : ℕ → ℝ) := Function.Injective (fun i => Int.fract (a i));
let big (r : ℕ) := ⨅ (a : ℕ → ℝ) (_ : distinct a),
  limsup (fun n : ℕ => ENNReal.ofReal ((n : ℝ)*high a n r)) atTop;
let small (r : ℕ) := ⨆ (a : ℕ → ℝ) (_ : distinct a),
  liminf (fun n : ℕ => ENNReal.ofReal ((n : ℝ)*low a n r)) atTop;
let ratio (r : ℕ) := ⨅ (a : ℕ → ℝ) (_ : distinct a),
  limsup (fun n : ℕ => ENNReal.ofReal (high a n r) / ENNReal.ofReal (low a n r)) atTop;
∀ K : ℝ,
  (∀ᶠ r : ℕ in atTop, ENNReal.ofReal (1+K/r) < big r) ∧
  (∀ᶠ r : ℕ in atTop, ENNReal.ofReal (1+K/r) < small r) ∧
  (∀ᶠ r : ℕ in atTop, ENNReal.ofReal ((r : ℝ)+K) < big r) ∧
  (∀ᶠ r : ℕ in atTop, small r < ENNReal.ofReal ((r : ℝ)-K)) ∧
  (∀ᶠ r : ℕ in atTop, ENNReal.ofReal (1+K/r) < ratio r)
) := by
  intro pos span high low distinct big small ratio K
  have hpos : pos = Erdos1221.unrolled := by
    funext a n i
    dsimp only [pos]
    unfold Erdos1221.unrolled Erdos1221.sortedPoint Erdos1221.pts
    congr!
  have hspan : span = Erdos1221.rSpan := by
    funext a n r i
    dsimp only [span]
    rw [hpos]
    rfl
  have hhigh : high = Erdos1221.maxSpan := by
    funext a n r
    dsimp only [high]
    rw [hspan]
    rfl
  have hlow : low = Erdos1221.minSpan := by
    funext a n r
    dsimp only [low]
    rw [hspan]
    rfl
  have hbig : big = Erdos1221.bigLambda := by
    funext r
    dsimp only [big, distinct]
    simp_rw [hhigh]
    rfl
  have hsmall : small = Erdos1221.smallLambda := by
    funext r
    dsimp only [small, distinct]
    simp_rw [hlow]
    rfl
  have hratio : ratio = Erdos1221.mu := by
    funext r
    dsimp only [ratio, distinct]
    simp_rw [hhigh, hlow]
    rfl
  rw [hbig, hsmall, hratio]
  exact ⟨Erdos1221.part_big_gt_one_add K, Erdos1221.part_small_gt_one_add K,
    Erdos1221.part_i K, Erdos1221.part_ii K, Erdos1221.part_iii K⟩
