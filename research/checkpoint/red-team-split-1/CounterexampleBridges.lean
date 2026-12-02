import Mathlib

namespace RedTeamSplit1

theorem twin_failure
    (h : ¬ (∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ (p + 2).Prime)) :
    ∃ B : ℕ, ∀ p : ℕ, B < p → p.Prime → ¬ (p + 2).Prime := by
  push Not at h
  exact h

theorem quadratic_failure
    (h : ¬ (∀ B : ℕ, ∃ n : ℕ, B < n ∧ (n ^ 2 + 1).Prime)) :
    ∃ B : ℕ, ∀ n : ℕ, B < n → ¬ (n ^ 2 + 1).Prime := by
  push Not at h
  exact h

theorem twin_band_budget (marked all scale : ℕ → ℝ)
    (hscale : ∀ X, 0 ≤ scale X)
    (hupper : ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X, X₀ ≤ X →
      marked X ≤ ((91 : ℝ) / 1000 + ε) * scale X / 2)
    (hbias : ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X, X₀ ≤ X →
      |6 * marked X - all X| ≤ ((1 : ℝ) / 50 + ε) * scale X / 2) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X, X₀ ≤ X →
      all X ≤ ((71 : ℝ) / 125 + ε) * scale X / 2 := by
  intro ε hε
  obtain ⟨a, ha, hua⟩ := hupper (ε / 7) (by positivity)
  obtain ⟨b, _, hbb⟩ := hbias (ε / 7) (by positivity)
  refine ⟨max a b, ha.trans (le_max_left _ _), ?_⟩
  intro X hX
  have hu := hua X ((le_max_left _ _).trans hX)
  have hb := (abs_le.mp (hbb X ((le_max_right _ _).trans hX))).1
  linarith [hscale X]

theorem cofactor_remainders (bad : ℕ → Prop) [DecidablePred bad]
    (f : ℕ → ℝ) (D₀ D : ℕ) (h₀ : 3 ≤ D₀) (hD : D₀ ≤ D)
    (a b : ℝ)
    (ha : ∑ d ∈ (Finset.Icc 3 D₀).filter bad, f d ≤ a)
    (hb : ∑ d ∈ (Finset.Ioc D₀ D).filter bad, f d ≤ b) :
    ∑ d ∈ (Finset.Icc 3 D).filter bad, f d ≤ a + b := by
  let L := (Finset.Icc 3 D₀).filter bad
  let R := (Finset.Ioc D₀ D).filter bad
  have hdis : Disjoint L R := Finset.disjoint_left.mpr (by
    intro d hdL hdR
    simp only [L, R, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hdL hdR
    omega)
  have hunion : L ∪ R = (Finset.Icc 3 D).filter bad := by
    ext d
    simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro (⟨⟨h₃, hsmall⟩, hd⟩ | ⟨⟨hlarge, hlast⟩, hd⟩)
      · exact ⟨⟨h₃, hsmall.trans hD⟩, hd⟩
      · exact ⟨⟨h₀.trans hlarge.le, hlast⟩, hd⟩
    · rintro ⟨⟨h₃, hlast⟩, hd⟩
      rcases le_or_gt d D₀ with hsmall | hlarge
      · exact Or.inl ⟨⟨h₃, hsmall⟩, hd⟩
      · exact Or.inr ⟨⟨hlarge, hlast⟩, hd⟩
  rw [← hunion, Finset.sum_union hdis]
  exact add_le_add ha hb

noncomputable def logRad (a b : ℕ) : ℝ :=
  Real.log (((a * b * (a + b)).primeFactors.prod id : ℕ) : ℝ)

theorem abc_failure
    (h : ¬ (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b : ℕ, 0 < a → 0 < b →
      Nat.Coprime a b → Real.log ((a : ℝ) + b) ≤ (1 + ε) * logRad a b + C)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ C : ℝ, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧
      (1 + ε) * logRad a b + C < Real.log ((a : ℝ) + b) := by
  push Not at h
  exact h

theorem modified_szpiro_excess (h r logConductor logInvariant c₁ c₂ ε C : ℝ)
    (hN : logConductor ≤ r + c₁)
    (hJ : 6 * h - c₂ ≤ logInvariant)
    (he : 0 < ε)
    (hbad : (1 + ε) * r + C < h) :
    (6 + 6 * ε) * logConductor + 6 * C - (6 + 6 * ε) * c₁ - c₂ < logInvariant := by
  have hmul := mul_le_mul_of_nonneg_left hN (show 0 ≤ 6 + 6 * ε by positivity)
  linarith

theorem ordinary_szpiro_excess (h r logConductor logDiscriminant c₁ c₂ ε η δ C : ℝ)
    (hN : logConductor ≤ r + c₁)
    (hD : (6 - 2 * η) * h - c₂ ≤ logDiscriminant)
    (hη : 0 < 6 - 2 * η)
    (hδ : 0 ≤ 6 + δ)
    (hr : 0 ≤ r)
    (hcoefficient : 6 + δ ≤ (6 - 2 * η) * (1 + ε))
    (hbad : (1 + ε) * r + C < h) :
    (6 + δ) * logConductor + (6 - 2 * η) * C - (6 + δ) * c₁ - c₂ <
      logDiscriminant := by
  have h1 := mul_le_mul_of_nonneg_left hN hδ
  have h2 := mul_le_mul_of_nonneg_right hcoefficient hr
  have h3 := mul_lt_mul_of_pos_left hbad hη
  linarith

theorem joshi_minimum_budget (l Q R H : ℝ) (hl : 7 ≤ l) :
    let b := (l + 1) / 4
    let A := l * (l + 1) / 12
    let k := 4 * l / ((l - 3) * (l + 1))
    H ≤ max 0 (H - l * Q / 3) +
      k * (max 0 (-b * Q - R) + max 0 (R + A * Q)) := by
  dsimp only
  let b := (l + 1) / 4
  let A := l * (l + 1) / 12
  let k := 4 * l / ((l - 3) * (l + 1))
  have h₁ : 0 < l - 3 := by linarith
  have h₂ : 0 < l + 1 := by linarith
  have hk : 0 ≤ k := by positivity
  have hcancel : k * (A - b) = l / 3 := by
    dsimp only [k, A, b]
    field_simp [h₁.ne', h₂.ne']
    ring
  have hgap : (A - b) * Q ≤ max 0 (-b * Q - R) + max 0 (R + A * Q) := by
    linarith [le_max_right 0 (-b * Q - R), le_max_right 0 (R + A * Q)]
  have hprod := mul_le_mul_of_nonneg_left hgap hk
  rw [← mul_assoc, hcancel] at hprod
  linarith [le_max_right 0 (H - l * Q / 3)]

theorem joshi_forced_hull_side (R lo hi s U δ : ℝ)
    (h : s < max 0 (lo - R) + max 0 (R - hi)) :
    (U ≤ s → max 0 (R - hi) ≤ U → R < lo - s + U) ∧
      (δ ≤ s → max 0 (lo - R) ≤ δ → hi + s - δ < R) := by
  constructor
  · intro hU hUpper
    by_contra! hR
    have hLower : max 0 (lo - R) ≤ s - U :=
      max_le (sub_nonneg.mpr hU) (by linarith)
    linarith
  · intro hδ hLower
    by_contra! hR
    have hUpper : max 0 (R - hi) ≤ s - δ :=
      max_le (sub_nonneg.mpr hδ) (by linarith)
    linarith

end RedTeamSplit1
