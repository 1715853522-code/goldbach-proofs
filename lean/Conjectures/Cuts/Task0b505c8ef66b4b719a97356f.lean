import Mathlib
import Conjectures.Goldbach.GrimmeltLogEndpoint

namespace Task0b505c8eAux

private lemma log_rpow_le_rpow_eventually {x1 B : ℝ} (hx1 : 0 < x1) (hB : 0 < B) :
    ∃ X₁ : ℕ, 100 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
      (Real.log (X : ℝ)) ^ B ≤ (X : ℝ) ^ x1 := by
  have hδ : 0 < x1 / B := div_pos hx1 hB
  have hlo := (isLittleO_log_rpow_atTop hδ).bound (show (0 : ℝ) < 1 by norm_num)
  rw [Filter.eventually_atTop] at hlo
  rcases hlo with ⟨R, hR⟩
  refine ⟨max (Nat.ceil R) 100, le_max_right _ _, ?_⟩
  intro X hX
  have hX100 : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (le_max_right (Nat.ceil R) 100).trans hX
  have hXR : R ≤ (X : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast (le_max_left (Nat.ceil R) 100).trans hX)
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlog_nonneg : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by linarith)
  have hrpow_nonneg : 0 ≤ (X : ℝ) ^ (x1 / B) := Real.rpow_nonneg hXpos.le _
  have hbound := hR (X : ℝ) hXR
  rw [one_mul, Real.norm_of_nonneg hlog_nonneg, Real.norm_of_nonneg hrpow_nonneg] at hbound
  calc
    (Real.log (X : ℝ)) ^ B ≤ ((X : ℝ) ^ (x1 / B)) ^ B :=
      Real.rpow_le_rpow hlog_nonneg hbound hB.le
    _ = (X : ℝ) ^ ((x1 / B) * B) := (Real.rpow_mul hXpos.le _ _).symm
    _ = (X : ℝ) ^ x1 := by rw [div_mul_cancel₀ _ hB.ne']

private lemma four_le_sub_of_lt_sqrt {X H : ℕ} (hX : 100 ≤ X) (hH : (H : ℝ) < (X : ℝ) ^ (1 / 2 : ℝ)) :
    4 ≤ X - H := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hXR : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hsq : ((H : ℝ)) ^ 2 < (X : ℝ) := by
    have h1 : (H : ℝ) < Real.sqrt (X : ℝ) := by rwa [Real.sqrt_eq_rpow]
    have h2 : (H : ℝ) ^ 2 < (Real.sqrt (X : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ h1 (Nat.cast_nonneg H) (by norm_num)
    rwa [Real.sq_sqrt hXpos.le] at h2
  have hH_lt : (H : ℝ) < (X : ℝ) - 4 := by nlinarith
  have hH_nat : H + 4 ≤ X := by
    have : (H : ℝ) + 4 < (X : ℝ) := by linarith
    have : H + 4 < X := by exact_mod_cast this
    omega
  omega

private lemma one_le_log_of_ge_100 {X : ℕ} (hX : 100 ≤ X) : (1 : ℝ) ≤ Real.log (X : ℝ) := by
  have hXR : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have he : Real.exp 1 ≤ (X : ℝ) := by linarith [Real.exp_one_lt_d9]
  exact (Real.le_log_iff_exp_le (by linarith)).mpr he

end Task0b505c8eAux

theorem Conjectures.Cuts.Task0b505c8ef66b4b719a97356f : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x7 : ℝ) < (↑x6 : ℝ) ^ (1 / 2 : ℝ) → (↑{x12 ∈ Finset.Icc (x6 - x7) x6 | Even x12 ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ (x3 + (1 : ℕ))) := by
  intro x1 hx1 x3
  have hApos : (0 : ℝ) < ((x3 + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨B, C, hB, hC, X₀, hG⟩ := Conjectures.Goldbach.GrimmeltLogEndpoint ((x3 + 1 : ℕ) : ℝ) hApos
  obtain ⟨X₁, hX₁100, hX₁⟩ := Task0b505c8eAux.log_rpow_le_rpow_eventually hx1 hB
  refine ⟨C * (2 : ℝ) ^ (x3 + 1), by positivity, max X₀ X₁, ?_⟩
  intro x6 x7 hx6 hx76 hpow hlt
  have hX₀le : X₀ ≤ x6 := (le_max_left X₀ X₁).trans hx6
  have hX₁le : X₁ ≤ x6 := (le_max_right X₀ X₁).trans hx6
  have h100 : 100 ≤ x6 := hX₁100.trans hX₁le
  have hx6pos : (0 : ℝ) < (x6 : ℝ) := by exact_mod_cast (show 0 < x6 by omega)
  have hHge : (x6 : ℝ) ^ ((7 : ℝ) / 120) * (Real.log (x6 : ℝ)) ^ B ≤ (x7 : ℝ) := by
    calc
      (x6 : ℝ) ^ ((7 : ℝ) / 120) * (Real.log (x6 : ℝ)) ^ B
          ≤ (x6 : ℝ) ^ ((7 : ℝ) / 120) * (x6 : ℝ) ^ x1 :=
            mul_le_mul_of_nonneg_left (hX₁ x6 hX₁le) (Real.rpow_nonneg hx6pos.le _)
      _ = (x6 : ℝ) ^ (((7 : ℝ) / 120) + x1) := (Real.rpow_add hx6pos _ _).symm
      _ ≤ (x7 : ℝ) := hpow
  have hmain := hG x6 x7 hX₀le hx76 hHge
  have hsub :
      {x12 ∈ Finset.Icc (x6 - x7) x6 |
        Even x12 ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) |
          Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card} ⊆
      (Finset.Icc (x6 - x7) x6).filter (fun n => 4 ≤ n ∧ Even n ∧
        ∀ p ∈ Finset.range (n + 1), ¬(Nat.Prime p ∧ Nat.Prime (n - p))) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hIcc, heven, hnotpos⟩
    refine Finset.mem_filter.mpr ⟨hIcc, ?_, heven, ?_⟩
    · have h4 : 4 ≤ x6 - x7 := Task0b505c8eAux.four_le_sub_of_lt_sqrt h100 hlt
      exact h4.trans (Finset.mem_Icc.mp hIcc).1
    · intro p hp hpair
      apply hnotpos
      exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpair⟩⟩
  have hcard :
      ({x12 ∈ Finset.Icc (x6 - x7) x6 |
        Even x12 ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) |
          Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card}.card : ℝ) ≤
      (((Finset.Icc (x6 - x7) x6).filter (fun n => 4 ≤ n ∧ Even n ∧
        ∀ p ∈ Finset.range (n + 1), ¬(Nat.Prime p ∧ Nat.Prime (n - p)))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hlog1 : (1 : ℝ) ≤ Real.log (x6 : ℝ) := Task0b505c8eAux.one_le_log_of_ge_100 h100
  have hlogpos : (0 : ℝ) < Real.log (x6 : ℝ) := by linarith
  have h1log_le : (1 : ℝ) + Real.log (x6 : ℝ) ≤ 2 * Real.log (x6 : ℝ) := by linarith
  have hpow_le :
      ((1 : ℝ) + Real.log (x6 : ℝ)) ^ (x3 + 1) ≤
        (2 : ℝ) ^ (x3 + 1) * (Real.log (x6 : ℝ)) ^ (x3 + 1) := by
    calc
      ((1 : ℝ) + Real.log (x6 : ℝ)) ^ (x3 + 1)
          ≤ (2 * Real.log (x6 : ℝ)) ^ (x3 + 1) :=
            pow_le_pow_left₀ (by linarith) h1log_le (x3 + 1)
      _ = (2 : ℝ) ^ (x3 + 1) * (Real.log (x6 : ℝ)) ^ (x3 + 1) := mul_pow _ _ _
  have hden1 : (0 : ℝ) < (Real.log (x6 : ℝ)) ^ (x3 + 1) := pow_pos hlogpos _
  have hden2 : (0 : ℝ) < ((1 : ℝ) + Real.log (x6 : ℝ)) ^ (x3 + 1) := pow_pos (by linarith) _
  have hrhs :
      C * (x7 : ℝ) / (Real.log (x6 : ℝ)) ^ ((x3 + 1 : ℕ) : ℝ) ≤
        (C * (2 : ℝ) ^ (x3 + 1)) * (x7 : ℝ) / ((1 : ℝ) + Real.log (x6 : ℝ)) ^ (x3 + 1) := by
    rw [Real.rpow_natCast]
    rw [div_le_div_iff₀ hden1 hden2]
    have hmul := mul_le_mul_of_nonneg_left hpow_le (show (0 : ℝ) ≤ C * (x7 : ℝ) by positivity)
    linarith [show C * (x7 : ℝ) * ((2 : ℝ) ^ (x3 + 1) * (Real.log (x6 : ℝ)) ^ (x3 + 1)) =
      C * (2 : ℝ) ^ (x3 + 1) * (x7 : ℝ) * (Real.log (x6 : ℝ)) ^ (x3 + 1) by ring]
  exact hcard.trans (hmain.trans hrhs)
