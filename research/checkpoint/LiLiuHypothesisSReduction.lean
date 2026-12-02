import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conditional consequences of the Li–Liu norm dictionary and Yilin Liu's
cofinal lower bound. The singular series bounds and the lower bound for the
actual operators are explicit inputs to the final theorem. -/

open Filter
open scoped Topology Asymptotics

namespace LiLiuReduction

noncomputable section

def width (σ h : ℕ → ℝ) (n : ℕ) : ℝ :=
  h n ^ 2 * Real.log n ^ 3 / ((n : ℝ) * σ n)

def chosenRate (n : ℕ) : ℝ :=
  if 2 ≤ n then Real.sqrt n / Real.log n ^ 2 else 1

def Admissible (σ h : ℕ → ℝ) : Prop :=
  (∀ n, 0 < h n) ∧ Tendsto h atTop atTop ∧
    ∀ᶠ n : ℕ in atTop, Even n → 0 < width σ h n ∧ width σ h n ≤ 1 / 4

theorem chosenRate_pos (n : ℕ) : 0 < chosenRate n := by
  by_cases hn : 2 ≤ n
  · have hx : (1 : ℝ) < n := by exact_mod_cast (show 1 < n from hn)
    rw [chosenRate, ite_eq_left hn]
    exact div_pos (Real.sqrt_pos.2 (by linarith)) (sq_pos_of_pos (Real.log_pos hx))
  · simp [chosenRate, hn]

theorem chosenRate_tendsto : Tendsto chosenRate atTop atTop := by
  have small : (fun x : ℝ => Real.log x ^ 2) =o[atTop] Real.sqrt := by
    exact (isLittleO_log_rpow_rpow_atTop 2 (s := 1 / 2) (by norm_num)).congr
      (fun x => Real.rpow_two (Real.log x)) (fun x => (Real.sqrt_eq_rpow x).symm)
  have rightLimit :
      Tendsto (fun x : ℝ => Real.log x ^ 2 / Real.sqrt x) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨small.tendsto_div_nhds_zero, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (sq_pos_of_pos (Real.log_pos hx)) (Real.sqrt_pos.2 (by linarith))
  apply ((tendsto_inv_nhdsGT_zero.comp rightLimit).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  simp [Function.comp_def, chosenRate, hn]

theorem width_chosenRate (σ : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) (hσ : 0 < σ n) :
    width σ chosenRate n = 1 / (σ n * Real.log n) := by
  have hx : (1 : ℝ) < n := by exact_mod_cast (show 1 < n from hn)
  have hp : (0 : ℝ) < n := by linarith
  have hL := Real.log_pos hx
  rw [width, chosenRate, ite_eq_left hn, div_pow, Real.sq_sqrt hp.le]
  field_simp [ne_of_gt hp, ne_of_gt hL, ne_of_gt hσ]

private theorem largeLog : ∀ᶠ n : ℕ in atTop, 4 ≤ Real.log n :=
  (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 4

theorem chosenRate_admissible (σ : ℕ → ℝ)
    (lower : ∀ᶠ n : ℕ in atTop, Even n → 1 ≤ σ n) : Admissible σ chosenRate := by
  refine ⟨chosenRate_pos, chosenRate_tendsto, ?_⟩
  filter_upwards [lower, largeLog, eventually_ge_atTop (2 : ℕ)] with n hσ hL hn he
  have hs := hσ he
  rw [width_chosenRate σ hn (by linarith)]
  have hprod : 4 ≤ σ n * Real.log n := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ Real.log n by linarith)]
  exact ⟨one_div_pos.mpr (by linarith), one_div_le_one_div_of_le (by norm_num) hprod⟩

/-- In the application, G n supplies the paper's size restriction and local GRH.
The Hardy operator only needs to exist at valid even moduli. -/
abbrev Modulus (G : ℕ → Prop) := {n : ℕ // Even n ∧ G n}

variable {G : ℕ → Prop} {E : Modulus G → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]

/-- The right-hand side of Li–Liu (2.28) on the actual family of bounded maps. -/
def EventualSNorm (σ h : ℕ → ℝ) (T : (i : Modulus G) → E i →L[ℂ] E i) : Prop :=
  ∃ n₁ : ℕ, ∀ i : Modulus G, n₁ ≤ i.val →
    ‖T i‖ ≤ σ i.val / (2 * h i.val * Real.sqrt (1 - width σ h i.val))

theorem not_chosenRate_of_liu (σ : ℕ → ℝ) (T : (i : Modulus G) → E i →L[ℂ] E i)
    (seriesBounds : ∀ᶠ n : ℕ in atTop, Even n → 1 ≤ σ n ∧ σ n ≤ 3 * Real.log n)
    (liu : ∀ k : ℕ, ∃ i : Modulus G, k ≤ i.val ∧
      Real.log i.val ^ 4 < Real.sqrt i.val * ‖T i‖) :
    ¬ EventualSNorm σ chosenRate T := by
  rintro ⟨k, upper⟩
  have admissible := chosenRate_admissible σ (seriesBounds.mono fun _ hb he => (hb he).1)
  obtain ⟨m, hm⟩ := eventually_atTop.1
    (seriesBounds.and (admissible.2.2.and (largeLog.and (eventually_ge_atTop (2 : ℕ)))))
  obtain ⟨i, hi, spike⟩ := liu (max k m)
  obtain ⟨hs, hw, hL, hn⟩ := hm i.val ((le_max_right k m).trans hi)
  obtain ⟨hs0, hs3⟩ := hs i.property.1
  have hw4 := (hw i.property.1).2
  have root : (1 / 2 : ℝ) ≤ Real.sqrt (1 - width σ chosenRate i.val) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have pos := chosenRate_pos i.val
  have den : chosenRate i.val ≤ 2 * chosenRate i.val * Real.sqrt (1 - width σ chosenRate i.val) := by
    nlinarith [mul_nonneg pos.le (sub_nonneg.mpr root)]
  have bound := (upper i ((le_max_left k m).trans hi)).trans
    (div_le_div_of_nonneg_left (show 0 ≤ σ i.val by linarith) pos den)
  have bound' := (le_div_iff₀ pos).mp bound
  rw [chosenRate, ite_eq_left hn, ← mul_div_assoc] at bound'
  have scaled := (div_le_iff₀ (sq_pos_of_pos (show 0 < Real.log i.val by linarith))).mp bound'
  have below : Real.sqrt i.val * ‖T i‖ ≤ 3 * Real.log i.val ^ 3 := by
    calc
      Real.sqrt i.val * ‖T i‖ ≤ σ i.val * Real.log i.val ^ 2 := by linarith only [scaled]
      _ ≤ (3 * Real.log i.val) * Real.log i.val ^ 2 :=
        mul_le_mul_of_nonneg_right hs3 (sq_nonneg _)
      _ = _ := by ring
  have h3 : (0 : ℝ) < Real.log i.val ^ 3 := pow_pos (by linarith) 3
  nlinarith [mul_pos h3 (show 0 < Real.log i.val - 3 by linarith)]

theorem not_forall_admissible_of_liu (σ : ℕ → ℝ) (T : (i : Modulus G) → E i →L[ℂ] E i)
    (seriesBounds : ∀ᶠ n : ℕ in atTop, Even n → 1 ≤ σ n ∧ σ n ≤ 3 * Real.log n)
    (liu : ∀ k : ℕ, ∃ i : Modulus G, k ≤ i.val ∧
      Real.log i.val ^ 4 < Real.sqrt i.val * ‖T i‖) :
    ¬ ∀ h, Admissible σ h → EventualSNorm σ h T := by
  intro allRates
  exact not_chosenRate_of_liu σ T seriesBounds liu
    (allRates chosenRate (chosenRate_admissible σ (seriesBounds.mono fun _ hb he => (hb he).1)))

/-- A strict violation by a real eigenvalue produces a root inside the open half-space. -/
theorem real_factor_root {δ μ η : ℝ} (hδ : 0 < δ)
    (violation : δ ^ 2 < 4 * μ ^ 2 * η * (1 - η)) :
    ∃ q : ℝ, 1 - η < q ∧ q < 1 ∧ 1 - (4 * μ ^ 2 / δ ^ 2) * q * (1 - q) = 0 := by
  have hm : μ ≠ 0 := by
    rintro rfl
    simpa using (lt_of_le_of_lt (sq_nonneg δ) violation)
  have μpos := sq_pos_of_ne_zero hm
  have ratio : δ ^ 2 / μ ^ 2 < 4 * η * (1 - η) := (div_lt_iff₀ μpos).2 (by linarith)
  have discr : (1 - 2 * η) ^ 2 < 1 - δ ^ 2 / μ ^ 2 := by nlinarith
  have nonneg : 0 ≤ 1 - δ ^ 2 / μ ^ 2 := (sq_nonneg _).trans discr.le
  let r := Real.sqrt (1 - δ ^ 2 / μ ^ 2)
  have rlo : 1 - 2 * η < r := Real.lt_sqrt_of_sq_lt discr
  have rhi : r < 1 := (Real.sqrt_lt' (by norm_num)).2 (by
    nlinarith [div_pos (sq_pos_of_pos hδ) μpos])
  refine ⟨(1 + r) / 2, by linarith, by linarith, ?_⟩
  have r2 : r ^ 2 = 1 - δ ^ 2 / μ ^ 2 := Real.sq_sqrt nonneg
  field_simp [hm, ne_of_gt hδ] at r2 ⊢
  nlinarith only [r2]

#print axioms chosenRate_admissible
#print axioms not_chosenRate_of_liu
#print axioms not_forall_admissible_of_liu
#print axioms real_factor_root

end
end LiLiuReduction
