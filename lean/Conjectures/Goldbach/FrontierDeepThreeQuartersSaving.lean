import Mathlib
import Main
import Conjectures.Goldbach.DeepThreeQuartersExceptionalZeroCriterion

private theorem deepSaving_listSumZero {α : Type} (l : List α) (F : α → ℂ)
    (hF : ∀ p, F p = 0) : (l.map F).sum = 0 := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [hF x, ih]

private theorem deepSaving_of_halfPlane
    (hgrh : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) :
    (let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ wideArcs n → ‖S n w t‖ ≤ (n : ℝ) ^ (3 / 4 + η)) := by
  intro w E S Q Q₁ H wideArcs
  obtain ⟨blocks, zeros, -, hz, -, hiff⟩ :=
    Conjectures.Goldbach.DeepThreeQuartersExceptionalZeroCriterion
  have hempty : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (B : ℝ),
      zeros q χ B = ∅ := by
    intro q _ χ B
    refine Finset.eq_empty_of_forall_notMem fun z hzmem => ?_
    obtain ⟨hre, -, hzero⟩ := (hz q χ B z).mp hzmem
    have hzero' : (@ite (ℂ → ℂ) (χ = 1) (Classical.propDecidable _)
        (DirichletCharacter.LFunctionTrivChar₁ q) (DirichletCharacter.LFunction χ)) z = 0 := hzero
    by_cases hχ : χ = 1
    · rw [ite_eq_left hχ] at hzero'
      by_cases hz1 : z = 1
      · rw [hz1] at hzero'
        exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q hzero'
      · have hval : DirichletCharacter.LFunctionTrivChar₁ q z =
            (z - 1) * DirichletCharacter.LFunctionTrivChar q z :=
          Function.update_of_ne hz1 _ _
        rw [hval] at hzero'
        rcases mul_eq_zero.mp hzero' with h | h
        · exact hz1 (sub_eq_zero.mp h)
        · exact hgrh q 1 z hre (Or.inr hz1) h
    · rw [ite_eq_right hχ] at hzero'
      exact hgrh q χ z hre (Or.inl hχ) hzero'
  refine hiff.mpr ?_
  intro η _
  refine ⟨0, ?_⟩
  intro n _ t _ _ a q hq _ _ _ _
  have hgoal : ∀ x : ℂ, x = 0 → ‖x‖ ≤ (n : ℝ) ^ (3 / 4 + η) := by
    intro x hx
    rw [hx, norm_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  apply hgoal
  apply deepSaving_listSumZero
  intro p
  apply Finset.sum_eq_zero
  intro χ _
  rw [hempty, Finset.sum_empty, mul_zero]

theorem Conjectures.Goldbach.FrontierDeepThreeQuartersSaving : (let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ wideArcs n → ‖S n w t‖ ≤ (n : ℝ) ^ (3 / 4 + η)) :=
  deepSaving_of_halfPlane LFunction_ne_zero_of_half_lt_re
