import Mathlib
import Main
import Conjectures.Goldbach.FrontierGrhMediumZones

theorem Conjectures.Goldbach.WideSignedUnconditional :
    let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let f := fun (n : ℕ) (t : ℝ) => (S n w t)^2*E (-(n:ℝ)*t); let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let lowWideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let lowPart := fun n : ℕ => lowWideArcs n \ arcs n; let remainder := fun n : ℕ => (wideArcs n \ arcs n) \ lowPart n; let inner := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n : ℝ) * (n : ℝ)^(1/6 : ℝ) / ((q:ℝ)*(n:ℝ))}; let J := fun (n : ℕ) (A : Set ℝ) => (intervalIntegral (fun t => A.indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume).re; let floor := fun (A : ℕ → Set ℝ) => ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n:ℝ)) ≤ J n (A n); floor (fun n => wideArcs n \ arcs n) := by
  have hMZ := Conjectures.Goldbach.FrontierGrhMediumZones LFunction_eq_zero_re
  dsimp only at hMZ ⊢
  intro e he
  obtain ⟨N₁, hN₁⟩ := hMZ e he
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp GoldbachGRHBudget.eventual_geometry
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn hEven
  have hMZ_n := hN₁ n (le_trans (le_max_left N₁ N₂) hn) hEven
  obtain ⟨_, hQ₀, hQU, _, _, _⟩ := hN₂ n (le_trans (le_max_right N₁ N₂) hn)
  have hQH : GoldbachGRHBudget.narrow n ≤ GoldbachGRHBudget.width n :=
    hQU.trans (GoldbachGRHBudget.width_ge_cutoff n hQ₀)
  have hF : Continuous (GoldbachGRHApproximation.integrand n) := by
    unfold GoldbachGRHApproximation.integrand GoldbachFourthMoment.primeSum GoldbachFourthMoment.phase
    fun_prop
  have hsplit :=
    GoldbachGRHArcs.integrate_middle_split (n := n) hQU hQH
      (GoldbachGRHApproximation.integrand n) hF
  have hsplit_re := congrArg Complex.re hsplit
  rw [Complex.add_re] at hsplit_re
  exact le_trans hMZ_n (le_of_eq hsplit_re)
