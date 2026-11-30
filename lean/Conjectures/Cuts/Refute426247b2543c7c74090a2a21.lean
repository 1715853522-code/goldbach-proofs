import Conjectures.Cuts.Refute4e48e364488d66608d49c449

namespace Refute4262Helper

private theorem theta_eq_chebyshev (t : ℝ) :
    (∑ p ∈ (Finset.Icc 2 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) = Chebyshev.theta t := by
  unfold Chebyshev.theta
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨_, hle⟩, hp⟩
    exact ⟨⟨hp.pos, hle⟩, hp⟩
  · rintro ⟨⟨_, hle⟩, hp⟩
    exact ⟨⟨hp.two_le, hle⟩, hp⟩

end Refute4262Helper

theorem Conjectures.Cuts.Refute426247b2543c7c74090a2a21 :
    ¬ (let θ := fun t : ℝ => ∑ p ∈ (Finset.Icc 2 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ); RiemannHypothesis → ∀ x δ : ℝ, (10 : ℝ)^13 ≤ x → 0 < δ → δ ≤ 1/(10 : ℝ)^13 → (intervalIntegral (fun y : ℝ => (θ ((1+δ)*y) - θ y - δ*y)^2) (1 : ℝ) x MeasureTheory.volume) ≤ (25571/10000 : ℝ)*δ*Real.log ((20001/10000 : ℝ)/δ)*x^2) := by
  intro h
  apply Conjectures.Cuts.Refute4e48e364488d66608d49c449
  intro hRH x2 x3 hx2 hx3 hx3le _
  have h1 := h hRH x2 x3 hx2 hx3 hx3le
  simpa only [Refute4262Helper.theta_eq_chebyshev] using h1
