import Mathlib

namespace JoshiRedTeamCorrection

/-- Normalize the index in degree seven and charge the deficit below the linear floor. -/
theorem local_linear_deficit (t L I R Q : ℝ) (idx : 21*t*L ≤ I)
    (vol : R = -Q-I/7) (mass : Q = (t+1/7)*L) :
    (2*t-1/7)*L ≤ -2*Q-R := by
  rw [vol, mass]
  linarith

/-- The cost of the extra radical factor on the square lift is at most h + log 2. -/
theorem lift_excess (ε h r r' C : ℝ) (pos : 0 < ε)
    (rad : r' ≤ r+h+C) :
    let δ := ε/(2+ε)
    (1-δ)*(h-(1+ε)*r) - (1+δ)*C ≤ 2*h - (1+δ)*r' := by
  dsimp only
  have den : 0 < 2 + ε := by linarith
  have eqn : (1-ε/(2+ε))*(1+ε) = 1+ε/(2+ε) := by
    field_simp [den.ne']
    ring
  have ht := mul_le_mul_of_nonneg_left rad (show 0 ≤ 1+ε/(2+ε) by positivity)
  nlinarith only [ht, eqn, congrArg (fun y : ℝ => y*r) eqn]

/-- The two summands of the lifted triple give the five-halves logarithmic lower bound
on its product, up to an absolute constant. -/
theorem lifted_volume_floor (Q R h cost : ℝ) (mass : 5*h - cost ≤ 14*Q)
    (volume : -2*Q ≤ R) :
    (20/21)*h - (4/21)*cost ≤ R + (14/3)*Q := by
  linarith

end JoshiRedTeamCorrection
