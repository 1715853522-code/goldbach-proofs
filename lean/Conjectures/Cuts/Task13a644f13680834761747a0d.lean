import Mathlib
import Main
import Conjectures.Cuts.Cutf9903e1cd953e96a2af6d8e3
import Conjectures.Cuts.Task0c19fb0ae51c94c6eb54f174
import Conjectures.Cuts.Taskc3a0d32cd777e2de393c1312
import Conjectures.Cuts.Task40761de5724ae4e06f711dd6

theorem Conjectures.Cuts.Task13a644f13680834761747a0d :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (10 : ℕ) ^ (12 : ℕ) < x2 → (1 : ℕ) + ⌊x1 * Real.log ↑x2 ^ (2 : ℕ)⌋₊ ≤ {x4 ∈ Finset.Ioc x2 ⌊↑x2 + (123 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ | (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card}.card) :=
  Conjectures.Cuts.Cutf9903e1cd953e96a2af6d8e3
    riemannHypothesis
    Conjectures.Cuts.Task0c19fb0ae51c94c6eb54f174
    Conjectures.Cuts.Taskc3a0d32cd777e2de393c1312
    Conjectures.Cuts.Task40761de5724ae4e06f711dd6
