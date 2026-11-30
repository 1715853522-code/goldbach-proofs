import Conjectures.Cuts.Task47d0aca2ea0a7c6a11464fda

/-!
The real-variable Mertens lower bound is from xzx34's accepted Task47d0aca2ea0a7c6a11464fda.
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/b27b1511e771bb74369ece05dafb988bf0808904
The frozen premise comes from saienhikari's cut.
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/b68f4e32e8ef8a56cdf3917dedd3ec906cb1cbf3
-/

theorem Conjectures.Cuts.Task3a99c7ae30f0eacc84ffae35 :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℕ), (10 : ℕ) ^ (12 : ℕ) < x2 → (10 : ℕ) ^ (15 : ℕ) < x2 → Real.log (Real.log ↑x2) + x1 - 2964e-9 / Real.log ↑x2 ≤ ∑ x5 ∈ Finset.range x2 with Nat.Prime x5, (1 : ℝ) / ↑x5) := by
  dsimp only
  intro n _ hn
  have hx : (10 : ℝ) ^ (15 : ℕ) < (n : ℝ) := by
    exact_mod_cast hn
  simpa only [Nat.ceil_natCast] using
    Conjectures.Cuts.Task47d0aca2ea0a7c6a11464fda (n : ℝ) hx
