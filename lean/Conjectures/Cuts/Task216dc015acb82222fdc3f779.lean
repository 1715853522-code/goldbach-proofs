import Mathlib
import Conjectures.Cuts.Task0a91116ada5cb3f110a24b13

/-!
The case of exponents in (1/2, 1] is `Conjectures.Cuts.Task0a91116ada5cb3f110a24b13` of this
repository (the theorem on two primes and six powers of two with a short power sum). Here it is only
restated as a count: larger exponents follow from the exponent one, and the representation is an
element of the counted set.
-/

theorem Conjectures.Cuts.Task216dc015acb82222fdc3f779 : (∀ (x1 : ℝ), (1 / 2 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 → (0 : ℕ) < {x7 ∈ (Finset.range (x4 + (1 : ℕ))).product (Fintype.piFinset fun (x7 : Fin (6 : ℕ)) => Finset.range (x4 + (1 : ℕ))) | Nat.Prime x7.1 ∧ Nat.Prime (x4 - (x7.1 + ∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7.2 x8 + (1 : ℕ)))) ∧ (↑(∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7.2 x8 + (1 : ℕ))) : ℝ) ≤ (↑x4 : ℝ) ^ x1}.card) := by
  intro e he
  have hm : (1 / 2 : ℝ) < min e 1 := lt_min he (by norm_num)
  obtain ⟨N0, hN0⟩ := Conjectures.Cuts.Task0a91116ada5cb3f110a24b13 (min e 1) hm (by linarith) (min_le_right _ _)
  refine ⟨max N0 1, fun n hn hev => ?_⟩
  obtain ⟨p, q, hp, hq, a, hsum, hle⟩ := hN0 n ((le_max_left _ _).trans hn) hev
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right N0 1).trans hn
  have hterm (i : Fin 6) : 2 ^ (a i + 1) ≤ n := by
    have h1 : 2 ^ (a i + 1) ≤ ∑ x12 : Fin 6, 2 ^ (a x12 + 1) :=
      Finset.single_le_sum (f := fun i => 2 ^ (a i + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  apply Finset.card_pos.mpr
  refine ⟨(p, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
    Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_⟩, hp, ?_, ?_⟩⟩
  · have h1 := hterm i
    have h2 : a i + 1 < 2 ^ (a i + 1) := Nat.lt_two_pow_self
    show a i < n + 1
    omega
  · have : n - (p + ∑ x8 : Fin 6, 2 ^ (a x8 + 1)) = q := by omega
    show Nat.Prime (n - (p + ∑ x8 : Fin 6, 2 ^ (a x8 + 1)))
    rw [this]; exact hq
  · exact hle.trans (Real.rpow_le_rpow_of_exponent_le hn1 (min_le_left _ _))
