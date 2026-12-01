import Mathlib
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612

private theorem primeWeight_le_vonMangoldt_conv (m : ℕ) :
    Goldbach.Linnik.primeWeight m ≤
      ∑ k ∈ Finset.range (m + 1),
        ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (m - k) := by
  unfold Goldbach.Linnik.primeWeight
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun p hp => ?_))
    (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ =>
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)
  · rw [Finset.mem_filter] at hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp.2.1,
      ArithmeticFunction.vonMangoldt_apply_prime hp.2.2]
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_range]
    omega

theorem Conjectures.Cuts.Task5dd7678ff66727a6ec0ac0c6 : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → Even x3 → ∃ (x6 : Fin (5 : ℕ) → ℕ), ∑ x7 : Fin (5 : ℕ), (2 : ℕ) ^ (x6 x7 + (1 : ℕ)) ≤ x3 ∧ x1 * ↑x3 < ∑ x7 ∈ Finset.range (x3 - ∑ x7 : Fin (5 : ℕ), (2 : ℕ) ^ (x6 x7 + (1 : ℕ)) + (1 : ℕ)), ArithmeticFunction.vonMangoldt x7 * ArithmeticFunction.vonMangoldt (x3 - ∑ x8 : Fin (5 : ℕ), (2 : ℕ) ^ (x6 x8 + (1 : ℕ)) - x7)) := by
  obtain ⟨hH, hP, hS, hT⟩ := Goldbach.lk5_inputs
  obtain ⟨N₁, hN₁⟩ := (Goldbach.lk5_quantitative_of hH hP hS hT LFunction_eq_zero_re).2
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (Goldbach.lk_cutoff_of.1.eventually_ge_atTop 1)
  refine ⟨(1 / 4 : ℝ), by norm_num, max (max N₁ N₂) 1, ?_⟩
  intro N hN hev
  have hN₁' : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₂' : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hbound : (1 / 2 : ℝ) * Goldbach.Linnik5.scale5 N ≤ Goldbach.Linnik.primeCount N 5 :=
    hN₁ N hN₁' hev
  have hell : 1 ≤ Goldbach.Linnik.ell N := hN₂ N hN₂'
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hellpos : (0 : ℝ) < (Goldbach.Linnik.ell N : ℝ) := by exact_mod_cast hell
  have hex : ∃ t : Fin 5 → Fin (Goldbach.Linnik.ell N),
      (1 / 4 : ℝ) * (N : ℝ) < Goldbach.Linnik.primeWeight (N - Goldbach.Linnik.powSum t) := by
    by_contra hall
    simp only [not_exists, not_lt] at hall
    have hsum : Goldbach.Linnik.primeCount N 5 ≤
        ((Finset.univ : Finset (Fin 5 → Fin (Goldbach.Linnik.ell N))).card : ℝ) *
          ((1 / 4 : ℝ) * (N : ℝ)) := by
      unfold Goldbach.Linnik.primeCount Goldbach.Linnik.tuples
      calc
        ∑ t : Fin 5 → Fin (Goldbach.Linnik.ell N),
            Goldbach.Linnik.primeWeight (N - Goldbach.Linnik.powSum t)
          ≤ ∑ _t : Fin 5 → Fin (Goldbach.Linnik.ell N), ((1 / 4 : ℝ) * (N : ℝ)) :=
            Finset.sum_le_sum fun t _ => hall t
        _ = ((Finset.univ : Finset (Fin 5 → Fin (Goldbach.Linnik.ell N))).card : ℝ) *
              ((1 / 4 : ℝ) * (N : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ : Finset (Fin 5 → Fin (Goldbach.Linnik.ell N))).card : ℝ) =
        (Goldbach.Linnik.ell N : ℝ) ^ 5 := by
      simp [Finset.card_univ, Fintype.card_fin]
    rw [hcard] at hsum
    have hlt : (Goldbach.Linnik.ell N : ℝ) ^ 5 * ((1 / 4 : ℝ) * (N : ℝ)) <
        (1 / 2 : ℝ) * Goldbach.Linnik5.scale5 N := by
      unfold Goldbach.Linnik5.scale5
      have hpow : (0 : ℝ) < (Goldbach.Linnik.ell N : ℝ) ^ 5 := pow_pos hellpos 5
      nlinarith
    linarith
  obtain ⟨t, ht⟩ := hex
  have hpw_pos : (0 : ℝ) < Goldbach.Linnik.primeWeight (N - Goldbach.Linnik.powSum t) :=
    lt_trans (mul_pos (by norm_num) hNpos) ht
  have hpw_ne : Goldbach.Linnik.primeWeight (N - Goldbach.Linnik.powSum t) ≠ 0 := hpw_pos.ne'
  have hle : Goldbach.Linnik.powSum t ≤ N := by
    unfold Goldbach.Linnik.primeWeight at hpw_ne
    obtain ⟨p, hp⟩ := Finset.nonempty_of_sum_ne_zero hpw_ne
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    omega
  refine ⟨fun i => (t i).val, hle, ?_⟩
  exact lt_of_lt_of_le ht (primeWeight_le_vonMangoldt_conv (N - Goldbach.Linnik.powSum t))
