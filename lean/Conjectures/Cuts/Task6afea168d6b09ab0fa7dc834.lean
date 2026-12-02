import Mathlib
import Conjectures.Cuts.Taskc76ab08e32ccf356d2990596

-- The modulus three bound, with the margin log x, is Conjectures.Cuts.Taskc76ab08e32ccf356d2990596
-- of this repository (lzauony, commit 1ccf154db1869e69e4ea0790628af084ff720bf6).
-- New here: a residue class modulo six differs from the class modulo three only by the powers of two
-- in it, and their von Mangoldt weights add up to at most log x.

namespace ModSixFromThree

open Finset

private theorem even_part_le (x : ℕ) (hx : 1 ≤ x) (s : Finset ℕ) (hs : s ⊆ range (x + 1))
    (he : ∀ n ∈ s, n % 2 = 0) :
    ∑ n ∈ s, ArithmeticFunction.vonMangoldt n ≤ Real.log x := by
  classical
  set m := Nat.log 2 x
  have hsub : s.filter (fun n => ArithmeticFunction.vonMangoldt n ≠ 0) ⊆ (2 ^ m).divisors := by
    intro n hn
    obtain ⟨hns, hne⟩ := mem_filter.mp hn
    have hpp := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    have h2 : 2 ∣ p ^ k := Nat.dvd_of_mod_eq_zero (he _ hns)
    have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
      (Nat.prime_two.dvd_of_dvd_pow h2)).symm
    subst hp2
    have hle : 2 ^ k ≤ x := Nat.lt_succ_iff.mp (mem_range.mp (hs hns))
    have hkm : k ≤ m := Nat.le_log_of_pow_le (by norm_num) hle
    exact Nat.mem_divisors.mpr ⟨Nat.pow_dvd_pow 2 hkm, by positivity⟩
  have h1 : ∑ n ∈ s, ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ s.filter (fun n => ArithmeticFunction.vonMangoldt n ≠ 0), ArithmeticFunction.vonMangoldt n := by
    rw [sum_filter_ne_zero]
  rw [h1]
  calc _ ≤ ∑ n ∈ (2 ^ m).divisors, ArithmeticFunction.vonMangoldt n :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
    _ = Real.log ((2 ^ m : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ ≤ Real.log x := by
        apply Real.log_le_log (by positivity)
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)

theorem six (a x : ℕ) (ha : a < 6) (hc : a.Coprime 6) (hx : 8000000000 ≤ x) :
    |∑ n ∈ range (x + 1) with n % 6 = a % 6, ArithmeticFunction.vonMangoldt n - (x : ℝ) / 2| ≤
      (x : ℝ) / (840 * Real.log x) := by
  classical
  have ha2 : a % 2 = 1 := by
    interval_cases a <;> first | rfl | (exfalso; revert hc; decide)
  have ha3 : a.Coprime 3 := Nat.Coprime.coprime_dvd_right (show 3 ∣ 6 by norm_num) hc
  have h3 := Conjectures.Cuts.Taskc76ab08e32ccf356d2990596 a x ha3 hx
  set A := (range (x + 1)).filter (fun n => n % 3 = a % 3)
  set B := (range (x + 1)).filter (fun n => n % 6 = a % 6)
  have hBA : B ⊆ A := by
    intro n hn
    obtain ⟨h1, h2⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨h1, by omega⟩
  have hsplit : ∑ n ∈ A, ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ B, ArithmeticFunction.vonMangoldt n + ∑ n ∈ A \ B, ArithmeticFunction.vonMangoldt n := by
    rw [← sum_sdiff hBA, add_comm]
  have hdiff0 : 0 ≤ ∑ n ∈ A \ B, ArithmeticFunction.vonMangoldt n :=
    sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hdiff : ∑ n ∈ A \ B, ArithmeticFunction.vonMangoldt n ≤ Real.log x := by
    apply even_part_le x (by omega) (A \ B)
    · intro n hn; exact (mem_filter.mp (mem_sdiff.mp hn).1).1
    · intro n hn
      obtain ⟨hA, hB⟩ := mem_sdiff.mp hn
      have h1 := (mem_filter.mp hA).2
      have h2 : ¬ n % 6 = a % 6 := fun h => hB (mem_filter.mpr ⟨(mem_filter.mp hA).1, h⟩)
      omega
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
  change |∑ n ∈ B, ArithmeticFunction.vonMangoldt n - (x : ℝ) / 2| ≤ _
  change |∑ n ∈ A, ArithmeticFunction.vonMangoldt n - (x : ℝ) / 2| ≤ _ at h3
  rw [hsplit] at h3
  rw [abs_le] at h3 ⊢
  constructor <;> linarith [h3.1, h3.2]

end ModSixFromThree

theorem Conjectures.Cuts.Task6afea168d6b09ab0fa7dc834 : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Even x1 → x1 ≤ (10 : ℕ) → x1 ≤ (6 : ℕ) → (4 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) < x3 → |∑ x14 ∈ Finset.range (x3 + (1 : ℕ)) with x14 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x14 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro q a x h3 h105 h30 hev h10 h6 h4 ha hc hx
  have hq : q = 6 := by obtain ⟨k, rfl⟩ := hev; omega
  subst hq
  rw [show Nat.totient 6 = 2 by decide]
  push_cast
  exact ModSixFromThree.six a x ha hc (le_trans (by norm_num) hx.le)
