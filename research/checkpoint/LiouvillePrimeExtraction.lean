import Mathlib

/-! A one-sided criterion for prime mass from a damped Liouville sum. -/

namespace LiouvilleAudit
open Finset

/-- A semiprime supplies the positive term. An odd composite costs at most `t^3`. -/
private theorem layer_bound {k : ℕ} (hk : k ≠ 1) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (if k = 2 then t ^ 2 else 0) - (if Odd k then t ^ 3 else 0) ≤ (-t) ^ k := by
  by_cases h₂ : k = 2
  · subst k
    norm_num
  · rcases Nat.even_or_odd k with he | ho
    · simp [h₂, Nat.not_odd_iff_even.mpr he, he.neg_pow, pow_nonneg ht]
    · have h₃ : 3 ≤ k := by
        obtain ⟨j, hj⟩ := ho
        omega
      simpa [h₂, ho, ho.neg_pow] using
        (neg_le_neg (pow_le_pow_of_le_one ht ht' h₃))

/-- The signed upper bound and the unsigned two-factor/tail inequality must use
the same sample, weights and damping parameter. -/
theorem prime_of_signed_budget {ι : Type*} (s : Finset ι) (value : ι → ℕ)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) {t E : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hs : (∑ i ∈ s, w i * (-t) ^ ArithmeticFunction.cardFactors (value i)) ≤ E)
    (hm : E < t^2 * (∑ i ∈ s, if ArithmeticFunction.cardFactors (value i) = 2 then w i else 0)
          - t^3 * (∑ i ∈ s, if 3 ≤ ArithmeticFunction.cardFactors (value i) ∧
                Odd (ArithmeticFunction.cardFactors (value i)) then w i else 0)) :
    ∃ i ∈ s, 0 < w i ∧ (value i).Prime := by
  classical
  by_contra! h
  have hsum := Finset.sum_le_sum (s := s) (fun i hi => show
      t^2 * (if ArithmeticFunction.cardFactors (value i) = 2 then w i else 0) -
      t^3 * (if 3 ≤ ArithmeticFunction.cardFactors (value i) ∧
              Odd (ArithmeticFunction.cardFactors (value i)) then w i else 0)
      ≤ w i * (-t) ^ ArithmeticFunction.cardFactors (value i) from by
    by_cases hp : (value i).Prime
    · have hz : w i = 0 := by
        by_contra hn
        exact h i hi (lt_of_le_of_ne (hw i hi) (Ne.symm hn)) hp
      simp [hz]
    · let k := ArithmeticFunction.cardFactors (value i)
      have hk : k ≠ 1 := fun e => hp (ArithmeticFunction.cardFactors_eq_one_iff_prime.mp e)
      have ho : Odd k → 3 ≤ k := by rintro ⟨j,hj⟩; omega
      have hiff : (3 ≤ k ∧ Odd k) ↔ Odd k := ⟨And.right, fun h => ⟨ho h, h⟩⟩
      have hb := mul_le_mul_of_nonneg_right (layer_bound hk ht ht') (hw i hi)
      change t^2 * (if k = 2 then w i else 0) -
        t^3 * (if 3 ≤ k ∧ Odd k then w i else 0) ≤ w i * (-t)^k
      simp only [hiff]
      calc
        _ = ((if k = 2 then t^2 else 0) - (if Odd k then t^3 else 0)) * w i := by
          split_ifs <;> ring
        _ ≤ w i * (-t)^k := hb.trans_eq (mul_comm _ _))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  exact (not_lt_of_ge (hsum.trans hs)) hm

/-- A one-sided measurement alone can separate primes if it is strictly below
the worst contribution of a multiset of three-factor integers. -/
theorem prime_of_negative_sum {ι : Type*} (s : Finset ι) (value : ι → ℕ)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hs : (∑ i ∈ s, w i * (-t)^ArithmeticFunction.cardFactors (value i)) <
      -(t^3) * ∑ i ∈ s, w i) : ∃ i ∈ s, 0 < w i ∧ (value i).Prime := by
  classical
  apply prime_of_signed_budget s value w hw ht ht' le_rfl
  have htail : (∑ i ∈ s, if 3 ≤ ArithmeticFunction.cardFactors (value i) ∧
      Odd (ArithmeticFunction.cardFactors (value i)) then w i else 0) ≤ ∑ i ∈ s, w i := by
    apply Finset.sum_le_sum
    intro i hi
    split_ifs <;> simp [hw i hi]
  have htwo : 0 ≤ ∑ i ∈ s, if ArithmeticFunction.cardFactors (value i) = 2 then w i else 0 := by
    apply Finset.sum_nonneg
    intro i hi
    split_ifs <;> simp [hw i hi]
  linarith only [hs, mul_le_mul_of_nonneg_left htail (pow_nonneg ht 3),
    mul_nonneg (sq_nonneg t) htwo]

/-- The local red audit covers only targets where the tests hold. -/
theorem goldbach_of_tests (pass : ℕ → Prop) (N₀ : ℕ)
    (small : ∀ n < N₀, 4 ≤ n → Even n → ∃ p : ℕ, p < n ∧ p.Prime ∧ (n-p).Prime)
    (eventual : ∀ n ≥ N₀, Even n → pass n)
    (audit : ∀ n ≥ 4, Even n → (∀ p < n, Nat.Prime p → ¬(n-p).Prime) → ¬pass n) :
    ∀ n : ℕ, 4 ≤ n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n := by
  intro n hn he
  have pair : ∃ p : ℕ, p < n ∧ p.Prime ∧ (n-p).Prime := by
    by_cases h : n < N₀
    · exact small n h hn he
    · by_contra! miss
      exact audit n hn he miss (eventual n (by omega) he)
  obtain ⟨p,hpn,hp,hq⟩ := pair
  exact ⟨p,n-p,hp,hq,by omega⟩

/-- A change of weight that passes the difference tests transfers every
individual signed estimate with the sum of the two error budgets. -/
theorem transfer_weight {ι : Type*} (s : Finset ι) (w f : ι → ℝ) {E D : ℝ}
    (h₁ : |∑ i ∈ s, f i| ≤ E) (h₂ : |∑ i ∈ s, (w i - 1) * f i| ≤ D) :
    |∑ i ∈ s, w i * f i| ≤ D + E := by
  have heq : (∑ i ∈ s, w i * f i) = (∑ i ∈ s, (w i - 1) * f i) + ∑ i ∈ s, f i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [heq]
  exact (abs_add_le ..).trans (add_le_add h₂ h₁)

/-- The red twin-prime obstruction uses the same eventual Möbius tests as blue. -/
theorem twins_of_tests (tests : Prop) (blue : tests)
    (red : (∃ B : ℕ, ∀ p > B, p.Prime → ¬(p+2).Prime) → ¬tests) :
    ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ (p+2).Prime := by
  intro B
  by_contra! h
  exact red ⟨B,h⟩ blue

end LiouvilleAudit

#print axioms LiouvilleAudit.prime_of_signed_budget
#print axioms LiouvilleAudit.prime_of_negative_sum
#print axioms LiouvilleAudit.goldbach_of_tests
#print axioms LiouvilleAudit.twins_of_tests
#print axioms LiouvilleAudit.transfer_weight
