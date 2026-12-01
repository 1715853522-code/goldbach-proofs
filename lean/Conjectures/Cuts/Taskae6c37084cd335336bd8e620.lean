import Conjectures.Cuts.Task5a10b8e4b80a2d6024199469
import Conjectures.Cuts.Taska123c32f5187ee3c1b326881
import Conjectures.Cuts.Task905e59908c9f54d37df87e29
import Conjectures.Cuts.Taskbffb98889c11e8449d94730c
import Conjectures.Cuts.Task337d615f8aa953b0dd273b3b

/-! Full modulus range `3 ≤ q ≤ 105` on `[9000000000, 10^10]`, combining odd moduli
`53 ≤ q ≤ 105` (`Task5a10b8e4`, inclusive on `[9e9, 10^10]`), odd moduli `3 ≤ q ≤ 52`
(`Task905e5990`, `Taskbffb9888`), even moduli `4 ∣ q` (`Taska123c32f`), and the `2 * m`
parity reduction (`Task337d615f`, adapted from `Taskaed3b0d3`, Apache-2.0). -/

private theorem odd_small :
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (52 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 →
      (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (10 : ℕ) →
      |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 := by
  intro q a x hq1 hq2 hodd
  by_cases hp : q.Prime
  · exact Conjectures.Cuts.Task905e59908c9f54d37df87e29 q a x hq1 hq2 hodd hp
  · exact Conjectures.Cuts.Taskbffb98889c11e8449d94730c q a x hq1 hq2 hodd hp

private theorem even_two_mod_four :
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → ¬(4 : ℕ) ∣ x1 →
      x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (10 : ℕ) →
      |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3 := by
  have h1 := Conjectures.Cuts.Task337d615f8aa953b0dd273b3b
  have h2 := odd_small
  intro q a x h3 h105 heven h4 haq hcop hx1 hx2
  obtain ⟨m, rfl⟩ : ∃ m, q = 2 * m := by
    obtain ⟨k, hk⟩ := heven
    exact ⟨k, by omega⟩
  have hmodd : Odd m := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | h
    · exact absurd ⟨k, by omega⟩ h4
    · exact h
  have hm3 : 3 ≤ m := by
    obtain ⟨k, hk⟩ := hmodd
    omega
  have hm52 : m ≤ 52 := by omega
  have haodd : Odd a := by
    rcases Nat.even_or_odd a with ⟨k, hk⟩ | h
    · exfalso
      have h2d : 2 ∣ Nat.gcd a (2 * m) := Nat.dvd_gcd ⟨k, by omega⟩ ⟨m, rfl⟩
      rw [hcop] at h2d
      omega
    · exact h
  have hcopm : (a % m).Coprime m := by
    have ham : a.Coprime m := Nat.Coprime.coprime_mul_left_right hcop
    unfold Nat.Coprime at ham ⊢
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact ham
  have hlt : a % m < m := Nat.mod_lt _ (by omega)
  have hB := h2 m (a % m) x hm3 hm52 hmodd hlt hcopm hx1 hx2
  rw [Nat.mod_mod] at hB
  have hA := h1 m a x hmodd haodd
  have htot : (2 * m).totient = m.totient := by
    rw [Nat.totient_mul (Nat.coprime_two_left.mpr hmodd), Nat.totient_two, one_mul]
  rw [htot]
  have key := abs_sub_le
    (∑ x10 ∈ Finset.range (x + (1 : ℕ)) with x10 % (2 * m) = a % (2 * m), ArithmeticFunction.vonMangoldt x10)
    (∑ x10 ∈ Finset.range (x + (1 : ℕ)) with x10 % m = a % m, ArithmeticFunction.vonMangoldt x10)
    ((x : ℝ) / (m.totient : ℝ))
  linarith

theorem Conjectures.Cuts.Taskae6c37084cd335336bd8e620 : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (9000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (10 : ℕ) → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) := by
  intro q a x h3 h105 haq hcop h9 hhi
  have h8 : (8000000000 : ℕ) ≤ x := by omega
  rcases Nat.even_or_odd q with heven | hodd
  · by_cases h4 : 4 ∣ q
    · exact Conjectures.Cuts.Taska123c32f5187ee3c1b326881 q a x h3 h105 heven h4 haq hcop h9 hhi
    · exact even_two_mod_four q a x h3 h105 heven h4 haq hcop h8 hhi
  · have hlog : (0 : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
    by_cases h52 : q ≤ 52
    · exact (odd_small q a x h3 h52 hodd haq hcop h8 hhi).trans (le_add_of_nonneg_right hlog)
    · have h53 : 53 ≤ q := by omega
      have h1 := GoldbachOdd53_105.odd53_105_bound q a x
        (GoldbachOdd53_105.odd53_105_cases h53 h105 hodd) haq hcop h9 hhi
      exact h1.trans (le_add_of_nonneg_right hlog)
