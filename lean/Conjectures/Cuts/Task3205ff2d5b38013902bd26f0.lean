import Conjectures.Cuts.Taskd919199b287c202e8fb43263
import Conjectures.Cuts.Task5a10b8e4b80a2d6024199469

theorem Conjectures.Cuts.Task3205ff2d5b38013902bd26f0 :
    ∀ (q a n : ℕ), 3 ≤ q → q ≤ 105 → Odd q → a < q → a.Coprime q →
      8000000000 ≤ n → n ≤ (10 : ℕ) ^ (10 : ℕ) →
      |∑ k ∈ Finset.range (n + 1) with k % q = a % q,
        ArithmeticFunction.vonMangoldt k - (n : ℝ) / (q.totient : ℝ)| ≤
          4 * √(n : ℝ) + Real.log (n : ℝ) := by
  intro q a n hqlo hqhi hodd ha hcop hlo hhi
  by_cases hmid : n ≤ 9000000000
  · exact Conjectures.Cuts.Taskd919199b287c202e8fb43263
      q a n hqlo hqhi hodd ha hcop hlo hhi hmid
  · exact Conjectures.Cuts.Task5a10b8e4b80a2d6024199469
      q a n hqlo hqhi hodd ha hcop hlo hhi (lt_of_not_ge hmid)
