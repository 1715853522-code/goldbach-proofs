import Main
import Conjectures.Cuts.Cutf9903e1cd953e96a2af6d8e3
import Conjectures.Cuts.Task0c19fb0ae51c94c6eb54f174
import Conjectures.Cuts.Taskc3a0d32cd777e2de393c1312
import Conjectures.Cuts.Task40761de5724ae4e06f711dd6
import Conjectures.Cuts.Cut527d31b21a9922b5bad27671
import Conjectures.Cuts.Task1ab74a857aa064cb6062d8b5
import Conjectures.Cuts.Cutabf16701807f501ba882db3d
import Conjectures.Cuts.Task20b5659b31c04bbd09e1afb6
import Conjectures.Cuts.Cutb388e0cfb30747aecce89493
import Conjectures.Cuts.Cut8bca111ea6ba6645034088f8
import Conjectures.Cuts.Taskdc0a505371b58c19da53c009

namespace WinLogSquare

/-- Trial division from `d` upward with fuel `f`: `true` certifies that no `m` with
`d ≤ m` and `m * m ≤ n` divides `n`. -/
noncomputable def noDiv (n f : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih d => Nat.blt n (Nat.mul d d) || (!Nat.beq (Nat.mod n d) 0 && ih (Nat.succ d))) f

noncomputable def primeK (n : ℕ) : Bool := Nat.ble 2 n && noDiv n n 2

/-- Searches `m = lo, lo + 1, ...` (fuel `f`) for a `primeK` hit. -/
noncomputable def findK (f : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih m => primeK m || ih (Nat.succ m)) f

/-- Every block `j < k` holds a prime in `[26382 + 10000 j, 26382 + 10000 j + 1500)`. -/
noncomputable def blocksK (k : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun j ih => findK 1500 (Nat.add 26382 (Nat.mul 10000 j)) && ih) k

theorem noDiv_spec (n : ℕ) :
    ∀ f d, noDiv n f d = true → ∀ m, d ≤ m → m * m ≤ n → n % m ≠ 0 := by
  intro f
  induction f with
  | zero =>
    intro d h
    have h0 : noDiv n 0 d = false := rfl
    rw [h0] at h
    exact absurd h Bool.false_ne_true
  | succ f ih =>
    intro d h m hdm hmm
    have h' : (Nat.blt n (Nat.mul d d) ||
        (!Nat.beq (Nat.mod n d) 0 && noDiv n f (Nat.succ d))) = true := h
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at h'
    rcases h' with hlt | ⟨hmod, hrest⟩
    · have hdd : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      have hlt' : n < d * d := hlt
      omega
    · rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
      · intro hz
        have hz' : Nat.beq (Nat.mod n d) 0 = true := by
          rw [Nat.beq_eq]
          exact hz
        rw [hz'] at hmod
        exact Bool.noConfusion hmod
      · exact ih (Nat.succ d) hrest m hlt hmm

theorem primeK_spec (n : ℕ) (h : primeK n = true) : Nat.Prime n := by
  have h' : (Nat.ble 2 n && noDiv n n 2) = true := h
  rw [Bool.and_eq_true] at h'
  obtain ⟨h2, hnd⟩ := h'
  have h2' : 2 ≤ n := Nat.le_of_ble_eq_true h2
  have key := noDiv_spec n n 2 hnd
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  have hmp := Nat.minFac_prime (show n ≠ 1 by omega)
  rw [pow_two] at hsq
  exact key (Nat.minFac n) hmp.two_le hsq (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

theorem findK_spec : ∀ f lo, findK f lo = true → ∃ m, lo ≤ m ∧ m < lo + f ∧ Nat.Prime m := by
  intro f
  induction f with
  | zero =>
    intro lo h
    have h0 : findK 0 lo = false := rfl
    rw [h0] at h
    exact absurd h Bool.false_ne_true
  | succ f ih =>
    intro lo h
    have h' : (primeK lo || findK f (Nat.succ lo)) = true := h
    rw [Bool.or_eq_true] at h'
    rcases h' with hp | hr
    · exact ⟨lo, le_refl _, by omega, primeK_spec lo hp⟩
    · obtain ⟨m, h1, h2, h3⟩ := ih (Nat.succ lo) hr
      exact ⟨m, by omega, by omega, h3⟩

theorem blocksK_spec : ∀ k, blocksK k = true →
    ∀ j < k, findK 1500 (Nat.add 26382 (Nat.mul 10000 j)) = true := by
  intro k
  induction k with
  | zero => intro _ j hj; omega
  | succ k ih =>
    intro h j hj
    have h' : (findK 1500 (Nat.add 26382 (Nat.mul 10000 k)) && blocksK k) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · exact ih h'.2 j hj'
    · exact h'.1

theorem blocks99 : blocksK 99 = true := by decide +kernel

theorem h1 : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (16384 : ℕ) ≤ x2 → x2 ≤ 1000000 →
      (1 : ℕ) + ⌊x1 * Real.log ↑x2 ^ (2 : ℕ)⌋₊ ≤
        {x4 ∈ Finset.Ioc x2 ⌊↑x2 + (123 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ |
          (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Odd x5 ∧
            Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card}.card := by
  refine ⟨1 / 2000000000000, by norm_num, ?_⟩
  intro x2 hlo hhi
  have hx1 : (1 : ℝ) ≤ (x2 : ℝ) := by exact_mod_cast (show 1 ≤ x2 by omega)
  have hxpos : (0 : ℝ) < (x2 : ℝ) := by linarith
  have hL0 : 0 ≤ Real.log (x2 : ℝ) := Real.log_nonneg hx1
  have hLhi : Real.log (x2 : ℝ) ≤ 1000000 := by
    have hcast : (x2 : ℝ) ≤ 1000000 := by exact_mod_cast hhi
    linarith [Real.log_le_sub_one_of_pos hxpos]
  have hzero : ⌊(1 / 2000000000000 : ℝ) * Real.log ↑x2 ^ (2 : ℕ)⌋₊ = 0 := by
    rw [Nat.floor_eq_zero]
    have hsq : Real.log (x2 : ℝ) ^ (2 : ℕ) ≤ 1000000 ^ (2 : ℕ) := pow_le_pow_left₀ hL0 hLhi 2
    nlinarith
  rw [hzero, add_zero]
  have hL97 : (97 / 10 : ℝ) ≤ Real.log (x2 : ℝ) := by
    have hmono : Real.log (16384 : ℝ) ≤ Real.log (x2 : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hlo)
    have h16 : Real.log (16384 : ℝ) = 14 * Real.log 2 := by
      rw [show (16384 : ℝ) = 2 ^ (14 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have h2 := Real.log_two_gt_d9
    linarith
  have hwin : (11500 : ℝ) ≤ 123 * Real.log (x2 : ℝ) ^ (2 : ℕ) := by
    nlinarith [mul_le_mul hL97 hL97 (by norm_num) hL0]
  obtain ⟨m, hm1, hm2, hmp⟩ := findK_spec 1500 _
    (blocksK_spec 99 blocks99 ((x2 - 16384) / 10000) (by omega))
  have hm1' : 26382 + 10000 * ((x2 - 16384) / 10000) ≤ m := hm1
  have hm2' : m < 26382 + 10000 * ((x2 - 16384) / 10000) + 1500 := hm2
  have hlt : x2 < m + 3 := by omega
  have hle : m + 3 ≤ x2 + 11500 := by omega
  have hmodd : Odd m := hmp.odd_of_ne_two (by omega)
  apply Finset.one_le_card.mpr
  refine ⟨m + 3, ?_⟩
  rw [Finset.mem_filter, Finset.mem_Ioc]
  refine ⟨⟨hlt, Nat.le_floor ?_⟩, ?_⟩
  · have hc : ((m + 3 : ℕ) : ℝ) ≤ (x2 : ℝ) + 11500 := by exact_mod_cast hle
    linarith
  · apply Finset.card_pos.mpr
    refine ⟨3, ?_⟩
    rw [Finset.mem_filter, Finset.mem_range]
    have hsub : m + 3 - 3 = m := by omega
    rw [hsub]
    exact ⟨by omega, Nat.prime_three, ⟨1, rfl⟩, hmp, hmodd⟩

end WinLogSquare

theorem Conjectures.Goldbach.LogSquareWindowDensity :
    (let good := fun n : ℕ => ∃ p q : ℕ, Nat.Prime p ∧ Odd p ∧ Nat.Prime q ∧ Odd q ∧ p + q = n; ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 2 ≤ x → let h := (Real.log x)^2; let W := Finset.Ioc ⌊x⌋₊ ⌊x + 123*h⌋₊; 1 + ⌊c*h⌋₊ ≤ (@Finset.filter ℕ good (Classical.decPred good) W).card) :=
  Conjectures.Cuts.Cut8bca111ea6ba6645034088f8 Conjectures.Cuts.Taskdc0a505371b58c19da53c009
    (Conjectures.Cuts.Cutb388e0cfb30747aecce89493 WinLogSquare.h1
    (Conjectures.Cuts.Cutabf16701807f501ba882db3d Conjectures.Cuts.Task20b5659b31c04bbd09e1afb6
      (Conjectures.Cuts.Cut527d31b21a9922b5bad27671 Conjectures.Cuts.Task1ab74a857aa064cb6062d8b5
        (Conjectures.Cuts.Cutf9903e1cd953e96a2af6d8e3 riemannHypothesis
          (fun h => Conjectures.Cuts.Task0c19fb0ae51c94c6eb54f174 h)
          Conjectures.Cuts.Taskc3a0d32cd777e2de393c1312
          Conjectures.Cuts.Task40761de5724ae4e06f711dd6))))
