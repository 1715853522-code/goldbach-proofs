import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ring

namespace OddPerfectDesk

def sigma (n : ℕ) : ℕ := n.divisors.sum id

/-- Count distinct target primes with a short incoming order and a genuine sigma edge. -/
noncomputable def captured (D n : ℕ) : ℕ := by
  classical
  exact (n.primeFactors.filter fun q =>
    ∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ sigma (p ^ n.factorization p) ∧
      ∃ h ∈ Finset.Icc 1 D, p ^ h % q = 1).card

def seed (j n r : ℕ) : Prop :=
  j < n ∧ Odd n ∧ (∃ e a s : ℕ, e.Prime ∧ e % 4 = 1 ∧ e.Coprime s ∧ n = e^(4*a+1)*s^2) ∧
  r.Prime ∧ j < r ∧ r ∣ n ∧ n ∣ r * sigma n ∧ ¬n ∣ sigma n ∧
  n < sigma n ∧ sigma n < 2*n ∧ j * (2*n - sigma n) < n ∧
  2*(j+1)*(captured j n + 1) ≤ n.primeFactors.card

/-- Dickson's bounded-support theorem is an explicit input to this reduction. -/
theorem blue (strata : ∀ K : ℕ, Set.Finite {n : ℕ | Odd n ∧ n.Perfect ∧ n.primeFactors.card ≤ K})
    (shortBound : ∀ D : ℕ, ∃ C : ℕ, ∀ n : ℕ, Odd n → n.Perfect → captured D n ≤ C)
    (coverage : ∃ D K : ℕ, 0 < D ∧ 0 < K ∧ ∀ n : ℕ, Odd n → n.Perfect →
      n.primeFactors.card ≤ K * (captured D n + 1)) :
    Set.Finite {n : ℕ | Odd n ∧ n.Perfect} := by
  obtain ⟨D,K,_,_,hK⟩ := coverage
  obtain ⟨C,hC⟩ := shortBound D
  apply (strata (K*(C+1))).subset
  rintro n ⟨ho,hp⟩
  exact ⟨ho,hp,(hK n ho hp).trans (Nat.mul_le_mul_left K (Nat.add_le_add_right (hC n ho hp) 1))⟩

private theorem sigma_mul {n m : ℕ} (h : n.Coprime m) : sigma (n*m) = sigma n * sigma m := by
  simpa [sigma] using h.sum_divisors_mul

/-- Repair of the old debt, coverage of the new square, and the abundancy
ceiling force multiplicity exactly two. -/
theorem repair {n r u : ℕ} (hn : 0 < n) (hu : 0 < u) (hc : n.Coprime u)
    (hdebt : n ∣ r * sigma n) (hr : r ∣ sigma (u^2))
    (hnew : u^2 ∣ sigma (n*u^2)) (hl : n < sigma n)
    (high : sigma (n*u^2) < 3*(n*u^2)) : (n*u^2).Perfect := by
  have hcop := hc.pow_right 2
  have heq := sigma_mul hcop
  have hdiv : n ∣ sigma (n*u^2) := by
    obtain ⟨a,ha⟩ := hr
    rw [heq,ha]
    exact hdebt.trans ⟨a, by ring⟩
  have hd := hcop.mul_dvd_of_dvd_of_dvd hdiv hnew
  have hpos : 0 < u^2 := pow_pos hu _
  have hself : u^2 ≤ sigma (u^2) := by
    apply Finset.single_le_sum (f := id) (fun x _ => Nat.zero_le x)
    exact Nat.mem_divisors.mpr ⟨dvd_rfl,hpos.ne'⟩
  have low : n*u^2 < sigma (n*u^2) := by
    rw [heq]
    exact (Nat.mul_lt_mul_of_pos_right hl hpos).trans_le (Nat.mul_le_mul_left _ hself)
  obtain ⟨a,ha⟩ := hd
  have hm : 0 < n*u^2 := Nat.mul_pos hn hpos
  have ha₁ : 1 < a := by
    by_contra! h
    have := Nat.mul_le_mul_left (n*u^2) h
    omega
  have ha₂ : a < 3 := by
    by_contra! h
    have hbad := Nat.mul_le_mul_left (n*u^2) h
    rw [← ha, Nat.mul_comm _ 3] at hbad
    omega
  apply (Nat.perfect_iff_sum_divisors_eq_two_mul hm).mpr
  change sigma (n*u^2) = 2 * (n*u^2)
  rw [ha, show a = 2 by omega, Nat.mul_comm]

def seedsExist : Prop := ∀ j : ℕ, 0 < j → ∃ n r : ℕ, seed j n r

def repairsExist : Prop := ∀ j : ℕ, 0 < j → (∃ n r : ℕ, seed j n r) →
  ∃ n r u : ℕ, seed j n r ∧ 0 < u ∧ Odd u ∧ n.Coprime u ∧
    r ∣ sigma (u^2) ∧ u^2 ∣ sigma (n*u^2) ∧ sigma (n*u^2) < 3*(n*u^2) ∧
    captured j (n*u^2) ≤ 2*captured j n+1

theorem escaping (s : seedsExist) (l : repairsExist) (j : ℕ) (hj : 0 < j) :
    ∃ m : ℕ, j < m ∧ Odd m ∧ m.Perfect ∧ (j+1)*(captured j m+1) ≤ m.primeFactors.card := by
  obtain ⟨n,r,u,hs,hu,hou,hc,hr,hnew,high,hcap⟩ := l j hj (s j hj)
  obtain ⟨hjn,ho,_,_,_,_,hd,_,hl,_,_,hcount⟩ := hs
  have hu₂ : 0 < u^2 := pow_pos hu _
  have hm : 0 < n*u^2 := Nat.mul_pos (by omega) hu₂
  have hnm : n ≤ n*u^2 := Nat.le_mul_of_pos_right _ hu₂
  have hsub := Nat.primeFactors_mono (Nat.dvd_mul_right n (u^2)) hm.ne'
  refine ⟨n*u^2,hjn.trans_le hnm,ho.mul hou.pow,repair (by omega) hu hc hd hr hnew hl high,?_⟩
  calc
    (j+1)*(captured j (n*u^2)+1) ≤ (j+1)*(2*(captured j n+1)) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = 2*(j+1)*(captured j n+1) := by ring
    _ ≤ _ := hcount.trans (Finset.card_le_card hsub)

theorem infinite_of_repairs (s : seedsExist) (l : repairsExist) :
    Set.Infinite {n : ℕ | Odd n ∧ n.Perfect} := by
  apply Set.infinite_of_not_bddAbove
  rw [not_bddAbove_iff]
  intro b
  obtain ⟨m,hm,ho,hp,_⟩ := escaping s l (b+1) (by omega)
  exact ⟨m,⟨ho,hp⟩,by omega⟩

theorem captured_mono {D j : ℕ} (h : D ≤ j) (n : ℕ) : captured D n ≤ captured j n := by
  classical
  unfold captured
  apply Finset.card_le_card
  intro q hq
  simp only [Finset.mem_filter] at hq ⊢
  obtain ⟨hq,p,hp,hne,hd,k,hk,hm⟩ := hq
  exact ⟨hq,p,hp,hne,hd,k,Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hk).1,(Finset.mem_Icc.mp hk).2.trans h⟩,hm⟩

theorem violates_coverage (s : seedsExist) (l : repairsExist) (D K B : ℕ) :
    ∃ m > B, Odd m ∧ m.Perfect ∧ K*(captured D m+1) < m.primeFactors.card := by
  let j := D + K + B + 1
  obtain ⟨m,hm,ho,hp,h⟩ := escaping s l j (by dsimp [j]; omega)
  have hD : D ≤ j := by dsimp [j]; omega
  have hK : K < j+1 := by dsimp [j]; omega
  refine ⟨m,by dsimp [j] at hm; omega,ho,hp,?_⟩
  exact (Nat.mul_le_mul_left K (Nat.add_le_add_right (captured_mono hD m) 1)).trans_lt
    ((Nat.mul_lt_mul_of_pos_right hK (Nat.succ_pos _)).trans_le h)

end OddPerfectDesk

#print axioms OddPerfectDesk.blue
#print axioms OddPerfectDesk.repair
#print axioms OddPerfectDesk.infinite_of_repairs
#print axioms OddPerfectDesk.violates_coverage
