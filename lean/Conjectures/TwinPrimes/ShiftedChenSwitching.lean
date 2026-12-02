import Mathlib.Data.Nat.Squarefree
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

private def chenTriple (z y n : ℕ) : Prop :=
  ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ z ≤ a ∧ a < y ∧ y ≤ b ∧ b ≤ c ∧ n = a*b*c

private theorem chenFactorCover {n z y : ℕ} (mid : Finset ℕ)
    (inMid : ∀ a, a ∈ mid ↔ ((z ≤ a ∧ a < y) ∧ a.Prime) ∧ a ∣ n)
    (hn : 0 < n) (hcube : n < y^3)
    (rough : ∀ q : ℕ, q.Prime → q ∣ n → z ≤ q) (sq : Squarefree n)
    (hl : 2 < n.primeFactorsList.length) :
    2 ≤ mid.card ∨ (1 ≤ mid.card ∧ chenTriple z y n) := by
  classical
  have prod := Nat.prod_primeFactorsList hn.ne'
  have sorted := (Nat.primeFactorsList_sorted n).pairwise
  have nodup := sq.nodup_primeFactorsList
  match hL : n.primeFactorsList with
  | [] | [_] | [_, _] => simp [hL] at hl
  | a :: b :: c :: tail =>
    rw [hL] at sorted nodup
    have am : a ∈ n.primeFactorsList := by simp [hL]
    have bm : b ∈ n.primeFactorsList := by simp [hL]
    have cm : c ∈ n.primeFactorsList := by simp [hL]
    have ap := Nat.prime_of_mem_primeFactorsList am
    have bp := Nat.prime_of_mem_primeFactorsList bm
    have cp := Nat.prime_of_mem_primeFactorsList cm
    have ad := Nat.dvd_of_mem_primeFactorsList am
    have bd := Nat.dvd_of_mem_primeFactorsList bm
    have za := rough _ ap ad
    have zb := rough _ bp bd
    have ab : a ≤ b := (List.pairwise_cons.mp sorted).1 _ (by simp)
    have bc : b ≤ c := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 _ (by simp)
    have abc : a * b * c ∣ n := ⟨tail.prod, by rw [← prod, hL]; simp [mul_assoc]⟩
    have ay : a < y := by
      by_contra! h
      have cmp := Nat.mul_le_mul (Nat.mul_le_mul h (h.trans ab)) ((h.trans ab).trans bc)
      have bound := Nat.le_of_dvd hn abc
      rw [pow_succ, pow_two] at hcube
      omega
    have ma : a ∈ mid := (inMid a).2 ⟨⟨⟨za, ay⟩, ap⟩, ad⟩
    by_cases by' : b < y
    · left
      have mb : b ∈ mid := (inMid b).2 ⟨⟨⟨zb, by'⟩, bp⟩, bd⟩
      have ne : a ≠ b := fun e => (List.nodup_cons.mp nodup).1 (by simp [e])
      exact Finset.one_lt_card.mpr ⟨a, ma, b, mb, ne⟩
    · right
      refine ⟨Finset.card_pos.mpr ⟨a, ma⟩, ?_⟩
      have yb : y ≤ b := by omega
      cases tail with
      | nil =>
        exact ⟨a,b,c,ap,bp,cp,za,ay,yb,bc,by rw [← prod,hL]; simp [mul_assoc]⟩
      | cons d rest =>
        have cd : c ≤ d :=
          (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).2).1 _ (by simp)
        have bcd : b*c*d ∣ n := ⟨a*rest.prod, by rw [← prod,hL]; simp [mul_assoc,mul_left_comm,mul_comm]⟩
        have cmp := Nat.mul_le_mul (Nat.mul_le_mul yb (yb.trans bc)) ((yb.trans bc).trans cd)
        have bound := Nat.le_of_dvd hn bcd
        rw [pow_succ, pow_two] at hcube
        omega

private theorem chenNatBounds {a : ℤ} {y : ℕ} (ha : 2 ≤ a) (ht : a < (y : ℤ) ^ 3) :
    0 < a.toNat ∧ a.toNat < y^3 := by
  have ht' : a < (↑(y^3 : ℕ) : ℤ) := by simpa using ht
  omega

set_option maxHeartbeats 1600000 in
theorem Conjectures.TwinPrimes.ShiftedChenSwitching : (letI := Classical.propDecidable;
∀ (ε h : ℤ) (x z y : ℕ) (w : ℕ → ℝ), (ε = 1 ∨ ε = -1) → 2 ≤ z → z ≤ y → (∀ p : ℕ, p ≤ x → ε * (p : ℤ) + h < (y : ℤ) ^ 3) → (∀ n : ℕ, 0 ≤ w n) →
let f : ℕ → ℕ := fun p => (ε * (p : ℤ) + h).toNat;
let P := (Finset.range (x + 1)).filter fun p : ℕ => p.Prime ∧ 2 ≤ ε * (p : ℤ) + h;
let S := P.filter fun p => ∀ q : ℕ, q.Prime → q ∣ f p → z ≤ q;
(∑ p ∈ S, w p) - (1 / 2 : ℝ) * (∑ q ∈ (Finset.Ico z y).filter Nat.Prime, ∑ p ∈ S.filter (fun p => q ∣ f p), w p) - (1 / 2 : ℝ) * (∑ p ∈ S.filter (fun p => ∃ q₁ q₂ q₃ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧ z ≤ q₁ ∧ q₁ < y ∧ y ≤ q₂ ∧ q₂ ≤ q₃ ∧ f p = q₁ * q₂ * q₃), w p) - (∑ p ∈ S.filter (fun p => ¬ Squarefree (f p)), w p) ≤ ∑ p ∈ P.filter (fun p => Squarefree (f p) ∧ (f p).primeFactorsList.length ≤ 2), w p) := by
  let _ := Classical.propDecidable
  intro ε h x z y w _ _ _ shift hw f P S
  let Q := (Finset.Ico z y).filter Nat.Prime
  let m (p : ℕ) := (Q.filter (· ∣ f p)).card
  let good (p : ℕ) := Squarefree (f p) ∧ (f p).primeFactorsList.length ≤ 2
  let triple (p : ℕ) := chenTriple z y (f p)
  change _ - 1/2 * (∑ q ∈ Q, ∑ p ∈ S.filter (fun p => q ∣ f p), w p)
    - 1/2 * (∑ p ∈ S.filter triple, w p)
    - (∑ p ∈ S.filter (fun p => ¬ Squarefree (f p)), w p) ≤ ∑ p ∈ P.filter good, w p
  have swap : (∑ q ∈ Q, ∑ p ∈ S.filter (fun p => q ∣ f p), w p) =
      ∑ p ∈ S, (m p : ℝ) * w p := by
    calc
      _ = ∑ q ∈ Q, ∑ p ∈ S, (if q ∣ f p then w p else 0) :=
        Finset.sum_congr rfl (fun q _ => Finset.sum_filter ..)
      _ = ∑ p ∈ S, ∑ q ∈ Q, (if q ∣ f p then w p else 0) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p _
        rw [← Finset.sum_filter]
        simp [m]
  have pointwise (p : ℕ) (hp : p ∈ S) :
      w p - 1/2 * ((m p : ℝ)*w p) - 1/2 * (if triple p then w p else 0)
          - (if ¬ Squarefree (f p) then w p else 0) ≤ (if good p then w p else 0) := by
    have wp := hw p
    have mp : 0 ≤ (m p : ℝ)*w p := mul_nonneg (Nat.cast_nonneg _) wp
    by_cases hs : Squarefree (f p)
    · by_cases hlen : (f p).primeFactorsList.length ≤ 2
      · simp only [good,hs,hlen,and_self,ite_true,not_true_eq_false,ite_false,sub_zero]
        split_ifs <;> linarith
      · have pin := (Finset.mem_filter.mp hp).1
        have bound := Finset.mem_filter.mp pin
        have px := Nat.le_of_lt_succ (Finset.mem_range.mp bound.1)
        obtain ⟨pos, cube⟩ := chenNatBounds bound.2.2 (shift p px)
        have lower : 0 < f p := pos
        have upper : f p < y^3 := cube
        have covered : 2 ≤ m p ∨ (1 ≤ m p ∧ triple p) :=
          chenFactorCover (Q.filter (· ∣ f p))
            (fun a => by simp only [Q, Finset.mem_filter, Finset.mem_Ico])
            lower upper (Finset.mem_filter.mp hp).2 hs (Nat.lt_of_not_ge hlen)
        rcases covered with count | ⟨count, hit⟩
        · have count' : (2:ℝ) ≤ m p := by exact_mod_cast count
          have weight := mul_le_mul_of_nonneg_right count' wp
          simp only [good,hs,hlen,true_and,ite_false,not_true_eq_false,sub_zero]
          split_ifs <;> linarith
        · have count' : (1:ℝ) ≤ m p := by exact_mod_cast count
          have weight := mul_le_mul_of_nonneg_right count' wp
          have hit' : triple p := hit
          simp only [good,hs,hlen,true_and,ite_false,not_true_eq_false,sub_zero,hit',ite_true]
          linarith
    · simp only [good,hs,false_and,ite_false,not_false_eq_true,ite_true]
      split_ifs <;> linarith
  calc
    _ = ∑ p ∈ S, (w p - 1/2 * ((m p : ℝ)*w p) - 1/2 * (if triple p then w p else 0)
                    - (if ¬ Squarefree (f p) then w p else 0)) := by
          rw [swap]
          simp only [Finset.sum_filter, Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ ∑ p ∈ S, (if good p then w p else 0) := Finset.sum_le_sum pointwise
    _ = ∑ p ∈ S.filter good, w p := (Finset.sum_filter ..).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1,
        (Finset.mem_filter.mp hp).2⟩) (fun p _ _ => hw p)
