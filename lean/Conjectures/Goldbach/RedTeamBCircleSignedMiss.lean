import Mathlib
import Main
import Conjectures.Goldbach.MinorSavingIffMajorUpper
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.ArcDisjoint

open MeasureTheory
open scoped BigOperators ArithmeticFunction.Moebius

namespace P5Signed
noncomputable section

def w (k : ℕ) : ℝ := if k.Prime then Real.log k else 0
def e (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)
def S (n : ℕ) (t : ℝ) : ℂ := ∑ k ∈ Finset.range (n+1), (w k : ℂ) * e (k*t)
def A (n Q : ℕ) (u : ℝ) : Set ℝ := {t : ℝ | ∃ q a : ℕ,
  1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧ |t - (a:ℝ)/q| ≤ u * Q / ((q:ℝ)*n)}
def R (n : ℕ) : ℝ := ∑ k ∈ Finset.range (n+1), w k * w (n-k)
def twin (p : ℕ) : ℝ := if p.Prime ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
def ss (n : ℕ) : ℝ := 2 * (∏' p : ℕ, twin p) *
  ∏ p ∈ n.primeFactors.filter (2 < ·), (((p:ℝ)-1)/((p:ℝ)-2))
def f (n : ℕ) (t : ℝ) : ℂ := (S n t)^2 * e (-(n:ℝ)*t)
def minor (n Q : ℕ) (u : ℝ) : ℝ :=
  (intervalIntegral ((A n Q u)ᶜ.indicator (f n)) (0:ℝ) 1 volume).re
def major (n Q : ℕ) (u : ℝ) : ℝ :=
  (intervalIntegral ((A n Q u).indicator (f n)) (0:ℝ) 1 volume).re
def Miss (n : ℕ) : Prop := ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n

def rad (n Q q : ℕ) (u : ℝ) : ℝ := u * Q / ((q : ℝ) * n)
def den (Q : ℕ) := Finset.Icc 1 Q
def num (q : ℕ) := (Finset.range q).filter (fun a => a.Coprime q)
def v (n : ℕ) (b : ℝ) : ℂ := ∑ k ∈ Finset.Icc 1 n, e (k * b)
def mq (q : ℕ) : ℝ := (μ q : ℝ) / (q.totient : ℝ)
def coeff (n q : ℕ) : ℂ := ((mq q : ℂ) ^ 2) *
  ∑ a ∈ num q, e (-(n : ℝ) * ((a : ℝ) / q))
def cutoffSum (n Q : ℕ) : ℝ := (∑ q ∈ den Q, coeff n q).re
def actual (n Q : ℕ) (u : ℝ) : ℝ :=
  (∑ q ∈ den Q, ∑ a ∈ num q,
    ∫ b in -(rad n Q q u)..(rad n Q q u), f n ((a : ℝ) / q + b)).re
def model (n Q : ℕ) (u : ℝ) : ℝ :=
  (∑ q ∈ den Q, coeff n q *
    ∫ b in -(rad n Q q u)..(rad n Q q u), (v n b)^2 * e (-(n : ℝ) * b)).re

def Window (n Q : ℕ) (u : ℝ) : Prop :=
  n ≤ Q^16 ∧ Q^12 ≤ n ∧ 1/2 ≤ u ∧ u ≤ 2
def rate (n : ℕ) : ℝ := (n : ℝ) / (Real.log n)^2
def Bound (g : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, Even n →
    ∀ Q u, Window n Q u → |g n Q u| ≤ C * rate n

theorem prime_progressions :
    ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → a.Coprime q → 2 ≤ X →
      |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (q.totient : ℝ)| ≤
        C * Real.sqrt X * (Real.log (2 * (q : ℝ) * X))^2 :=
  Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re

end
end P5Signed

-- Adapted from Conjectures.Goldbach.LiLiuHypothesisSRefutation, section LiLiuSource255.
-- The source credits Leiming Fu, subfish-zhou and contributors.
namespace P5Signed.ProductProof
open Finset

theorem twin_unit (n : ℕ) : 0 ≤ twin n ∧ twin n ≤ 1 := by
  unfold twin
  split_ifs with h
  · have hh : 2 < (n:ℝ) := by exact_mod_cast h.2
    constructor
    · have hpos : 0 < ((n:ℝ)-1)^2 := sq_pos_of_pos (by linarith)
      have hle : 1 / ((n:ℝ)-1)^2 ≤ 1 := (div_le_iff₀ hpos).mpr (by nlinarith)
      linarith
    · have := sq_nonneg ((n:ℝ)-1)
      linarith [one_div_nonneg.mpr this]
  · norm_num

private theorem range_lower (k : ℕ) :
    ((k:ℝ)+2)/(2*((k:ℝ)+1)) ≤ ∏ n ∈ range (k+3), twin n := by
  induction k with
  | zero => norm_num [Finset.prod_range_succ, twin]
  | succ k ih =>
    rw [show k+1+3 = (k+3)+1 by omega, prod_range_succ]
    have kp : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
    let a : ℝ := (k:ℝ)+2
    have ap : 0 < a := by dsimp [a]; linarith
    have lo : 1-1/a^2 ≤ twin (k+3) := by
      unfold twin
      split_ifs
      · push_cast
        have eqn : (k:ℝ)+3-1 = a := by dsimp [a]; ring
        rw [eqn]
      · linarith [one_div_nonneg.mpr (sq_nonneg a)]
    have first : 0 ≤ ((k:ℝ)+2)/(2*((k:ℝ)+1)) := by positivity
    have factor : 0 ≤ 1-1/a^2 := by
      have h1 : 1 ≤ a^2 := by dsimp [a]; nlinarith [sq_nonneg (k:ℝ)]
      linarith [(div_le_iff₀ (sq_pos_of_pos ap)).mpr (by linarith : (1:ℝ) ≤ 1*a^2)]
    calc
      _ = (((k:ℝ)+2)/(2*((k:ℝ)+1))) * (1-1/a^2) := by
        dsimp [a]
        push_cast
        field_simp
        ring
      _ ≤ _ := mul_le_mul ih lo factor (first.trans ih)

theorem twin_convergence :
    Multipliable twin ∧ (1/2:ℝ) ≤ ∏' n, twin n := by
  let F := fun (s : Finset ℕ) => ∏ i ∈ s, twin i
  have anti : Antitone F := Finset.prod_anti_set_of_le_one₀
    (fun n => (twin_unit n).1) (fun n => (twin_unit n).2)
  have lower (s : Finset ℕ) : (1/2:ℝ) ≤ F s := by
    let k := s.sup id
    have inc : s ⊆ range (k+3) := by
      intro n hn
      have hk : n ≤ k := Finset.le_sup (f := id) hn
      exact mem_range.mpr (by omega)
    have hfrac : (1/2:ℝ) ≤ ((k:ℝ)+2)/(2*((k:ℝ)+1)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    exact hfrac.trans ((range_lower k).trans (anti inc))
  have bd : BddBelow (Set.range F) := ⟨1/2,fun _ ⟨s,hs⟩ => hs ▸ lower s⟩
  have hprod : HasProd twin (⨅ s, F s) := tendsto_atTop_ciInf anti bd
  exact ⟨hprod.multipliable, hprod.tprod_eq ▸ le_ciInf lower⟩

theorem singular_lower (N : ℕ) : 1 ≤ ss N := by
  have hf : 1 ≤ ∏ p ∈ N.primeFactors.filter (2 < ·), (((p:ℝ)-1)/((p:ℝ)-2)) := by
    apply Finset.one_le_prod₀
    intro p hp
    have hh : 2 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2
    rw [le_div_iff₀ (by linarith)]; linarith
  unfold ss
  nlinarith [mul_nonneg (sub_nonneg.mpr twin_convergence.2) (sub_nonneg.mpr hf),
    twin_convergence.2]

end P5Signed.ProductProof

namespace P5Signed

def Split : Prop := (∀ n Q u, major n Q u + minor n Q u = R n) ∧
  ∀ n, Miss n → R n = 0

private theorem split_measurable (n Q : ℕ) (u : ℝ) : MeasurableSet (A n Q u) := by
  unfold A
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  by_cases h : 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q
  · obtain ⟨hq, hQ, ha, hc⟩ := h
    have hm := measurableSet_le
      (show Continuous (fun t : ℝ => |t - (a : ℝ) / q|) by fun_prop).measurable
      (measurable_const (a := u * Q / ((q : ℝ) * n)))
    convert hm using 1
    ext t
    exact ⟨fun h => h.2.2.2.2, fun h => ⟨hq, hQ, ha, hc, h⟩⟩
  · convert MeasurableSet.empty (α := ℝ) using 1
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hq, hQ, ha, hc, _⟩
    exact h ⟨hq, hQ, ha, hc⟩

theorem split_proved : Split := by
  constructor
  · intro n Q u
    have hc : Continuous (f n) := by unfold f S e; fun_prop
    have hs := Conjectures.Goldbach.MinorSavingIffMajorUpper_aux.indicator_integral_split
      (split_measurable n Q u) (hc.intervalIntegrable (0 : ℝ) 1)
    have hf : intervalIntegral (f n) 0 1 volume = (R n : ℂ) :=
      Conjectures.Goldbach.MinorSavingIffMajorUpper_aux.coefficient w n
    exact congrArg Complex.re (hs.trans hf)
  · intro n hm
    unfold R
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
    by_cases hp : k.Prime
    · have hq : ¬ (n - k).Prime := fun hq => hm ⟨k, n-k, hp, hq, by omega⟩
      simp [w, hq]
    · simp [w, hp]

end P5Signed

namespace P5Signed

def ProductBound : Prop := Multipliable twin ∧ 1 ≤ 2 * (∏' p : ℕ, twin p) ∧ ∀ n, 1 ≤ ss n

theorem product_proved : ProductBound := by
  obtain ⟨hm, hl⟩ := ProductProof.twin_convergence
  exact ⟨hm, by linarith, ProductProof.singular_lower⟩

end P5Signed

-- BEGIN geometry
namespace P5Signed

def Geometry : Prop := ∃ N : ℕ, ∀ n ≥ N, Even n →
  ∀ Q u, Window n Q u → major n Q u = actual n Q u

open Finset

-- Arc indicators and endpoint integrals adapted from TwistedPrimeSumGRH.MajorArcDesk
-- by JasperHuwww in Crescent12138/goldbach-grh-circle-toolkit.
private theorem geometry_mem {t c r : ℝ} : t ∈ Set.Icc (c - r) (c + r) ↔ |t - c| ≤ r := by
  rw [Set.mem_Icc, abs_le]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

private theorem geometry_unique {M Q q a q' a' : ℕ} {u t : ℝ} (hu : u ≤ 2)
    (hQM : 2 * (2 * Q) ^ 2 < M) (hq : 1 ≤ q) (hqQ : q ≤ Q)
    (hq' : 1 ≤ q') (hqQ' : q' ≤ Q) (ha : a.Coprime q) (ha' : a'.Coprime q')
    (ht : |t - a / q| ≤ rad M Q q u) (ht' : |t - a' / q'| ≤ rad M Q q' u) :
    q = q' ∧ a = a' := by
  have hr (s : ℕ) : rad M Q s u ≤ ((2 * Q : ℕ) : ℝ) / (s * M) := by
    unfold rad
    push_cast
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg Q))
      (by positivity)
  have heq : a * q' = a' * q := by
    by_contra hne
    have hsep := Conjectures.Goldbach.ArcDisjoint a a' q q' (2 * Q) M t
      hq hq' (by omega) (by omega) hQM hne (ht.trans (hr q))
    exact hsep.not_ge (ht'.trans (hr q'))
  have h1 : q ∣ q' := ha.symm.dvd_of_dvd_mul_left ⟨a', by rw [heq]; ring⟩
  have h2 : q' ∣ q := ha'.symm.dvd_of_dvd_mul_left ⟨a, by rw [← heq]; ring⟩
  obtain rfl := Nat.dvd_antisymm h1 h2
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hq heq⟩

private theorem geometry_indicator {M Q : ℕ} {u : ℝ} (hu : u ≤ 2) (hQM : 2 * (2 * Q) ^ 2 < M) (f : ℝ → ℂ) (t : ℝ) :
    (A M Q u).indicator f t =
      ∑ q ∈ Icc 1 Q, ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
        (Set.Icc ((a : ℝ) / q - rad M Q q u) ((a : ℝ) / q + rad M Q q u)).indicator f t := by
  by_cases ht : t ∈ A M Q u
  · obtain ⟨q0, a0, hq1, hqQ, haq, hc, habs⟩ := ht
    have habs' : |t - a0 / q0| ≤ rad M Q q0 u := habs
    rw [Set.indicator_of_mem (show t ∈ A M Q u from ⟨q0, a0, hq1, hqQ, haq, hc, habs⟩),
      Finset.sum_eq_single_of_mem q0 (mem_Icc.mpr ⟨hq1, hqQ⟩),
      Finset.sum_eq_single_of_mem a0 (mem_filter.mpr ⟨mem_range.mpr (by omega), hc⟩),
      Set.indicator_of_mem (geometry_mem.mpr habs')]
    · intro a ha hne
      apply Set.indicator_of_notMem
      intro hmem
      have := geometry_unique hu hQM hq1 hqQ hq1 hqQ (mem_filter.mp ha).2 hc
        (geometry_mem.mp hmem) habs'
      exact hne this.2
    · intro q hq hne
      apply sum_eq_zero
      intro a ha
      apply Set.indicator_of_notMem
      intro hmem
      obtain ⟨hq1', hqQ'⟩ := mem_Icc.mp hq
      have := geometry_unique hu hQM hq1' hqQ' hq1 hqQ (mem_filter.mp ha).2 hc
        (geometry_mem.mp hmem) habs'
      exact hne this.1
  · rw [Set.indicator_of_notMem ht]
    symm
    apply sum_eq_zero
    intro q hq
    apply sum_eq_zero
    intro a ha
    apply Set.indicator_of_notMem
    intro hmem
    obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
    obtain ⟨har, hc⟩ := mem_filter.mp ha
    exact ht ⟨q, a, hq1, hqQ, by have := mem_range.mp har; omega, hc,
      geometry_mem.mp hmem⟩

private theorem geometry_indicator_integrable {f : ℝ → ℂ} (hf : Continuous f) {S : Set ℝ}
    (hS : MeasurableSet S) : IntervalIntegrable (S.indicator f) volume 0 1 :=
  intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp (hf.intervalIntegrable 0 1)).indicator hS)

private theorem geometry_sum_integrable {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℂ}
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume 0 1) :
    IntervalIntegrable (fun t => ∑ i ∈ s, g i t) volume 0 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
      simp_rw [sum_insert hi]
      exact (hg i (mem_insert_self i s)).add (ih fun j hj => hg j (mem_insert_of_mem hj))

private theorem geometry_inner {f : ℝ → ℂ} {lo hi : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi)
    (hhi : hi ≤ 1) :
    ∫ t in (0 : ℝ)..1, (Set.Icc lo hi).indicator f t = ∫ t in lo..hi, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.setIntegral_indicator
    measurableSet_Icc, show Set.Ioc (0 : ℝ) 1 ∩ Set.Icc lo hi = Set.Icc lo hi by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, by linarith⟩, h1, h2⟩,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]

private theorem geometry_left {f : ℝ → ℂ} {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ t in (0 : ℝ)..1, (Set.Icc (0 - r) (0 + r)).indicator f t = ∫ t in (0 : ℝ)..r, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.setIntegral_indicator
    measurableSet_Icc, show Set.Ioc (0 : ℝ) 1 ∩ Set.Icc (0 - r) (0 + r) = Set.Ioc 0 r by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
      constructor
      · rintro ⟨⟨h1, _⟩, _, h4⟩; exact ⟨h1, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, by linarith, by linarith⟩,
    ← intervalIntegral.integral_of_le hr]

private theorem geometry_right {f : ℝ → ℂ} {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    ∫ t in (0 : ℝ)..1, (Set.Icc (1 - r) (1 + r)).indicator f t = ∫ t in (1 - r)..1, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.setIntegral_indicator
    measurableSet_Icc, show Set.Ioc (0 : ℝ) 1 ∩ Set.Icc (1 - r) (1 + r) = Set.Icc (1 - r) 1 by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
      constructor
      · rintro ⟨⟨_, h2⟩, h3, _⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1, by linarith⟩,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]

private theorem geometry_integral {M Q : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 2)
    (hQM : 2 * (2 * Q) ^ 2 < M) {f : ℝ → ℂ}
    (hf : Continuous f) (hper : Function.Periodic f 1) :
    ∫ t in (0 : ℝ)..1, (A M Q u).indicator f t =
      ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ∫ α in ((a : ℝ) / q - rad M Q q u)..((a : ℝ) / q + rad M Q q u), f α := by
  have hM : 0 < M := by omega
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hwidth : u * Q < M := calc
    u * Q ≤ 2 * (Q : ℝ) := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg Q)
    _ < M := by
      exact_mod_cast (show 2 * Q < M by nlinarith [Nat.le_mul_self (2 * Q)])
  have hii : ∀ q a : ℕ, IntervalIntegrable
      ((Set.Icc ((a : ℝ) / q - rad M Q q u) ((a : ℝ) / q + rad M Q q u)).indicator f) volume 0 1 :=
    fun q a => geometry_indicator_integrable hf measurableSet_Icc
  simp_rw [geometry_indicator hu hQM f]
  rw [intervalIntegral.integral_finsetSum fun q _ =>
    geometry_sum_integrable _ fun a _ => hii q a]
  refine sum_congr rfl fun q hq => ?_
  rw [intervalIntegral.integral_finsetSum fun a _ => hii q a]
  obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hr0 : 0 ≤ rad M Q q u := by unfold rad; positivity
  have hrq : rad M Q q u * q < 1 := by
    unfold rad
    rw [div_mul_eq_mul_div, div_lt_one (by positivity), mul_comm (q : ℝ) M]
    exact mul_lt_mul_of_pos_right hwidth (by positivity)
  rcases Nat.lt_or_ge q 2 with hq2 | hq2
  · -- q = 1: the arcs at 0 and 1 fold into the arc around 0
    have hq1' : q = 1 := by omega
    subst hq1'
    have hr1 : rad M Q 1 u < 1 := by simpa using hrq
    have hf2 : (range (1 + 1)).filter (fun a => a.Coprime 1) = range 2 :=
      Finset.filter_true_of_mem fun a _ => Nat.coprime_one_right a
    have hf1 : (range 1).filter (fun a => a.Coprime 1) = range 1 :=
      Finset.filter_true_of_mem fun a _ => Nat.coprime_one_right a
    rw [hf2, hf1, sum_range_succ, sum_range_one, sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, div_one]
    rw [geometry_left hr0 hr1.le, geometry_right hr0 hr1]
    have hshift : ∫ t in (1 - rad M Q 1 u)..1, f t = ∫ t in (0 - rad M Q 1 u)..0, f t := by
      have h := intervalIntegral.integral_comp_add_right f (1 : ℝ) (a := 0 - rad M Q 1 u) (b := 0)
      have hp : ∀ x : ℝ, f (x + 1) = f x := hper
      simp only [hp] at h
      rw [h]; congr 1 <;> ring
    rw [hshift, add_comm, intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _), zero_add]
  · -- q ≥ 2: a = 0 and a = q are not coprime to q, the other arcs lie inside (0, 1)
    have hnq : ¬ q.Coprime q := by rw [Nat.coprime_self]; omega
    rw [Finset.range_add_one, filter_insert, ite_eq_right hnq]
    refine sum_congr rfl fun a ha => ?_
    obtain ⟨har, hc⟩ := mem_filter.mp ha
    have ha1 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · subst h0; rw [Nat.coprime_zero_left] at hc; omega
      · exact h0
    have haq : a + 1 ≤ q := mem_range.mp har
    have ha1r : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    have haqr : (a : ℝ) + 1 ≤ q := by exact_mod_cast haq
    have hq0 : (0 : ℝ) < q := by linarith
    apply geometry_inner
    · rw [sub_pos, lt_div_iff₀ hq0]; nlinarith
    · linarith
    · rw [div_add' _ _ _ hq0.ne', div_le_one hq0]; nlinarith

private theorem geometry_mode (m : ℤ) (x : ℝ) :
    e ((m : ℝ) * (x + 1)) = e ((m : ℝ) * x) := by
  have ha : e ((m : ℝ) * x + m) = e ((m : ℝ) * x) * e m :=
    Conjectures.Goldbach.MinorSavingIffMajorUpper_aux.phase_add _ _
  have hm : e m = 1 := by
    unfold e
    rw [← Complex.exp_int_mul_two_pi_mul_I m]
    congr 1
    push_cast
    ring
  rw [mul_add, mul_one, ha, hm, mul_one]

private theorem geometry_periodic (n : ℕ) : Function.Periodic (f n) 1 := by
  intro x
  have hs : S n (x + 1) = S n x := by
    unfold S
    refine sum_congr rfl fun k _ => ?_
    rw [show e ((k : ℝ) * (x + 1)) = e ((k : ℝ) * x) by
      simpa only [Int.cast_natCast] using geometry_mode (k : ℤ) x]
  have he : e (-(n : ℝ) * (x + 1)) = e (-(n : ℝ) * x) := by
    simpa only [Int.cast_neg, Int.cast_natCast] using geometry_mode (-(n : ℤ)) x
  simp only [f, hs, he]

theorem geometry_proved : Geometry := by
  refine ⟨2, ?_⟩
  intro n hn _ Q u hw
  obtain ⟨hnQ, hQn, hu0, hu⟩ := hw
  have hQ : 2 ≤ Q := by
    by_contra! h
    interval_cases Q <;> norm_num at hnQ <;> omega
  have hpow : 2 ^ 10 ≤ Q ^ 10 := Nat.pow_le_pow_left hQ 10
  have hQM : 2 * (2 * Q) ^ 2 < n := calc
    2 * (2 * Q) ^ 2 = 8 * Q ^ 2 := by ring
    _ < Q ^ 10 * Q ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = Q ^ 12 := by ring
    _ ≤ n := hQn
  have hf : Continuous (f n) := by unfold f S e; fun_prop
  unfold major actual
  apply congrArg Complex.re
  rw [geometry_integral (by linarith : 0 ≤ u) hu hQM hf (geometry_periodic n)]
  refine sum_congr rfl fun q _ => sum_congr rfl fun a _ => ?_
  rw [intervalIntegral.integral_comp_add_left, sub_eq_add_neg]

end P5Signed
-- END geometry

-- BEGIN prime_model
namespace P5Signed

def PrimeModel : Prop := Bound (fun n Q u => actual n Q u - model n Q u)

-- Residue class decomposition and Abel summation adapted from the contributors to
-- Conjectures.Goldbach.MajorArcAbelApproximation in the goldbach-proofs repository.
private noncomputable def prime_model_classSum (n q r : ℕ) (β : ℝ) : ℂ :=
  ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % q = r), (w k : ℂ) * P5Signed.e ((k : ℝ) * β)

private theorem prime_model_class_split_aux_norm_abelE (x : ℝ) : ‖P5Signed.e x‖ = 1 := by
  unfold P5Signed.e
  have hre : (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I).re = 0 := by simp
  rw [Complex.norm_exp, hre, Real.exp_zero]

private theorem prime_model_class_split_aux_abelE_add (x y : ℝ) :
    P5Signed.e (x + y) = P5Signed.e x * P5Signed.e y := by
  unfold P5Signed.e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem prime_model_class_split_aux_abelE_int_shift (x : ℝ) (m : ℕ) :
    P5Signed.e (x + (m : ℝ)) = P5Signed.e x := by
  rw [prime_model_class_split_aux_abelE_add]
  have h1 : P5Signed.e (m : ℝ) = 1 := by
    unfold P5Signed.e
    have h2 : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)
        = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [h2]
    exact Complex.exp_nat_mul_two_pi_mul_I m
  rw [h1, mul_one]

private theorem prime_model_class_split_aux_phase_mod (k q a : ℕ) (hq : 1 ≤ q) :
    P5Signed.e ((k : ℝ) * (a : ℝ) / q) = P5Signed.e (((k % q : ℕ) : ℝ) * (a : ℝ) / q) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hk : (k : ℝ) = (q : ℝ) * ((k / q : ℕ) : ℝ) + ((k % q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod k q).symm
  have hkey : (k : ℝ) * (a : ℝ) / q
      = ((k % q : ℕ) : ℝ) * (a : ℝ) / q + (((k / q) * a : ℕ) : ℝ) := by
    rw [hk]
    push_cast
    field_simp
    ring
  rw [hkey, prime_model_class_split_aux_abelE_int_shift]

private theorem prime_model_class_split_aux_w_nonneg (k : ℕ) : 0 ≤ w k := by
  unfold w
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_le)
  · exact le_rfl

private theorem prime_model_class_split_aux_norm_abelC (n q r : ℕ) (β : ℝ) :
    ‖prime_model_classSum n q r β‖
      ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % q = r), w k := by
  unfold prime_model_classSum
  refine le_trans (norm_sum_le _ _) ?_
  refine Finset.sum_le_sum ?_
  intro k _
  have h1 : ‖(w k : ℂ) * P5Signed.e ((k : ℝ) * β)‖ = w k := by
    rw [norm_mul, prime_model_class_split_aux_norm_abelE, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (prime_model_class_split_aux_w_nonneg k)]
  exact le_of_eq h1

private theorem prime_model_class_split_aux_complete_phase_sum (m a : ℕ) (hm : 0 < m) :
    ∑ b ∈ Finset.range m, P5Signed.e ((a : ℝ) * (b : ℝ) / m) =
      if m ∣ a then (m : ℂ) else 0 := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * a / m)
  have hz : z = 1 ↔ m ∣ a :=
    Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hm.ne'
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hpow (b : ℕ) : P5Signed.e ((a : ℝ) * (b : ℝ) / m) = z ^ b := by
    rw [← Complex.exp_nat_mul]
    unfold P5Signed.e
    push_cast
    congr 1
    field_simp
  simp_rw [hpow]
  by_cases h : m ∣ a
  · simp [h, hz.mpr h]
  · simp only [h, ite_false]
    have hzm : z ^ m = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (m : ℂ) * (2 * Real.pi * Complex.I * a / m) =
          a * (2 * Real.pi * Complex.I) := by
        field_simp
      rw [harg]
      exact Complex.exp_nat_mul_two_pi_mul_I a
    have hsum := geom_sum_mul z m
    rw [hzm, sub_self] at hsum
    exact (mul_eq_zero.mp hsum).resolve_right
      (sub_ne_zero.mpr (fun hz1 => h (hz.mp hz1)))

private theorem prime_model_class_split_aux_coprime_indicator (q b : ℕ) (hq : 0 < q) :
    (∑ d ∈ q.divisors, if d ∣ b then (ArithmeticFunction.moebius d : ℂ) else 0) =
      if Nat.Coprime b q then 1 else 0 := by
  have hg : Nat.gcd b q ≠ 0 := (Nat.gcd_pos_of_pos_right b hq).ne'
  have hs : q.divisors.filter (fun d => d ∣ b) = (Nat.gcd b q).divisors := by
    ext d
    simp [Nat.mem_divisors, hq.ne', hg, Nat.dvd_gcd_iff, and_comm]
  rw [← Finset.sum_filter, hs]
  have h := DFunLike.congr_fun
    (ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℂ)) (Nat.gcd b q)
  simpa only [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.one_apply,
    ArithmeticFunction.intCoe_apply, Nat.Coprime] using h

private theorem prime_model_class_split_aux_multiples_phase_sum (q a d : ℕ) (hq : 0 < q) (hd : d ∣ q) :
    ∑ b ∈ (Finset.range q).filter (fun b => d ∣ b),
        P5Signed.e ((a : ℝ) * (b : ℝ) / q) =
      if q / d ∣ a then ((q / d : ℕ) : ℂ) else 0 := by
  obtain ⟨m, rfl⟩ := hd
  have hd : 0 < d := Nat.pos_of_mul_pos_right hq
  have hm : 0 < m := Nat.pos_of_mul_pos_left hq
  rw [Nat.mul_div_cancel_left _ hd, ← prime_model_class_split_aux_complete_phase_sum m a hm]
  symm
  apply Finset.sum_nbij' (d * ·) (· / d)
  · intro j hj
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hj) hd),
        dvd_mul_right d j⟩
  · intro k hk
    apply Finset.mem_range.mpr
    exact (Nat.div_lt_iff_lt_mul hd).mpr
      (by simpa [Nat.mul_comm] using Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
  · intro j _
    exact Nat.mul_div_cancel_left j hd
  · intro k hk
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hk).2
  · intro j _
    unfold P5Signed.e
    push_cast
    congr 1
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp

private theorem prime_model_class_split_aux_ramanujan_sum (q a : ℕ) (hq : 0 < q) :
    ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
        P5Signed.e ((a : ℝ) * (b : ℝ) / q) =
      ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        (if q / d ∣ a then ((q / d : ℕ) : ℂ) else 0) := by
  calc
    _ = ∑ b ∈ Finset.range q,
        (∑ d ∈ q.divisors,
          if d ∣ b then (ArithmeticFunction.moebius d : ℂ) else 0) *
          P5Signed.e ((a : ℝ) * (b : ℝ) / q) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      rw [prime_model_class_split_aux_coprime_indicator q b hq]
      by_cases h : Nat.Coprime b q <;> simp [h]
    _ = ∑ d ∈ q.divisors, ∑ b ∈ Finset.range q,
        (if d ∣ b then (ArithmeticFunction.moebius d : ℂ) else 0) *
          P5Signed.e ((a : ℝ) * (b : ℝ) / q) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [← prime_model_class_split_aux_multiples_phase_sum q a d hq (Nat.dvd_of_mem_divisors hd),
        Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : d ∣ b <;> simp [h]

private theorem prime_model_class_split_aux_ramanujan_divisor_formula (q a : ℕ) (hq : 0 < q) :
    ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
        P5Signed.e ((a : ℝ) * (b : ℝ) / q) =
      ∑ d ∈ q.divisors,
        if d ∣ a then
          (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ)
        else 0 := by
  rw [prime_model_class_split_aux_ramanujan_sum q a hq]
  let f : ℕ → ℂ := fun d =>
    if d ∣ a then (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) else 0
  calc
    (∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        (if q / d ∣ a then ((q / d : ℕ) : ℂ) else 0)) =
        ∑ d ∈ q.divisors, f (q / d) := by
      apply Finset.sum_congr rfl
      intro d hd
      have hcomp : q / (q / d) = d :=
        Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hq.ne'
      unfold f
      rw [hcomp]
      by_cases ha : q / d ∣ a <;> simp [ha]
      ring
    _ = ∑ d ∈ q.divisors, f d := Nat.sum_div_divisors q f
    _ = ∑ d ∈ q.divisors,
        if d ∣ a then
          (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ)
        else 0 := rfl

private theorem prime_model_class_split_aux_ramanujan (q a : ℕ) (hq : 1 ≤ q) (ha : Nat.Coprime a q) :
    ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        P5Signed.e ((r : ℝ) * (a : ℝ) / q) = (ArithmeticFunction.moebius q : ℂ) := by
  have hqpos : 0 < q := by omega
  have hcomm : ∀ r : ℕ, P5Signed.e ((r : ℝ) * (a : ℝ) / q) = P5Signed.e ((a : ℝ) * (r : ℝ) / q) := by
    intro r
    unfold P5Signed.e
    congr 1
    push_cast
    ring
  simp_rw [hcomm]
  rw [prime_model_class_split_aux_ramanujan_divisor_formula q a hqpos]
  have h_one : 1 ∈ q.divisors := by
    simp [Nat.mem_divisors, hqpos.ne']
  rw [Finset.sum_eq_single_of_mem 1 h_one]
  · simp
  · intro d hd hne
    by_cases hdh : d ∣ a
    · have hd_one : d = 1 :=
        Nat.eq_one_of_dvd_coprimes ha hdh (Nat.dvd_of_mem_divisors hd)
      exact (hne hd_one).elim
    · simp [hdh]

private theorem prime_model_class_split (n q a : ℕ) (β : ℝ) (hq : 1 ≤ q) (ha : Nat.Coprime a q) :
    ‖(∑ k ∈ Finset.range (n + 1), (w k : ℂ) * P5Signed.e ((k : ℝ) * ((a : ℝ) / q + β)))
        - ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * v n β‖
      ≤ (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ‖prime_model_classSum n q r β - (1 / (Nat.totient q : ℂ)) * v n β‖)
        + ∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
          ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % q = r), w k := by
  have hqpos : 0 < q := by omega
  have hq0 : q ≠ 0 := hqpos.ne'
  have hfiber : (∑ k ∈ Finset.range (n + 1),
        (w k : ℂ) * P5Signed.e ((k : ℝ) * ((a : ℝ) / q + β)))
      = ∑ r ∈ Finset.range q, P5Signed.e ((r : ℝ) * (a : ℝ) / q) * prime_model_classSum n q r β := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.range (n + 1))
      (t := Finset.range q) (g := fun k => k % q)
      (fun k _ => Finset.mem_range.mpr (Nat.mod_lt k hqpos))]
    simp only [prime_model_classSum]
    refine Finset.sum_congr rfl ?_
    intro r _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [Finset.mem_filter] at hk
    have hkr : k % q = r := hk.2
    have h1 : P5Signed.e ((k : ℝ) * ((a : ℝ) / q + β))
        = P5Signed.e ((k : ℝ) * (a : ℝ) / q) * P5Signed.e ((k : ℝ) * β) := by
      rw [← prime_model_class_split_aux_abelE_add]
      congr 1
      ring
    rw [h1, prime_model_class_split_aux_phase_mod k q a hq, hkr]
    ring
  have hram := prime_model_class_split_aux_ramanujan q a hq ha
  have hcop : (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        P5Signed.e ((r : ℝ) * (a : ℝ) / q) * prime_model_classSum n q r β)
      = (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          P5Signed.e ((r : ℝ) * (a : ℝ) / q)
            * (prime_model_classSum n q r β - (1 / (Nat.totient q : ℂ)) * v n β))
        + ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * v n β := by
    have h1 : (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          P5Signed.e ((r : ℝ) * (a : ℝ) / q)
            * (prime_model_classSum n q r β - (1 / (Nat.totient q : ℂ)) * v n β))
        = (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            P5Signed.e ((r : ℝ) * (a : ℝ) / q) * prime_model_classSum n q r β)
          - (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
              P5Signed.e ((r : ℝ) * (a : ℝ) / q)) * ((1 / (Nat.totient q : ℂ)) * v n β) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro r _
      ring
    rw [h1, hram]
    ring
  have hdecomp : (∑ r ∈ Finset.range q, P5Signed.e ((r : ℝ) * (a : ℝ) / q) * prime_model_classSum n q r β)
        - ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) * v n β
      = (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          P5Signed.e ((r : ℝ) * (a : ℝ) / q)
            * (prime_model_classSum n q r β - (1 / (Nat.totient q : ℂ)) * v n β))
        + ∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
          P5Signed.e ((r : ℝ) * (a : ℝ) / q) * prime_model_classSum n q r β := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range q) (fun r => Nat.Coprime r q)
      (fun r => P5Signed.e ((r : ℝ) * (a : ℝ) / q) * prime_model_classSum n q r β)]
    rw [hcop]
    ring
  rw [hfiber, hdecomp]
  refine le_trans (norm_add_le _ _) ?_
  refine add_le_add ?_ ?_
  · refine le_trans (norm_sum_le _ _) ?_
    refine Finset.sum_le_sum ?_
    intro r _
    refine le_of_eq ?_
    rw [norm_mul, prime_model_class_split_aux_norm_abelE, one_mul]
  · refine le_trans (norm_sum_le _ _) ?_
    refine Finset.sum_le_sum ?_
    intro r _
    calc ‖P5Signed.e ((r : ℝ) * (a : ℝ) / q) * prime_model_classSum n q r β‖
        = ‖P5Signed.e ((r : ℝ) * (a : ℝ) / q)‖ * ‖prime_model_classSum n q r β‖ := norm_mul _ _
      _ = ‖prime_model_classSum n q r β‖ := by rw [prime_model_class_split_aux_norm_abelE, one_mul]
      _ ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % q = r), w k :=
          prime_model_class_split_aux_norm_abelC n q r β

private theorem prime_model_abel_class_aux_summation (d z : ℕ → ℂ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, d k * z k)
      = (∑ k ∈ Finset.Icc 1 n, d k) * z n
        - ∑ m ∈ Finset.range n, (∑ k ∈ Finset.Icc 1 m, d k) * (z (m + 1) - z m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Finset.sum_range_succ, ih]
    ring

private theorem prime_model_abel_class (n q r : ℕ) (β e : ℝ) (_hq : 1 ≤ q) (he : 0 ≤ e)
    (h : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      |(∑ k ∈ (Finset.range (m + 1)).filter (fun k => k % q = r), w k)
        - (m : ℝ) / (Nat.totient q : ℝ)| ≤ e) :
    ‖prime_model_classSum n q r β - (1 / (Nat.totient q : ℂ)) * v n β‖
      ≤ e * (1 + 2 * Real.pi * (n : ℝ) * |β|) := by
  have hrange : ∀ m : ℕ, Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    intro m
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hzero : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
  have hW0 : w 0 = 0 := by simp [w]
  have hsum_eq : ∀ m : ℕ,
      (∑ k ∈ (Finset.range (m + 1)).filter (fun k => k % q = r), w k)
        = ∑ k ∈ Finset.Icc 1 m, (if k % q = r then w k else 0) := by
    intro m
    rw [Finset.sum_filter, hrange m, Finset.sum_insert (by simp [Finset.mem_Icc])]
    have h0 : (if (0 : ℕ) % q = r then w 0 else 0) = 0 := by
      split_ifs with hz
      · exact hW0
      · rfl
    rw [h0, zero_add]
  have hC : (∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % q = r),
        (w k : ℂ) * P5Signed.e ((k : ℝ) * β))
      = ∑ k ∈ Finset.Icc 1 n, ((if k % q = r then w k else 0 : ℝ) : ℂ)
          * P5Signed.e ((k : ℝ) * β) := by
    rw [Finset.sum_filter, hrange n, Finset.sum_insert hzero]
    have h0 : (if (0 : ℕ) % q = r then (w 0 : ℂ) * P5Signed.e (((0 : ℕ) : ℝ) * β) else 0) = 0 := by
      split_ifs with hz
      · simp [hW0]
      · rfl
    rw [h0, zero_add]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k % q = r <;> simp [hk]
  have hterm : ∀ k : ℕ,
      (((if k % q = r then w k else 0) - 1 / (Nat.totient q : ℝ) : ℝ) : ℂ)
          * P5Signed.e ((k : ℝ) * β)
        = ((if k % q = r then w k else 0 : ℝ) : ℂ) * P5Signed.e ((k : ℝ) * β)
          - (1 / (Nat.totient q : ℂ)) * P5Signed.e ((k : ℝ) * β) := by
    intro k
    have hsplit : (((if k % q = r then w k else 0) - 1 / (Nat.totient q : ℝ) : ℝ) : ℂ)
        = ((if k % q = r then w k else 0 : ℝ) : ℂ) - (1 / (Nat.totient q : ℂ)) := by
      rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    rw [hsplit, sub_mul]
  have key : prime_model_classSum n q r β - (1 / (Nat.totient q : ℂ)) * v n β
      = ∑ k ∈ Finset.Icc 1 n,
          (((if k % q = r then w k else 0) - 1 / (Nat.totient q : ℝ) : ℝ) : ℂ)
            * P5Signed.e ((k : ℝ) * β) := by
    simp only [prime_model_classSum, v]
    rw [hC, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    exact (hterm k).symm
  have hcard : ∀ m : ℕ, (Finset.Icc 1 m).card = m := by
    intro m
    rw [Nat.card_Icc]
    omega
  have hD : ∀ m : ℕ,
      (∑ k ∈ Finset.Icc 1 m,
        (((if k % q = r then w k else 0) - 1 / (Nat.totient q : ℝ) : ℝ) : ℂ))
        = (((∑ k ∈ Finset.Icc 1 m, (if k % q = r then w k else 0))
            - (m : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) := by
    intro m
    rw [← Complex.ofReal_sum, Complex.ofReal_inj]
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard m, nsmul_eq_mul]
    ring
  have hDnorm : ∀ m : ℕ, m ≤ n →
      ‖∑ k ∈ Finset.Icc 1 m,
        (((if k % q = r then w k else 0) - 1 / (Nat.totient q : ℝ) : ℝ) : ℂ)‖ ≤ e := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty, norm_zero]
      exact he
    · rw [hD m, Complex.norm_real, Real.norm_eq_abs]
      have hh := h m hm1 hm
      rwa [hsum_eq m] at hh
  have hE : ∀ x : ℝ, ‖P5Signed.e x‖ = 1 := by
    intro x
    rw [P5Signed.e, Complex.norm_exp_ofReal_mul_I]
  have hEadd : ∀ x y : ℝ, P5Signed.e (x + y) = P5Signed.e x * P5Signed.e y := by
    intro x y
    simp only [P5Signed.e, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hEsub : ‖P5Signed.e β - 1‖ ≤ 2 * Real.pi * |β| := by
    have h2 : P5Signed.e β - 1
        = Complex.exp (Complex.I * ((2 * Real.pi * β : ℝ) : ℂ)) - 1 := by
      rw [P5Signed.e, mul_comm]
    have h3 : |2 * Real.pi * β| = 2 * Real.pi * |β| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
    calc ‖P5Signed.e β - 1‖
        = ‖Complex.exp (Complex.I * ((2 * Real.pi * β : ℝ) : ℂ)) - 1‖ := by rw [h2]
      _ ≤ ‖(2 * Real.pi * β : ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = 2 * Real.pi * |β| := by rw [Real.norm_eq_abs, h3]
  have hzdiff : ∀ m : ℕ,
      ‖P5Signed.e (((m + 1 : ℕ) : ℝ) * β) - P5Signed.e ((m : ℝ) * β)‖ ≤ 2 * Real.pi * |β| := by
    intro m
    have h1 : (((m + 1 : ℕ) : ℝ) * β) = (m : ℝ) * β + β := by
      push_cast
      ring
    rw [h1, hEadd]
    have h2 : P5Signed.e ((m : ℝ) * β) * P5Signed.e β - P5Signed.e ((m : ℝ) * β)
        = P5Signed.e ((m : ℝ) * β) * (P5Signed.e β - 1) := by ring
    rw [h2, norm_mul, hE, one_mul]
    exact hEsub
  rw [key, prime_model_abel_class_aux_summation]
  have hb1 : ‖(∑ k ∈ Finset.Icc 1 n,
        (((if k % q = r then w k else 0) - 1 / (Nat.totient q : ℝ) : ℝ) : ℂ))
      * P5Signed.e ((n : ℝ) * β)‖ ≤ e := by
    rw [norm_mul, hE, mul_one]
    exact hDnorm n le_rfl
  have hb2 : ‖∑ m ∈ Finset.range n, (∑ k ∈ Finset.Icc 1 m,
        (((if k % q = r then w k else 0) - 1 / (Nat.totient q : ℝ) : ℝ) : ℂ))
      * (P5Signed.e (((m + 1 : ℕ) : ℝ) * β) - P5Signed.e ((m : ℝ) * β))‖
      ≤ (n : ℝ) * (e * (2 * Real.pi * |β|)) := by
    calc ‖∑ m ∈ Finset.range n, (∑ k ∈ Finset.Icc 1 m,
          (((if k % q = r then w k else 0) - 1 / (Nat.totient q : ℝ) : ℝ) : ℂ))
        * (P5Signed.e (((m + 1 : ℕ) : ℝ) * β) - P5Signed.e ((m : ℝ) * β))‖
        ≤ ∑ m ∈ Finset.range n, ‖(∑ k ∈ Finset.Icc 1 m,
            (((if k % q = r then w k else 0) - 1 / (Nat.totient q : ℝ) : ℝ) : ℂ))
          * (P5Signed.e (((m + 1 : ℕ) : ℝ) * β) - P5Signed.e ((m : ℝ) * β))‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range n, e * (2 * Real.pi * |β|) := by
          apply Finset.sum_le_sum
          intro m hm
          rw [Finset.mem_range] at hm
          rw [norm_mul]
          exact mul_le_mul (hDnorm m (le_of_lt hm)) (hzdiff m) (norm_nonneg _) he
      _ = (n : ℝ) * (e * (2 * Real.pi * |β|)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ‖(∑ k ∈ Finset.Icc 1 n,
        (((if k % q = r then w k else 0) - 1 / (Nat.totient q : ℝ) : ℝ) : ℂ))
      * P5Signed.e ((n : ℝ) * β)
      - ∑ m ∈ Finset.range n, (∑ k ∈ Finset.Icc 1 m,
        (((if k % q = r then w k else 0) - 1 / (Nat.totient q : ℝ) : ℝ) : ℂ))
      * (P5Signed.e (((m + 1 : ℕ) : ℝ) * β) - P5Signed.e ((m : ℝ) * β))‖
      ≤ ‖(∑ k ∈ Finset.Icc 1 n,
        (((if k % q = r then w k else 0) - 1 / (Nat.totient q : ℝ) : ℝ) : ℂ))
      * P5Signed.e ((n : ℝ) * β)‖
        + ‖∑ m ∈ Finset.range n, (∑ k ∈ Finset.Icc 1 m,
        (((if k % q = r then w k else 0) - 1 / (Nat.totient q : ℝ) : ℝ) : ℂ))
      * (P5Signed.e (((m + 1 : ℕ) : ℝ) * β) - P5Signed.e ((m : ℝ) * β))‖ := norm_sub_le _ _
    _ ≤ e + (n : ℝ) * (e * (2 * Real.pi * |β|)) := add_le_add hb1 hb2
    _ = e * (1 + 2 * Real.pi * (n : ℝ) * |β|) := by ring

private theorem prime_model_noncoprime_weight_aux_reindex (n q : ℕ) (hq : 1 ≤ q) :
    (∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % q = r), w k)
      = ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ Nat.Coprime (k % q) q), w k := by
  have hq0 : 0 < q := hq
  have hswap : (∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % q = r), w k)
      = ∑ k ∈ Finset.range (n + 1), ∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
          if k % q = r then w k else 0 := by
    calc (∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
          ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % q = r), w k)
        = ∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
          ∑ k ∈ Finset.range (n + 1), if k % q = r then w k else 0 := by
          apply Finset.sum_congr rfl
          intro r _
          exact Finset.sum_filter (s := Finset.range (n + 1)) (fun k => k % q = r) w
      _ = ∑ k ∈ Finset.range (n + 1), ∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
          if k % q = r then w k else 0 := Finset.sum_comm
  rw [hswap]
  have hinner : ∀ k ∈ Finset.range (n + 1),
      (∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
        if k % q = r then w k else 0)
        = if ¬ Nat.Coprime (k % q) q then w k else 0 := by
    intro k _
    have hlt : k % q < q := Nat.mod_lt k hq0
    by_cases hc : Nat.Coprime (k % q) q
    · rw [ite_eq_right (fun h => h hc)]
      apply Finset.sum_eq_zero
      intro r hr
      have hrn : ¬ Nat.Coprime r q := (Finset.mem_filter.mp hr).2
      rw [ite_eq_right (fun h => hrn (by rw [← h]; exact hc))]
    · rw [ite_eq_left hc]
      have hmem : k % q ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hc⟩
      have hsingle := Finset.sum_eq_single
        (s := (Finset.range q).filter (fun r => ¬ Nat.Coprime r q))
        (f := fun r => if k % q = r then w k else 0) (k % q)
        (fun b _ hne => ite_eq_right (fun h => hne h.symm))
        (fun hnot => absurd hmem hnot)
      simpa using hsingle
  calc (∑ k ∈ Finset.range (n + 1), ∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
          if k % q = r then w k else 0)
      = ∑ k ∈ Finset.range (n + 1), if ¬ Nat.Coprime (k % q) q then w k else 0 :=
        Finset.sum_congr rfl hinner
    _ = ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ Nat.Coprime (k % q) q), w k :=
        (Finset.sum_filter (s := Finset.range (n + 1))
          (fun k => ¬ Nat.Coprime (k % q) q) w).symm

private theorem prime_model_noncoprime_weight_aux_primes (n q : ℕ) (hq : 1 ≤ q) :
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ Nat.Coprime (k % q) q), w k)
      ≤ ∑ p ∈ q.primeFactors, Real.log (p : ℝ) := by
  have hq0 : 0 < q := hq
  have hqne : q ≠ 0 := ne_of_gt hq0
  have hsub : ((Finset.range (n + 1)).filter (fun k => ¬ Nat.Coprime (k % q) q)).filter Nat.Prime
      ⊆ q.primeFactors := by
    intro k hk
    have hk1 : k ∈ (Finset.range (n + 1)).filter (fun k => ¬ Nat.Coprime (k % q) q) :=
      (Finset.mem_filter.mp hk).1
    have hkp : Nat.Prime k := (Finset.mem_filter.mp hk).2
    have hknc : ¬ Nat.Coprime (k % q) q := (Finset.mem_filter.mp hk1).2
    have hcop : Nat.Coprime k q → Nat.Coprime (k % q) q := by
      intro h
      rw [Nat.coprime_iff_gcd_eq_one] at h ⊢
      rw [Nat.gcd_comm] at h
      rw [Nat.gcd_rec q k] at h
      exact h
    have hdv : k ∣ q := by
      by_contra hcon
      exact hknc (hcop ((Nat.Prime.coprime_iff_not_dvd hkp).mpr hcon))
    exact Nat.mem_primeFactors.mpr ⟨hkp, hdv, hqne⟩
  have hnonneg : ∀ p ∈ q.primeFactors, (0 : ℝ) ≤ Real.log (p : ℝ) := by
    intro p hp
    have hpp : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
    exact Real.log_nonneg (by exact_mod_cast (Nat.Prime.one_lt hpp).le)
  calc (∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ Nat.Coprime (k % q) q), w k)
      = ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ Nat.Coprime (k % q) q),
          if Nat.Prime k then Real.log (k : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro k hk
        rfl
    _ = ∑ k ∈ ((Finset.range (n + 1)).filter (fun k => ¬ Nat.Coprime (k % q) q)).filter Nat.Prime,
          Real.log (k : ℝ) :=
        (Finset.sum_filter (s := (Finset.range (n + 1)).filter (fun k => ¬ Nat.Coprime (k % q) q))
          Nat.Prime (fun k => Real.log (k : ℝ))).symm
    _ ≤ ∑ p ∈ q.primeFactors, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hnonneg i hi)

private theorem prime_model_noncoprime_weight_aux_log (q : ℕ) (hq : 1 ≤ q) :
    (∑ p ∈ q.primeFactors, Real.log (p : ℝ)) ≤ Real.log (q : ℝ) := by
  have hq0 : 0 < q := hq
  have hpos : ∀ p ∈ q.primeFactors, (0 : ℝ) < (p : ℝ) := by
    intro p hp
    have hpp : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
    exact_mod_cast Nat.Prime.pos hpp
  have hle : (∏ p ∈ q.primeFactors, p) ≤ q :=
    Nat.le_of_dvd hq0 (Nat.prod_primeFactors_dvd q)
  have hcast : (∏ p ∈ q.primeFactors, (p : ℝ)) ≤ (q : ℝ) := by
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr hle
  calc (∑ p ∈ q.primeFactors, Real.log (p : ℝ))
      = Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) :=
        (Real.log_prod (s := q.primeFactors) (f := fun p => (p : ℝ))
          (fun p hp => ne_of_gt (hpos p hp))).symm
    _ ≤ Real.log (q : ℝ) := Real.log_le_log (Finset.prod_pos hpos) hcast

private theorem prime_model_noncoprime_weight (n q : ℕ) (hq : 1 ≤ q) :
    (∑ r ∈ (Finset.range q).filter (fun r => ¬ Nat.Coprime r q),
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % q = r), w k)
      ≤ Real.log (q : ℝ) := by
  rw [prime_model_noncoprime_weight_aux_reindex n q hq]
  exact (prime_model_noncoprime_weight_aux_primes n q hq).trans (prime_model_noncoprime_weight_aux_log q hq)

private theorem prime_model_theta_sum (m : ℕ) :
    ∑ k ∈ Finset.range (m+1), w k = Chebyshev.theta m := by
  rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, Finset.sum_filter]
  simp only [Nat.range_succ_eq_Icc_zero, w]

-- The contribution from higher prime powers in one class is at most the global excess.
private theorem prime_model_power_error (m : ℕ) (F : Finset ℕ)
    (hF : F ⊆ Finset.range (m+1)) :
    |(∑ k ∈ F, w k) - ∑ k ∈ F, ArithmeticFunction.vonMangoldt k| ≤
      Chebyshev.psi m - Chebyshev.theta m := by
  have h (k : ℕ) : w k ≤ ArithmeticFunction.vonMangoldt k := by
    unfold w
    split_ifs with hk
    · rw [ArithmeticFunction.vonMangoldt_apply_prime hk]
    · exact ArithmeticFunction.vonMangoldt_nonneg
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Finset.sum_le_sum fun k _ => h k)),
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ Finset.range (m+1), (ArithmeticFunction.vonMangoldt k - w k) :=
      Finset.sum_le_sum_of_subset_of_nonneg hF (fun k _ _ => sub_nonneg.mpr (h k))
    _ = _ := by rw [Finset.sum_sub_distrib, prime_model_theta_sum, Chebyshev.psi_eq_sum_Icc,
                  Nat.floor_natCast, Nat.range_succ_eq_Icc_zero]

private theorem prime_model_discrepancy :
    ∃ A : ℝ, 0 < A ∧ ∀ (n q : ℕ), 2 ≤ n → 1 ≤ Real.log n → 1 ≤ q → q ≤ n →
    ∀ m : ℕ, 1 ≤ m → m ≤ n → ∀ r < q, r.Coprime q →
      |(∑ k ∈ (Finset.range (m+1)).filter (fun k => k % q = r), w k) -
        (m : ℝ) / q.totient| ≤ A * Real.sqrt n * (Real.log n)^2 := by
  obtain ⟨C, hC, hG⟩ := prime_progressions
  refine ⟨9*C+3, by positivity, ?_⟩
  intro n q hn hL hq hqn m hm hmn r hr hc
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have ht : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hs : 1 ≤ Real.sqrt n := (Real.one_le_sqrt).mpr (by linarith)
  have hLsq : 1 ≤ (Real.log n)^2 := one_le_pow₀ hL
  have hlog : Real.log m ≤ Real.log n := Real.log_le_log (by linarith) hmn'
  let F := (Finset.range (m+1)).filter (fun k => k % q = r)
  by_cases hsmall : m = 1
  · subst m
    have hz : ∑ k ∈ F, w k = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hk' := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      interval_cases k <;> simp [w]
    change |(∑ k ∈ F, w k) - (1 : ℕ) / (q.totient : ℝ)| ≤ _
    rw [hz]
    simp only [Nat.cast_one, zero_sub, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1 / (q.totient : ℝ))]
    calc
      _ ≤ 1 := (div_le_one (by linarith)).mpr ht
      _ ≤ (9*C+3) * Real.sqrt n * (Real.log n)^2 := by
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hs) hLsq
  · have hg := hG q r m hq hc (by omega)
    rw [Nat.mod_eq_of_lt hr] at hg
    have harg : 2 * (q : ℝ) * m ≤ (n : ℝ)^3 := by
      calc 2 * (q : ℝ) * m ≤ (n : ℝ) * n * n := by gcongr
           _ = _ := by ring
    have harg1 : 1 ≤ 2 * (q : ℝ) * m :=
      one_le_mul_of_one_le_of_one_le (by linarith) hm'
    have hlog' := Real.log_le_log (zero_lt_one.trans_le harg1) harg
    rw [Real.log_pow] at hlog'
    have hg' : |(∑ k ∈ F, ArithmeticFunction.vonMangoldt k) - (m : ℝ) / q.totient| ≤
        C * Real.sqrt n * (3 * Real.log n)^2 := by
      apply hg.trans
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmn') hC.le)
        (pow_le_pow_left₀ (Real.log_nonneg harg1) (by simpa using hlog') 2)
        (sq_nonneg _) (by positivity)
    have hp := (prime_model_power_error m F (Finset.filter_subset _ _)).trans
      (Chebyshev.psi_sub_theta_le hm')
    have hp' : |(∑ k ∈ F, w k) - ∑ k ∈ F, ArithmeticFunction.vonMangoldt k| ≤
        2 * Real.sqrt n * (Real.log n)^2 := by
      apply hp.trans
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmn') (by norm_num))
        (hlog.trans (by nlinarith only [hL, sq_nonneg (Real.log n - 1)]))
        (Real.log_nonneg hm') (by positivity)
    have hh := abs_sub_le (∑ k ∈ F, w k) (∑ k ∈ F, ArithmeticFunction.vonMangoldt k)
      ((m : ℝ) / q.totient)
    refine hh.trans ((add_le_add hp' hg').trans ?_)
    nlinarith only [mul_nonneg (Real.sqrt_nonneg (n : ℝ)) (sq_nonneg (Real.log n))]

private theorem prime_model_abel (n q a : ℕ) (b D : ℝ) (hq : 1 ≤ q)
    (ha : a.Coprime q) (hD : 0 ≤ D)
    (hap : ∀ m : ℕ, 1 ≤ m → m ≤ n → ∀ r < q, r.Coprime q →
      |(∑ k ∈ (Finset.range (m+1)).filter (fun k => k % q = r), w k) -
        (m : ℝ) / q.totient| ≤ D) :
    ‖S n ((a : ℝ)/q+b) - (mq q : ℂ) * v n b‖ ≤
      Real.log q + q.totient * D * (1 + 2 * Real.pi * n * |b|) := by
  have hs := prime_model_class_split n q a b hq ha
  have hn := prime_model_noncoprime_weight n q hq
  have hab (r) (hr : r ∈ num q) :
      ‖prime_model_classSum n q r b - (1 / (q.totient : ℂ)) * v n b‖ ≤
        D * (1 + 2 * Real.pi * n * |b|) := by
    obtain ⟨hr, hc⟩ := Finset.mem_filter.mp hr
    exact prime_model_abel_class n q r b D hq hD
      (fun m hm hmn => hap m hm hmn r (Finset.mem_range.mp hr) hc)
  have hcard : (num q).card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    exact Finset.filter_congr fun r _ => Nat.coprime_comm
  have hsum := Finset.sum_le_card_nsmul _ _ _ hab
  rw [hcard, nsmul_eq_mul] at hsum
  unfold mq
  push_cast
  apply hs.trans
  change (∑ r ∈ num q, _) + _ ≤ _
  linarith only [hsum, hn]


-- On each arc the denominator cancels the reciprocal denominator in its width.
private theorem prime_model_pointwise :
    ∃ K : ℝ, 0 < K ∧ ∀ n Q q a : ℕ, ∀ u b : ℝ, 2 ≤ n → 1 ≤ Real.log n →
      q ∈ den Q → Q ≤ n → a.Coprime q → u ≤ 2 → |b| ≤ rad n Q q u →
      ‖S n ((a : ℝ) / q + b) - (mq q : ℂ) * v n b‖ ≤
        K * Real.sqrt n * (Real.log n)^2 * Q := by
  obtain ⟨A, hA, hdisc⟩ := prime_model_discrepancy
  refine ⟨1 + (1 + 4*Real.pi)*A, by positivity, ?_⟩
  intro n Q q a u b hn hL hq hQn ha hu hb
  obtain ⟨hq, hqQ⟩ := Finset.mem_Icc.mp hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hqQR : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have ht : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hb' := (le_div_iff₀ (mul_pos hqR hnR)).mp hb
  have hwidth : (q : ℝ) * (1 + 2*Real.pi*n*|b|) ≤ (1 + 4*Real.pi) * Q := by
    have hx : |b| * ((q : ℝ) * n) ≤ 2 * Q :=
      hb'.trans (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg Q))
    linarith only [hqQR, mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*Real.pi by positivity)]
  let D := A * Real.sqrt n * (Real.log n)^2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hmain := prime_model_abel n q a b D hq ha hD (hdisc n q hn hL hq (hqQ.trans hQn))
  have hs : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n))
  have hfactor := one_le_mul_of_one_le_of_one_le hs (one_le_pow₀ hL (n := 2))
  have hlog : Real.log q ≤ Real.sqrt n * (Real.log n)^2 * Q := by
    calc Real.log q ≤ q := Real.log_le_self (le_of_lt hqR)
         _ ≤ Q := hqQR
         _ ≤ _ := le_mul_of_one_le_left (by positivity) hfactor
  calc
    _ ≤ _ := hmain
    _ = Real.log q + D * ((q.totient : ℝ) * (1+2*Real.pi*n*|b|)) := by ring
    _ ≤ Real.sqrt n * (Real.log n)^2 * Q + D * ((1+4*Real.pi)*Q) := by
      apply add_le_add hlog
      apply mul_le_mul_of_nonneg_left _ hD
      exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans hwidth
    _ = _ := by dsimp [D]; ring

private theorem prime_model_sum_norm (n q : ℕ) (x b : ℝ) (hq : 1 ≤ q) :
    ‖S n x + (mq q : ℂ) * v n b‖ ≤ (Real.log 4 + 1) * n := by
  have hS : ‖S n x‖ ≤ Real.log 4 * n := by
    unfold S
    refine (norm_sum_le _ _).trans ?_
    simpa only [norm_mul, prime_model_class_split_aux_norm_abelE, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (prime_model_class_split_aux_w_nonneg _),
      prime_model_theta_sum] using (Chebyshev.theta_le_log4_mul_x (x := n) (by positivity))
  have hv : ‖v n b‖ ≤ n := by
    unfold v
    refine (norm_sum_le _ _).trans ?_
    simp [prime_model_class_split_aux_norm_abelE, Nat.card_Icc]
  have ht : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hm : ‖(mq q : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, mq, abs_div, abs_of_nonneg (Nat.cast_nonneg q.totient : (0 : ℝ) ≤ _)]
    apply (div_le_one (by linarith)).mpr
    exact le_trans (by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))) ht
  calc
    _ ≤ ‖S n x‖ + ‖(mq q : ℂ) * v n b‖ := norm_add_le _ _
    _ ≤ Real.log 4 * n + 1 * n := by
      rw [norm_mul]
      exact add_le_add hS (mul_le_mul hm hv (norm_nonneg _) zero_le_one)
    _ = _ := by ring

private noncomputable def prime_model_arc (n q a : ℕ) (b : ℝ) : ℂ :=
  ((mq q : ℂ) * v n b)^2 * e (-(n : ℝ) * ((a : ℝ)/q + b))

private theorem prime_model_integral_eq (n Q q : ℕ) (u : ℝ) :
    coeff n q * (∫ b in -(rad n Q q u)..(rad n Q q u), (v n b)^2 * e (-(n : ℝ)*b)) =
    ∑ a ∈ num q, ∫ b in -(rad n Q q u)..(rad n Q q u), prime_model_arc n q a b := by
  unfold coeff
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro b _
  unfold prime_model_arc
  rw [mul_add, prime_model_class_split_aux_abelE_add]
  ring

private theorem prime_model_integrand_estimate (n q a : ℕ) (b B : ℝ)
    (hq : 1 ≤ q) (hb : ‖S n ((a : ℝ)/q+b) - (mq q : ℂ) * v n b‖ ≤ B) :
    ‖f n ((a : ℝ)/q+b) - prime_model_arc n q a b‖ ≤ B * ((Real.log 4 + 1) * n) := by
  unfold f prime_model_arc
  rw [← sub_mul, norm_mul, prime_model_class_split_aux_norm_abelE, mul_one,
    sq_sub_sq, norm_mul]
  rw [mul_comm]
  exact mul_le_mul hb (prime_model_sum_norm n q _ _ hq) (norm_nonneg _) ((norm_nonneg _).trans hb)


-- The total length at any one denominator is at most four times Q divided by n.
private theorem prime_model_integrate (n Q : ℕ) (u B : ℝ)
    (hn : 0 < n) (hu : 0 ≤ u) (hu' : u ≤ 2) (hB : 0 ≤ B)
    (hpoint : ∀ q ∈ den Q, ∀ a ∈ num q, ∀ b : ℝ, |b| ≤ rad n Q q u →
      ‖f n ((a : ℝ)/q+b) - prime_model_arc n q a b‖ ≤ B) :
    |actual n Q u - model n Q u| ≤ 4 * B * Q^2 / n := by
  let X (q a : ℕ) := ∫ b in -(rad n Q q u)..(rad n Q q u), f n ((a : ℝ)/q+b)
  let Y (q a : ℕ) := ∫ b in -(rad n Q q u)..(rad n Q q u), prime_model_arc n q a b
  have hqsum (q : ℕ) (hq : q ∈ den Q) :
      ‖∑ a ∈ num q, (X q a - Y q a)‖ ≤ 4 * B * Q / n := by
    have hq0 := (Finset.mem_Icc.mp hq).1
    have hqr : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q from hq0)
    have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
    have hrad : 0 ≤ rad n Q q u := by unfold rad; positivity
    have harc (a : ℕ) (ha : a ∈ num q) : ‖X q a - Y q a‖ ≤ B * (2 * rad n Q q u) := by
      have hf : Continuous (fun b : ℝ => f n ((a : ℝ)/q+b)) := by unfold f S e; fun_prop
      have hy : Continuous (prime_model_arc n q a) := by
        unfold prime_model_arc v e
        fun_prop
      dsimp only [X, Y]
      rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hy.intervalIntegrable _ _)]
      have hh := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := -rad n Q q u) (b := rad n Q q u) (C := B)
        (f := fun b : ℝ => f n ((a : ℝ)/q+b) - prime_model_arc n q a b) (by
          intro b hb
          rw [Set.uIoc_of_le (by linarith only [hrad])] at hb
          exact hpoint q hq a ha b (abs_le.mpr ⟨hb.1.le, hb.2⟩))
      simpa only [sub_neg_eq_add, abs_of_nonneg (add_nonneg hrad hrad), two_mul] using hh
    have hc : ((num q).card : ℝ) ≤ q := by
      exact_mod_cast (Finset.card_filter_le (Finset.range q) (fun a => a.Coprime q)).trans_eq
        (Finset.card_range q)
    calc
      _ ≤ ∑ a ∈ num q, ‖X q a - Y q a‖ := norm_sum_le _ _
      _ ≤ (num q).card * (B * (2 * rad n Q q u)) := by
        simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ harc
      _ ≤ q * (B * (2 * rad n Q q u)) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 2 * B * u * Q / n := by unfold rad; field_simp
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hnr.le
        exact mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left hu' hB])
          (Nat.cast_nonneg Q)
  have hm : model n Q u = (∑ q ∈ den Q, ∑ a ∈ num q, Y q a).re := by
    unfold model
    simp_rw [prime_model_integral_eq]
    rfl
  rw [hm]
  change |(∑ q ∈ den Q, ∑ a ∈ num q, X q a).re - _| ≤ _
  rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ _ := Complex.abs_re_le_norm _
    _ ≤ ∑ q ∈ den Q, ‖∑ a ∈ num q, (X q a - Y q a)‖ := norm_sum_le _ _
    _ ≤ (den Q).card * (4 * B * Q / n) := by
      simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ hqsum
    _ = _ := by simp [den, Nat.card_Icc]; ring

private theorem prime_model_total_error :
    ∃ K : ℝ, 0 < K ∧ ∀ n Q : ℕ, ∀ u : ℝ, 2 ≤ n → 1 ≤ Real.log n →
      Window n Q u → |actual n Q u - model n Q u| ≤
        K * Real.sqrt n * (Q : ℝ)^3 * (Real.log n)^2 := by
  obtain ⟨K, hK, hpoint⟩ := prime_model_pointwise
  refine ⟨4*K*(Real.log 4+1), by positivity, ?_⟩
  intro n Q u hn hL hw
  obtain ⟨_, h12, hu, hu'⟩ := hw
  have hQn : Q ≤ n := (Nat.le_self_pow (by decide : 12 ≠ 0) Q).trans h12
  have hn' : 0 < n := by omega
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn'.ne'
  let B := K * Real.sqrt n * (Real.log n)^2 * Q * ((Real.log 4 + 1) * n)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  apply (prime_model_integrate n Q u B hn' (by linarith) hu' hB ?_).trans
  · apply le_of_eq
    dsimp [B]
    field_simp
  · intro q hq a ha b hb
    exact prime_model_integrand_estimate n q a b _ (Finset.mem_Icc.mp hq).1
      (hpoint n Q q a u b hn hL hq hQn (Finset.mem_filter.mp ha).2 hu' hb)


private theorem prime_model_scale (n Q : ℕ) (hn : 1 ≤ Real.log n) (hQ : Q^12 ≤ n)
    (hlog : (Real.log n)^16 ≤ (n : ℝ)) :
    Real.sqrt n * (Q : ℝ)^3 * (Real.log n)^2 ≤ rate n := by
  have hnn := Nat.cast_nonneg (α := ℝ) n
  have hqr : (Q : ℝ)^12 ≤ n := by exact_mod_cast hQ
  have hprod : Real.sqrt n * (Q : ℝ)^3 * (Real.log n)^4 ≤ n := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) hnn
    calc
      _ = (Real.sqrt n ^ 2)^2 * ((Q : ℝ)^12 * (Real.log n)^16) := by ring
      _ ≤ (n : ℝ)^2 * ((n : ℝ)*n) := by
        rw [Real.sq_sqrt hnn]
        gcongr
      _ = _ := by ring
  unfold rate
  apply (le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < Real.log n))).mpr
  convert hprod using 1
  ring

open Filter in
theorem prime_model_proved : PrimeModel := by
  obtain ⟨K, hK, htotal⟩ := prime_model_total_error
  have hlim : Tendsto (fun n : ℕ => (Real.log n)^16 / (n : ℝ)) atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast, Real.rpow_ofNat, Real.rpow_one] using
      ((isLittleO_log_rpow_rpow_atTop (16 : ℝ) (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hlarge : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 1 ≤ Real.log n ∧ (Real.log n)^16 ≤ (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ),
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1,
      hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with n hn hL h
    have hnr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact ⟨hn, hL, by simpa only [one_mul] using ((div_lt_iff₀ hnr).mp h).le⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlarge
  refine ⟨K, hK, N, ?_⟩
  intro n hn _ Q u hw
  obtain ⟨hn2, hL, hlog⟩ := hN n hn
  calc
    _ ≤ _ := htotal n Q u hn2 hL hw
    _ = K * (Real.sqrt n * (Q : ℝ)^3 * (Real.log n)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (prime_model_scale n Q hL hw.2.1 hlog) hK.le

end P5Signed
-- END prime_model

-- BEGIN completion
namespace P5Signed

def Completion : Prop := Bound (fun n Q u => model n Q u - n * cutoffSum n Q)

noncomputable section
open Complex Finset ArithmeticFunction

-- Adapted from TwistedPrimeSumGRH.TwistedPrimeSumGRH by JasperHuwww.
private lemma completion_norm_ex (t : ℝ) : ‖P5Signed.e t‖ = 1 := by
  unfold P5Signed.e; rw [Complex.norm_exp_ofReal_mul_I]

private lemma completion_ex_add (s t : ℝ) : P5Signed.e (s + t) = P5Signed.e s * P5Signed.e t := by
  unfold P5Signed.e; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma completion_ex_int (k : ℤ) : P5Signed.e k = 1 := by
  unfold P5Signed.e
  rw [Complex.exp_eq_one_iff]; exact ⟨k, by push_cast; ring⟩

private lemma completion_ex_add_int (t : ℝ) (k : ℤ) : P5Signed.e (t + k) = P5Signed.e t := by
  rw [completion_ex_add, completion_ex_int, mul_one]

private lemma completion_ex_nat_mul (n : ℕ) (t : ℝ) : P5Signed.e (n * t) = P5Signed.e t ^ n := by
  induction n with
  | zero => simp [P5Signed.e]
  | succ n ih => rw [pow_succ, ← ih, ← completion_ex_add]; congr 1; push_cast; ring

private lemma completion_ex_eq_one_iff (t : ℝ) : P5Signed.e t = 1 ↔ ∃ k : ℤ, t = k := by
  unfold P5Signed.e
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h2 : ((t : ℂ)) * (2 * Real.pi * Complex.I) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [← hk]; push_cast; ring
    have := mul_right_cancel₀ hpi h2
    exact_mod_cast this
  · rintro ⟨k, rfl⟩; exact ⟨k, by push_cast; ring⟩

private lemma completion_geom_ex_zero (m : ℕ) (t : ℝ) (hm : ∃ k : ℤ, (m : ℝ) * t = k) (hne : ¬ ∃ k : ℤ, t = k) :
    ∑ n ∈ range m, P5Signed.e (n * t) = 0 := by
  have hz : P5Signed.e t ≠ 1 := fun h => hne ((completion_ex_eq_one_iff t).mp h)
  have hzm : P5Signed.e t ^ m = 1 := by
    obtain ⟨k, hk⟩ := hm; rw [← completion_ex_nat_mul, hk, completion_ex_int]
  simp_rw [completion_ex_nat_mul]
  rw [geom_sum_eq hz, hzm, sub_self, zero_div]

private theorem completion_aux_sum_moebius_dvd_eq (n q : ℕ) (hq : q ≠ 0) :
    ∑ d ∈ q.divisors, (if d ∣ n then (ArithmeticFunction.moebius d : ℂ) else 0) =
      if n.Coprime q then 1 else 0 := by
  rw [← Finset.sum_filter]
  have h1 : q.divisors.filter (fun d => d ∣ n) = (Nat.gcd n q).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hdq, _⟩, hdn⟩
      exact ⟨⟨hdn, hdq⟩, Nat.gcd_ne_zero_right hq⟩
    · rintro ⟨⟨hdn, hdq⟩, _⟩
      exact ⟨⟨hdq, hq⟩, hdn⟩
  rw [h1]
  have h2 := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd n q))
    ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h2
  have h3 : ∑ d ∈ (Nat.gcd n q).divisors, (ArithmeticFunction.moebius d : ℂ) =
      ((∑ d ∈ (Nat.gcd n q).divisors, ArithmeticFunction.moebius d : ℤ) : ℂ) := by
    push_cast
    rfl
  rw [h3, h2]
  unfold Nat.Coprime
  split_ifs <;> simp

private theorem completion_aux_sum_filter_dvd_range {q d : ℕ} (hd : 0 < d) (hdq : d ∣ q) (f : ℕ → ℂ) :
    ∑ n ∈ (range q).filter (fun n => d ∣ n), f n = ∑ s ∈ range (q / d), f (d * s) := by
  obtain ⟨m, rfl⟩ := hdq
  rw [Nat.mul_div_cancel_left m hd]
  refine Finset.sum_nbij' (fun n : ℕ => n / d) (fun s : ℕ => d * s) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    simp only [Finset.mem_range]
    obtain ⟨hnq, k, rfl⟩ := hn
    rw [Nat.mul_div_cancel_left k hd]
    exact Nat.lt_of_mul_lt_mul_left hnq
  · intro s hs
    simp only [Finset.mem_range] at hs
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mul_lt_mul_of_pos_left hs hd, Dvd.intro s rfl⟩
  · intro n hn
    simp only [Finset.mem_filter] at hn
    exact Nat.mul_div_cancel' hn.2
  · intro s _
    exact Nat.mul_div_cancel_left s hd
  · intro n hn
    simp only [Finset.mem_filter] at hn
    rw [Nat.mul_div_cancel' hn.2]

private theorem completion_aux_sum_coprime_eq_sum_divisors {q : ℕ} (hq : q ≠ 0) (f : ℕ → ℂ) :
    ∑ n ∈ (range q).filter (fun n => n.Coprime q), f n =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) * ∑ s ∈ range (q / d), f (d * s) := by
  rw [Finset.sum_filter]
  have step1 : ∀ n ∈ range q, (if n.Coprime q then f n else 0) =
      ∑ d ∈ q.divisors, (if d ∣ n then (ArithmeticFunction.moebius d : ℂ) * f n else 0) := by
    intro n _
    have h1 : ∑ d ∈ q.divisors, (if d ∣ n then (ArithmeticFunction.moebius d : ℂ) * f n else 0) =
        (∑ d ∈ q.divisors, (if d ∣ n then (ArithmeticFunction.moebius d : ℂ) else 0)) * f n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      split_ifs <;> simp
    rw [h1, completion_aux_sum_moebius_dvd_eq n q hq]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl step1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [Nat.mem_divisors] at hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hq)
  rw [← Finset.sum_filter, ← Finset.mul_sum, completion_aux_sum_filter_dvd_range hd0 hd.1 f]

-- Adapted from TwistedPrimeSumGRH.MajorArcGRH by JasperHuwww.
private noncomputable def completion_TI (L U : ℕ) (η : ℝ) : ℂ := ∑ n ∈ Ico L U, P5Signed.e (n * η)

private noncomputable def completion_cq (q : ℕ) (m : ℤ) : ℂ :=
  ∑ a ∈ (range q).filter (fun a => a.Coprime q), P5Signed.e (-((m : ℝ) * ((a : ℝ) / q)))

private lemma completion_continuous_ex : Continuous P5Signed.e := by
  unfold P5Signed.e
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)

private lemma completion_continuous_TI (L U : ℕ) : Continuous (completion_TI L U) := by
  unfold completion_TI
  exact continuous_finsetSum _ fun n _ => completion_continuous_ex.comp (continuous_const.mul continuous_id)

private noncomputable def completion_rho (L₁ U₁ L₂ U₂ : ℕ) (m : ℤ) : ℕ :=
  ((Ico L₁ U₁ ×ˢ Ico L₂ U₂).filter (fun p : ℕ × ℕ => ((p.1 + p.2 : ℕ) : ℤ) = m)).card

private lemma completion_continuous_ex_neg (m : ℤ) : Continuous fun α : ℝ => P5Signed.e (-((m : ℝ) * α)) :=
  completion_continuous_ex.comp (continuous_const.mul continuous_id).neg

private lemma completion_integral_ex_int (k : ℤ) :
    ∫ η in (-(1 / 2 : ℝ))..(1 / 2), P5Signed.e ((k : ℝ) * η) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [P5Signed.e]; norm_num
  · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    have hc : ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I ≠ 0 := by
      refine mul_ne_zero ?_ Complex.I_ne_zero
      exact_mod_cast mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hk'
    have hfun : (fun η : ℝ => P5Signed.e ((k : ℝ) * η)) =
        fun η : ℝ => Complex.exp ((((2 * Real.pi * k : ℝ) : ℂ) * Complex.I) * η) := by
      ext η; unfold P5Signed.e; congr 1; push_cast; ring
    rw [hfun, integral_exp_mul_complex hc]
    have e1 : Complex.exp ((((2 * Real.pi * k : ℝ) : ℂ) * Complex.I) * ((1 / 2 : ℝ) : ℂ)) =
        P5Signed.e ((k : ℝ) / 2) := by unfold P5Signed.e; congr 1; push_cast; ring
    have e2 : Complex.exp ((((2 * Real.pi * k : ℝ) : ℂ) * Complex.I) * ((-(1 / 2) : ℝ) : ℂ)) =
        P5Signed.e (-(k : ℝ) / 2) := by unfold P5Signed.e; congr 1; push_cast; ring
    rw [e1, e2]
    have e3 : P5Signed.e ((k : ℝ) / 2) = P5Signed.e (-(k : ℝ) / 2) := by
      rw [← completion_ex_add_int (-(k : ℝ) / 2) k]; congr 1; ring
    rw [e3, sub_self, zero_div]

private lemma completion_TI_mul_expand (L₁ U₁ L₂ U₂ : ℕ) (m : ℤ) (η : ℝ) :
    completion_TI L₁ U₁ η * completion_TI L₂ U₂ η * P5Signed.e (-((m : ℝ) * η)) =
      ∑ n₁ ∈ Ico L₁ U₁, ∑ n₂ ∈ Ico L₂ U₂, P5Signed.e ((((n₁ + n₂ : ℕ) : ℤ) - m : ℤ) * η) := by
  unfold completion_TI
  rw [sum_mul_sum, sum_mul]
  refine sum_congr rfl fun n₁ _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun n₂ _ => ?_
  rw [← completion_ex_add, ← completion_ex_add]; congr 1; push_cast; ring

private lemma completion_integral_full (L₁ U₁ L₂ U₂ : ℕ) (m : ℤ) :
    ∫ η in (-(1 / 2 : ℝ))..(1 / 2), completion_TI L₁ U₁ η * completion_TI L₂ U₂ η * P5Signed.e (-((m : ℝ) * η)) =
      completion_rho L₁ U₁ L₂ U₂ m := by
  simp_rw [completion_TI_mul_expand]
  have hc : ∀ k : ℤ, Continuous fun η : ℝ => P5Signed.e ((k : ℝ) * η) :=
    fun k => completion_continuous_ex.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_finsetSum fun n₁ _ =>
    (continuous_finsetSum _ fun n₂ _ => hc _).intervalIntegrable _ _]
  simp_rw [intervalIntegral.integral_finsetSum fun n₂ _ => (hc _).intervalIntegrable _ _,
    completion_integral_ex_int, sub_eq_zero]
  rw [← Finset.sum_product' (f := fun n₁ n₂ => if (((n₁ + n₂ : ℕ) : ℤ) = m) then (1 : ℂ) else 0),
    Finset.sum_boole]
  rfl

private lemma completion_norm_ex_sub_one_ge {η : ℝ} (hη : |η| ≤ 1 / 2) : 4 * |η| ≤ ‖P5Signed.e η - 1‖ := by
  have h : P5Signed.e η = Complex.exp (Complex.I * ((2 * Real.pi * η : ℝ) : ℂ)) := by
    unfold P5Signed.e; rw [mul_comm]
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_two, show 2 * Real.pi * η / 2 = Real.pi * η by ring]
  have hx0 : 0 ≤ Real.pi * |η| := by positivity
  have hx1 : Real.pi * |η| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hj := Real.mul_le_sin hx0 hx1
  have hj' : 2 * |η| ≤ Real.sin (Real.pi * |η|) := by
    have : 2 / Real.pi * (Real.pi * |η|) = 2 * |η| := by field_simp
    linarith
  have hs : Real.sin (Real.pi * |η|) ≤ |Real.sin (Real.pi * η)| := by
    rcases le_total 0 η with h0 | h0
    · rw [abs_of_nonneg h0]; exact le_abs_self _
    · rw [abs_of_nonpos h0, show Real.pi * -η = -(Real.pi * η) by ring, Real.sin_neg]
      exact neg_le_abs _
  linarith

private lemma completion_norm_TI_le_inv {L U : ℕ} {η : ℝ} (h0 : η ≠ 0) (hη : |η| ≤ 1 / 2) :
    ‖completion_TI L U η‖ ≤ 1 / (2 * |η|) := by
  have hpos : 0 < |η| := abs_pos.mpr h0
  have hge := completion_norm_ex_sub_one_ge hη
  have hne : P5Signed.e η ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at hge; linarith
  have hT : completion_TI L U η = P5Signed.e (L * η) * ∑ k ∈ range (U - L), P5Signed.e η ^ k := by
    unfold completion_TI
    rw [Finset.sum_Ico_eq_sum_range, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← completion_ex_nat_mul, ← completion_ex_add]; congr 1; push_cast; ring
  rw [hT, geom_sum_eq hne, norm_mul, completion_norm_ex, one_mul, norm_div]
  have hnum : ‖P5Signed.e η ^ (U - L) - 1‖ ≤ 2 := by
    calc _ ≤ ‖P5Signed.e η ^ (U - L)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, completion_norm_ex, one_pow, norm_one]; norm_num
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith

private lemma completion_norm_F_le {L₁ U₁ L₂ U₂ : ℕ} (m : ℤ) {η : ℝ} (h0 : η ≠ 0) (hη : |η| ≤ 1 / 2) :
    ‖completion_TI L₁ U₁ η * completion_TI L₂ U₂ η * P5Signed.e (-((m : ℝ) * η))‖ ≤ (1 / 4 : ℝ) * (η ^ 2)⁻¹ := by
  rw [norm_mul, norm_mul, completion_norm_ex, mul_one]
  have h1 := completion_norm_TI_le_inv (L := L₁) (U := U₁) h0 hη
  have h2 := completion_norm_TI_le_inv (L := L₂) (U := U₂) h0 hη
  have hpos : 0 < |η| := abs_pos.mpr h0
  calc _ ≤ (1 / (2 * |η|)) * (1 / (2 * |η|)) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = (1 / 4 : ℝ) * (η ^ 2)⁻¹ := by rw [← sq_abs η]; field_simp; ring

private lemma completion_intervalIntegrable_inv_sq {a b : ℝ} (h : ∀ x ∈ Set.uIcc a b, x ≠ 0) :
    IntervalIntegrable (fun x : ℝ => (1 / 4 : ℝ) * (x ^ 2)⁻¹) volume a b :=
  ContinuousOn.intervalIntegrable
    (continuousOn_const.mul ((continuousOn_pow 2).inv₀ fun x hx => pow_ne_zero 2 (h x hx)))

private lemma completion_integral_inv_sq' {a b : ℝ} (h : ∀ x ∈ Set.uIcc a b, x ≠ 0) :
    ∫ x in a..b, (1 / 4 : ℝ) * (x ^ 2)⁻¹ = (1 / 4) * (a⁻¹ - b⁻¹) := by
  have hd : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y : ℝ => -(1 / 4 : ℝ) * y⁻¹) ((1 / 4 : ℝ) * (x ^ 2)⁻¹) x := by
    intro x hx
    have := (hasDerivAt_inv (h x hx)).const_mul (-(1 / 4 : ℝ))
    convert this using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (completion_intervalIntegrable_inv_sq h)]; ring

private theorem completion_singular_integral (L₁ U₁ L₂ U₂ : ℕ) (m : ℤ) {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 1 / 2) :
    ‖(∫ η in (-r)..r, completion_TI L₁ U₁ η * completion_TI L₂ U₂ η * P5Signed.e (-((m : ℝ) * η))) - completion_rho L₁ U₁ L₂ U₂ m‖ ≤
      1 / (2 * r) := by
  have hfull := completion_integral_full L₁ U₁ L₂ U₂ m
  have hFc : Continuous fun η : ℝ => completion_TI L₁ U₁ η * completion_TI L₂ U₂ η * P5Signed.e (-((m : ℝ) * η)) :=
    ((completion_continuous_TI _ _).mul (completion_continuous_TI _ _)).mul (completion_continuous_ex_neg m)
  have hsplit : (∫ η in (-(1 / 2 : ℝ))..(1 / 2), completion_TI L₁ U₁ η * completion_TI L₂ U₂ η * P5Signed.e (-((m : ℝ) * η))) =
      (∫ η in (-(1 / 2 : ℝ))..(-r), completion_TI L₁ U₁ η * completion_TI L₂ U₂ η * P5Signed.e (-((m : ℝ) * η))) +
        (∫ η in (-r)..r, completion_TI L₁ U₁ η * completion_TI L₂ U₂ η * P5Signed.e (-((m : ℝ) * η))) +
        ∫ η in r..(1 / 2), completion_TI L₁ U₁ η * completion_TI L₂ U₂ η * P5Signed.e (-((m : ℝ) * η)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable _ _)
        (hFc.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable _ _)
        (hFc.intervalIntegrable _ _)]
  have hJ : (∫ η in (-r)..r, completion_TI L₁ U₁ η * completion_TI L₂ U₂ η * P5Signed.e (-((m : ℝ) * η))) -
      (completion_rho L₁ U₁ L₂ U₂ m : ℂ) =
      -((∫ η in (-(1 / 2 : ℝ))..(-r), completion_TI L₁ U₁ η * completion_TI L₂ U₂ η * P5Signed.e (-((m : ℝ) * η))) +
        ∫ η in r..(1 / 2), completion_TI L₁ U₁ η * completion_TI L₂ U₂ η * P5Signed.e (-((m : ℝ) * η))) := by
    rw [← hfull, hsplit]; ring
  rw [hJ, norm_neg]
  have ht1 : ‖∫ η in r..(1 / 2), completion_TI L₁ U₁ η * completion_TI L₂ U₂ η * P5Signed.e (-((m : ℝ) * η))‖ ≤
      1 / (4 * r) - 1 / 2 := by
    have hne : ∀ x ∈ Set.uIcc r (1 / 2), x ≠ 0 := by
      intro x hx; rw [Set.uIcc_of_le hr2] at hx; exact (lt_of_lt_of_le hr hx.1).ne'
    calc _ ≤ ∫ η in r..(1 / 2), (1 / 4 : ℝ) * (η ^ 2)⁻¹ :=
          intervalIntegral.norm_integral_le_of_norm_le hr2 (Filter.Eventually.of_forall
            fun η hη => completion_norm_F_le m (lt_of_lt_of_le hr hη.1.le).ne' (by
              rw [abs_of_pos (lt_of_lt_of_le hr hη.1.le)]; exact hη.2))
            (completion_intervalIntegrable_inv_sq hne)
      _ = 1 / (4 * r) - 1 / 2 := by rw [completion_integral_inv_sq' hne]; field_simp; ring
  have ht2 : ‖∫ η in (-(1 / 2 : ℝ))..(-r), completion_TI L₁ U₁ η * completion_TI L₂ U₂ η * P5Signed.e (-((m : ℝ) * η))‖ ≤
      1 / (4 * r) - 1 / 2 := by
    have hab : -(1 / 2 : ℝ) ≤ -r := by linarith
    have hne : ∀ x ∈ Set.uIcc (-(1 / 2 : ℝ)) (-r), x ≠ 0 := by
      intro x hx; rw [Set.uIcc_of_le hab] at hx; linarith [hx.2]
    calc _ ≤ ∫ η in (-(1 / 2 : ℝ))..(-r), (1 / 4 : ℝ) * (η ^ 2)⁻¹ :=
          intervalIntegral.norm_integral_le_of_norm_le hab (Filter.Eventually.of_forall
            fun η hη => completion_norm_F_le m (by linarith [hη.2]) (by
              rw [abs_of_neg (by linarith [hη.2])]; linarith [hη.1]))
            (completion_intervalIntegrable_inv_sq hne)
      _ = 1 / (4 * r) - 1 / 2 := by rw [completion_integral_inv_sq' hne]; field_simp; ring
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ (1 / (4 * r) - 1 / 2) + (1 / (4 * r) - 1 / 2) := add_le_add ht2 ht1
    _ ≤ 1 / (2 * r) := by
        have : 1 / (4 * r) + 1 / (4 * r) = 1 / (2 * r) := by field_simp; ring
        linarith

-- Adapted from TwistedPrimeSumGRH.MajorArcSingular by JasperHuwww.
private noncomputable def completion_dvdId (m : ℤ) : ArithmeticFunction ℝ :=
  ⟨fun b => if (b : ℤ) ∣ m then (b : ℝ) else 0, by simp⟩

private lemma completion_dvdId_apply (m : ℤ) (b : ℕ) : completion_dvdId m b = if (b : ℤ) ∣ m then (b : ℝ) else 0 := rfl

private lemma completion_isMultiplicative_dvdId (m : ℤ) : (completion_dvdId m).IsMultiplicative := by
  refine ⟨by simp [completion_dvdId_apply], fun {a b} hab => ?_⟩
  simp only [completion_dvdId_apply]
  have hiff : (a : ℤ) * (b : ℤ) ∣ m ↔ (a : ℤ) ∣ m ∧ (b : ℤ) ∣ m := by
    constructor
    · intro h; exact ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩
    · rintro ⟨h1, h2⟩; exact (Nat.isCoprime_iff_coprime.mpr hab).mul_dvd h1 h2
  by_cases h1 : (a : ℤ) ∣ m <;> by_cases h2 : (b : ℤ) ∣ m <;>
    simp [Nat.cast_mul, hiff, h1, h2]

private noncomputable def completion_rr (m : ℤ) : ArithmeticFunction ℝ :=
  ((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) * completion_dvdId m

private lemma completion_isMultiplicative_rr (m : ℤ) : (completion_rr m).IsMultiplicative :=
  isMultiplicative_moebius.intCast.mul (completion_isMultiplicative_dvdId m)

private lemma completion_rr_apply (m : ℤ) (q : ℕ) :
    completion_rr m q = ∑ d ∈ q.divisors, ((moebius d : ℤ) : ℝ) * completion_dvdId m (q / d) := by
  unfold completion_rr
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun x y => ((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) x * completion_dvdId m y)]
  simp [intCoe_apply]

private lemma completion_cq_eq_rr {q : ℕ} (hq : 0 < q) (m : ℤ) : completion_cq q m = ((completion_rr m q : ℝ) : ℂ) := by
  unfold completion_cq
  rw [completion_aux_sum_coprime_eq_sum_divisors (by omega)
    (fun a : ℕ => P5Signed.e (-((m : ℝ) * ((a : ℝ) / q)))), completion_rr_apply]
  push_cast
  refine sum_congr rfl fun d hd => ?_
  congr 1
  obtain ⟨hdq, -⟩ := Nat.mem_divisors.mp hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hde : q = d * (q / d) := (Nat.mul_div_cancel' hdq).symm
  set e := q / d with he
  have he0 : 0 < e := Nat.div_pos (Nat.le_of_dvd hq hdq) hd0
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have heR : (0 : ℝ) < e := by exact_mod_cast he0
  have hfun : ∀ s : ℕ, P5Signed.e (-((m : ℝ) * ((d : ℝ) * (s : ℝ) / q))) =
      P5Signed.e ((s : ℝ) * (-(m : ℝ) / e)) := by
    intro s; congr 1; rw [hde]; push_cast; field_simp
  simp_rw [hfun]
  rw [completion_dvdId_apply]
  split_ifs with hdiv
  · obtain ⟨k, hk⟩ := hdiv
    have h1 : ∀ s : ℕ, P5Signed.e ((s : ℝ) * (-(m : ℝ) / e)) = 1 := by
      intro s
      rw [show (s : ℝ) * (-(m : ℝ) / e) = ((-(s * k) : ℤ) : ℝ) by
        rw [hk]; push_cast; field_simp]
      exact completion_ex_int _
    simp [h1]
  · rw [completion_geom_ex_zero e _ ⟨-m, by field_simp; push_cast; ring⟩ ?_]
    · simp
    · rintro ⟨k, hk⟩
      apply hdiv
      refine ⟨-k, ?_⟩
      have : (m : ℝ) = (e : ℝ) * (-(k : ℝ)) := by
        field_simp at hk; linarith
      exact_mod_cast this

private noncomputable def completion_gS (m : ℤ) : ArithmeticFunction ℝ :=
  ⟨fun q => ((moebius q : ℤ) : ℝ) ^ 2 * completion_rr m q / (q.totient : ℝ) ^ 2, by simp⟩

private lemma completion_gS_apply (m : ℤ) (q : ℕ) :
    completion_gS m q = ((moebius q : ℤ) : ℝ) ^ 2 * completion_rr m q / (q.totient : ℝ) ^ 2 := rfl

private lemma completion_isMultiplicative_gS (m : ℤ) : (completion_gS m).IsMultiplicative := by
  refine ⟨by simp [completion_gS_apply, (completion_isMultiplicative_rr m).map_one], fun {a b} hab => ?_⟩
  simp only [completion_gS_apply]
  rw [isMultiplicative_moebius.map_mul_of_coprime hab,
    (completion_isMultiplicative_rr m).map_mul_of_coprime hab, Nat.totient_mul hab]
  push_cast; ring

private lemma completion_gS_prime (m : ℤ) {p : ℕ} (hp : p.Prime) :
    completion_gS m p = (if (p : ℤ) ∣ m then ((p : ℝ) - 1) else -1) / ((p : ℝ) - 1) ^ 2 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have h1 : completion_dvdId m 1 = 1 := by simp [completion_dvdId_apply]
  rw [completion_gS_apply, moebius_apply_prime hp, Nat.totient_prime hp, completion_rr_apply, Nat.Prime.sum_divisors hp,
    Nat.div_self hp.pos, Nat.div_one, moebius_apply_prime hp, moebius_apply_one, h1, completion_dvdId_apply,
    Nat.cast_sub hp.one_lt.le]
  split_ifs with h <;> push_cast <;> ring

private def completion_primesTo (Q : ℕ) : Finset ℕ := (range (Q + 1)).filter Nat.Prime

private lemma completion_squarefree_prod_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Squarefree (∏ p ∈ P, p) := by
  classical
  induction P using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [prod_insert ha, Nat.squarefree_mul_iff]
      have hpa := hP a (mem_insert_self a s)
      refine ⟨Nat.Coprime.prod_right fun i hi => ?_, hpa.prime.squarefree,
        ih fun p hp => hP p (mem_insert_of_mem hp)⟩
      exact (Nat.coprime_primes hpa (hP i (mem_insert_of_mem hi))).mpr
        (fun h => ha (h ▸ hi))

private lemma completion_euler_sum (_m : ℤ) (Q : ℕ) (f : ArithmeticFunction ℝ) (hf : f.IsMultiplicative) :
    ∑ d ∈ (∏ p ∈ completion_primesTo Q, p).divisors, f d = ∏ p ∈ completion_primesTo Q, (1 + f p) := by
  have hP : ∀ p ∈ completion_primesTo Q, p.Prime := fun p hp => (mem_filter.mp hp).2
  rw [← hf.prodPrimeFactors_one_add_of_squarefree (completion_squarefree_prod_primes _ hP),
    Nat.primeFactors_prod hP]

private lemma completion_prod_primesTo_ne_zero (Q : ℕ) : ∏ p ∈ completion_primesTo Q, p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp => (mem_filter.mp hp).2.ne_zero

private noncomputable def completion_gSq (m : ℤ) : ArithmeticFunction ℝ :=
  ⟨fun d => |completion_gS m d| * Real.sqrt d, by simp⟩

private lemma completion_isMultiplicative_gSq (m : ℤ) : (completion_gSq m).IsMultiplicative := by
  refine ⟨?_, fun {a b} hab => ?_⟩
  · show |completion_gS m 1| * Real.sqrt ((1 : ℕ) : ℝ) = 1
    rw [(completion_isMultiplicative_gS m).map_one]; simp
  · show |completion_gS m (a * b)| * Real.sqrt ((a * b : ℕ) : ℝ) =
      (|completion_gS m a| * Real.sqrt (a : ℝ)) * (|completion_gS m b| * Real.sqrt (b : ℝ))
    rw [(completion_isMultiplicative_gS m).map_mul_of_coprime hab, abs_mul, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg _)]
    ring

private lemma completion_sqrt_le_two_mul {x : ℝ} (hx : 2 ≤ x) : Real.sqrt x ≤ 2 * (x - 1) := by
  have h1 : Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  rw [Real.sqrt_sq (by linarith)] at h1
  linarith

private lemma completion_subset_image_add_three (T : Finset ℕ) (hT : ∀ p ∈ T, 3 ≤ p) :
    T ⊆ (range (T.sup id + 1)).image (fun i => i + 3) := by
  intro p hp
  have hle : p ≤ T.sup id := Finset.le_sup (f := id) hp
  exact mem_image.mpr ⟨p - 3, mem_range.mpr (by omega), by have := hT p hp; omega⟩

private lemma completion_term_le_telescope {x : ℝ} (hx : 3 ≤ x) :
    Real.sqrt x / (x - 1) ^ 2 ≤
      2 * Real.sqrt 2 * (1 / Real.sqrt (x - 2) - 1 / Real.sqrt (x - 1)) := by
  set a := Real.sqrt (x - 2) with ha
  set b := Real.sqrt (x - 1) with hb
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb0 : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have ha2 : a ^ 2 = x - 2 := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = x - 1 := Real.sq_sqrt (by linarith)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have hc : Real.sqrt x ≤ Real.sqrt 2 * b := by
    rw [hb, ← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
  have h1 : (b - a) * (b + a) = 1 := by nlinarith
  have h2 : a * b * (a + b) ≤ 2 * b ^ 3 := by nlinarith [mul_le_mul hab hab ha0.le hb0.le]
  have key : a * b ≤ (b - a) * (2 * b ^ 3) := by
    calc a * b = a * b * ((b - a) * (b + a)) := by rw [h1, mul_one]
      _ = (a * b * (a + b)) * (b - a) := by ring
      _ ≤ (2 * b ^ 3) * (b - a) := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = (b - a) * (2 * b ^ 3) := by ring
  have hinv : 1 / (2 * b ^ 3) ≤ 1 / a - 1 / b := by
    rw [div_sub_div _ _ ha0.ne' hb0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hx1 : (x - 1) ^ 2 = b ^ 4 := by rw [← hb2]; ring
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  calc Real.sqrt x / (x - 1) ^ 2 ≤ Real.sqrt 2 * b / b ^ 4 := by
        rw [hx1]; gcongr
    _ = 2 * Real.sqrt 2 * (1 / (2 * b ^ 3)) := by field_simp
    _ ≤ 2 * Real.sqrt 2 * (1 / a - 1 / b) := by gcongr

private lemma completion_sum_sqrt_div_le (T : Finset ℕ) (hT : ∀ p ∈ T, 3 ≤ p) :
    ∑ p ∈ T, Real.sqrt p / ((p : ℝ) - 1) ^ 2 ≤ 3 := by
  set n := T.sup id + 1
  have hsub := completion_subset_image_add_three T hT
  set τ : ℕ → ℝ := fun p => 2 * Real.sqrt 2 *
    (1 / Real.sqrt ((p : ℝ) - 2) - 1 / Real.sqrt ((p : ℝ) - 1)) with hτ
  have hτ0 : ∀ x : ℕ, x ∈ (range n).image (fun i => i + 3) → 0 ≤ τ x := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hle : Real.sqrt (((i + 3 : ℕ) : ℝ) - 2) ≤ Real.sqrt (((i + 3 : ℕ) : ℝ) - 1) :=
      Real.sqrt_le_sqrt (by linarith)
    have hp : 0 < Real.sqrt (((i + 3 : ℕ) : ℝ) - 2) := Real.sqrt_pos.mpr (by push_cast; linarith)
    have : 1 / Real.sqrt (((i + 3 : ℕ) : ℝ) - 1) ≤ 1 / Real.sqrt (((i + 3 : ℕ) : ℝ) - 2) :=
      one_div_le_one_div_of_le hp hle
    simp only [hτ]
    have := Real.sqrt_nonneg 2
    nlinarith
  have hsumU : ∑ x ∈ (range n).image (fun i => i + 3), τ x = 2 * Real.sqrt 2 *
      (1 - 1 / Real.sqrt ((n : ℝ) + 1)) := by
    rw [sum_image (fun a _ b _ h => Nat.add_right_cancel h)]
    have : ∀ i ∈ range n, τ (i + 3) =
        2 * Real.sqrt 2 * ((fun j : ℕ => 1 / Real.sqrt ((j : ℝ) + 1)) i -
          (fun j : ℕ => 1 / Real.sqrt ((j : ℝ) + 1)) (i + 1)) := by
      intro i _; simp only [hτ]; push_cast; ring_nf
    rw [sum_congr rfl this, ← mul_sum, sum_range_sub']
    simp
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hlast : 0 ≤ 1 / Real.sqrt ((n : ℝ) + 1) := by positivity
  calc ∑ p ∈ T, Real.sqrt p / ((p : ℝ) - 1) ^ 2 ≤ ∑ p ∈ T, τ p :=
        sum_le_sum fun p hp => completion_term_le_telescope (by exact_mod_cast hT p hp)
    _ ≤ ∑ x ∈ (range n).image (fun i => i + 3), τ x := sum_le_sum_of_subset_of_nonneg hsub
        fun x hx _ => hτ0 x hx
    _ = 2 * Real.sqrt 2 * (1 - 1 / Real.sqrt ((n : ℝ) + 1)) := hsumU
    _ ≤ 3 := by nlinarith [Real.sqrt_nonneg 2]

private noncomputable def completion_omegaQ (Q : ℕ) (m : ℤ) : ℕ := ((completion_primesTo Q).filter fun p : ℕ => (p : ℤ) ∣ m).card

private lemma completion_exp_three_lt : Real.exp 3 < 21 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith [pow_lt_pow_left₀ h h0.le (by norm_num : (3 : ℕ) ≠ 0)]

private lemma completion_rankin_prod_le (m : ℤ) (hm : Even m) (Q : ℕ) :
    ∏ p ∈ completion_primesTo Q, (1 + |completion_gS m p| * Real.sqrt p) ≤ 21 * 3 ^ completion_omegaQ Q m := by
  have h2m : (2 : ℤ) ∣ m := even_iff_two_dvd.mp hm
  rw [← prod_filter_mul_prod_filter_not (completion_primesTo Q) (fun p : ℕ => (p : ℤ) ∣ m)]
  have hA : ∏ p ∈ (completion_primesTo Q).filter (fun p : ℕ => (p : ℤ) ∣ m), (1 + |completion_gS m p| * Real.sqrt p) ≤
      3 ^ completion_omegaQ Q m := by
    rw [completion_omegaQ, ← prod_const]
    refine prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
    obtain ⟨hpP, hdiv⟩ := mem_filter.mp hp
    have hpr := (mem_filter.mp hpP).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    rw [completion_gS_prime m hpr, ite_eq_left hdiv]
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have e : ((p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 = 1 / ((p : ℝ) - 1) := by field_simp
    rw [e, abs_of_pos (by positivity)]
    have hs := completion_sqrt_le_two_mul hp2
    have : 1 / ((p : ℝ) - 1) * Real.sqrt p ≤ 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hp1]; linarith
    linarith
  have hB : ∏ p ∈ (completion_primesTo Q).filter (fun p : ℕ => ¬ (p : ℤ) ∣ m), (1 + |completion_gS m p| * Real.sqrt p) ≤
      21 := by
    set T := (completion_primesTo Q).filter (fun p : ℕ => ¬ (p : ℤ) ∣ m)
    have hT : ∀ p ∈ T, 3 ≤ p := by
      intro p hp
      obtain ⟨hpP, hndiv⟩ := mem_filter.mp hp
      have hpr := (mem_filter.mp hpP).2
      have hne : p ≠ 2 := by rintro rfl; exact hndiv (by exact_mod_cast h2m)
      have := hpr.two_le; omega
    have hterm : ∀ p ∈ T, 1 + |completion_gS m p| * Real.sqrt p ≤
        Real.exp (Real.sqrt p / ((p : ℝ) - 1) ^ 2) := by
      intro p hp
      obtain ⟨hpP, hndiv⟩ := mem_filter.mp hp
      have hpr := (mem_filter.mp hpP).2
      rw [completion_gS_prime m hpr, ite_eq_right hndiv, abs_div, abs_neg, abs_one,
        abs_of_pos (by have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hT p hp
                       nlinarith)]
      have := Real.add_one_le_exp (Real.sqrt p / ((p : ℝ) - 1) ^ 2)
      rw [show 1 / ((p : ℝ) - 1) ^ 2 * Real.sqrt p = Real.sqrt p / ((p : ℝ) - 1) ^ 2 by ring]
      linarith
    calc _ ≤ ∏ p ∈ T, Real.exp (Real.sqrt p / ((p : ℝ) - 1) ^ 2) :=
          prod_le_prod₀ (fun p _ => by positivity) hterm
      _ = Real.exp (∑ p ∈ T, Real.sqrt p / ((p : ℝ) - 1) ^ 2) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp 3 := Real.exp_le_exp.mpr (completion_sum_sqrt_div_le T hT)
      _ ≤ 21 := completion_exp_three_lt.le
  have hA0 : 0 ≤ ∏ p ∈ (completion_primesTo Q).filter (fun p : ℕ => (p : ℤ) ∣ m),
      (1 + |completion_gS m p| * Real.sqrt p) := prod_nonneg fun p _ => by positivity
  have hB0 : 0 ≤ ∏ p ∈ (completion_primesTo Q).filter (fun p : ℕ => ¬ (p : ℤ) ∣ m),
      (1 + |completion_gS m p| * Real.sqrt p) := prod_nonneg fun p _ => by positivity
  calc _ ≤ 3 ^ completion_omegaQ Q m * 21 := mul_le_mul hA hB hB0 (by positivity)
    _ = 21 * 3 ^ completion_omegaQ Q m := by ring


-- The allowed pairs are exactly (k, n-k) with 1 ≤ k < n.
private theorem completion_pairs (n : ℕ) :
    completion_rho 1 (n+1) 1 (n+1) n = n - 1 := by
  unfold completion_rho
  rw [← Nat.card_Ico 1 n]
  apply Finset.card_nbij' Prod.fst (fun k => (k, n-k))
  · rintro ⟨i,j⟩ hp
    simp only [mem_coe, mem_filter, mem_product, mem_Ico] at hp ⊢
    dsimp at *
    omega
  · intro k hk
    simp only [mem_coe, mem_filter, mem_product, mem_Ico] at hk ⊢
    dsimp
    omega
  · rintro ⟨i,j⟩ hp
    simp only [mem_coe, mem_filter, mem_product, mem_Ico] at hp
    dsimp at *
    congr 1
    omega
  · intro k _
    rfl

private noncomputable def completion_J (n : ℕ) (r : ℝ) : ℂ :=
  ∫ b in -r..r, (v n b)^2 * e (-(n : ℝ) * b)

private theorem completion_J_bound {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2) :
    ‖completion_J n r - n‖ ≤ 1 / (2*r) + 1 := by
  have h := completion_singular_integral 1 (n+1) 1 (n+1) (n : ℤ) hr hr'
  have hset : Ico 1 (n+1) = Icc 1 n := by ext k; simp only [mem_Ico, mem_Icc]; omega
  have hJ : ‖completion_J n r - ((n : ℂ) - 1)‖ ≤ 1 / (2*r) := by
    simpa only [completion_J, v, completion_TI, hset, sq, Int.cast_natCast, neg_mul,
      completion_pairs, Nat.cast_sub hn, Nat.cast_one] using h
  calc ‖completion_J n r - n‖ = ‖(completion_J n r - ((n : ℂ) - 1)) - 1‖ := by congr 1; ring
    _ ≤ ‖completion_J n r - ((n : ℂ) - 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ _ := by simpa using hJ

private theorem completion_coeff_norm {q n : ℕ} (hq : 0 < q) :
    ‖coeff n q‖ = |completion_gS n q| := by
  have hs : (∑ a ∈ num q, e (-(n : ℝ) * ((a : ℝ) / q))) = completion_cq q n := by
    simp only [completion_cq, num, Int.cast_natCast, neg_mul]
  have hv : coeff n q = (completion_gS n q : ℂ) := by
    rw [coeff, hs, completion_cq_eq_rr hq, completion_gS_apply, mq]
    push_cast
    ring
  rw [hv, Complex.norm_real, Real.norm_eq_abs]

-- Multiply each coefficient by √q and extend the nonnegative sum to the primorial divisors.
private theorem completion_weighted_sum (n Q : ℕ) (he : Even n) :
    ∑ q ∈ den Q, ‖coeff n q‖ * Real.sqrt q ≤ 21 * 3 ^ completion_omegaQ Q n := by
  let D := (∏ p ∈ completion_primesTo Q, p).divisors
  have hcut : ∑ q ∈ den Q, completion_gSq n q =
      ∑ q ∈ D.filter (· ≤ Q), completion_gSq n q := by
    symm
    apply sum_subset
    · intro q hq
      obtain ⟨hd, hl⟩ := mem_filter.mp hq
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, hl⟩
    · intro q hq hout
      obtain ⟨h1, hQ⟩ := mem_Icc.mp hq
      by_contra hw
      have hs : Squarefree q := by
        by_contra hns
        apply hw
        change |completion_gS n q| * Real.sqrt q = 0
        rw [completion_gS_apply, moebius_eq_zero_of_not_squarefree hns]
        simp
      apply hout
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, completion_prod_primesTo_ne_zero Q⟩, hQ⟩
      rw [← Nat.prod_primeFactors_of_squarefree hs]
      apply Finset.prod_dvd_prod_of_subset
      intro p hp
      have hle := Nat.le_of_dvd (show 0 < q by omega) (Nat.dvd_of_mem_primeFactors hp)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors hp⟩
  calc _ = ∑ q ∈ den Q, completion_gSq n q := by
          apply sum_congr rfl
          intro q hq
          rw [completion_coeff_norm (mem_Icc.mp hq).1]
          rfl
    _ = _ := hcut
    _ ≤ ∑ q ∈ D, completion_gSq n q := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro q _ _
      change 0 ≤ |completion_gS n q| * Real.sqrt q
      positivity
    _ = ∏ p ∈ completion_primesTo Q, (1 + |completion_gS n p| * Real.sqrt p) :=
      completion_euler_sum n Q (completion_gSq n) (completion_isMultiplicative_gSq n)
    _ ≤ _ := completion_rankin_prod_le n (by exact_mod_cast he) Q

-- Large primes dividing n pay for their factor of 3 from p raised to the power 1/64.
private theorem completion_omega_bound : ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 0 < n → ∀ Q : ℕ,
    (3 : ℝ) ^ completion_omegaQ Q n ≤ A * (n : ℝ) ^ (1/64 : ℝ) := by
  obtain ⟨K, hK⟩ := exists_nat_ge ((3 : ℝ) ^ (64 : ℕ))
  refine ⟨3 ^ K, by positivity, ?_⟩
  intro n hn Q
  let S := (completion_primesTo Q).filter fun p : ℕ => (p : ℤ) ∣ (n : ℤ)
  let T := S.filter fun p => ¬p < K
  have hsmall : (S.filter (· < K)).card ≤ K := by
    apply le_trans _ (card_range K).le
    exact card_le_card fun p hp => mem_range.mpr (mem_filter.mp hp).2
  have hsub : T ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hpS, _⟩ := mem_filter.mp hp
    obtain ⟨hpQ, hd⟩ := mem_filter.mp hpS
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hpQ).2, by exact_mod_cast hd, hn.ne'⟩
  have hprod : ∏ p ∈ T, p ≤ n := Nat.le_of_dvd hn
    ((Finset.prod_dvd_prod_of_subset T n.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd n))
  have hb : ∀ p ∈ T, (3 : ℝ) ≤ (p : ℝ)^(1/64 : ℝ) := by
    intro p hp
    have hpK : K ≤ p := Nat.le_of_not_gt (mem_filter.mp hp).2
    calc (3 : ℝ) = ((3 : ℝ) ^ (64 : ℕ)) ^ (1/64 : ℝ) := by
           rw [← Real.rpow_natCast_mul (by norm_num)]
           norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (hK.trans (Nat.cast_le.mpr hpK)) (by norm_num)
  change (3 : ℝ) ^ S.card ≤ 3 ^ K * _
  rw [← prod_const, ← prod_filter_mul_prod_filter_not S (· < K)]
  refine mul_le_mul ?_ ?_ (prod_nonneg fun _ _ => by norm_num) (by positivity)
  · rw [prod_const]
    exact pow_le_pow_right₀ (by norm_num) hsmall
  · calc ∏ _p ∈ T, (3 : ℝ) ≤ ∏ p ∈ T, (p : ℝ) ^ (1/64 : ℝ) :=
           prod_le_prod₀ (fun _ _ => by norm_num) hb
      _ = (∏ p ∈ T, (p : ℝ)) ^ (1/64 : ℝ) := by
        rw [Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p)]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr hprod) (by norm_num)



private theorem completion_window_kernel {n Q q : ℕ} {u : ℝ} (hn : 2 ≤ n)
    (hw : Window n Q u) (hq : q ∈ den Q) :
    ‖completion_J n (rad n Q q u) - n‖ ≤
      (2 * (n : ℝ) / Real.sqrt Q) * Real.sqrt q := by
  obtain ⟨h16, h12, hu, hu'⟩ := hw
  obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
  have hQ2 : 2 ≤ Q := by
    by_contra! h
    interval_cases Q <;> norm_num at h16 <;> omega
  have h4 : 4 * Q ≤ n := by
    have h3 : Q^3 ≤ Q^12 := Nat.pow_le_pow_right (by omega) (by decide)
    have hsq : 4 ≤ Q^2 := by nlinarith [Nat.mul_self_le_mul_self hQ2]
    calc 4 * Q ≤ Q^2 * Q := Nat.mul_le_mul_right Q hsq
      _ = Q^3 := by ring
      _ ≤ n := h3.trans h12
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have qp : (0 : ℝ) < q := by linarith
  have Qp : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have np : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have Qn : (4 : ℝ) * Q ≤ n := by exact_mod_cast h4
  have up : 0 < u := by linarith
  have rp : 0 < rad n Q q u := by unfold rad; positivity
  have rh : rad n Q q u ≤ 1/2 := by
    rw [rad, div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hu' Qp.le, Qn, mul_le_mul_of_nonneg_right q1 np.le]
  have hJ := completion_J_bound (by omega : 1 ≤ n) rp rh
  have huq : 1 / (2 * rad n Q q u) ≤ (q : ℝ) * n / Q := by
    rw [rad, show 2 * (u * Q / ((q : ℝ) * n)) = (2*u*Q) / ((q : ℝ)*n) by ring,
      one_div_div]
    exact div_le_div_of_nonneg_left (by positivity) Qp (by nlinarith [mul_le_mul_of_nonneg_right hu Qp.le])
  have hone : 1 ≤ (q : ℝ)*n/Q := by
    rw [le_div_iff₀ Qp]
    nlinarith [mul_le_mul_of_nonneg_right q1 np.le]
  have hs : Real.sqrt q ≤ Real.sqrt Q := Real.sqrt_le_sqrt (by exact_mod_cast hqQ)
  have sQp := Real.sqrt_pos.mpr Qp
  calc _ ≤ 2 * ((q : ℝ)*n/Q) := by linarith
    _ = (2 * (n : ℝ) / Q) * (Real.sqrt q * Real.sqrt q) := by
      rw [Real.mul_self_sqrt (by positivity)]; ring
    _ ≤ (2 * (n : ℝ) / Q) * (Real.sqrt Q * Real.sqrt q) := by gcongr
    _ = _ := by
      field_simp
      nlinarith only [Real.sq_sqrt Qp.le, Real.mul_self_sqrt Qp.le]

private theorem completion_model_bound (n Q : ℕ) (u : ℝ) (hn : 2 ≤ n) (he : Even n)
    (hw : Window n Q u) :
    |model n Q u - n * cutoffSum n Q| ≤
      (2 * (n : ℝ) / Real.sqrt Q) * (21 * 3 ^ completion_omegaQ Q n) := by
  let J := fun q => completion_J n (rad n Q q u)
  have hid : model n Q u - n * cutoffSum n Q =
      (∑ q ∈ den Q, coeff n q * (J q - (n : ℂ))).re := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, Complex.sub_re]
    change _ - _ = model n Q u - ((∑ q ∈ den Q, coeff n q) * (n : ℂ)).re
    simp [cutoffSum, Complex.mul_re, mul_comm]
  rw [hid]
  calc _ ≤ ‖∑ q ∈ den Q, coeff n q * (J q - n)‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ q ∈ den Q, ‖coeff n q * (J q - n)‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ den Q, (2 * (n : ℝ) / Real.sqrt Q) * (‖coeff n q‖ * Real.sqrt q) := by
      refine sum_le_sum fun q hq => ?_
      rw [norm_mul, ← mul_left_comm]
      exact mul_le_mul_of_nonneg_left (completion_window_kernel hn hw hq) (norm_nonneg _)
    _ = _ * (∑ q ∈ den Q, ‖coeff n q‖ * Real.sqrt q) := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (completion_weighted_sum n Q he) (by positivity)

-- Since n ≤ Q^16, √Q absorbs both the prime divisor factor and the two logarithms.
private theorem completion_log_budget {n Q : ℕ} (hn : 2 ≤ n) (hQ : n ≤ Q^16) :
    (n : ℝ) ^ (1/64 : ℝ) * (Real.log n)^2 ≤ 128^2 * Real.sqrt Q := by
  have np : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hlog' := Real.log_natCast_le_rpow_div n (by norm_num : 0 < (1/128 : ℝ))
  have hh : Real.log n ≤ 128 * (n : ℝ)^(1/128 : ℝ) := by linarith
  calc _ ≤ (n : ℝ) ^ (1/64 : ℝ) * (128 * (n : ℝ) ^ (1/128 : ℝ))^2 := by gcongr
    _ = 128^2 * (n : ℝ) ^ (1/32 : ℝ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast np.le]
      rw [mul_left_comm, ← Real.rpow_add np]
      norm_num
    _ ≤ 128^2 * (((Q : ℝ)^16) ^ (1/32 : ℝ)) := by
      gcongr
      exact_mod_cast hQ
    _ = _ := by rw [← Real.rpow_natCast_mul (by positivity), Real.sqrt_eq_rpow]; norm_num

theorem completion_proved : Completion := by
  obtain ⟨A, hA, hω⟩ := completion_omega_bound
  refine ⟨42 * A * 128^2, by positivity, 2, ?_⟩
  intro n hn he Q u hw
  have np : 0 < n := by omega
  have qp : 0 < Q := by
    by_contra! h
    have heq : Q = 0 := by omega
    have := hw.1
    simp [heq] at this
    omega
  have sqp : 0 < Real.sqrt (Q : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr qp)
  have lp : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have h := completion_model_bound n Q u hn he hw
  have hg : (3 : ℝ) ^ completion_omegaQ Q n ≤ A * (n : ℝ)^(1/64 : ℝ) :=
    hω n np Q
  have hb := completion_log_budget hn hw.1
  calc _ ≤ (2 * (n : ℝ) / Real.sqrt Q) * (21 * (A * (n : ℝ)^(1/64 : ℝ))) :=
          h.trans (by gcongr)
    _ ≤ 42 * A * 128^2 * rate n := by
      unfold rate
      rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos lp)]
      rw [show (2 * (n : ℝ) / Real.sqrt Q) * (21 * (A * (n : ℝ)^(1/64 : ℝ))) *
        (Real.log n)^2 = (42*A*n) * ((n : ℝ)^(1/64 : ℝ) * (Real.log n)^2) / Real.sqrt Q by ring]
      rw [div_le_iff₀ sqp]
      calc _ ≤ (42*A*n) * (128^2 * Real.sqrt Q) := by gcongr
        _ = _ := by ring


end
end P5Signed
-- END completion

-- BEGIN series_tail
namespace P5Signed

def SeriesTail : Prop := Bound (fun n Q _ => (n : ℝ) * cutoffSum n Q - n * ss n)

open Finset Complex ArithmeticFunction Filter
open scoped Topology

-- The character identities and finite Rankin estimates below are adapted from JasperHuwww,
-- TwistedPrimeSumGRH.TwistedPrimeSumGRH, TwistedPrimeSumGRH.MajorArcGRH and
-- TwistedPrimeSumGRH.MajorArcSingular in the goldbach-grh-circle-toolkit repository.

private theorem series_tail_ex_add (s t : ℝ) : P5Signed.e (s + t) = P5Signed.e s * P5Signed.e t := by
  unfold P5Signed.e; rw [← Complex.exp_add]; congr 1; push_cast; ring

private theorem series_tail_ex_int (k : ℤ) : P5Signed.e k = 1 := by
  unfold P5Signed.e
  rw [Complex.exp_eq_one_iff]; exact ⟨k, by push_cast; ring⟩

private theorem series_tail_ex_nat_mul (n : ℕ) (t : ℝ) : P5Signed.e (n * t) = P5Signed.e t ^ n := by
  induction n with
  | zero => simp [P5Signed.e]
  | succ n ih => rw [pow_succ, ← ih, ← series_tail_ex_add]; congr 1; push_cast; ring

private theorem series_tail_ex_eq_one_iff (t : ℝ) : P5Signed.e t = 1 ↔ ∃ k : ℤ, t = k := by
  unfold P5Signed.e
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h2 : ((t : ℂ)) * (2 * Real.pi * Complex.I) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [← hk]; push_cast; ring
    have := mul_right_cancel₀ hpi h2
    exact_mod_cast this
  · rintro ⟨k, rfl⟩; exact ⟨k, by push_cast; ring⟩

private theorem series_tail_geom_ex_zero (m : ℕ) (t : ℝ) (hm : ∃ k : ℤ, (m : ℝ) * t = k) (hne : ¬ ∃ k : ℤ, t = k) :
    ∑ n ∈ range m, P5Signed.e (n * t) = 0 := by
  have hz : P5Signed.e t ≠ 1 := fun h => hne ((series_tail_ex_eq_one_iff t).mp h)
  have hzm : P5Signed.e t ^ m = 1 := by
    obtain ⟨k, hk⟩ := hm; rw [← series_tail_ex_nat_mul, hk, series_tail_ex_int]
  simp_rw [series_tail_ex_nat_mul]
  rw [geom_sum_eq hz, hzm, sub_self, zero_div]

private theorem series_tail_aux_sum_moebius_dvd_eq (n q : ℕ) (hq : q ≠ 0) :
    ∑ d ∈ q.divisors, (if d ∣ n then (ArithmeticFunction.moebius d : ℂ) else 0) =
      if n.Coprime q then 1 else 0 := by
  rw [← Finset.sum_filter]
  have h1 : q.divisors.filter (fun d => d ∣ n) = (Nat.gcd n q).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hdq, _⟩, hdn⟩
      exact ⟨⟨hdn, hdq⟩, Nat.gcd_ne_zero_right hq⟩
    · rintro ⟨⟨hdn, hdq⟩, _⟩
      exact ⟨⟨hdq, hq⟩, hdn⟩
  rw [h1]
  have h2 := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd n q))
    ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h2
  have h3 : ∑ d ∈ (Nat.gcd n q).divisors, (ArithmeticFunction.moebius d : ℂ) =
      ((∑ d ∈ (Nat.gcd n q).divisors, ArithmeticFunction.moebius d : ℤ) : ℂ) := by
    push_cast
    rfl
  rw [h3, h2]
  unfold Nat.Coprime
  split_ifs <;> simp

private theorem series_tail_aux_sum_filter_dvd_range {q d : ℕ} (hd : 0 < d) (hdq : d ∣ q) (f : ℕ → ℂ) :
    ∑ n ∈ (range q).filter (fun n => d ∣ n), f n = ∑ s ∈ range (q / d), f (d * s) := by
  obtain ⟨m, rfl⟩ := hdq
  rw [Nat.mul_div_cancel_left m hd]
  refine Finset.sum_nbij' (fun n : ℕ => n / d) (fun s : ℕ => d * s) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    simp only [Finset.mem_range]
    obtain ⟨hnq, k, rfl⟩ := hn
    rw [Nat.mul_div_cancel_left k hd]
    exact Nat.lt_of_mul_lt_mul_left hnq
  · intro s hs
    simp only [Finset.mem_range] at hs
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mul_lt_mul_of_pos_left hs hd, Dvd.intro s rfl⟩
  · intro n hn
    simp only [Finset.mem_filter] at hn
    exact Nat.mul_div_cancel' hn.2
  · intro s _
    exact Nat.mul_div_cancel_left s hd
  · intro n hn
    simp only [Finset.mem_filter] at hn
    rw [Nat.mul_div_cancel' hn.2]

private theorem series_tail_aux_sum_coprime_eq_sum_divisors {q : ℕ} (hq : q ≠ 0) (f : ℕ → ℂ) :
    ∑ n ∈ (range q).filter (fun n => n.Coprime q), f n =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) * ∑ s ∈ range (q / d), f (d * s) := by
  rw [Finset.sum_filter]
  have step1 : ∀ n ∈ range q, (if n.Coprime q then f n else 0) =
      ∑ d ∈ q.divisors, (if d ∣ n then (ArithmeticFunction.moebius d : ℂ) * f n else 0) := by
    intro n _
    have h1 : ∑ d ∈ q.divisors, (if d ∣ n then (ArithmeticFunction.moebius d : ℂ) * f n else 0) =
        (∑ d ∈ q.divisors, (if d ∣ n then (ArithmeticFunction.moebius d : ℂ) else 0)) * f n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      split_ifs <;> simp
    rw [h1, series_tail_aux_sum_moebius_dvd_eq n q hq]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl step1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [Nat.mem_divisors] at hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hq)
  rw [← Finset.sum_filter, ← Finset.mul_sum, series_tail_aux_sum_filter_dvd_range hd0 hd.1 f]

private noncomputable def series_tail_cq (q : ℕ) (m : ℤ) : ℂ :=
  ∑ a ∈ (range q).filter (fun a => a.Coprime q), P5Signed.e (-((m : ℝ) * ((a : ℝ) / q)))

private noncomputable def series_tail_dvdId (m : ℤ) : ArithmeticFunction ℝ :=
  ⟨fun b => if (b : ℤ) ∣ m then (b : ℝ) else 0, by simp⟩

private theorem series_tail_dvdId_apply (m : ℤ) (b : ℕ) : series_tail_dvdId m b = if (b : ℤ) ∣ m then (b : ℝ) else 0 := rfl

private theorem series_tail_isMultiplicative_dvdId (m : ℤ) : (series_tail_dvdId m).IsMultiplicative := by
  refine ⟨by simp [series_tail_dvdId_apply], fun {a b} hab => ?_⟩
  simp only [series_tail_dvdId_apply]
  have hiff : (a : ℤ) * (b : ℤ) ∣ m ↔ (a : ℤ) ∣ m ∧ (b : ℤ) ∣ m := by
    constructor
    · intro h; exact ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩
    · rintro ⟨h1, h2⟩; exact (Nat.isCoprime_iff_coprime.mpr hab).mul_dvd h1 h2
  by_cases h1 : (a : ℤ) ∣ m <;> by_cases h2 : (b : ℤ) ∣ m <;>
    simp [Nat.cast_mul, hiff, h1, h2]

private noncomputable def series_tail_rr (m : ℤ) : ArithmeticFunction ℝ :=
  ((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) * series_tail_dvdId m

private theorem series_tail_isMultiplicative_rr (m : ℤ) : (series_tail_rr m).IsMultiplicative :=
  isMultiplicative_moebius.intCast.mul (series_tail_isMultiplicative_dvdId m)

private theorem series_tail_rr_apply (m : ℤ) (q : ℕ) :
    series_tail_rr m q = ∑ d ∈ q.divisors, ((moebius d : ℤ) : ℝ) * series_tail_dvdId m (q / d) := by
  unfold series_tail_rr
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun x y => ((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) x * series_tail_dvdId m y)]
  simp [intCoe_apply]

private theorem series_tail_cq_eq_rr {q : ℕ} (hq : 0 < q) (m : ℤ) : series_tail_cq q m = ((series_tail_rr m q : ℝ) : ℂ) := by
  unfold series_tail_cq
  rw [series_tail_aux_sum_coprime_eq_sum_divisors (by omega)
    (fun a : ℕ => P5Signed.e (-((m : ℝ) * ((a : ℝ) / q)))), series_tail_rr_apply]
  push_cast
  refine sum_congr rfl fun d hd => ?_
  congr 1
  obtain ⟨hdq, -⟩ := Nat.mem_divisors.mp hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hde : q = d * (q / d) := (Nat.mul_div_cancel' hdq).symm
  set e := q / d with he
  have he0 : 0 < e := Nat.div_pos (Nat.le_of_dvd hq hdq) hd0
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have heR : (0 : ℝ) < e := by exact_mod_cast he0
  have hfun : ∀ s : ℕ, P5Signed.e (-((m : ℝ) * ((d : ℝ) * (s : ℝ) / q))) =
      P5Signed.e ((s : ℝ) * (-(m : ℝ) / e)) := by
    intro s; congr 1; rw [hde]; push_cast; field_simp
  simp_rw [hfun]
  rw [series_tail_dvdId_apply]
  split_ifs with hdiv
  · obtain ⟨k, hk⟩ := hdiv
    have h1 : ∀ s : ℕ, P5Signed.e ((s : ℝ) * (-(m : ℝ) / e)) = 1 := by
      intro s
      rw [show (s : ℝ) * (-(m : ℝ) / e) = ((-(s * k) : ℤ) : ℝ) by
        rw [hk]; push_cast; field_simp]
      exact series_tail_ex_int _
    simp [h1]
  · rw [series_tail_geom_ex_zero e _ ⟨-m, by field_simp; push_cast; ring⟩ ?_]
    · simp
    · rintro ⟨k, hk⟩
      apply hdiv
      refine ⟨-k, ?_⟩
      have : (m : ℝ) = (e : ℝ) * (-(k : ℝ)) := by
        field_simp at hk; linarith
      exact_mod_cast this

private noncomputable def series_tail_gS (m : ℤ) : ArithmeticFunction ℝ :=
  ⟨fun q => ((moebius q : ℤ) : ℝ) ^ 2 * series_tail_rr m q / (q.totient : ℝ) ^ 2, by simp⟩

private theorem series_tail_gS_apply (m : ℤ) (q : ℕ) :
    series_tail_gS m q = ((moebius q : ℤ) : ℝ) ^ 2 * series_tail_rr m q / (q.totient : ℝ) ^ 2 := rfl

private theorem series_tail_isMultiplicative_gS (m : ℤ) : (series_tail_gS m).IsMultiplicative := by
  refine ⟨by simp [series_tail_gS_apply, (series_tail_isMultiplicative_rr m).map_one], fun {a b} hab => ?_⟩
  simp only [series_tail_gS_apply]
  rw [isMultiplicative_moebius.map_mul_of_coprime hab,
    (series_tail_isMultiplicative_rr m).map_mul_of_coprime hab, Nat.totient_mul hab]
  push_cast; ring

private theorem series_tail_cutoff_eq (n Q : ℕ) : cutoffSum n Q = ∑ q ∈ Icc 1 Q, series_tail_gS n q := by
  unfold cutoffSum den
  have hq (q : ℕ) (hq : 0 < q) : coeff n q = ((series_tail_gS n q : ℝ) : ℂ) := by
    unfold coeff num
    have h := series_tail_cq_eq_rr hq (n : ℤ)
    simp only [series_tail_cq, Int.cast_natCast, ← neg_mul] at h
    rw [h, series_tail_gS_apply, mq]
    push_cast
    ring
  rw [show (∑ q ∈ Icc 1 Q, coeff n q) = ((∑ q ∈ Icc 1 Q, series_tail_gS n q : ℝ) : ℂ) by
    push_cast; exact sum_congr rfl fun q h => hq q (mem_Icc.mp h).1]
  rfl

private theorem series_tail_gS_prime (m : ℤ) {p : ℕ} (hp : p.Prime) :
    series_tail_gS m p = (if (p : ℤ) ∣ m then ((p : ℝ) - 1) else -1) / ((p : ℝ) - 1) ^ 2 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have h1 : series_tail_dvdId m 1 = 1 := by simp [series_tail_dvdId_apply]
  rw [series_tail_gS_apply, moebius_apply_prime hp, Nat.totient_prime hp, series_tail_rr_apply, Nat.Prime.sum_divisors hp,
    Nat.div_self hp.pos, Nat.div_one, moebius_apply_prime hp, moebius_apply_one, h1, series_tail_dvdId_apply,
    Nat.cast_sub hp.one_lt.le]
  split_ifs with h <;> push_cast <;> ring

private def series_tail_primesTo (Q : ℕ) : Finset ℕ := (range (Q + 1)).filter Nat.Prime

private theorem series_tail_squarefree_prod_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Squarefree (∏ p ∈ P, p) := by
  classical
  induction P using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [prod_insert ha, Nat.squarefree_mul_iff]
      have hpa := hP a (mem_insert_self a s)
      refine ⟨Nat.Coprime.prod_right fun i hi => ?_, hpa.prime.squarefree,
        ih fun p hp => hP p (mem_insert_of_mem hp)⟩
      exact (Nat.coprime_primes hpa (hP i (mem_insert_of_mem hi))).mpr
        (fun h => ha (h ▸ hi))

private theorem series_tail_euler_sum (Q : ℕ) (f : ArithmeticFunction ℝ) (hf : f.IsMultiplicative) :
    ∑ d ∈ (∏ p ∈ series_tail_primesTo Q, p).divisors, f d = ∏ p ∈ series_tail_primesTo Q, (1 + f p) := by
  have hP : ∀ p ∈ series_tail_primesTo Q, p.Prime := fun p hp => (mem_filter.mp hp).2
  rw [← hf.prodPrimeFactors_one_add_of_squarefree (series_tail_squarefree_prod_primes _ hP),
    Nat.primeFactors_prod hP]

private theorem series_tail_prod_primesTo_ne_zero (Q : ℕ) : ∏ p ∈ series_tail_primesTo Q, p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp => (mem_filter.mp hp).2.ne_zero

private theorem series_tail_trunc_eq (m : ℤ) (Q T : ℕ) (hQT : Q ≤ T) :
    ∑ q ∈ Icc 1 Q, series_tail_gS m q =
      ∑ d ∈ (∏ p ∈ series_tail_primesTo T, p).divisors.filter (· ≤ Q), series_tail_gS m d := by
  symm
  refine Finset.sum_subset (fun d hd => ?_) (fun x hx hnot => ?_)
  · obtain ⟨hdiv, hle⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdiv, hle⟩
  · obtain ⟨hx1, hxQ⟩ := mem_Icc.mp hx
    by_contra hne
    apply hnot
    have hsq : Squarefree x := by
      by_contra hns
      apply hne
      rw [series_tail_gS_apply, moebius_eq_zero_of_not_squarefree hns]; simp
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, series_tail_prod_primesTo_ne_zero T⟩, hxQ⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpx : p ≤ x := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hpp⟩

private theorem series_tail_subset_image_add_three (T : Finset ℕ) (hT : ∀ p ∈ T, 3 ≤ p) :
    T ⊆ (range (T.sup id + 1)).image (fun i => i + 3) := by
  intro p hp
  have hle : p ≤ T.sup id := Finset.le_sup (f := id) hp
  exact mem_image.mpr ⟨p - 3, mem_range.mpr (by omega), by have := hT p hp; omega⟩

private noncomputable def series_tail_gSq (m : ℤ) : ArithmeticFunction ℝ :=
  ⟨fun d => |series_tail_gS m d| * Real.sqrt d, by simp⟩

private theorem series_tail_isMultiplicative_gSq (m : ℤ) : (series_tail_gSq m).IsMultiplicative := by
  refine ⟨?_, fun {a b} hab => ?_⟩
  · show |series_tail_gS m 1| * Real.sqrt ((1 : ℕ) : ℝ) = 1
    rw [(series_tail_isMultiplicative_gS m).map_one]; simp
  · show |series_tail_gS m (a * b)| * Real.sqrt ((a * b : ℕ) : ℝ) =
      (|series_tail_gS m a| * Real.sqrt (a : ℝ)) * (|series_tail_gS m b| * Real.sqrt (b : ℝ))
    rw [(series_tail_isMultiplicative_gS m).map_mul_of_coprime hab, abs_mul, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg _)]
    ring
private theorem series_tail_sqrt_le_two_mul {x : ℝ} (hx : 2 ≤ x) : Real.sqrt x ≤ 2 * (x - 1) := by
  have h1 : Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  rw [Real.sqrt_sq (by linarith)] at h1
  linarith

private theorem series_tail_term_le_telescope {x : ℝ} (hx : 3 ≤ x) :
    Real.sqrt x / (x - 1) ^ 2 ≤
      2 * Real.sqrt 2 * (1 / Real.sqrt (x - 2) - 1 / Real.sqrt (x - 1)) := by
  set a := Real.sqrt (x - 2) with ha
  set b := Real.sqrt (x - 1) with hb
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb0 : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have ha2 : a ^ 2 = x - 2 := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = x - 1 := Real.sq_sqrt (by linarith)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have hc : Real.sqrt x ≤ Real.sqrt 2 * b := by
    rw [hb, ← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
  have h1 : (b - a) * (b + a) = 1 := by nlinarith
  have h2 : a * b * (a + b) ≤ 2 * b ^ 3 := by nlinarith [mul_le_mul hab hab ha0.le hb0.le]
  have key : a * b ≤ (b - a) * (2 * b ^ 3) := by
    calc a * b = a * b * ((b - a) * (b + a)) := by rw [h1, mul_one]
      _ = (a * b * (a + b)) * (b - a) := by ring
      _ ≤ (2 * b ^ 3) * (b - a) := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = (b - a) * (2 * b ^ 3) := by ring
  have hinv : 1 / (2 * b ^ 3) ≤ 1 / a - 1 / b := by
    rw [div_sub_div _ _ ha0.ne' hb0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hx1 : (x - 1) ^ 2 = b ^ 4 := by rw [← hb2]; ring
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  calc Real.sqrt x / (x - 1) ^ 2 ≤ Real.sqrt 2 * b / b ^ 4 := by
        rw [hx1]; gcongr
    _ = 2 * Real.sqrt 2 * (1 / (2 * b ^ 3)) := by field_simp
    _ ≤ 2 * Real.sqrt 2 * (1 / a - 1 / b) := by gcongr

private theorem series_tail_sum_sqrt_div_le (T : Finset ℕ) (hT : ∀ p ∈ T, 3 ≤ p) :
    ∑ p ∈ T, Real.sqrt p / ((p : ℝ) - 1) ^ 2 ≤ 3 := by
  set n := T.sup id + 1
  have hsub := series_tail_subset_image_add_three T hT
  set τ : ℕ → ℝ := fun p => 2 * Real.sqrt 2 *
    (1 / Real.sqrt ((p : ℝ) - 2) - 1 / Real.sqrt ((p : ℝ) - 1)) with hτ
  have hτ0 : ∀ x : ℕ, x ∈ (range n).image (fun i => i + 3) → 0 ≤ τ x := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hle : Real.sqrt (((i + 3 : ℕ) : ℝ) - 2) ≤ Real.sqrt (((i + 3 : ℕ) : ℝ) - 1) :=
      Real.sqrt_le_sqrt (by linarith)
    have hp : 0 < Real.sqrt (((i + 3 : ℕ) : ℝ) - 2) := Real.sqrt_pos.mpr (by push_cast; linarith)
    have : 1 / Real.sqrt (((i + 3 : ℕ) : ℝ) - 1) ≤ 1 / Real.sqrt (((i + 3 : ℕ) : ℝ) - 2) :=
      one_div_le_one_div_of_le hp hle
    simp only [hτ]
    have := Real.sqrt_nonneg 2
    nlinarith
  have hsumU : ∑ x ∈ (range n).image (fun i => i + 3), τ x = 2 * Real.sqrt 2 *
      (1 - 1 / Real.sqrt ((n : ℝ) + 1)) := by
    rw [sum_image (fun a _ b _ h => Nat.add_right_cancel h)]
    have : ∀ i ∈ range n, τ (i + 3) =
        2 * Real.sqrt 2 * ((fun j : ℕ => 1 / Real.sqrt ((j : ℝ) + 1)) i -
          (fun j : ℕ => 1 / Real.sqrt ((j : ℝ) + 1)) (i + 1)) := by
      intro i _; simp only [hτ]; push_cast; ring_nf
    rw [sum_congr rfl this, ← mul_sum, sum_range_sub']
    simp
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hlast : 0 ≤ 1 / Real.sqrt ((n : ℝ) + 1) := by positivity
  calc ∑ p ∈ T, Real.sqrt p / ((p : ℝ) - 1) ^ 2 ≤ ∑ p ∈ T, τ p :=
        sum_le_sum fun p hp => series_tail_term_le_telescope (by exact_mod_cast hT p hp)
    _ ≤ ∑ x ∈ (range n).image (fun i => i + 3), τ x := sum_le_sum_of_subset_of_nonneg hsub
        fun x hx _ => hτ0 x hx
    _ = 2 * Real.sqrt 2 * (1 - 1 / Real.sqrt ((n : ℝ) + 1)) := hsumU
    _ ≤ 3 := by nlinarith [Real.sqrt_nonneg 2]

private noncomputable def series_tail_omegaQ (Q : ℕ) (m : ℤ) : ℕ := ((series_tail_primesTo Q).filter fun p : ℕ => (p : ℤ) ∣ m).card

private theorem series_tail_exp_three_lt : Real.exp 3 < 21 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith [pow_lt_pow_left₀ h h0.le (by norm_num : (3 : ℕ) ≠ 0)]

private theorem series_tail_rankin_prod_le (m : ℤ) (hm : Even m) (Q : ℕ) :
    ∏ p ∈ series_tail_primesTo Q, (1 + |series_tail_gS m p| * Real.sqrt p) ≤ 21 * 3 ^ series_tail_omegaQ Q m := by
  have h2m : (2 : ℤ) ∣ m := even_iff_two_dvd.mp hm
  rw [← prod_filter_mul_prod_filter_not (series_tail_primesTo Q) (fun p : ℕ => (p : ℤ) ∣ m)]
  have hA : ∏ p ∈ (series_tail_primesTo Q).filter (fun p : ℕ => (p : ℤ) ∣ m), (1 + |series_tail_gS m p| * Real.sqrt p) ≤
      3 ^ series_tail_omegaQ Q m := by
    rw [series_tail_omegaQ, ← prod_const]
    refine prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
    obtain ⟨hpP, hdiv⟩ := mem_filter.mp hp
    have hpr := (mem_filter.mp hpP).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    rw [series_tail_gS_prime m hpr, ite_eq_left hdiv]
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have e : ((p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 = 1 / ((p : ℝ) - 1) := by field_simp
    rw [e, abs_of_pos (by positivity)]
    have hs := series_tail_sqrt_le_two_mul hp2
    have : 1 / ((p : ℝ) - 1) * Real.sqrt p ≤ 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hp1]; linarith
    linarith
  have hB : ∏ p ∈ (series_tail_primesTo Q).filter (fun p : ℕ => ¬ (p : ℤ) ∣ m), (1 + |series_tail_gS m p| * Real.sqrt p) ≤
      21 := by
    set T := (series_tail_primesTo Q).filter (fun p : ℕ => ¬ (p : ℤ) ∣ m)
    have hT : ∀ p ∈ T, 3 ≤ p := by
      intro p hp
      obtain ⟨hpP, hndiv⟩ := mem_filter.mp hp
      have hpr := (mem_filter.mp hpP).2
      have hne : p ≠ 2 := by rintro rfl; exact hndiv (by exact_mod_cast h2m)
      have := hpr.two_le; omega
    have hterm : ∀ p ∈ T, 1 + |series_tail_gS m p| * Real.sqrt p ≤
        Real.exp (Real.sqrt p / ((p : ℝ) - 1) ^ 2) := by
      intro p hp
      obtain ⟨hpP, hndiv⟩ := mem_filter.mp hp
      have hpr := (mem_filter.mp hpP).2
      rw [series_tail_gS_prime m hpr, ite_eq_right hndiv, abs_div, abs_neg, abs_one,
        abs_of_pos (by have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hT p hp
                       nlinarith)]
      have := Real.add_one_le_exp (Real.sqrt p / ((p : ℝ) - 1) ^ 2)
      rw [show 1 / ((p : ℝ) - 1) ^ 2 * Real.sqrt p = Real.sqrt p / ((p : ℝ) - 1) ^ 2 by ring]
      linarith
    calc _ ≤ ∏ p ∈ T, Real.exp (Real.sqrt p / ((p : ℝ) - 1) ^ 2) :=
          prod_le_prod₀ (fun p _ => by positivity) hterm
      _ = Real.exp (∑ p ∈ T, Real.sqrt p / ((p : ℝ) - 1) ^ 2) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp 3 := Real.exp_le_exp.mpr (series_tail_sum_sqrt_div_le T hT)
      _ ≤ 21 := series_tail_exp_three_lt.le
  have hA0 : 0 ≤ ∏ p ∈ (series_tail_primesTo Q).filter (fun p : ℕ => (p : ℤ) ∣ m),
      (1 + |series_tail_gS m p| * Real.sqrt p) := prod_nonneg fun p _ => by positivity
  have hB0 : 0 ≤ ∏ p ∈ (series_tail_primesTo Q).filter (fun p : ℕ => ¬ (p : ℤ) ∣ m),
      (1 + |series_tail_gS m p| * Real.sqrt p) := prod_nonneg fun p _ => by positivity
  calc _ ≤ 3 ^ series_tail_omegaQ Q m * 21 := mul_le_mul hA hB hB0 (by positivity)
    _ = 21 * 3 ^ series_tail_omegaQ Q m := by ring

-- Separate the denominator cutoff Q from the prime cutoff T of the finite product.
private theorem series_tail_finite (n Q T : ℕ) (he : Even n) (hQ : 0 < Q) (hQT : Q ≤ T) :
    |cutoffSum n Q - ∏ p ∈ series_tail_primesTo T, (1 + series_tail_gS n p)| ≤
      21 * 3 ^ series_tail_omegaQ T n / Real.sqrt Q := by
  let D := (∏ p ∈ series_tail_primesTo T, p).divisors
  have hcut : cutoffSum n Q = ∑ d ∈ D.filter (· ≤ Q), series_tail_gS n d :=
    (series_tail_cutoff_eq n Q).trans (series_tail_trunc_eq n Q T hQT)
  have hfull := series_tail_euler_sum T _ (series_tail_isMultiplicative_gS n)
  have hsplit := sum_filter_add_sum_filter_not D (· ≤ Q) (fun d => series_tail_gS n d)
  rw [hcut, ← hfull]
  change |(∑ d ∈ D.filter (· ≤ Q), series_tail_gS n d) - ∑ d ∈ D, series_tail_gS n d| ≤ _
  rw [← hsplit, sub_add_cancel_left, abs_neg]
  have hQ0 : 0 < Real.sqrt Q := Real.sqrt_pos.mpr (by exact_mod_cast hQ)
  apply (le_div_iff₀ hQ0).mpr
  calc
    _ ≤ (∑ d ∈ D.filter (fun d => ¬ d ≤ Q), |series_tail_gS n d|) * Real.sqrt Q :=
      mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hQ0.le
    _ = ∑ d ∈ D.filter (fun d => ¬ d ≤ Q), |series_tail_gS n d| * Real.sqrt Q := sum_mul _ _ _
    _ ≤ ∑ d ∈ D.filter (fun d => ¬ d ≤ Q), series_tail_gSq n d := by
      refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (abs_nonneg _)
      exact_mod_cast (lt_of_not_ge (mem_filter.mp hd).2).le
    _ ≤ ∑ d ∈ D, series_tail_gSq n d := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d _ _ => ?_
      change 0 ≤ |series_tail_gS n d| * Real.sqrt d
      positivity
    _ = ∏ p ∈ series_tail_primesTo T, (1 + |series_tail_gS n p| * Real.sqrt p) :=
      series_tail_euler_sum T _ (series_tail_isMultiplicative_gSq n)
    _ ≤ _ := series_tail_rankin_prod_le n (by exact_mod_cast he) T

private theorem series_tail_growth :
    ∃ A : ℝ, 0 < A ∧ ∀ n T : ℕ, 0 < n →
      (3 : ℝ) ^ series_tail_omegaQ T n ≤ A * (n : ℝ) ^ (1 / 64 : ℝ) := by
  let K : ℕ := 3 ^ 64
  refine ⟨3 ^ K, by positivity, ?_⟩
  intro n T hn
  let P := (series_tail_primesTo T).filter fun p : ℕ => (p : ℤ) ∣ (n : ℤ)
  let L := P.filter fun p => ¬ p < K
  have hP : P ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hpr, hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hpr).2, by exact_mod_cast hd, hn.ne'⟩
  have hL : L ⊆ n.primeFactors := (filter_subset _ _).trans hP
  have hlarge : (3 ^ 64 : ℕ) ^ L.card ≤ n := by
    calc
      _ = ∏ _p ∈ L, K := by rw [prod_const]
      _ ≤ ∏ p ∈ L, p := prod_le_prod fun p hp => le_of_not_gt (mem_filter.mp hp).2
      _ ≤ n := Nat.le_of_dvd hn ((Finset.prod_dvd_prod_of_subset _ _ _ hL).trans n.prod_primeFactors_dvd)
  have hreal : ((3 : ℝ) ^ L.card) ^ 64 ≤ (n : ℝ) := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact_mod_cast hlarge
  have hroot : (3 : ℝ) ^ L.card ≤ (n : ℝ) ^ (1 / 64 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hreal (by norm_num : (0 : ℝ) ≤ 1 / 64)
    rw [← Real.rpow_natCast_mul (by positivity)] at h
    norm_num at h
    exact h
  have hsmall : (P.filter (· < K)).card ≤ K := by
    calc
      _ ≤ (range K).card := card_le_card fun p hp => mem_range.mpr (mem_filter.mp hp).2
      _ = K := card_range _
  have hcard : (P.filter (· < K)).card + L.card = P.card := card_filter_add_card_filter_not _
  change (3 : ℝ) ^ P.card ≤ _
  rw [← hcard, pow_add]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hsmall) hroot (by positivity) (by positivity)

private theorem series_tail_factor (n p : ℕ) (hn : 0 < n) (he : Even n) :
    (if p.Prime then 1 + series_tail_gS n p else 1) =
      (if p = 2 then 2 else 1) * twin p *
        (if p ∈ n.primeFactors.filter (2 < ·) then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
  by_cases hp : p.Prime
  · rw [ite_eq_left hp, series_tail_gS_prime n hp]
    by_cases h2 : p = 2
    · subst p
      have hd : ((2 : ℕ) : ℤ) ∣ (n : ℤ) := by exact_mod_cast (even_iff_two_dvd.mp he)
      rw [ite_eq_left hd]
      norm_num [twin]
    have hodd : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm h2)
    have hx : (2 : ℝ) < p := by exact_mod_cast hodd
    have ha : (p : ℝ) - 1 ≠ 0 := by linarith
    have hb : (p : ℝ) - 2 ≠ 0 := by linarith
    by_cases hd : p ∣ n
    · have hz : (p : ℤ) ∣ (n : ℤ) := by exact_mod_cast hd
      simp [hp, h2, hodd, twin, Nat.mem_primeFactors, hd, hz, hn.ne']
      field_simp
      ring
    · have hz : ¬ (p : ℤ) ∣ (n : ℤ) := by exact_mod_cast hd
      simp [hp, h2, hodd, twin, Nat.mem_primeFactors, hd, hz]
      ring
  · have h2 : p ≠ 2 := fun h => hp (h ▸ Nat.prime_two)
    simp [hp, twin, h2, Nat.mem_primeFactors]

private theorem series_tail_product_limit (n : ℕ) (hn : 2 ≤ n) (he : Even n) :
    Tendsto (fun T => ∏ p ∈ series_tail_primesTo T, (1 + series_tail_gS n p)) atTop (𝓝 (ss n)) := by
  let B := n.primeFactors.filter (2 < ·)
  let H := fun p : ℕ => ((p : ℝ) - 1) / ((p : ℝ) - 2)
  have ht := ProductProof.twin_convergence.1.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun T : ℕ => 2 * (∏ p ∈ range (T+1), twin p) * ∏ p ∈ B, H p)
      atTop (𝓝 (ss n)) :=
    (tendsto_const_nhds.mul ht).mul tendsto_const_nhds
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop n] with T hT
  have hB : (range (T+1)).filter (· ∈ B) = B := by
    ext p
    simp only [mem_filter, mem_range, and_iff_right_iff_imp]
    intro hp
    have hdiv := Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1
    have := Nat.le_of_dvd (by omega : 0 < n) hdiv
    omega
  have htwo : 2 ∈ range (T+1) := mem_range.mpr (by omega)
  symm
  unfold series_tail_primesTo
  rw [prod_filter]
  simp_rw [series_tail_factor n _ (by omega) he]
  change (∏ p ∈ range (T+1), (if p = 2 then (2 : ℝ) else 1) * twin p *
    (if p ∈ B then H p else 1)) = _
  rw [prod_mul_distrib, prod_mul_distrib, prod_ite_eq', ite_eq_left htwo,
    ← prod_filter, hB]

private theorem series_tail_bound (n Q : ℕ) (hn : 2 ≤ n) (he : Even n) (hQ : 0 < Q)
    (A : ℝ) (hA : ∀ T, (3 : ℝ) ^ series_tail_omegaQ T n ≤ A * (n : ℝ) ^ (1 / 64 : ℝ)) :
    |cutoffSum n Q - ss n| ≤ 21 * (A * (n : ℝ) ^ (1 / 64 : ℝ)) / Real.sqrt Q := by
  apply le_of_tendsto ((tendsto_const_nhds.sub (series_tail_product_limit n hn he)).abs)
  filter_upwards [eventually_ge_atTop Q] with T hT
  apply (series_tail_finite n Q T he hQ hT).trans
  gcongr
  exact hA T

theorem series_tail_proved : SeriesTail := by
  obtain ⟨A, hA, hg⟩ := series_tail_growth
  refine ⟨21 * A * 128 ^ 2, by positivity, 2, ?_⟩
  intro n hn he Q u hw
  have hnpos : 0 < n := by omega
  obtain ⟨h16, _, _, _⟩ := hw
  have hQ : 0 < Q := by
    by_contra! h
    have : Q = 0 := by omega
    simp [this] at h16
    omega
  have hs := series_tail_bound n Q hn he hQ A (fun T => hg n T hnpos)
  have hR : 0 < (n : ℝ) := by exact_mod_cast hnpos
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr (by exact_mod_cast hQ)
  have hx : (n : ℝ) ^ (1 / 32 : ℝ) ≤ Real.sqrt Q := by
    have h := Real.rpow_le_rpow hR.le (by exact_mod_cast h16 : (n : ℝ) ≤ (Q : ℝ) ^ 16)
      (by norm_num : (0 : ℝ) ≤ 1 / 32)
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg Q)] at h
    rw [Real.sqrt_eq_rpow]
    norm_num at h ⊢
    exact h
  have hlog2 : (Real.log (n : ℝ)) ^ 2 ≤ 128 ^ 2 * (n : ℝ) ^ (1 / 64 : ℝ) := by
    have hl := Real.log_le_rpow_div hR.le (by norm_num : (0 : ℝ) < 1 / 128)
    calc
      _ ≤ ((n : ℝ) ^ (1 / 128 : ℝ) / (1/128)) ^ 2 := pow_le_pow_left₀ hlog.le hl _
      _ = _ := by rw [div_pow, ← Real.rpow_mul_natCast hR.le]; norm_num; ring
  have hbudget : (n : ℝ) ^ (1 / 64 : ℝ) * Real.log (n : ℝ) ^ 2 ≤ 128 ^ 2 * Real.sqrt Q := by
    calc
      _ ≤ (n : ℝ) ^ (1 / 64 : ℝ) * (128 ^ 2 * (n : ℝ) ^ (1 / 64 : ℝ)) := by gcongr
      _ = 128 ^ 2 * (n : ℝ) ^ (1 / 32 : ℝ) := by
        rw [mul_left_comm, ← Real.rpow_add hR]; norm_num
      _ ≤ _ := by gcongr
  have hfinal : |cutoffSum n Q - ss n| ≤ 21 * A * 128 ^ 2 / Real.log (n : ℝ) ^ 2 := by
    refine hs.trans ((div_le_div_iff₀ hsQ (sq_pos_of_pos hlog)).mpr ?_)
    calc
      _ = 21 * A * ((n : ℝ) ^ (1 / 64 : ℝ) * Real.log (n : ℝ) ^ 2) := by ring
      _ ≤ 21 * A * (128 ^ 2 * Real.sqrt Q) := by gcongr
      _ = _ := by ring
  change |(n : ℝ) * cutoffSum n Q - n * ss n| ≤ _ * rate n
  rw [← mul_sub, abs_mul, abs_of_pos hR, rate]
  calc
    _ ≤ (n : ℝ) * (21 * A * 128 ^ 2 / Real.log (n : ℝ) ^ 2) := by gcongr
    _ = _ := by ring

end P5Signed
-- END series_tail

namespace P5Signed

theorem signed_result :
    (∀ n : ℕ, 4 ≤ n → Even n → Miss n →
      ∀ Q : ℕ, ∀ u : ℝ, minor n Q u = -major n Q u) ∧
    Multipliable twin ∧ ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n →
      1 ≤ ss n ∧ ∀ Q : ℕ, n ≤ Q^16 → Q^12 ≤ n → ∀ u : ℝ, 1/2 ≤ u → u ≤ 2 →
        |minor n Q u - (R n - n * ss n)| ≤ C*n/(Real.log n)^2 ∧
        (Miss n → |minor n Q u + n * ss n| ≤ C*n/(Real.log n)^2) := by
  obtain ⟨hsplit, hzero⟩ := (by solve_by_elim [split_proved] : Split)
  obtain ⟨htwin, _, hlower⟩ := (by solve_by_elim [product_proved] : ProductBound)
  refine ⟨?_, htwin, ?_⟩
  · intro n _ _ hm Q u
    linarith only [hsplit n Q u, hzero n hm]
  obtain ⟨Ng, hg⟩ := (by solve_by_elim [geometry_proved] : Geometry)
  obtain ⟨B, hB, Nb, hb⟩ := (by solve_by_elim [prime_model_proved] : PrimeModel)
  obtain ⟨K, hK, Nk, hk⟩ := (by solve_by_elim [completion_proved] : Completion)
  obtain ⟨T, hT, Nt, ht⟩ := (by solve_by_elim [series_tail_proved] : SeriesTail)
  refine ⟨B + K + T, by positivity, max (max Ng Nb) (max Nk Nt), ?_⟩
  intro n hn he
  refine ⟨hlower n, ?_⟩
  intro Q h16 h12 u hhalf htwo
  have hw : Window n Q u := ⟨h16, h12, hhalf, htwo⟩
  have g := hg n (by omega) he Q u hw
  have b := abs_le.mp (hb n (by omega) he Q u hw)
  have k := abs_le.mp (hk n (by omega) he Q u hw)
  have t := abs_le.mp (ht n (by omega) he Q u hw)
  have h : |minor n Q u - (R n - n * ss n)| ≤ (B + K + T) * rate n := by
    rw [add_mul, add_mul]
    apply abs_le.mpr
    constructor <;> linarith only [g, hsplit n Q u, b.1, b.2, k.1, k.2, t.1, t.2]
  rw [rate, ← mul_div_assoc] at h
  refine ⟨h, ?_⟩
  intro hm
  simpa only [hzero n hm, zero_sub, sub_neg_eq_add] using h

end P5Signed

theorem Conjectures.Goldbach.RedTeamBCircleSignedMiss : (by
  classical
  exact
    let w := fun k : ℕ => if k.Prime then Real.log k else 0
    let e := fun x : ℝ => Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)
    let S := fun (n : ℕ) (t : ℝ) => ∑ k ∈ Finset.range (n+1), (w k : ℂ) * e (k*t)
    let A := fun (n Q : ℕ) (r : ℕ → ℕ → ℝ) => {t : ℝ | ∃ q a : ℕ,
      1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧ |t - (a:ℝ)/q| ≤ r q a * Q / ((q:ℝ)*n)}
    let R := fun n : ℕ => ∑ k ∈ Finset.range (n+1), w k * w (n-k)
    let twin := fun p : ℕ => if p.Prime ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let ss := fun n : ℕ => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ n.primeFactors.filter (2 < ·), (((p:ℝ)-1)/((p:ℝ)-2))
    let minor := fun (n Q : ℕ) (u : ℝ) =>
      (intervalIntegral ((A n Q (fun _ _ => u))ᶜ.indicator
        (fun t => (S n t)^2 * e (-(n:ℝ)*t))) (0:ℝ) 1 MeasureTheory.volume).re
    let major := fun (n Q : ℕ) (u : ℝ) =>
      (intervalIntegral ((A n Q (fun _ _ => u)).indicator
        (fun t => (S n t)^2 * e (-(n:ℝ)*t))) (0:ℝ) 1 MeasureTheory.volume).re
    (∀ n : ℕ, 4 ≤ n → Even n → (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n) →
      ∀ Q : ℕ, ∀ u : ℝ, minor n Q u = -major n Q u) ∧
    Multipliable twin ∧ ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n →
      1 ≤ ss n ∧ ∀ Q : ℕ, n ≤ Q^16 → Q^12 ≤ n → ∀ u : ℝ, 1/2 ≤ u → u ≤ 2 →
        |minor n Q u - (R n - n * ss n)| ≤ C*n/(Real.log n)^2 ∧
        ((¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n) →
          |minor n Q u + n * ss n| ≤ C*n/(Real.log n)^2)) := by
  apply P5Signed.signed_result
  all_goals assumption
