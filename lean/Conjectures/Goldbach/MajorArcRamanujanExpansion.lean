import Mathlib
import Conjectures.Goldbach.MajorArcTotalExpansion
import Conjectures.Goldbach.RamanujanSumBounds

/-!
# The major-arc integral after the sum over the numerators

`Conjectures.Goldbach.MajorArcTotalExpansion` writes the major-arc integral `majorU n u` as
a finite sum, over the denominators `q` up to `Q n` and the reduced numerators `a`, of the
residue-class model on each rational arc. This module carries out the sum over the
numerators `a`: the phases `E (r a / q) E (s a / q) E (-n a / q)` of a model term combine
into `E ((r + s - n) a / q)`, and summing over the reduced numerators turns them into
Ramanujan sums. The result is the classical major-arc form, in which every denominator
`q ≥ 2` contributes one integral over the symmetric window `|β| ≤ Q n / (q * n)` of

`ramModel n q u β = ∑ r < q, ∑ s < q, cRZ q (r + s - n) * Sres r β * Sres s β * E (-n β)`,

while the denominator `q = 1` contributes the principal arc, the integral of the integrand
over the symmetric window `|β| ≤ Q n / n`.

The reusable statements live in `Conjectures.Goldbach.MajorArcRamanujanExpansion_aux`:

* `cRZ`: the Ramanujan sum with an integer frequency; `cRZ_ofNat`, `cRZ_neg`,
  `cRZ_neg_nat` identify it with `cR` of `RamanujanSumBasics`, and `norm_cRZ_le`,
  `norm_cRZ_le_gcd` bound it.
* `ramModel`, `principalWindow`: the model of one denominator and the principal arc.
* `sum_resIntegrand_eq_ramModel`: the sum over the reduced numerators of the residue model
  is `ramModel`.
* `ramModel_eq_sum_S_sq`: `ramModel` is the sum over the reduced numerators of the squared
  exponential sum at `a / q + β` with the arc phase, which is the form produced by the
  circle method.
* `ramModel_diag`: the split of `ramModel` into the diagonal `r = s`, where the arithmetic
  factor is the Ramanujan sum at `2 * r - n`, and the off-diagonal part `r ≠ s`.
* `majorU_eq_ramanujan`: the major-arc integral as the principal window plus the Ramanujan
  models of the denominators `2 ≤ q ≤ Q n`.
* `norm_ramModel_le`, `norm_ramModel_le_gcd`, `norm_ramModel_le_mass`,
  `norm_majorU_le_ramanujan`: the bounds that follow, the last one for the whole
  major-arc integral.

Two facts are used about the arcs. For `2 ≤ q` and `Q n < n` every arc with denominator
`q` lies inside the unit interval, so its local window is exactly `[-Q n / (q * n), Q n / (q * n)]`
(`arcLo1_eq_arcLo`, `arcHi1_eq_arcHi`); this is what makes the sum over `a` collapse into
one integral. For `q = 1` the two arcs around `0` and `1` are clipped, and the periodicity
of the integrand (`fU_add_one`) glues them into the symmetric window around the integers.

Caveat. This module performs exact algebra only. The Ramanujan sums `cRZ q (r + s - n)` are
not evaluated further, and no approximation of the class sums `Sres` by a local density is
made, so the singular series does not appear here; the diagonal and off-diagonal bounds
below are triangle inequalities and prove no cancellation.
-/

open MeasureTheory
open Conjectures.Goldbach.MajorArcResidueSplit_aux (E S Sres)
open Conjectures.Goldbach.WeightArcSplit_aux (Q fU majorU)
open Conjectures.Goldbach.MajorArcLocalModel_aux (arcLo arcHi arcLo1 arcHi1 redRange)
open Conjectures.Goldbach.MajorArcTotalExpansion_aux (resIntegrand classMass)
open Conjectures.Goldbach.RamanujanSumBasics_aux (cR filter_coprime_Icc_eq_range)

namespace Conjectures.Goldbach.MajorArcRamanujanExpansion_aux

/-- The Ramanujan sum with an integer frequency, over the reduced numerators of
`Finset.range q`. -/
noncomputable def cRZ (q : ℕ) (k : ℤ) : ℂ :=
  Finset.sum ((Finset.range q).filter (fun a => Nat.Coprime a q))
    (fun a => E ((k : ℝ) * (a : ℝ) / (q : ℝ)))

/-- The model of the major arcs with denominator `q`, after the sum over the reduced
numerators. -/
noncomputable def ramModel (n q : ℕ) (u : ℕ → ℝ) (β : ℝ) : ℂ :=
  ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
    cRZ q ((r : ℤ) + (s : ℤ) - (n : ℤ)) *
      (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β))

/-- The principal arc: the integral of the integrand over the symmetric window of half
width `Q n / n` around the integers. -/
noncomputable def principalWindow (n : ℕ) (u : ℕ → ℝ) : ℂ :=
  intervalIntegral (fU n u) (-(Q n : ℝ) / (n : ℝ)) ((Q n : ℝ) / (n : ℝ)) volume

/-- At a natural frequency the integer Ramanujan sum is the usual one. -/
lemma cRZ_ofNat (q k : ℕ) (hq : 2 ≤ q) : cRZ q (k : ℤ) = cR q k := by
  unfold cRZ cR
  rw [filter_coprime_Icc_eq_range q hq]
  refine Finset.sum_congr rfl fun a _ => ?_
  have harg : ((k : ℤ) : ℝ) * (a : ℝ) / (q : ℝ) = (a : ℝ) * (k : ℝ) / (q : ℝ) := by
    push_cast
    ring
  rw [harg]
  rfl

lemma continuous_E : Continuous E := by
  unfold E
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)

lemma continuous_Sres (n q r : ℕ) (u : ℕ → ℝ) : Continuous (Sres n q r u) := by
  unfold Sres
  exact continuous_finsetSum _ (fun k _ => continuous_const.mul (continuous_E.comp (by fun_prop)))

lemma continuous_resIntegrand (n : ℕ) (u : ℕ → ℝ) (q a : ℕ) :
    Continuous (resIntegrand n u q a) := by
  unfold resIntegrand
  refine (continuous_E.comp (by fun_prop)).mul ?_
  refine continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun s _ => ?_
  exact ((continuous_E.comp (by fun_prop)).mul (continuous_E.comp (by fun_prop))).mul
    (((continuous_Sres n q r u).mul (continuous_Sres n q s u)).mul
      (continuous_E.comp (by fun_prop)))

/-- The character is one on natural numbers. -/
lemma E_nat_one (k : ℕ) : E (k : ℝ) = 1 := by
  have h := Conjectures.Goldbach.MajorArcResidueSplit_aux.E_int (k : ℤ)
  simpa using h

lemma E_add_int (x : ℝ) (m : ℤ) : E (x + (m : ℝ)) = E x := by
  rw [Conjectures.Goldbach.MajorArcResidueSplit_aux.E_add,
    Conjectures.Goldbach.MajorArcResidueSplit_aux.E_int, mul_one]

/-- The integrand of the circle method has period one. -/
lemma fU_add_one (n : ℕ) (u : ℕ → ℝ) (t : ℝ) : fU n u (t + 1) = fU n u t := by
  have hS : S n u (t + 1) = S n u t := by
    unfold S
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : ((k : ℝ) * (t + 1)) = ((k : ℝ) * t) + ((k : ℕ) : ℝ) := by ring
    rw [hk, Conjectures.Goldbach.MajorArcResidueSplit_aux.E_add, E_nat_one, mul_one]
  have hE : E (-(n : ℝ) * (t + 1)) = E (-(n : ℝ) * t) := by
    have harg : (-(n : ℝ) * (t + 1)) = (-(n : ℝ) * t) + ((-n : ℤ) : ℝ) := by
      push_cast
      ring
    rw [harg, Conjectures.Goldbach.MajorArcResidueSplit_aux.E_add,
      Conjectures.Goldbach.MajorArcResidueSplit_aux.E_int, mul_one]
  unfold fU
  rw [← Conjectures.Goldbach.MajorArcResidueModel_aux.S_eq_weight n u (t + 1),
    ← Conjectures.Goldbach.MajorArcResidueModel_aux.S_eq_weight n u t,
    ← Conjectures.Goldbach.MajorArcResidueModel_aux.E_eq_weight (-(n : ℝ) * (t + 1)),
    ← Conjectures.Goldbach.MajorArcResidueModel_aux.E_eq_weight (-(n : ℝ) * t), hS, hE]

/-- The three phases of a model term combine into the phase of `r + s - n`. -/
lemma phase_three (n q a r s : ℕ) :
    E (-(n : ℝ) * (a : ℝ) / (q : ℝ)) *
        (E ((r : ℝ) * (a : ℝ) / (q : ℝ)) * E ((s : ℝ) * (a : ℝ) / (q : ℝ))) =
      E ((((r : ℤ) + (s : ℤ) - (n : ℤ) : ℤ) : ℝ) * (a : ℝ) / (q : ℝ)) := by
  rw [← mul_assoc, ← Conjectures.Goldbach.MajorArcResidueSplit_aux.E_add,
    ← Conjectures.Goldbach.MajorArcResidueSplit_aux.E_add]
  congr 1
  push_cast
  ring

/-- The reduced numerators of `redRange q` are those of `Finset.range q` for `2 ≤ q`. -/
lemma redRange_eq_filter_range (q : ℕ) (hq : 2 ≤ q) :
    redRange q = (Finset.range q).filter (fun a => Nat.Coprime a q) := by
  unfold redRange
  exact filter_coprime_Icc_eq_range q hq

/-- The sum over the reduced numerators of the residue model is the Ramanujan double sum. -/
theorem sum_resIntegrand_eq_ramModel (n q : ℕ) (u : ℕ → ℝ) (β : ℝ) (hq : 2 ≤ q) :
    (∑ a ∈ redRange q, resIntegrand n u q a β) = ramModel n q u β := by
  rw [redRange_eq_filter_range q hq]
  unfold resIntegrand ramModel
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.range q).filter (fun a => Nat.Coprime a q))
    (t := Finset.range q)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm (s := (Finset.range q).filter (fun a => Nat.Coprime a q))
    (t := Finset.range q)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hrew : ∀ a : ℕ,
      E (-(n : ℝ) * (a : ℝ) / (q : ℝ)) *
          (E ((r : ℝ) * (a : ℝ) / (q : ℝ)) * E ((s : ℝ) * (a : ℝ) / (q : ℝ)) *
            (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β))) =
        E ((((r : ℤ) + (s : ℤ) - (n : ℤ) : ℤ) : ℝ) * (a : ℝ) / (q : ℝ)) *
          (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β)) := by
    intro a
    rw [← mul_assoc, phase_three]
  simp_rw [hrew]
  unfold cRZ
  rw [← Finset.sum_mul]

lemma mem_redRange_sub (q a : ℕ) (hq : 2 ≤ q)
    (ha : a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q)) :
    q - a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q) := by
  have ha' := Finset.mem_filter.mp ha
  have hlt : a < q := Finset.mem_range.mp ha'.1
  have hcop : Nat.Coprime a q := ha'.2
  have ha0 : 1 ≤ a := by
    by_contra h
    have h0 : a = 0 := by omega
    subst h0
    rw [Nat.coprime_zero_left] at hcop
    omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
  exact (Nat.coprime_self_sub_left (by omega : a ≤ q)).mpr hcop

/-- The Ramanujan sum is even in its frequency. -/
lemma cRZ_neg (q : ℕ) (k : ℤ) (hq : 2 ≤ q) : cRZ q (-k) = cRZ q k := by
  unfold cRZ
  refine Finset.sum_nbij' (fun a => q - a) (fun a => q - a) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    exact mem_redRange_sub q a hq ha
  · intro a ha
    exact mem_redRange_sub q a hq ha
  · intro a ha
    have hlt : a < q := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    omega
  · intro a ha
    have hlt : a < q := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    omega
  · intro a ha
    have hlt : a < q := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have harg : ((-k : ℤ) : ℝ) * (a : ℝ) / (q : ℝ) =
        (k : ℝ) * ((q - a : ℕ) : ℝ) / (q : ℝ) + ((-k : ℤ) : ℝ) := by
      rw [Nat.cast_sub (by omega : a ≤ q)]
      push_cast
      field_simp [hq0]
      ring
    rw [harg, E_add_int]

/-- At a negative natural frequency the integer Ramanujan sum is the usual one. -/
lemma cRZ_neg_nat (q n : ℕ) (hq : 2 ≤ q) : cRZ q (-(n : ℤ)) = cR q n := by
  rw [cRZ_neg q (n : ℤ) hq, cRZ_ofNat q n hq]

lemma norm_cRZ_le (q : ℕ) (k : ℤ) (_hq : 2 ≤ q) : ‖cRZ q k‖ ≤ (Nat.totient q : ℝ) := by
  unfold cRZ
  calc ‖∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          E ((k : ℝ) * (a : ℝ) / (q : ℝ))‖
      ≤ ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖E ((k : ℝ) * (a : ℝ) / (q : ℝ))‖ := norm_sum_le _ _
    _ = (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ) := by
        simp [Conjectures.Goldbach.MajorArcResidueSplit_aux.norm_E]
    _ = (Nat.totient q : ℝ) := by
        have hcard : ((Finset.range q).filter (fun a => Nat.Coprime a q)).card = Nat.totient q := by
          have hset : (Finset.range q).filter (fun a => Nat.Coprime a q) =
              (Finset.range q).filter (fun a => Nat.Coprime q a) :=
            Finset.filter_congr (fun a _ => Nat.coprime_comm)
          rw [hset, ← Nat.totient_eq_card_coprime]
        exact_mod_cast hcard

lemma norm_cRZ_le_gcd (q : ℕ) (k : ℤ) (hq : 2 ≤ q) :
    ‖cRZ q k‖ ≤ (Nat.gcd q (Int.natAbs k) : ℝ) := by
  rcases le_or_gt 0 k with hk | hk
  · have hk' : ((Int.toNat k : ℤ)) = k := Int.toNat_of_nonneg hk
    have habs : Int.natAbs k = Int.toNat k := by
      have h1 : ((Int.natAbs k : ℤ)) = k := Int.natAbs_of_nonneg hk
      exact_mod_cast h1.trans hk'.symm
    rw [habs, ← hk', cRZ_ofNat q (Int.toNat k) hq]
    exact Conjectures.Goldbach.RamanujanSumBounds_aux.norm_cR_le_gcd q (Int.toNat k) hq
  · have hk' : ((Int.toNat (-k) : ℤ)) = -k := Int.toNat_of_nonneg (by omega)
    have habs : Int.natAbs k = Int.toNat (-k) := by
      have h1 : ((Int.natAbs (-k) : ℤ)) = -k := Int.natAbs_of_nonneg (by omega)
      have h2 : Int.natAbs (-k) = Int.natAbs k := Int.natAbs_neg k
      rw [h2] at h1
      exact_mod_cast h1.trans hk'.symm
    rw [habs, ← cRZ_neg q k hq, ← hk', cRZ_ofNat q (Int.toNat (-k)) hq]
    exact Conjectures.Goldbach.RamanujanSumBounds_aux.norm_cR_le_gcd q (Int.toNat (-k)) hq

/-- For `2 ≤ q` the arcs with denominator `q` are not clipped at the left. -/
lemma arcLo1_eq_arcLo (n q a : ℕ) (hn1 : 1 ≤ n) (hn : 2 * (Q n) ^ 2 < n) (hq : 2 ≤ q)
    (ha : a ∈ redRange q) : arcLo1 n q a = arcLo n q a := by
  have haq : a ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
  have hcop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
  have ha0 : 1 ≤ a := by
    by_contra h
    have h0 : a = 0 := by omega
    subst h0
    rw [Nat.coprime_zero_left] at hcop
    omega
  have hlt : Q n < n := Conjectures.Goldbach.MajorArcLocalModel_aux.Q_lt_n n hn1 hn
  have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hpos : (0 : ℝ) < (q : ℝ) * (n : ℝ) := mul_pos hq' hn'
  have hkey : (Q n : ℝ) ≤ (a : ℝ) * (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha0
    have h2 : (Q n : ℝ) < (n : ℝ) := by exact_mod_cast hlt
    nlinarith
  have heq : (a : ℝ) / (q : ℝ) - (Q n : ℝ) / ((q : ℝ) * (n : ℝ)) =
      ((a : ℝ) * (n : ℝ) - (Q n : ℝ)) / ((q : ℝ) * (n : ℝ)) := by
    field_simp [hq'.ne', hn'.ne']
  rw [arcLo1, arcLo, heq]
  exact max_eq_right (div_nonneg (by linarith) hpos.le)

/-- For `2 ≤ q` the arcs with denominator `q` are not clipped at the right. -/
lemma arcHi1_eq_arcHi (n q a : ℕ) (hn1 : 1 ≤ n) (hn : 2 * (Q n) ^ 2 < n) (hq : 2 ≤ q)
    (ha : a ∈ redRange q) : arcHi1 n q a = arcHi n q a := by
  have haq : a ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
  have hcop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
  have haq1 : a ≤ q - 1 := by
    have hne : a ≠ q := by
      intro heq
      subst heq
      rw [Nat.coprime_self] at hcop
      omega
    omega
  have hlt : Q n < n := Conjectures.Goldbach.MajorArcLocalModel_aux.Q_lt_n n hn1 hn
  have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hpos : (0 : ℝ) < (q : ℝ) * (n : ℝ) := mul_pos hq' hn'
  have hkey : (Q n : ℝ) ≤ ((q - a : ℕ) : ℝ) * (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((q - a : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ q - a)
    have h2 : (Q n : ℝ) < (n : ℝ) := by exact_mod_cast hlt
    nlinarith
  have hcast : ((q - a : ℕ) : ℝ) * (n : ℝ) = (q : ℝ) * (n : ℝ) - (a : ℝ) * (n : ℝ) := by
    rw [Nat.cast_sub haq]
    ring
  have heq : (a : ℝ) / (q : ℝ) + (Q n : ℝ) / ((q : ℝ) * (n : ℝ)) =
      ((a : ℝ) * (n : ℝ) + (Q n : ℝ)) / ((q : ℝ) * (n : ℝ)) := by
    field_simp [hq'.ne', hn'.ne']
  have hle : (a : ℝ) * (n : ℝ) + (Q n : ℝ) ≤ (q : ℝ) * (n : ℝ) := by linarith
  rw [arcHi1, arcHi, heq]
  exact min_eq_right ((div_le_one hpos).mpr hle)

lemma arcHi1_one_zero (n : ℕ) (hn1 : 1 ≤ n) (hn : 2 * (Q n) ^ 2 < n) :
    arcHi1 n 1 0 = (Q n : ℝ) / (n : ℝ) := by
  have h := Conjectures.Goldbach.MajorArcLocalModel_aux.arcHi_one_zero_le_one n hn1 hn
  have heq : arcHi n 1 0 = (Q n : ℝ) / (n : ℝ) := by norm_num [arcHi]
  rw [heq] at h
  rw [arcHi1, heq]
  exact min_eq_right h

lemma arcLo1_one_one (n : ℕ) (hn1 : 1 ≤ n) (hn : 2 * (Q n) ^ 2 < n) :
    arcLo1 n 1 1 = 1 - (Q n : ℝ) / (n : ℝ) := by
  have h := Conjectures.Goldbach.MajorArcLocalModel_aux.arcLo_one_one_nonneg n hn1 hn
  have heq : arcLo n 1 1 = 1 - (Q n : ℝ) / (n : ℝ) := by norm_num [arcLo]
  rw [heq] at h
  rw [arcLo1, heq]
  exact max_eq_right h

/-- The model is the sum over the reduced numerators of the squared exponential sum at
`a / q + β` with the arc phase. -/
theorem ramModel_eq_sum_S_sq (n q : ℕ) (u : ℕ → ℝ) (β : ℝ) (_hq : 2 ≤ q) :
    ramModel n q u β = ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      E (-(n : ℝ) * (a : ℝ) / (q : ℝ)) *
        (S n u ((a : ℝ) / (q : ℝ) + β) * S n u ((a : ℝ) / (q : ℝ) + β) *
          E (-(n : ℝ) * β)) := by
  rw [← sum_resIntegrand_eq_ramModel n q u β _hq, redRange_eq_filter_range q _hq]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold resIntegrand
  rw [← Conjectures.Goldbach.MajorArcResidueModel_aux.integrand_residue_expand n u q a β
    (by omega)]
  have hE : E (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β)) =
      E (-(n : ℝ) * (a : ℝ) / (q : ℝ)) * E (-(n : ℝ) * β) := by
    rw [← Conjectures.Goldbach.MajorArcResidueSplit_aux.E_add]
    exact congrArg E (by ring)
  rw [hE, sq]
  ring

/-- The model split into its diagonal part `r = s`, where the arithmetic factor is the
Ramanujan sum at `2 * r - n`, and its off-diagonal part `r ≠ s`. -/
theorem ramModel_diag (n q : ℕ) (u : ℕ → ℝ) (β : ℝ) (_hq : 2 ≤ q) :
    ramModel n q u β =
      (∑ r ∈ Finset.range q,
        cRZ q ((r : ℤ) + (r : ℤ) - (n : ℤ)) *
          (Sres n q r u β * Sres n q r u β * E (-(n : ℝ) * β))) +
      (∑ r ∈ Finset.range q,
        ∑ s ∈ (Finset.range q).filter (fun s => s ≠ r),
          cRZ q ((r : ℤ) + (s : ℤ) - (n : ℤ)) *
            (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β))) := by
  unfold ramModel
  have hsplit : ∀ r : ℕ,
      (∑ s ∈ Finset.range q,
          cRZ q ((r : ℤ) + (s : ℤ) - (n : ℤ)) *
            (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β))) =
        (∑ s ∈ (Finset.range q).filter (fun s => s = r),
          cRZ q ((r : ℤ) + (s : ℤ) - (n : ℤ)) *
            (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β))) +
        (∑ s ∈ (Finset.range q).filter (fun s => s ≠ r),
          cRZ q ((r : ℤ) + (s : ℤ) - (n : ℤ)) *
            (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β))) := by
    intro r
    have hsplit' := Finset.sum_filter_add_sum_filter_not (Finset.range q) (fun s => s = r)
      (fun s => cRZ q ((r : ℤ) + (s : ℤ) - (n : ℤ)) *
        (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β)))
    have hfilt : (Finset.range q).filter (fun s => ¬ s = r) =
        (Finset.range q).filter (fun s => s ≠ r) :=
      Finset.filter_congr (fun s _ => Iff.of_eq (ne_eq s r).symm)
    rw [hfilt] at hsplit'
    exact hsplit'.symm
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, add_left_inj]
  refine Finset.sum_congr rfl ?_
  intro r hr
  have hdiag : (∑ s ∈ (Finset.range q).filter (fun s => s = r),
        cRZ q ((r : ℤ) + (s : ℤ) - (n : ℤ)) *
          (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β))) =
      cRZ q ((r : ℤ) + (r : ℤ) - (n : ℤ)) *
        (Sres n q r u β * Sres n q r u β * E (-(n : ℝ) * β)) := by
    refine Finset.sum_eq_single_of_mem r (Finset.mem_filter.mpr ⟨hr, rfl⟩) ?_
    intro b hb hne
    exact absurd (Finset.mem_filter.mp hb).2 hne
  rw [hdiag]

/-- The model is bounded by `φ q` times the square of the ℓ¹ mass of the class sums. -/
theorem norm_ramModel_le (n q : ℕ) (u : ℕ → ℝ) (β : ℝ) (hq : 2 ≤ q) :
    ‖ramModel n q u β‖ ≤
      (Nat.totient q : ℝ) * (∑ r ∈ Finset.range q, ‖Sres n q r u β‖) ^ 2 := by
  unfold ramModel
  have h1 : ‖∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
        cRZ q ((r : ℤ) + (s : ℤ) - (n : ℤ)) *
          (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β))‖ ≤
      ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
        (Nat.totient q : ℝ) * (‖Sres n q r u β‖ * ‖Sres n q s u β‖) := by
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun r _ => (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun s _ => ?_
    have hnorm : ‖cRZ q ((r : ℤ) + (s : ℤ) - (n : ℤ)) *
        (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β))‖ =
        ‖cRZ q ((r : ℤ) + (s : ℤ) - (n : ℤ))‖ * (‖Sres n q r u β‖ * ‖Sres n q s u β‖) := by
      simp only [norm_mul, Conjectures.Goldbach.MajorArcResidueSplit_aux.norm_E]
      ring
    rw [hnorm]
    exact mul_le_mul_of_nonneg_right (norm_cRZ_le q _ hq)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  refine h1.trans_eq ?_
  have e1 : ∀ r : ℕ, (∑ s ∈ Finset.range q,
      (Nat.totient q : ℝ) * (‖Sres n q r u β‖ * ‖Sres n q s u β‖)) =
      (Nat.totient q : ℝ) * ‖Sres n q r u β‖ * ∑ s ∈ Finset.range q, ‖Sres n q s u β‖ := by
    intro r
    have e2 : ∀ s : ℕ, (Nat.totient q : ℝ) * (‖Sres n q r u β‖ * ‖Sres n q s u β‖) =
        ((Nat.totient q : ℝ) * ‖Sres n q r u β‖) * ‖Sres n q s u β‖ := fun s => by ring
    simp_rw [e2, ← Finset.mul_sum]
  simp_rw [e1, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- The model is bounded by the gcd-weighted double sum of the class sums. -/
theorem norm_ramModel_le_gcd (n q : ℕ) (u : ℕ → ℝ) (β : ℝ) (hq : 2 ≤ q) :
    ‖ramModel n q u β‖ ≤ ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
      (Nat.gcd q (Int.natAbs ((r : ℤ) + (s : ℤ) - (n : ℤ))) : ℝ) *
        ‖Sres n q r u β‖ * ‖Sres n q s u β‖ := by
  unfold ramModel
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun r _ => (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun s _ => ?_
  have hnorm : ‖cRZ q ((r : ℤ) + (s : ℤ) - (n : ℤ)) *
      (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β))‖ =
      ‖cRZ q ((r : ℤ) + (s : ℤ) - (n : ℤ))‖ * (‖Sres n q r u β‖ * ‖Sres n q s u β‖) := by
    simp only [norm_mul, Conjectures.Goldbach.MajorArcResidueSplit_aux.norm_E]
    ring
  rw [hnorm]
  have hg := norm_cRZ_le_gcd q ((r : ℤ) + (s : ℤ) - (n : ℤ)) hq
  have hnn : 0 ≤ ‖Sres n q r u β‖ * ‖Sres n q s u β‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc ‖cRZ q ((r : ℤ) + (s : ℤ) - (n : ℤ))‖ * (‖Sres n q r u β‖ * ‖Sres n q s u β‖)
      ≤ (Nat.gcd q (Int.natAbs ((r : ℤ) + (s : ℤ) - (n : ℤ))) : ℝ) *
          (‖Sres n q r u β‖ * ‖Sres n q s u β‖) := mul_le_mul_of_nonneg_right hg hnn
    _ = (Nat.gcd q (Int.natAbs ((r : ℤ) + (s : ℤ) - (n : ℤ))) : ℝ) *
          ‖Sres n q r u β‖ * ‖Sres n q s u β‖ := by ring

/-- The model is bounded by `φ q` times the square of the ℓ¹ mass of the weight. -/
theorem norm_ramModel_le_mass (n q : ℕ) (u : ℕ → ℝ) (β : ℝ) (hq : 2 ≤ q) :
    ‖ramModel n q u β‖ ≤
      (Nat.totient q : ℝ) * (∑ k ∈ Finset.range (n + 1), |u k|) ^ 2 := by
  refine (norm_ramModel_le n q u β hq).trans ?_
  have hsum : (∑ r ∈ Finset.range q, ‖Sres n q r u β‖) ≤ ∑ k ∈ Finset.range (n + 1), |u k| := by
    calc ∑ r ∈ Finset.range q, ‖Sres n q r u β‖
        ≤ ∑ r ∈ Finset.range q, classMass n q r u := Finset.sum_le_sum fun r _ =>
            Conjectures.Goldbach.MajorArcResidueModel_aux.norm_Sres_class_le n q r u β
      _ = ∑ k ∈ Finset.range (n + 1), |u k| :=
            Conjectures.Goldbach.MajorArcTotalExpansion_aux.sum_classMass n q u (by omega)
  have hφ : (0 : ℝ) ≤ (Nat.totient q : ℝ) := Nat.cast_nonneg _
  have hsq : (∑ r ∈ Finset.range q, ‖Sres n q r u β‖) ^ 2 ≤
      (∑ k ∈ Finset.range (n + 1), |u k|) ^ 2 := by
    have h0 : 0 ≤ ∑ r ∈ Finset.range q, ‖Sres n q r u β‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    exact pow_le_pow_left₀ h0 hsum 2
  exact mul_le_mul_of_nonneg_left hsq hφ

/-- The major-arc integral as the principal window plus the Ramanujan models. -/
theorem majorU_eq_ramanujan (n : ℕ) (u : ℕ → ℝ) (hn1 : 1 ≤ n) (hn : 2 * (Q n) ^ 2 < n) :
    majorU n u = principalWindow n u +
      ∑ q ∈ Finset.Icc 2 (Q n),
        intervalIntegral (ramModel n q u) (-(Q n : ℝ) / ((q : ℝ) * (n : ℝ)))
          ((Q n : ℝ) / ((q : ℝ) * (n : ℝ))) volume := by
  rw [Conjectures.Goldbach.MajorArcTotalExpansion_aux.majorU_eq_residue_sum_res n u hn]
  have hQ : 1 ≤ Q n := Conjectures.Goldbach.MajorArcLocalModel_aux.one_le_Q n hn1
  have hIcc : Finset.Icc 1 (Q n) = insert 1 (Finset.Icc 2 (Q n)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by rw [Finset.mem_Icc]; omega)]
  have h1 : (∑ a ∈ redRange 1, intervalIntegral (resIntegrand n u 1 a)
        (arcLo1 n 1 a - (a : ℝ) / ((1 : ℕ) : ℝ)) (arcHi1 n 1 a - (a : ℝ) / ((1 : ℕ) : ℝ))
        volume) = principalWindow n u := by
    rw [Conjectures.Goldbach.MajorArcLocalModel_aux.redRange_one,
      Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    rw [← Conjectures.Goldbach.MajorArcTotalExpansion_aux.arc_residue_model n u 1 0
        (arcLo1 n 1 0) (arcHi1 n 1 0) (by omega),
      ← Conjectures.Goldbach.MajorArcTotalExpansion_aux.arc_residue_model n u 1 1
        (arcLo1 n 1 1) (arcHi1 n 1 1) (by omega)]
    rw [Conjectures.Goldbach.MajorArcLocalModel_aux.arcLo1_one_zero n hn1,
      arcHi1_one_zero n hn1 hn, arcLo1_one_one n hn1 hn,
      Conjectures.Goldbach.MajorArcLocalModel_aux.arcHi1_one_one n hn1]
    unfold principalWindow
    have hshift : intervalIntegral (fU n u) (1 - (Q n : ℝ) / (n : ℝ)) 1 volume =
        intervalIntegral (fU n u) (-(Q n : ℝ) / (n : ℝ)) 0 volume := by
      have hc := intervalIntegral.integral_comp_add_right (fU n u) 1
        (a := -(Q n : ℝ) / (n : ℝ)) (b := 0)
      have harg : (-(Q n : ℝ) / (n : ℝ)) + 1 = 1 - (Q n : ℝ) / (n : ℝ) := by ring
      rw [harg, zero_add] at hc
      rw [← hc]
      exact intervalIntegral.integral_congr fun x _ => fU_add_one n u x
    rw [hshift, add_comm]
    rw [intervalIntegral.integral_add_adjacent_intervals
      ((Conjectures.Goldbach.WeightArcSplit_aux.continuous_fU n u).intervalIntegrable
        (μ := volume) (-(Q n : ℝ) / (n : ℝ)) 0)
      ((Conjectures.Goldbach.WeightArcSplit_aux.continuous_fU n u).intervalIntegrable
        (μ := volume) 0 ((Q n : ℝ) / (n : ℝ)))]
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hq).1
  have hlo : ∀ a ∈ redRange q,
      arcLo1 n q a - (a : ℝ) / (q : ℝ) = -(Q n : ℝ) / ((q : ℝ) * (n : ℝ)) := by
    intro a ha
    rw [arcLo1_eq_arcLo n q a hn1 hn hq2 ha,
      Conjectures.Goldbach.MajorArcTotalExpansion_aux.arcLo_sub]
  have hhi : ∀ a ∈ redRange q,
      arcHi1 n q a - (a : ℝ) / (q : ℝ) = (Q n : ℝ) / ((q : ℝ) * (n : ℝ)) := by
    intro a ha
    rw [arcHi1_eq_arcHi n q a hn1 hn hq2 ha,
      Conjectures.Goldbach.MajorArcTotalExpansion_aux.arcHi_sub]
  have hsum : (∑ a ∈ redRange q, intervalIntegral (resIntegrand n u q a)
        (arcLo1 n q a - (a : ℝ) / (q : ℝ)) (arcHi1 n q a - (a : ℝ) / (q : ℝ)) volume) =
      ∑ a ∈ redRange q, intervalIntegral (resIntegrand n u q a)
        (-(Q n : ℝ) / ((q : ℝ) * (n : ℝ))) ((Q n : ℝ) / ((q : ℝ) * (n : ℝ))) volume :=
    Finset.sum_congr rfl fun a ha => by rw [hlo a ha, hhi a ha]
  rw [hsum, ← intervalIntegral.integral_finsetSum (fun a ha =>
    (continuous_resIntegrand n u q a).intervalIntegrable (μ := volume) _ _)]
  apply intervalIntegral.integral_congr
  intro β _
  exact sum_resIntegrand_eq_ramModel n q u β hq2

/-- The norm of the major-arc integral through the Ramanujan models. -/
theorem norm_majorU_le_ramanujan (n : ℕ) (u : ℕ → ℝ) (hn1 : 1 ≤ n) (hn : 2 * (Q n) ^ 2 < n) :
    ‖majorU n u‖ ≤ 2 * (Q n : ℝ) / (n : ℝ) * (∑ k ∈ Finset.range (n + 1), |u k|) ^ 2 +
      ∑ q ∈ Finset.Icc 2 (Q n),
        2 * (Q n : ℝ) / ((q : ℝ) * (n : ℝ)) * (Nat.totient q : ℝ) *
          (∑ k ∈ Finset.range (n + 1), |u k|) ^ 2 := by
  rw [majorU_eq_ramanujan n u hn1 hn]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have h := Conjectures.Goldbach.MajorArcLocalModel_aux.norm_arc_integral_le n u
      (-(Q n : ℝ) / (n : ℝ)) ((Q n : ℝ) / (n : ℝ))
      (by rw [neg_div]
          linarith [show (0 : ℝ) ≤ (Q n : ℝ) / (n : ℝ) by positivity])
    unfold principalWindow
    refine h.trans_eq ?_
    ring
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
    have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hq).1
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (Nat.totient q : ℝ) * (∑ k ∈ Finset.range (n + 1), |u k|) ^ 2) ?_).trans_eq ?_
    · intro x _
      exact norm_ramModel_le_mass n q u x hq2
    · have h0 : 0 ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ)) := by positivity
      have hnn : 0 ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ)) - -(Q n : ℝ) / ((q : ℝ) * (n : ℝ)) := by
        rw [neg_div]
        linarith
      rw [abs_of_nonneg hnn]
      ring

/-- The facts collected for the statement of the module. -/
theorem main (n : ℕ) (u : ℕ → ℝ) (hn1 : 1 ≤ n) (hn : 2 * (Q n) ^ 2 < n) :
    (majorU n u = principalWindow n u +
      ∑ q ∈ Finset.Icc 2 (Q n),
        intervalIntegral (ramModel n q u) (-(Q n : ℝ) / ((q : ℝ) * (n : ℝ)))
          ((Q n : ℝ) / ((q : ℝ) * (n : ℝ))) volume) ∧
    (∀ q : ℕ, 2 ≤ q → ∀ β : ℝ,
      ramModel n q u β = ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
        cRZ q ((r : ℤ) + (s : ℤ) - (n : ℤ)) *
          (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β))) ∧
    (∀ q : ℕ, 2 ≤ q → ∀ β : ℝ, ∑ a ∈ redRange q, resIntegrand n u q a β = ramModel n q u β) ∧
    (∀ q : ℕ, 2 ≤ q → ∀ β : ℝ,
      ramModel n q u β = ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        E (-(n : ℝ) * (a : ℝ) / (q : ℝ)) *
          (S n u ((a : ℝ) / (q : ℝ) + β) * S n u ((a : ℝ) / (q : ℝ) + β) *
            E (-(n : ℝ) * β))) ∧
    (∀ q : ℕ, 2 ≤ q → ∀ β : ℝ,
      ‖ramModel n q u β‖ ≤
        (Nat.totient q : ℝ) * (∑ r ∈ Finset.range q, ‖Sres n q r u β‖) ^ 2) ∧
    (‖majorU n u‖ ≤ 2 * (Q n : ℝ) / (n : ℝ) * (∑ k ∈ Finset.range (n + 1), |u k|) ^ 2 +
      ∑ q ∈ Finset.Icc 2 (Q n),
        2 * (Q n : ℝ) / ((q : ℝ) * (n : ℝ)) * (Nat.totient q : ℝ) *
          (∑ k ∈ Finset.range (n + 1), |u k|) ^ 2) :=
  ⟨majorU_eq_ramanujan n u hn1 hn, fun _q _hq _β => rfl, fun q hq β =>
    sum_resIntegrand_eq_ramModel n q u β hq, fun q hq β => ramModel_eq_sum_S_sq n q u β hq,
    fun q hq β => norm_ramModel_le n q u β hq, norm_majorU_le_ramanujan n u hn1 hn⟩

end Conjectures.Goldbach.MajorArcRamanujanExpansion_aux

open Conjectures.Goldbach.MajorArcRamanujanExpansion_aux

/-- The major-arc integral after the sum over the numerators: the principal window plus,
for every denominator `2 ≤ q ≤ Q n`, the integral over the symmetric window of half width
`Q n / (q * n)` of the Ramanujan model of `q`; the model is the sum over the reduced
numerators of the squared exponential sum, and it is bounded by `φ q` times the square of
the ℓ¹ mass of the class sums. -/
theorem Conjectures.Goldbach.MajorArcRamanujanExpansion :
    ∀ (n : ℕ) (u : ℕ → ℝ), 1 ≤ n → 2 * ((Nat.log 2 (n + 2)) ^ 2) ^ 2 < n →
      (majorU n u = principalWindow n u +
        ∑ q ∈ Finset.Icc 2 (Q n),
          intervalIntegral (ramModel n q u) (-(Q n : ℝ) / ((q : ℝ) * (n : ℝ)))
            ((Q n : ℝ) / ((q : ℝ) * (n : ℝ))) volume) ∧
      (∀ q : ℕ, 2 ≤ q → ∀ β : ℝ,
        ramModel n q u β = ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range q,
          cRZ q ((r : ℤ) + (s : ℤ) - (n : ℤ)) *
            (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β))) ∧
      (∀ q : ℕ, 2 ≤ q → ∀ β : ℝ, ∑ a ∈ redRange q, resIntegrand n u q a β = ramModel n q u β) ∧
      (∀ q : ℕ, 2 ≤ q → ∀ β : ℝ,
        ramModel n q u β = ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          E (-(n : ℝ) * (a : ℝ) / (q : ℝ)) *
            (S n u ((a : ℝ) / (q : ℝ) + β) * S n u ((a : ℝ) / (q : ℝ) + β) *
              E (-(n : ℝ) * β))) ∧
      (∀ q : ℕ, 2 ≤ q → ∀ β : ℝ,
        ‖ramModel n q u β‖ ≤
          (Nat.totient q : ℝ) * (∑ r ∈ Finset.range q, ‖Sres n q r u β‖) ^ 2) ∧
      (‖majorU n u‖ ≤ 2 * (Q n : ℝ) / (n : ℝ) * (∑ k ∈ Finset.range (n + 1), |u k|) ^ 2 +
        ∑ q ∈ Finset.Icc 2 (Q n),
          2 * (Q n : ℝ) / ((q : ℝ) * (n : ℝ)) * (Nat.totient q : ℝ) *
            (∑ k ∈ Finset.range (n + 1), |u k|) ^ 2) := by
  intro n u hn1 hn
  exact Conjectures.Goldbach.MajorArcRamanujanExpansion_aux.main n u hn1 hn
