import Mathlib
import Main
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.Goldbach.BinaryShiftOrderTail
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.ContinuousParseval

/-!
The positive parts of the signed two-power and three-power weights have
joint support greater than the odd target set. The proof applies the
centered residual estimate from the verified five-power theorem and
bounds the finite Ramanujan model by folding 31 exact dyadic orbit rows.
-/

section

/-
Arithmetic lemmas reused from the Apache-2.0 Goldbach proof
Conjectures.Cuts.Task6fd7a6e0b05b27520b40eae8 (blob 7b89d8c282d81cddc5b88de43640cb1486032045).
The pure radix section is kept unchanged for the local proof check.
-/

namespace GoldbachLiLiuPackedHead

open Finset
open scoped BigOperators

def words (q : ℕ) (xs ys : List ℕ) : List ℕ :=
  xs.flatMap fun x => ys.map fun y => (x+y)%q

def pack (b : ℕ) (xs : List ℕ) : ℕ := (xs.map fun x => b^x).sum

def cyclicProduct (b q u v : ℕ) : ℕ := (u*v) % (b^q-1)

def digit (b v r : ℕ) : ℕ := v / b^r % b

theorem words_length (q : ℕ) (xs ys : List ℕ) :
    (words q xs ys).length = xs.length*ys.length := by
  induction xs with
  | nil => simp [words]
  | cons x xs ih =>
    change (List.map (fun y => (x+y)%q) ys ++ words q xs ys).length = _
    rw [List.length_append,List.length_map,ih]
    simp [List.length_cons,add_mul,add_comm]

theorem word_lt {q : ℕ} (hq : 0 < q) (xs ys : List ℕ) :
    ∀ z ∈ words q xs ys, z < q := by
  intro z hz
  obtain ⟨x,_,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hz
  exact Nat.mod_lt _ hq

private theorem pack_append (b : ℕ) (xs ys : List ℕ) :
    pack b (xs++ys) = pack b xs+pack b ys := by
  simp [pack]

private theorem pack_shift (b a : ℕ) (xs : List ℕ) :
    pack b (xs.map fun x => a+x) = b^a*pack b xs := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    simp only [pack,List.map_cons,List.sum_cons,pow_add,mul_add] at ih ⊢
    rw [ih]

private theorem pow_mod_exponent {b q : ℕ} (hb : 0 < b) (j : ℕ) :
    b^j ≡ b^(j % q) [MOD b^q-1] := by
  let m := b^q-1
  have hbq : 0 < b^q := pow_pos hb _
  have hbm : b^q = m+1 := by dsimp [m]; omega
  have hm : b^q ≡ 1 [MOD m] := by
    rw [hbm]
    simp [Nat.ModEq,Nat.add_mod]
  have he : b^j = b^(j % q)*(b^q)^(j/q) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [he]
  have hr : b^(j % q) ≡ b^(j % q) [MOD m] := Nat.ModEq.refl _
  simpa only [one_pow,mul_one] using hr.mul (hm.pow (j/q))

private theorem pack_wrap {b q : ℕ} (hb : 0 < b) (a : ℕ) (ys : List ℕ) :
    pack b (ys.map fun y => (a+y)%q) ≡
      pack b (ys.map fun y => a+y) [MOD b^q-1] := by
  induction ys with
  | nil => exact Nat.ModEq.refl _
  | cons y ys ih =>
    simpa only [pack,List.map_cons,List.sum_cons] using
      (pow_mod_exponent (q := q) hb (a+y)).symm.add ih

private theorem pack_words_congr {b q : ℕ} (hb : 0 < b) (xs ys : List ℕ) :
    pack b (words q xs ys) ≡ pack b xs*pack b ys [MOD b^q-1] := by
  induction xs with
  | nil => simp [words,pack,Nat.ModEq]
  | cons x xs ih =>
    have ht := pack_wrap (q := q) hb x ys
    rw [pack_shift] at ht
    simpa only [words,List.flatMap_cons,pack_append,show pack b (x::xs) =
        b^x+pack b xs from rfl,add_mul] using ht.add ih

private theorem pack_le {b q : ℕ} (hb : 0 < b) (xs : List ℕ)
    (hxs : ∀ x ∈ xs, x < q) : pack b xs ≤ xs.length*b^(q-1) := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    have hx : x ≤ q-1 := by have hh := hxs x (by simp); omega
    have hx' : b^x ≤ b^(q-1) := Nat.pow_le_pow_right hb hx
    have hs := ih (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
    calc
      _ = b^x+pack b xs := rfl
      _ ≤ b^(q-1)+xs.length*b^(q-1) := Nat.add_le_add hx' hs
      _ = _ := by simp [List.length_cons,add_mul,add_comm]

theorem pack_cyclicProduct {b q : ℕ} (hb : 1 < b) (hq : 0 < q)
    (xs ys : List ℕ) (hxy : xs.length*ys.length < b-1) :
    pack b (words q xs ys) = cyclicProduct b q (pack b xs) (pack b ys) := by
  have hpos : 0 < b^(q-1) := pow_pos (by omega) _
  have hpow : b^q = b^(q-1)*b := by
    conv_lhs => rw [show q=(q-1)+1 by omega,pow_succ]
  have hBound : pack b (words q xs ys) < b^q-1 := by
    calc
      _ ≤ (words q xs ys).length*b^(q-1) := pack_le (by omega) _ (word_lt hq xs ys)
      _ < (b-1)*b^(q-1) := by
        rw [words_length]
        exact Nat.mul_lt_mul_of_pos_right hxy hpos
      _ ≤ _ := by
        rw [Nat.sub_mul,one_mul,hpow,mul_comm b (b^(q-1))]
        omega
  have h := pack_words_congr (q := q) (by omega : 0 < b) xs ys
  rw [Nat.ModEq,Nat.mod_eq_of_lt hBound] at h
  exact h

private theorem positional_sum (b : ℕ) (f : ℕ → ℕ) (a q : ℕ) :
    Nat.ofDigits b ((List.range q).map fun i => f (a+i)) =
      ∑ i ∈ range q, f (a+i)*b^i := by
  induction q generalizing a with
  | zero => simp [Nat.ofDigits]
  | succ q ih =>
    rw [List.range_succ_eq_map, List.map_cons,List.map_map,Nat.ofDigits_cons,
      Finset.sum_range_succ']
    have hn : (fun i => f (a+i)) ∘ Nat.succ = fun i => f (a+1+i) := by
      funext i
      dsimp
      congr 1
      omega
    simp only [hn,add_zero,pow_zero,mul_one]
    rw [ih (a+1),Finset.mul_sum]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show a+1+i=a+(i+1) by omega,pow_succ]
    ring

private theorem count_sum (b q : ℕ) (xs : List ℕ) (hx : ∀ x ∈ xs, x<q) :
    pack b xs = ∑ r ∈ range q, xs.count r*b^r := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    have hx' : x ∈ range q := mem_range.mpr (hx x (by simp))
    have hs : ∀ y ∈ xs, y<q := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    have hc (r : ℕ) : (x::xs).count r = xs.count r+(if r=x then 1 else 0) := by
      by_cases h : r=x
      · simp [h]
      · rw [List.count_cons_of_ne (Ne.symm h),if_neg h,add_zero]
    have he : (∑ r ∈ range q, (if r=x then 1 else 0)*b^r) = b^x := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro i _ hi
        simp [hi]
      · exact fun hc => False.elim (hc hx')
    simp only [hc,add_mul,Finset.sum_add_distrib,he]
    change b^x+pack b xs = _
    rw [ih hs]
    exact add_comm _ _

theorem digit_pack {b q r : ℕ} (hb : 1 < b) (hr : r<q) (xs : List ℕ)
    (hxs : ∀ x ∈ xs, x<q) (hlen : xs.length<b) :
    digit b (pack b xs) r = xs.count r := by
  let counts := (List.range q).map fun i => xs.count i
  have hcount (c : ℕ) (hc : c ∈ counts) : c<b := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    exact List.count_le_length.trans_lt hlen
  have he : pack b xs = Nat.ofDigits b counts := by
    rw [count_sum b q xs hxs]
    simpa [counts] using (positional_sum b (fun i => xs.count i) 0 q).symm
  have hrC : r<counts.length := by simpa [counts] using hr
  unfold digit
  rw [he,Nat.ofDigits_div_pow_eq_ofDigits_drop r (by omega : 0 < b) counts hcount,
    List.drop_eq_getElem_cons hrC,Nat.ofDigits_cons,Nat.add_mul_mod_self_left]
  have hc : counts[r] = xs.count r := by simp [counts]
  rw [hc,Nat.mod_eq_of_lt (List.count_le_length.trans_lt hlen)]

end GoldbachLiLiuPackedHead

end

section

open Finset
open scoped ArithmeticFunction ComplexConjugate

namespace GoldbachLinnikResearch

private theorem sum_powers_on_multiples {q d : ℕ} {ξ : ℂ} (hξ : IsPrimitiveRoot ξ q)
    (hq : 0 < q) (hd : d ∣ q) (m : ℕ) :
    (∑ a ∈ (Finset.range q).filter (fun a => d ∣ a), ξ^(a*m)) =
      if q/d ∣ m then ((q/d : ℕ) : ℂ) else 0 := by
  have hd₀ : 0 < d := by
    by_contra! h
    have hz : d = 0 := by omega
    rw [hz,zero_dvd_iff] at hd
    omega
  have hqd : d*(q/d) = q := Nat.mul_div_cancel' hd
  have hReindex :
      (∑ i ∈ Finset.range (q/d), (ξ^(d*m))^i) =
        ∑ a ∈ (Finset.range q).filter (fun a => d ∣ a), ξ^(a*m) := by
    refine Finset.sum_bij (fun i _ => d*i) ?_ ?_ ?_ ?_
    · intro i hi
      apply Finset.mem_filter.mpr
      have h := Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hi) hd₀
      rw [hqd] at h
      exact ⟨Finset.mem_range.mpr h, dvd_mul_right d i⟩
    · intro _ _ _ _ he
      exact Nat.eq_of_mul_eq_mul_left hd₀ he
    · intro a ha
      obtain ⟨haq,had⟩ := Finset.mem_filter.mp ha
      obtain ⟨j,rfl⟩ := had
      refine ⟨j,Finset.mem_range.mpr ?_,rfl⟩
      have hh : d*j < d*(q/d) := by rw [hqd]; exact Finset.mem_range.mp haq
      exact (Nat.mul_lt_mul_left hd₀).mp hh
    · intro i _
      rw [← pow_mul]
      congr 1
      ring
  rw [← hReindex]
  by_cases hdiv : q/d ∣ m
  · have h : ξ^(d*m)=1 := by
      apply (hξ.pow_eq_one_iff_dvd _).mpr
      exact hqd ▸ Nat.mul_dvd_mul_left d hdiv
    simp [hdiv,h]
  · have hNe : ξ^(d*m)≠1 := by
      intro he
      apply hdiv
      have hh := (hξ.pow_eq_one_iff_dvd _).mp he
      rw [← hqd] at hh
      exact Nat.dvd_of_mul_dvd_mul_left hd₀ hh
    have hPow : (ξ^(d*m))^(q/d)=1 := by
      rw [← pow_mul,show d*m*(q/d)=q*m by rw [mul_right_comm,hqd],pow_mul,(hξ.pow_eq_one_iff_dvd q).mpr (dvd_refl q),one_pow]
    have he := geom_sum_mul (ξ^(d*m)) (q/d)
    rw [hPow,sub_self] at he
    rw [ite_eq_right hdiv]
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hNe)

private theorem mobius_coprime_indicator (q a : ℕ) (hq : 0 < q) :
    (∑ d ∈ q.divisors, if d ∣ a then (ArithmeticFunction.moebius d : ℂ) else 0) =
      if a.Coprime q then 1 else 0 := by
  let g := q.gcd a
  have hgq : g ∣ q := Nat.gcd_dvd_left q a
  have hsum : (∑ d ∈ q.divisors, if d ∣ a then (ArithmeticFunction.moebius d : ℂ) else 0) =
      ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℂ) := by
    rw [← Nat.divisors_filter_dvd_of_dvd hq.ne' hgq,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    have hdq := Nat.dvd_of_mem_divisors hd
    have he : d ∣ a ↔ d ∣ g := ⟨fun ha => Nat.dvd_gcd hdq ha,
      fun hg => hg.trans (Nat.gcd_dvd_right q a)⟩
    simp only [he]
  rw [hsum]
  have hm := DFunLike.congr_fun (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ)) g
  rw [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.one_apply] at hm
  change (∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℂ)) =
    (if g = 1 then 1 else 0) at hm
  simpa only [g,Nat.Coprime,Nat.gcd_comm] using hm

/-- Exact Ramanujan summation, stated for a primitive root and nonnegative
integer exponents. No estimate of trigonometric sums is used. -/
theorem primitive_unit_gram_kernel {q : ℕ} {ξ : ℂ}
    (hq : 0 < q) (hξ : IsPrimitiveRoot ξ q) (m : ℕ) :
    (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ξ^(a*m)) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
        (if q/d ∣ m then ((q/d : ℕ) : ℂ) else 0) := by
  calc
    _ = ∑ a ∈ Finset.range q, (if a.Coprime q then (1:ℂ) else 0)*ξ^(a*m) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : a.Coprime q <;> simp [h]
    _ = ∑ a ∈ Finset.range q,
        (∑ d ∈ q.divisors, if d ∣ a then (ArithmeticFunction.moebius d : ℂ) else 0)*ξ^(a*m) := by
      simp_rw [mobius_coprime_indicator q _ hq]
    _ = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
        (∑ a ∈ (Finset.range q).filter (fun a => d ∣ a), ξ^(a*m)) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_filter,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : d ∣ a <;> simp [h]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [sum_powers_on_multiples hξ hq (Nat.dvd_of_mem_divisors hd)]

theorem primitive_pow_mul_mod {q : ℕ} {ξ : ℂ}
    (hξ : IsPrimitiveRoot ξ q) (a m : ℕ) :
    ξ^(a*m) = ξ^(a*(m %q)) := by
  have hOne : ξ^q=1 := (hξ.pow_eq_one_iff_dvd q).mpr (dvd_refl q)
  calc
    _ = ξ^(a*(m %q+q*(m/q))) := by rw [Nat.mod_add_div]
    _ = _ := by
      rw [Nat.mul_add,pow_add,show a*(q*(m/q))=q*(a*(m/q)) by ring,
        pow_mul ξ q,hOne,one_pow,mul_one]

private theorem primitive_conj_mul_pow {q : ℕ} {ξ : ℂ}
    (hq : 0 < q) (hξ : IsPrimitiveRoot ξ q) (a j : ℕ) (hj : j ≤ q) :
    conj (ξ^(a*j)) = ξ^(a*(q-j)) := by
  have hOne : ξ^q=1 := (hξ.pow_eq_one_iff_dvd q).mpr (dvd_refl q)
  have hNormPow : ‖ξ‖^q=1 := by rw [← norm_pow,hOne,norm_one]
  have hNorm : ‖ξ‖=1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hq.ne').mp hNormPow
  have hNe : ξ ≠ 0 := by
    intro h
    rw [h,norm_zero] at hNorm
    norm_num at hNorm
  have h₁ : ξ^(a*j)*conj (ξ^(a*j))=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,hNorm,one_pow,one_pow]
    norm_num
  have h₂ : ξ^(a*j)*ξ^(a*(q-j))=1 := by
    rw [← pow_add,← Nat.mul_add,Nat.add_sub_of_le hj,mul_comm a q,pow_mul,hOne,one_pow]
  exact mul_left_cancel₀ (pow_ne_zero _ hNe) (h₁.trans h₂.symm)

private theorem norm_sq_cast_eq_mul_conj (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z*conj z := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

/-- The sum of squared Fourier values over the reduced residues is
an integer quadratic form in the coefficient row. -/
theorem primitive_unit_fourier_energy {q : ℕ} {ξ : ℂ}
    (hq : 0 < q) (hξ : IsPrimitiveRoot ξ q) (c : ℕ → ℤ) :
    (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ((‖∑ i ∈ Finset.range q, (c i : ℂ)*ξ^(a*i)‖^2 : ℝ) : ℂ)) =
      ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q, (c i : ℂ)*(c j : ℂ) *
        (∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
          (if q/d ∣ (i+(q-j))%q then ((q/d : ℕ) : ℂ) else 0)) := by
  let U := (Finset.range q).filter (fun a => a.Coprime q)
  let R := Finset.range q
  let P (a : ℕ) := ∑ i ∈ R, (c i : ℂ)*ξ^(a*i)
  have hConj (a : ℕ) : conj (P a) = ∑ j ∈ R, (c j : ℂ)*ξ^(a*(q-j)) := by
    unfold P
    simp only [map_sum,map_mul,map_intCast]
    apply Finset.sum_congr rfl
    intro j hj
    rw [primitive_conj_mul_pow hq hξ a j (Finset.mem_range.mp hj).le]
  have hTerm (a : ℕ) :
      (↑(‖P a‖^2 : ℝ) : ℂ) =
        ∑ i ∈ R, ∑ j ∈ R, (c i : ℂ)*(c j : ℂ)*ξ^(a*((i+(q-j))%q)) := by
    rw [norm_sq_cast_eq_mul_conj,hConj]
    unfold P
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← primitive_pow_mul_mod hξ a (i+(q-j)),Nat.mul_add,pow_add]
    ring
  change (∑ a ∈ U, (↑(‖P a‖^2 : ℝ) : ℂ)) = _
  calc
    _ = ∑ a ∈ U, ∑ i ∈ R, ∑ j ∈ R, (c i : ℂ)*(c j : ℂ)*ξ^(a*((i+(q-j))%q)) :=
      Finset.sum_congr rfl (fun a _ => hTerm a)
    _ = ∑ i ∈ R, ∑ a ∈ U, ∑ j ∈ R, (c i : ℂ)*(c j : ℂ)*ξ^(a*((i+(q-j))%q)) :=
      Finset.sum_comm
    _ = ∑ i ∈ R, ∑ j ∈ R, ∑ a ∈ U, (c i : ℂ)*(c j : ℂ)*ξ^(a*((i+(q-j))%q)) :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ i ∈ R, ∑ j ∈ R, (c i : ℂ)*(c j : ℂ) *
        (∑ a ∈ U, ξ^(a*((i+(q-j))%q))) := by simp only [Finset.mul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [primitive_unit_gram_kernel hq hξ]

def residueHistogram (q : ℕ) (l : List ℕ) : Array ℕ :=
  l.foldl (fun a i => a.modify i (·+1)) (Array.replicate q 0)

private theorem histogram_folding_size (l : List ℕ) (a : Array ℕ) :
    (l.foldl (fun arr i => arr.modify i (·+1)) a).size = a.size := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih => simp only [List.foldl_cons, ih, Array.size_modify]

private theorem histogram_folding_count (l : List ℕ) (a : Array ℕ)
    {i : ℕ} (hi : i < a.size) :
    (((l.foldl (fun arr k => arr.modify k (·+1)) a)[i]?).getD 0) =
      a[i]+l.count i := by
  induction l generalizing a with
  | nil => simp [hi]
  | cons j l ih =>
    have hi' : i < (a.modify j (·+1)).size := by simpa only [Array.size_modify] using hi
    rw [List.foldl_cons,ih (a.modify j (·+1)) hi',Array.getElem_modify hi']
    by_cases h : i=j
    · subst j
      simp [Nat.add_assoc,Nat.add_comm]
    · simp [Ne.symm h]

theorem residueHistogram_getD (q : ℕ) (l : List ℕ) {i : ℕ} (hi : i < q) :
    ((residueHistogram q l)[i]?).getD 0 = l.count i := by
  unfold residueHistogram
  have ha : i < (Array.replicate q (0 : ℕ)).size := by simpa using hi
  rw [histogram_folding_count l (Array.replicate q 0) ha]
  simp

/-- Each input contributes its coefficient exactly once after sorting
the inputs into their residue bins. -/
theorem sum_histogram_weight_eq (q : ℕ) (l : List ℕ) (W : ℕ → ℂ)
    (hl : ∀ i ∈ l, i < q) :
    (∑ i ∈ Finset.range q, (((residueHistogram q l)[i]?).getD 0 : ℂ)*W i) =
      (l.map W).sum := by
  have hCounts : (∑ i ∈ Finset.range q, (((residueHistogram q l)[i]?).getD 0 : ℂ)*W i) =
      ∑ i ∈ Finset.range q, (l.count i : ℂ)*W i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [residueHistogram_getD q l (Finset.mem_range.mp hi)]
  rw [hCounts]
  clear hCounts
  induction l with
  | nil => simp
  | cons k l ih =>
    have hk : k < q := hl k (by simp)
    have hl' : ∀ i ∈ l, i < q := fun i hi => hl i (by simp [hi])
    have hPoint (i : ℕ) :
        ((k::l).count i : ℂ)*W i =
          (if i=k then W k else 0)+(l.count i : ℂ)*W i := by
      by_cases h : i=k
      · subst i
        simp [Nat.cast_add,add_mul,add_comm]
      · simp [h,Ne.symm h]
    simp_rw [hPoint,Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq',ite_eq_left (Finset.mem_range.mpr hk),ih hl']
    simp

def modularAddList (q : ℕ) (xs ys : List ℕ) : List ℕ :=
  xs.flatMap (fun x => ys.map (fun y => (x+y)%q))

noncomputable def listSpectrum (ξ : ℂ) (a : ℕ) (xs : List ℕ) : ℂ :=
  (xs.map (fun x => ξ^(a*x))).sum

/-- The spectrum of the convolution of two residue lists is the product
of their spectra. Reduction modulo the period leaves the powers unchanged. -/
theorem listSpectrum_modularAddList {q : ℕ} {ξ : ℂ} (hξ : IsPrimitiveRoot ξ q)
    (a : ℕ) (xs ys : List ℕ) :
    listSpectrum ξ a (modularAddList q xs ys) = listSpectrum ξ a xs*listSpectrum ξ a ys := by
  have hRow (x : ℕ) :
      listSpectrum ξ a (ys.map (fun y => (x+y)%q)) = ξ^(a*x)*listSpectrum ξ a ys := by
    induction ys with
    | nil => simp [listSpectrum]
    | cons y ys ih =>
      simp only [List.map_cons,listSpectrum,List.sum_cons] at ih ⊢
      rw [← primitive_pow_mul_mod hξ a (x+y),Nat.mul_add,pow_add,ih,mul_add]
  induction xs with
  | nil => simp [modularAddList,listSpectrum]
  | cons x xs ih =>
    change listSpectrum ξ a (ys.map (fun y => (x+y)%q) ++ modularAddList q xs ys) =
      listSpectrum ξ a (x::xs)*listSpectrum ξ a ys
    have hAdd (p r : List ℕ) : listSpectrum ξ a (p++r)=listSpectrum ξ a p+listSpectrum ξ a r := by
      simp [listSpectrum]
    rw [hAdd,hRow,ih]
    simp only [listSpectrum,List.map_cons,List.sum_cons,add_mul]

theorem modularAddList_lt {q : ℕ} (hq : 0 < q) (xs ys : List ℕ) :
    ∀ x ∈ modularAddList q xs ys, x < q := by
  intro x hx
  unfold modularAddList at hx
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hx
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  exact Nat.mod_lt _ hq

/-- Fourier transforms of the three histogram rows used in the Gram
certificate. The second and third rows carry scales 8e² and 16e³. -/
theorem signed_histogram_fourier {q : ℕ} {ξ : ℂ} (hq : 0 < q) (hξ : IsPrimitiveRoot ξ q)
    (a : ℕ) (orbit : List ℕ) (hOrb : ∀ i ∈ orbit, i < q) :
    let e : ℂ := orbit.length
    let S := listSpectrum ξ a orbit
    let l₂ := modularAddList q orbit orbit
    let l₃ := modularAddList q l₂ orbit
    let H (l : List ℕ) (i : ℕ) : ℂ := ((residueHistogram q l)[i]?.getD 0 : ℂ)
    (∑ i ∈ Finset.range q, H orbit i * ξ^(a*i)) = S ∧
    (∑ i ∈ Finset.range q, (8*H l₂ i-e*H orbit i)*ξ^(a*i)) = 8*S^2-e*S ∧
    (∑ i ∈ Finset.range q, (16*H l₃ i-4*e*H l₂ i-e^2*H orbit i)*ξ^(a*i)) =
      16*S^3-4*e*S^2-e^2*S := by
  let e : ℂ := orbit.length
  let S := listSpectrum ξ a orbit
  let l₂ := modularAddList q orbit orbit
  let l₃ := modularAddList q l₂ orbit
  let H (l : List ℕ) (i : ℕ) : ℂ := ((residueHistogram q l)[i]?.getD 0 : ℂ)
  have hTwo : listSpectrum ξ a l₂ = S^2 := by
    dsimp only [l₂,S]
    rw [listSpectrum_modularAddList hξ,pow_two]
  have hThree : listSpectrum ξ a l₃ = S^3 := by
    dsimp only [l₃]
    rw [listSpectrum_modularAddList hξ,hTwo,← pow_succ]
  have hBase : (∑ i ∈ Finset.range q, H orbit i * ξ^(a*i)) = S :=
    sum_histogram_weight_eq q orbit (fun i => ξ^(a*i)) hOrb
  have hSq : (∑ i ∈ Finset.range q, H l₂ i * ξ^(a*i)) = S^2 :=
    (sum_histogram_weight_eq q l₂ (fun i => ξ^(a*i)) (modularAddList_lt hq orbit orbit)).trans hTwo
  have hCube : (∑ i ∈ Finset.range q, H l₃ i * ξ^(a*i)) = S^3 :=
    (sum_histogram_weight_eq q l₃ (fun i => ξ^(a*i)) (modularAddList_lt hq l₂ orbit)).trans hThree
  change _ ∧ (∑ i ∈ Finset.range q, (8*H l₂ i-e*H orbit i)*ξ^(a*i)) = _ ∧
    (∑ i ∈ Finset.range q, (16*H l₃ i-4*e*H l₂ i-e^2*H orbit i)*ξ^(a*i)) = _
  refine ⟨hBase,?_,?_⟩
  · simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,hSq,hBase]
    rfl
  · simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,hCube,hSq,hBase]
    rfl

end GoldbachLinnikResearch

end

section

namespace GoldbachLinnikResearch

structure GramRow where
  modulus : ℕ
  period : ℕ
  primes : List ℕ
deriving DecidableEq

/-- A finite portion of odd squarefree moduli for the joint Gram sum. -/
def jointGramRows : List GramRow := [
  ⟨3,2,[3]⟩,
  ⟨5,4,[5]⟩,
  ⟨7,3,[7]⟩,
  ⟨11,10,[11]⟩,
  ⟨13,12,[13]⟩,
  ⟨15,4,[3,5]⟩,
  ⟨17,8,[17]⟩,
  ⟨19,18,[19]⟩,
  ⟨21,6,[3,7]⟩,
  ⟨23,11,[23]⟩,
  ⟨31,5,[31]⟩,
  ⟨33,10,[3,11]⟩,
  ⟨35,12,[5,7]⟩,
  ⟨39,12,[3,13]⟩,
  ⟨41,20,[41]⟩,
  ⟨43,14,[43]⟩,
  ⟨47,23,[47]⟩,
  ⟨51,8,[3,17]⟩,
  ⟨55,20,[5,11]⟩,
  ⟨57,18,[3,19]⟩,
  ⟨65,12,[5,13]⟩,
  ⟨73,9,[73]⟩,
  ⟨85,8,[5,17]⟩,
  ⟨89,11,[89]⟩,
  ⟨91,12,[7,13]⟩,
  ⟨93,10,[3,31]⟩,
  ⟨105,12,[3,5,7]⟩,
  ⟨127,7,[127]⟩,
  ⟨129,14,[3,43]⟩,
  ⟨195,12,[3,5,13]⟩,
  ⟨255,8,[3,5,17]⟩
]

def GramRow.Valid (r : GramRow) : Prop :=
  1 < r.modulus ∧ r.modulus % 2 = 1 ∧ 0 < r.period ∧ r.period ≤ 36 ∧
  r.primes.prod = r.modulus ∧ r.primes.Nodup ∧ (∀ p ∈ r.primes, p.Prime) ∧
  (2 : ℕ)^r.period % r.modulus = 1 ∧
  (∀ j ∈ List.range r.period, j ≠ 0 → (2 : ℕ)^j % r.modulus ≠ 1)

instance (r : GramRow) : Decidable r.Valid := by unfold GramRow.Valid; infer_instance

theorem jointGramRows_valid : ∀ r ∈ jointGramRows, r.Valid := by decide +kernel

theorem jointGramRows_distinct : (jointGramRows.map GramRow.modulus).Nodup := by decide +kernel

def negAndPosDivisors : List ℕ → List (ℕ × ℤ)
  | [] => [(1,1)]
  | p :: ps =>
    let prev := negAndPosDivisors ps
    prev.map (fun (d,s) => (d,-s)) ++ prev.map (fun (d,s) => (p*d,s))

def radixPow (j : ℕ) : ℕ := (1 : ℕ) <<< (16*j)

def packedOrbit (r : GramRow) : ℕ :=
  (List.range r.period).foldl
    (fun x j => x+radixPow ((2 : ℕ)^j % r.modulus)) 0

def foldCyclic (q x : ℕ) : ℕ :=
  let b := radixPow q
  x % b + (x / b) % b + x/(b*b)

def radixDigit (x j : ℕ) : ℤ :=
  (((x >>> (16*j)) % 65536) : ℕ)

def gramRowsAt (r : GramRow) : Array (ℤ × ℤ × ℤ) :=
  let a := packedOrbit r
  let b := foldCyclic r.modulus (a^2)
  let c := foldCyclic r.modulus (a^3)
  let k : ℤ := r.period
  ((List.range r.modulus).map fun j =>
    let p := radixDigit a j
    let q := radixDigit b j
    let s := radixDigit c j
    (p,8*q-k*p,16*s-4*k*q-k^2*p)).toArray

def addTriple (x y : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (x.1+y.1,x.2.1+y.2.1,x.2.2+y.2.2)

def columnGrams (q d : ℕ) (rows : Array (ℤ × ℤ × ℤ)) : ℤ × ℤ × ℤ :=
  (List.range d).foldl (fun acc j =>
    let x := (List.range (q/d)).foldl
      (fun u k => addTriple u (rows[j+k*d]?.getD (0,0,0))) (0,0,0)
    addTriple acc (x.1^2,x.2.1^2,x.2.2^2)) (0,0,0)

def gramNumerators (r : GramRow) : ℤ × ℤ × ℤ :=
  let rows := gramRowsAt r
  (negAndPosDivisors r.primes).foldl (fun acc (d,s) =>
    let x := columnGrams r.modulus d rows
    let c := (d:ℤ)*s
    addTriple acc (c*x.1,c*x.2.1,c*x.2.2)) (0,0,0)

/-- The rational saving relative to 85/32 times the linear modulus Gram
term. The two signed polynomials have denominators 8e² and 16e³. -/
def jointGramSaving (r : GramRow) : ℚ :=
  let n := gramNumerators r
  let k : ℤ := r.period
  let f : ℤ := ((r.primes.map (fun p : ℕ => p-1)).prod : ℕ)
  ((680*k^4*n.1-4*k^2*n.2.1-4*n.2.2 : ℤ) : ℚ) /
    ((256*f^2*k^6 : ℤ) : ℚ)

def jointGramLowerBound : ℚ :=
  (jointGramRows.map jointGramSaving).sum

end GoldbachLinnikResearch

end

section

open Finset

namespace GoldbachLinnikResearch

private theorem sum_over_residue_fibre {q d b : ℕ}
    (hd : 0 < d) (hdq : d ∣ q) (hb : b < d) (c : ℕ → ℤ) :
    (∑ k ∈ range (q/d), c (b+k*d)) =
      ∑ i ∈ (range q).filter (fun i => i %d=b), c i := by
  refine Finset.sum_bij (fun k _ => b+k*d) ?_ ?_ ?_ ?_
  · intro k hk
    have hkq : k < q/d := mem_range.mp hk
    have hlt : b+k*d < q := by
      calc
        _ < d+k*d := Nat.add_lt_add_right hb (k*d)
        _ = (k+1)*d := by ring
        _ ≤ (q/d)*d := Nat.mul_le_mul_right _ (by omega)
        _ = q := Nat.div_mul_cancel hdq
    have hmod : (b+k*d)%d = b := by simp [Nat.add_mod,Nat.mod_eq_of_lt hb]
    exact mem_filter.mpr ⟨mem_range.mpr hlt,hmod⟩
  · intro k _ l _ h
    apply Nat.eq_of_mul_eq_mul_right hd
    exact Nat.add_left_cancel h
  · intro i hi
    obtain ⟨hi,hmod⟩ := mem_filter.mp hi
    refine ⟨i/d,mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr ?_),?_⟩
    · rw [Nat.div_mul_cancel hdq]
      exact mem_range.mp hi
    · simpa only [hmod,mul_comm (i/d) d] using Nat.mod_add_div i d
  · intro i _
    rfl

private theorem dvd_residue_difference_iff {q d i j : ℕ} (hdq : d ∣ q) (hj : j ≤ q) :
    d ∣ (i+(q-j))%q ↔ i %d=j %d := by
  rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ hdq,← Nat.dvd_iff_mod_eq_zero,
    ← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_natCast_iff' i j d,
    Nat.cast_add,Nat.cast_sub hj,(ZMod.natCast_eq_zero_iff q d).mpr hdq,
    zero_sub,← sub_eq_add_neg,sub_eq_zero]

/-- Squaring the residue-column sums is the same as retaining exactly
the pairs with equal residues in the integer quadratic form. -/
theorem column_gram_eq_quadratic {q d : ℕ} (hd : 0 < d) (hdq : d ∣ q) (c : ℕ → ℤ) :
    (∑ b ∈ range d, (∑ k ∈ range (q/d), c (b+k*d))^2) =
      ∑ i ∈ range q, ∑ j ∈ range q, if d ∣ (i+(q-j))%q then c i*c j else 0 := by
  let C (b : ℕ) := ∑ k ∈ (range q).filter (fun k => k %d=b), c k
  calc
    _ = ∑ b ∈ range d, (C b)^2 := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [sum_over_residue_fibre hd hdq (mem_range.mp hb)]
    _ = ∑ b ∈ range d, ∑ i ∈ (range q).filter (fun i => i %d=b), c i*C b := by
      apply Finset.sum_congr rfl
      intro b _
      rw [← Finset.sum_mul,pow_two]
    _ = ∑ b ∈ range d, ∑ i ∈ (range q).filter (fun i => i %d=b), c i*C (i %d) := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
    _ = ∑ i ∈ range q, c i*C (i %d) :=
      Finset.sum_fiberwise_of_maps_to (g := fun i => i %d)
        (fun i _ => mem_range.mpr (Nat.mod_lt i hd)) _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      unfold C
      rw [Finset.sum_filter,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [dvd_residue_difference_iff hdq (mem_range.mp hj).le]
      by_cases h : i %d=j %d
      · rw [ite_eq_left h.symm,ite_eq_left h]
      · rw [ite_eq_right (Ne.symm h),ite_eq_right h,mul_zero]

/-- Collect the Möbius multipliers after grouping by equal residues. -/
theorem collect_divisor_quadratic (q : ℕ) (c : ℕ → ℤ) :
    (∑ d ∈ q.divisors, (ArithmeticFunction.moebius d * (((q/d) : ℕ) : ℤ)) *
      (∑ i ∈ range q, ∑ j ∈ range q, if q/d ∣ (i+(q-j))%q then c i*c j else 0)) =
      ∑ i ∈ range q, ∑ j ∈ range q, c i*c j *
        (∑ d ∈ q.divisors, ArithmeticFunction.moebius d *
          (if q/d ∣ (i+(q-j))%q then (((q/d) : ℕ) : ℤ) else 0)) := by
  let w (i j d : ℕ) := c i*c j * (ArithmeticFunction.moebius d *
    (if q/d ∣ (i+(q-j))%q then (((q/d) : ℕ) : ℤ) else 0))
  calc
    _ = ∑ d ∈ q.divisors, ∑ i ∈ range q, ∑ j ∈ range q, w i j d := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : q/d ∣ (i+(q-j))%q <;> simp [w,h,mul_assoc,mul_left_comm,mul_comm]
    _ = ∑ i ∈ range q, ∑ d ∈ q.divisors, ∑ j ∈ range q, w i j d :=
      Finset.sum_comm
    _ = ∑ i ∈ range q, ∑ j ∈ range q, ∑ d ∈ q.divisors, w i j d :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = _ := by simp only [w,Finset.mul_sum]


abbrev GramVector := ℤ × ℤ × ℤ

def dyadicOrbitResidues (r : GramRow) : List ℕ :=
  (List.range r.period).map (fun j => (2 : ℕ)^j %r.modulus)

def unpackedGramRows (r : GramRow) : Array GramVector :=
  let a := dyadicOrbitResidues r
  let b := modularAddList r.modulus a a
  let c := modularAddList r.modulus b a
  let counts1 := residueHistogram r.modulus a
  let counts2 := residueHistogram r.modulus b
  let counts3 := residueHistogram r.modulus c
  let k : ℤ := r.period
  ((List.range r.modulus).map fun j =>
    let x := Int.ofNat ((counts1[j]?).getD 0)
    let y := Int.ofNat ((counts2[j]?).getD 0)
    let z := Int.ofNat ((counts3[j]?).getD 0)
    (x,8*y-k*x,16*z-4*k*y-k^2*x)).toArray

private def divisorEntry (q d : ℕ) : ℕ × ℤ := (q/d,ArithmeticFunction.moebius d)

private def divisorData (r : GramRow) : Prop :=
  (negAndPosDivisors r.primes).Nodup ∧
  (negAndPosDivisors r.primes).toFinset =
    r.modulus.divisors.image (divisorEntry r.modulus) ∧
  (∀ d ∈ r.modulus.divisors, ∀ e ∈ r.modulus.divisors,
    divisorEntry r.modulus d = divisorEntry r.modulus e → d=e) ∧
  (r.primes.map (fun p => p-1)).prod = r.modulus.totient

private instance (r : GramRow) : Decidable (divisorData r) := by
  unfold divisorData
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem jointGramRows_divisors : ∀ r ∈ jointGramRows, divisorData r := by
  decide +kernel

theorem gramRow_totient_eq (r : GramRow) (hr : r ∈ jointGramRows) :
    (r.primes.map (fun p => p-1)).prod = r.modulus.totient :=
  (jointGramRows_divisors r hr).2.2.2

private theorem sum_list_range_eq {A : Type*} [AddCommMonoid A] (n : ℕ) (f : ℕ → A) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  rw [← List.sum_toFinset f List.nodup_range,List.toFinset_range]

private theorem foldl_triple_zero {A : Type*} (l : List A) (f : A → GramVector) :
    l.foldl (fun x i => addTriple x (f i)) (0,0,0) = (l.map f).sum := by
  have h (v : GramVector) :
      l.foldl (fun x i => addTriple x (f i)) v = v+(l.map f).sum := by
    induction l generalizing v with
    | nil => simp
    | cons i l ih =>
      simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih]
      change (v+f i)+(l.map f).sum=v+(f i+(l.map f).sum)
      exact add_assoc _ _ _
  rw [h]
  exact zero_add _

private theorem columnGrams_eq (q d : ℕ) (rows : Array GramVector) :
    columnGrams q d rows =
      ∑ b ∈ Finset.range d,
        ((∑ k ∈ Finset.range (q/d), (rows[b+k*d]?.getD (0,0,0)).1)^2,
          (∑ k ∈ Finset.range (q/d), (rows[b+k*d]?.getD (0,0,0)).2.1)^2,
          (∑ k ∈ Finset.range (q/d), (rows[b+k*d]?.getD (0,0,0)).2.2)^2) := by
  unfold columnGrams
  simp_rw [foldl_triple_zero,sum_list_range_eq,Prod.fst_sum,Prod.snd_sum]
  simp only [Prod.fst_sum]

private def rowQuadratic (r : GramRow) (d : ℕ) (c : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range r.modulus, ∑ j ∈ Finset.range r.modulus,
    if d ∣ (i+(r.modulus-j))%r.modulus then c i*c j else 0

theorem gramNumerators_eq_of_histograms (r : GramRow) (hr : r ∈ jointGramRows)
    (hPacked : gramRowsAt r = unpackedGramRows r) :
    let coeff (j : ℕ) := (unpackedGramRows r)[j]?.getD (0,0,0)
    gramNumerators r =
      ∑ d ∈ r.modulus.divisors,
        let m := r.modulus/d
        let w := (ArithmeticFunction.moebius d)*((m : ℕ) : ℤ)
        (w*rowQuadratic r m (fun j => (coeff j).1),
          w*rowQuadratic r m (fun j => (coeff j).2.1),
          w*rowQuadratic r m (fun j => (coeff j).2.2)) := by
  have hData := jointGramRows_divisors r hr
  have hq : 0 < r.modulus := by have h := (jointGramRows_valid r hr).1; omega
  have hInj : Set.InjOn (divisorEntry r.modulus) (↑r.modulus.divisors : Set ℕ) := by
    intro d hd e he h
    exact hData.2.2.1 d hd e he h
  unfold gramNumerators
  rw [hPacked,foldl_triple_zero,← List.sum_toFinset _ hData.1,
    hData.2.1,Finset.sum_image hInj]
  apply Finset.sum_congr rfl
  intro d hd
  have hdv : d ∣ r.modulus := Nat.dvd_of_mem_divisors hd
  have hd₀ : 0 < d := Nat.pos_of_mem_divisors hd
  have hm : 0 < r.modulus/d := Nat.div_pos (Nat.le_of_dvd hq hdv) hd₀
  have hmd : r.modulus/d ∣ r.modulus := Nat.div_dvd_of_dvd hdv
  let A := unpackedGramRows r
  let g (j : ℕ) := (A[j]?).getD (0,0,0)
  let m := r.modulus/d
  let P : GramVector :=
    (rowQuadratic r m (fun j => (g j).1),
      rowQuadratic r m (fun j => (g j).2.1),
      rowQuadratic r m (fun j => (g j).2.2))
  have hC : columnGrams r.modulus m A = P := by
    rw [columnGrams_eq]
    apply Prod.ext
    · rw [Prod.fst_sum]
      exact column_gram_eq_quadratic hm hmd (fun j => (g j).1)
    · apply Prod.ext
      · rw [Prod.snd_sum,Prod.fst_sum]
        exact column_gram_eq_quadratic hm hmd (fun j => (g j).2.1)
      · rw [Prod.snd_sum,Prod.snd_sum]
        exact column_gram_eq_quadratic hm hmd (fun j => (g j).2.2)
  change (((m : ℤ)*ArithmeticFunction.moebius d)*(columnGrams r.modulus m A).1,
    ((m : ℤ)*ArithmeticFunction.moebius d)*(columnGrams r.modulus m A).2.1,
    ((m : ℤ)*ArithmeticFunction.moebius d)*(columnGrams r.modulus m A).2.2) =
      (ArithmeticFunction.moebius d*(m : ℤ)*P.1,
        ArithmeticFunction.moebius d*(m : ℤ)*P.2.1,
        ArithmeticFunction.moebius d*(m : ℤ)*P.2.2)
  rw [hC,mul_comm (m : ℤ) (ArithmeticFunction.moebius d)]

private theorem mod_add_eq_iff {q a b j : ℕ} (ha : a < q) (hb : b < q) (hj : j < q) :
    (a+b)%q=j ↔ b=(j+q-a)%q := by
  have hCast : (((j+q-a : ℕ)) : ZMod q) = (j : ZMod q)-(a : ZMod q) := by
    rw [Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_self,add_zero]
  calc
    _ ↔ (a : ZMod q)+(b : ZMod q)=(j : ZMod q) := by
      rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hj]
    _ ↔ (b : ZMod q)=(j : ZMod q)-(a : ZMod q) := by
      rw [eq_sub_iff_add_eq,add_comm (b : ZMod q)]
    _ ↔ _ := by
      rw [← hCast,ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hb]

private theorem count_shift_and_reduce {q a j : ℕ} (ha : a < q) (hj : j < q)
    (ys : List ℕ) (hys : ∀ b ∈ ys, b < q) :
    (ys.map (fun b => (a+b)%q)).count j = ys.count ((j+q-a)%q) := by
  induction ys with
  | nil => simp
  | cons b ys ih =>
    have hb := hys b (by simp)
    have hrest : ∀ t ∈ ys, t < q := fun b hb => hys b (by simp [hb])
    have hEq := mod_add_eq_iff ha hb hj
    simp only [List.map_cons,List.count_cons,ih hrest,beq_iff_eq,hEq]

private theorem count_modular_add {q j : ℕ} (hj : j < q)
    (xs ys : List ℕ) (hxs : ∀ a ∈ xs, a < q) (hys : ∀ b ∈ ys, b < q) :
    (modularAddList q xs ys).count j =
      (xs.map (fun a => ys.count ((j+q-a)%q))).sum := by
  unfold modularAddList
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := hxs a (by simp)
    have htail : ∀ x ∈ xs, x < q := fun x hx => hxs x (by simp [hx])
    simp only [List.flatMap_cons,List.count_append,List.map_cons,List.sum_cons,
      count_shift_and_reduce ha hj ys hys,ih htail]

def convolutionCounts (q : ℕ) (orbit : List ℕ) (counts : Array ℕ) : Array ℕ :=
  ((List.range q).map fun j =>
    (orbit.map fun a => (counts[(j+q-a)%q]?).getD 0).sum).toArray

private theorem convolutionCounts_getD {q j : ℕ} (hj : j < q)
    (orbit ys : List ℕ) (counts : Array ℕ)
    (horbit : ∀ a ∈ orbit, a < q) (hys : ∀ a ∈ ys, a < q)
    (hcounts : ∀ k < q, (counts[k]?).getD 0 = ys.count k) :
    ((convolutionCounts q orbit counts)[j]?).getD 0 =
      (modularAddList q orbit ys).count j := by
  unfold convolutionCounts
  simp only [List.getElem?_toArray,List.getElem?_map,List.getElem?_range hj,Option.map_some,Option.getD_some]
  rw [count_modular_add hj orbit ys horbit hys]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  exact hcounts _ (Nat.mod_lt _ (by omega))

/-- The three rows can be evaluated by two small cyclic convolutions
instead of repeated updates of a cube-sized histogram. -/
def convolvedGramRows (r : GramRow) : Array GramVector :=
  let orbit := dyadicOrbitResidues r
  let counts1 := ((List.range r.modulus).map orbit.count).toArray
  let counts2 := convolutionCounts r.modulus orbit counts1
  let counts3 := convolutionCounts r.modulus orbit counts2
  let k : ℤ := r.period
  ((List.range r.modulus).map fun j =>
    let x := Int.ofNat ((counts1[j]?).getD 0)
    let y := Int.ofNat ((counts2[j]?).getD 0)
    let z := Int.ofNat ((counts3[j]?).getD 0)
    (x,8*y-k*x,16*z-4*k*y-k^2*x)).toArray

private theorem flatMap_map_swap_perm (xs ys : List ℕ) (f : ℕ → ℕ → ℕ) :
    List.Perm (xs.flatMap (fun x => ys.map (f x)))
      (ys.flatMap (fun y => xs.map (fun x => f x y))) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.map_cons]
    exact (ih.append_left (ys.map (f a))).trans (List.map_append_flatMap_perm ys _ _)

theorem convolvedGramRows_eq_unpacked (r : GramRow) (hq : 0 < r.modulus) :
    convolvedGramRows r = unpackedGramRows r := by
  let A := dyadicOrbitResidues r
  let C1 := ((List.range r.modulus).map A.count).toArray
  let C2 := convolutionCounts r.modulus A C1
  let C3 := convolutionCounts r.modulus A C2
  have hA : ∀ a ∈ A, a < r.modulus := by
    intro a ha
    change a ∈ (List.range r.period).map (fun j => (2 : ℕ)^j %r.modulus) at ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    exact Nat.mod_lt _ hq
  have h1 (j : ℕ) (hj : j < r.modulus) : (C1[j]?).getD 0 = A.count j := by
    simp only [C1,List.getElem?_toArray,List.getElem?_map,List.getElem?_range hj,
      Option.map_some,Option.getD_some]
  have h2 (j : ℕ) (hj : j < r.modulus) :
      (C2[j]?).getD 0 = (modularAddList r.modulus A A).count j :=
    convolutionCounts_getD hj A A C1 hA hA h1
  have h3 (j : ℕ) (hj : j < r.modulus) :
      (C3[j]?).getD 0 = (modularAddList r.modulus (modularAddList r.modulus A A) A).count j := by
    rw [convolutionCounts_getD hj A _ C2 hA (modularAddList_lt hq A A) h2]
    -- Convolution of two residue histograms is commutative.
    let B := modularAddList r.modulus A A
    have hSwap : List.Perm (modularAddList r.modulus A B) (modularAddList r.modulus B A) := by
      simpa only [modularAddList,Nat.add_comm] using
        flatMap_map_swap_perm A B (fun x y => (x+y)%r.modulus)
    exact hSwap.count_eq _
  unfold convolvedGramRows unpackedGramRows
  apply congrArg List.toArray
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  change (Int.ofNat ((C1[j]?).getD 0),
    8*(Int.ofNat ((C2[j]?).getD 0))-(r.period : ℤ)*(Int.ofNat ((C1[j]?).getD 0)),
    16*(Int.ofNat ((C3[j]?).getD 0))-4*(r.period : ℤ)*(Int.ofNat ((C2[j]?).getD 0))-
      (r.period : ℤ)^2*(Int.ofNat ((C1[j]?).getD 0))) = _
  rw [h1 j hj',h2 j hj',h3 j hj']
  simp only [residueHistogram_getD _ _ hj']
  rfl

end GoldbachLinnikResearch

end

section

open GoldbachLiLiuPackedHead

namespace GoldbachLinnikResearch

private theorem radixPow_eq_power (j : ℕ) : radixPow j = 65536^j := by
  rw [radixPow,Nat.shiftLeft_eq_mul_pow,one_mul,pow_mul]
  norm_num

private theorem packedOrbit_eq_pack (r : GramRow) :
    packedOrbit r = pack 65536 (dyadicOrbitResidues r) := by
  let f (j : ℕ) := radixPow ((2 : ℕ)^j %r.modulus)
  have h (l : List ℕ) (z : ℕ) :
      l.foldl (fun x j => x+f j) z = z+(l.map f).sum := by
    induction l generalizing z with
    | nil => simp
    | cons a l ih => simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons,add_assoc]
  unfold packedOrbit dyadicOrbitResidues pack
  rw [h,zero_add,List.map_map]
  simp only [f,radixPow_eq_power]
  rfl

private theorem radixDigit_eq_digit (x j : ℕ) :
    radixDigit x j = (digit 65536 x j : ℤ) := by
  unfold radixDigit digit
  rw [Nat.shiftRight_eq_div_pow,pow_mul]
  norm_num


private def unwrappedAddList (xs ys : List ℕ) : List ℕ :=
  xs.flatMap (fun a => ys.map (fun b => a+b))

private theorem unwrappedAddList_length (xs ys : List ℕ) :
    (unwrappedAddList xs ys).length = xs.length*ys.length := by
  induction xs with
  | nil => simp [unwrappedAddList]
  | cons a xs ih =>
    change ((ys.map (fun b => a+b)) ++ unwrappedAddList xs ys).length = _
    rw [List.length_append,List.length_map,ih,List.length_cons,add_mul,one_mul,add_comm]

private theorem pack_append_list (B : ℕ) (xs ys : List ℕ) :
    pack B (xs++ys) = pack B xs + pack B ys := by simp [pack,List.map_append]

private theorem pack_add_unwrapped (B : ℕ) (xs ys : List ℕ) :
    pack B (unwrappedAddList xs ys) = pack B xs * pack B ys := by
  have step (a : ℕ) : pack B (ys.map (fun b => a+b)) = B^a * pack B ys := by
    induction ys with
    | nil => simp [pack]
    | cons b ys ih =>
      change B^(a+b)+pack B (ys.map (fun b => a+b)) = B^a*(B^b+pack B ys)
      rw [pow_add,ih,mul_add]
  induction xs with
  | nil => simp [unwrappedAddList,pack]
  | cons a xs ih =>
    change pack B ((ys.map (fun b => a+b)) ++ unwrappedAddList xs ys) =
      (B^a+pack B xs)*pack B ys
    rw [pack_append_list,step,ih,add_mul]

private theorem map_mod_unwrapped (q : ℕ) (xs ys : List ℕ) :
    (unwrappedAddList xs ys).map (·%q) =
      modularAddList q (xs.map (·%q)) (ys.map (·%q)) := by
  unfold unwrappedAddList modularAddList
  simp only [List.map_flatMap,List.flatMap_map,List.map_map]
  congr 1
  funext a
  apply List.map_congr_left
  intro b _
  exact Nat.add_mod a b q

private def radixBlock (q k : ℕ) (xs : List ℕ) : ℕ :=
  pack 65536 ((xs.filter (fun x => x/q=k)).map (·%q))

private theorem radixBlock_lt (q k : ℕ) (xs : List ℕ) (hq : 0<q)
    (hlen : xs.length < 65536) :
    radixBlock q k xs < 65536^q := by
  let ys := (xs.filter (fun x => x/q=k)).map (·%q)
  have hy (x : ℕ) (hx : x∈ys) : x<q := by
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact Nat.mod_lt _ hq
  have hLen : ys.length < 65536 := by
    simp only [ys,List.length_map]
    exact (List.length_filter_le _ _).trans_lt hlen
  change pack 65536 ys < _
  calc
    _ ≤ (ys.map (fun _ => (65536:ℕ)^(q-1))).sum :=
      List.sum_le_sum (fun x hx => Nat.pow_le_pow_right (by decide) (by have := hy x hx; omega))
    _ = ys.length*65536^(q-1) := by simp
    _ < 65536*65536^(q-1) := Nat.mul_lt_mul_of_pos_right hLen (by positivity)
    _ = 65536^q := by
      rw [mul_comm,← pow_succ,show q-1+1=q by omega]

private theorem radixBlock_cons (q k x : ℕ) (xs : List ℕ) :
    radixBlock q k (x::xs) =
      if x/q=k then 65536^(x %q)+radixBlock q k xs else radixBlock q k xs := by
  by_cases h : x/q=k <;> simp [radixBlock,pack,h]

private theorem eq_zero_one_two_of_lt_three (k : ℕ) (h : k<3) :
    k=0 ∨ k=1 ∨ k=2 := by omega

private theorem pack_split_three (q : ℕ) (xs : List ℕ) (hq : 0<q)
    (hx : ∀ x ∈ xs, x<3*q) :
    pack 65536 xs =
      radixBlock q 0 xs+65536^q*(radixBlock q 1 xs+65536^q*radixBlock q 2 xs) := by
  induction xs with
  | nil => simp [pack,radixBlock]
  | cons x xs ih =>
    have hx' := hx x (by simp)
    have htail : ∀ z ∈ xs, z<3*q := fun z hz => hx z (List.mem_cons_of_mem _ hz)
    have hb : x/q < 3 := (Nat.div_lt_iff_lt_mul hq).mpr hx'
    have hp : (65536 : ℕ)^x = 65536^(x %q)*(65536^q)^(x/q) := by
      rw [← pow_mul,← pow_add,Nat.mod_add_div]
    change 65536^x+pack 65536 xs = _
    rw [hp,ih htail]
    rcases eq_zero_one_two_of_lt_three (x/q) hb with h|h|h <;>
      simp [radixBlock_cons,h] <;> ring

private theorem pack_residue_blocks (q : ℕ) (xs : List ℕ) (hq : 0<q)
    (hx : ∀ x ∈ xs, x<3*q) :
    pack 65536 (xs.map (·%q)) =
      radixBlock q 0 xs+radixBlock q 1 xs+radixBlock q 2 xs := by
  induction xs with
  | nil => simp [pack,radixBlock]
  | cons x xs ih =>
    have hx' := hx x (by simp)
    have htail : ∀ z ∈ xs, z<3*q := fun z hz => hx z (List.mem_cons_of_mem _ hz)
    have hb : x/q<3 := (Nat.div_lt_iff_lt_mul hq).mpr hx'
    change 65536^(x %q)+pack 65536 (xs.map (·%q))=_
    rw [ih htail]
    rcases eq_zero_one_two_of_lt_three (x/q) hb with h|h|h <;>
      simp [radixBlock_cons,h] <;> ring

/-- The block algorithm extracts the three bounded base-65536 pieces
and sums them, without evaluating large divisions by a non-power. -/
theorem foldCyclic_eq_pack_residues (q : ℕ) (xs : List ℕ) (hq : 0<q)
    (hx : ∀ x ∈ xs, x<3*q) (hlen : xs.length<65536) :
    foldCyclic q (pack 65536 xs) = pack 65536 (xs.map (·%q)) := by
  let D := (65536 : ℕ)^q
  let A := radixBlock q 0 xs
  let B := radixBlock q 1 xs
  let C := radixBlock q 2 xs
  let X := pack 65536 xs
  have hD : 0<D := by dsimp only [D]; positivity
  have hA : A<D := radixBlock_lt q 0 xs hq hlen
  have hB : B<D := radixBlock_lt q 1 xs hq hlen
  have hX : X=A+D*(B+D*C) := pack_split_three q xs hq hx
  have hmod : X %D=A := by rw [hX,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hA]
  have hdiv : X/D=B+D*C := by
    rw [hX,Nat.add_mul_div_left _ _ hD,Nat.div_eq_of_lt hA,zero_add]
  have hmod2 : (X/D)%D=B := by rw [hdiv,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hB]
  have hdiv2 : X/(D*D)=C := by
    rw [← Nat.div_div_eq_div_mul,hdiv,Nat.add_mul_div_left _ _ hD,Nat.div_eq_of_lt hB,zero_add]
  unfold foldCyclic
  rw [radixPow_eq_power]
  change X %D + (X/D)%D + X/(D*D) = _
  rw [hmod,hmod2,hdiv2]
  exact (pack_residue_blocks q xs hq hx).symm

/-- Base-65536 packing has no carries for the certified first, second
and third convolution rows. -/
theorem gramRowsAt_eq_histograms (r : GramRow) (hv : r.Valid) :
    gramRowsAt r = unpackedGramRows r := by
  let q := r.modulus
  let a := dyadicOrbitResidues r
  let b := modularAddList q a a
  let c := modularAddList q b a
  let p := packedOrbit r
  have hq : 0 < q := by have h := hv.1; dsimp only [q]; omega
  have hBase : 1 < (65536 : ℕ) := by decide
  have ha : ∀ x ∈ a, x < q := by
    intro x hx
    change x ∈ (List.range r.period).map (fun i => (2 : ℕ)^i %q) at hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact Nat.mod_lt _ hq
  have hb : ∀ x ∈ b, x < q := modularAddList_lt hq a a
  have hc : ∀ x ∈ c, x < q := modularAddList_lt hq b a
  have hA : a.length ≤ 36 := by
    simpa only [a,dyadicOrbitResidues,List.length_map,List.length_range] using hv.2.2.2.1
  have hAB : a.length*a.length ≤ 36*36 := Nat.mul_le_mul hA hA
  have hB : b.length ≤ 36*36 := by
    change (words q a a).length ≤ 36*36
    rw [words_length]
    exact hAB
  have hBC : b.length*a.length ≤ (36*36)*36 := Nat.mul_le_mul hB hA
  have hC : c.length ≤ (36*36)*36 := by
    change (words q b a).length ≤ (36*36)*36
    rw [words_length]
    exact hBC
  have hp : pack 65536 a = p := (packedOrbit_eq_pack r).symm

  let raw2 := unwrappedAddList a a
  let raw3 := unwrappedAddList raw2 a
  have hModA : a.map (·%q)=a := by
    calc
      _ = a.map id := by apply List.map_congr_left; intro x hx; exact Nat.mod_eq_of_lt (ha x hx)
      _ = _ := List.map_id _
  have hMod₂ : raw2.map (·%q)=b := by
    dsimp only [raw2,b]
    rw [map_mod_unwrapped,hModA]
  have hMod₃ : raw3.map (·%q)=c := by
    dsimp only [raw3,c]
    rw [map_mod_unwrapped,hMod₂,hModA]
  have hLt₂ : ∀ x∈raw2, x<2*q := by
    intro x hx
    change x ∈ a.flatMap (fun b=>a.map (fun c=>b+c)) at hx
    obtain ⟨y,hy,hh⟩ := List.mem_flatMap.mp hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hh
    have hy' := ha y hy
    have hz' := ha z hz
    omega
  have hLt₃ : ∀ x∈raw3, x<3*q := by
    intro x hx
    change x ∈ raw2.flatMap (fun b=>a.map (fun c=>b+c)) at hx
    obtain ⟨y,hy,hh⟩ := List.mem_flatMap.mp hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hh
    have hy' := hLt₂ y hy
    have hz' := ha z hz
    omega
  have hLn₂ : raw2.length ≤ 36*36 := by
    dsimp only [raw2]
    rw [unwrappedAddList_length]
    exact hAB
  have hLn₃ : raw3.length ≤ (36*36)*36 := by
    dsimp only [raw3]
    rw [unwrappedAddList_length]
    exact Nat.mul_le_mul hLn₂ hA
  have hP₂ : pack 65536 raw2 = p^2 := by
    dsimp only [raw2]
    rw [pack_add_unwrapped,hp,pow_two]
  have hP₃ : pack 65536 raw3 = p^3 := by
    dsimp only [raw3]
    rw [pack_add_unwrapped,hP₂,hp,← pow_succ]
  have h2 : pack 65536 b = foldCyclic q (p^2) := by
    rw [← hMod₂,← foldCyclic_eq_pack_residues q raw2 hq
      (fun x hx => (hLt₂ x hx).trans_le (by omega)) (by omega),hP₂]
  have h3 : pack 65536 c = foldCyclic q (p^3) := by
    rw [← hMod₃,← foldCyclic_eq_pack_residues q raw3 hq hLt₃ (by omega),hP₃]
  unfold gramRowsAt unpackedGramRows
  apply congrArg List.toArray
  apply List.map_congr_left
  intro j hj
  have hjq : j < q := List.mem_range.mp hj
  have hd1 : radixDigit p j = ((residueHistogram q a)[j]?.getD 0 : ℕ) := by
    rw [radixDigit_eq_digit,← hp,digit_pack hBase hjq a ha (by omega),residueHistogram_getD q a hjq]
  have hd2 : radixDigit (foldCyclic q (p^2)) j = ((residueHistogram q b)[j]?.getD 0 : ℕ) := by
    rw [radixDigit_eq_digit,← h2,digit_pack hBase hjq b hb (by omega),residueHistogram_getD q b hjq]
  have hd3 : radixDigit (foldCyclic q (p^3)) j = ((residueHistogram q c)[j]?.getD 0 : ℕ) := by
    rw [radixDigit_eq_digit,← h3,digit_pack hBase hjq c hc (by omega),residueHistogram_getD q c hjq]
  change (radixDigit p j,
    8*radixDigit (foldCyclic q (p^2)) j-(r.period:ℤ)*radixDigit p j,
    16*radixDigit (foldCyclic q (p^3)) j-4*(r.period:ℤ)*radixDigit (foldCyclic q (p^2)) j-
      (r.period:ℤ)^2*radixDigit p j)=_
  rw [hd1,hd2,hd3]
  rfl

theorem jointGramRows_histograms :
    ∀ r ∈ jointGramRows, gramRowsAt r = unpackedGramRows r :=
  fun r hr => gramRowsAt_eq_histograms r (jointGramRows_valid r hr)

end GoldbachLinnikResearch

end

section

open Finset

namespace GoldbachLinnikResearch

private theorem complex_norm_sq_xy (z : ℂ) : ‖z‖^2 = z.re^2+z.im^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

/-- On a finite orbit of the squaring map, the average has the same
first and second complex moments. The centered square yields this region. -/
theorem cyclic_average_region {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hs : 0 < s.card) (hf : ∀ i ∈ s, ‖f i‖ = 1)
    (hSq : (∑ i ∈ s, (f i)^2) = ∑ i ∈ s, f i)
    (z : ℂ) (hz : (∑ i ∈ s, f i) = (s.card : ℂ)*z) :
    ‖z‖ ≤ 1 ∧ ‖z‖^2*(3-2*z.re) ≤ 1 := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs
  have hnorm : ‖z‖ ≤ 1 := by
    have h := norm_sum_le s f
    have hsum : (∑ i ∈ s, ‖f i‖) = (s.card : ℝ) := by
      exact (Finset.sum_congr rfl hf).trans (by simp)
    rw [hz,norm_mul,Complex.norm_natCast,hsum] at h
    exact (mul_le_mul_iff_right₀ hc).mp (by simpa only [mul_one] using h)
  have hRe : (∑ i ∈ s, (f i).re) = (s.card : ℝ)*z.re := by
    have h := congrArg Complex.reAddGroupHom hz
    rw [map_sum] at h
    simpa only [Complex.coe_reAddGroupHom,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
      zero_mul,sub_zero] using h
  have hIm : (∑ i ∈ s, (f i).im) = (s.card : ℝ)*z.im := by
    have h := congrArg Complex.imAddGroupHom hz
    rw [map_sum] at h
    simpa only [Complex.coe_imAddGroupHom,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,
      zero_mul,add_zero] using h
  have hCsum : (∑ i ∈ s, (f i-z)^2) = (s.card : ℂ)*(z-z^2) := by
    calc
      _ = ∑ i ∈ s, ((f i)^2-2*z*f i+z^2) := Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hSq,hz,Finset.sum_const,
          nsmul_eq_mul]
        ring
  have hVsum : (∑ i ∈ s, ‖f i-z‖^2) = (s.card : ℝ)*(1-‖z‖^2) := by
    calc
      _ = ∑ i ∈ s, (1-2*z.re*(f i).re-2*z.im*(f i).im+‖z‖^2) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hUnit := complex_norm_sq_xy (f i)
        rw [hf i hi,one_pow] at hUnit
        rw [complex_norm_sq_xy (f i-z),Complex.sub_re,Complex.sub_im,complex_norm_sq_xy z]
        nlinarith only [hUnit]
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
          ← Finset.mul_sum,hRe,hIm,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,
          complex_norm_sq_xy z]
        ring
  have hvar : ‖z-z^2‖ ≤ 1-‖z‖^2 := by
    have h := norm_sum_le s (fun i => (f i-z)^2)
    simp_rw [norm_pow] at h
    rw [hCsum,hVsum,norm_mul,Complex.norm_natCast] at h
    exact (mul_le_mul_iff_right₀ hc).mp h
  have hA := pow_le_pow_left₀ (norm_nonneg _) hvar 2
  have hB : ‖z-z^2‖^2 = ‖z‖^2*(1-2*z.re+‖z‖^2) := by
    rw [show z-z^2 = z*(1-z) by ring,norm_mul,mul_pow]
    have h : ‖1-z‖^2 = 1-2*z.re+‖z‖^2 := by
      rw [complex_norm_sq_xy (1-z),complex_norm_sq_xy z,Complex.sub_re,Complex.sub_im,
        Complex.one_re,Complex.one_im]
      ring
    rw [h]
  rw [hB] at hA
  exact ⟨hnorm,by nlinarith only [hA]⟩

private theorem cyclic_x_bounds {x u : ℝ} (h0 : x^2 ≤ u) (h1 : u ≤ 1) (h2 : u*(3-2*x) ≤ 1) :
    -(1/2 : ℝ) ≤ x ∧ x ≤ 1 := by
  have hx : x ≤ 1 := by
    by_contra! h
    have hsq := mul_lt_mul_of_pos_right h (show 0 < x by linarith only [h])
    nlinarith only [hsq,h,h0,h1]
  refine ⟨?_,hx⟩
  by_contra! h
  have hD : 4 < 3-2*x := by linarith only [h]
  have hxs : (1/2 : ℝ)^2 < x^2 := by
    have h' : (1/2 : ℝ) < -x := by linarith only [h]
    nlinarith only [h',sq_nonneg (-x-1/2)]
  have hp := mul_lt_mul_of_pos_right hD (show 0 < u by nlinarith only [hxs,h0])
  nlinarith only [hp,h2,hxs,h0]

/-- The factor multiplying the second-moment weight is bounded on the
entire cyclic orbit region, including the trivial average z = 1. -/
theorem joint_factor_le_of_cyclic_region {x y : ℝ}
    (h₁ : x^2+y^2 ≤ 1) (h₂ : (x^2+y^2)*(3-2*x) ≤ 1) :
    (x-1/8)^2+y^2+4*((x^2-y^2-x/4-1/16)^2+(2*x*y-y/4)^2) ≤ 85/32 := by
  let u := x^2+y^2
  let t := 1-x
  let d := 3-2*x
  let U := d⁻¹
  obtain ⟨hxlo,hxhi⟩ := cyclic_x_bounds (x := x) (u := u)
    (by dsimp only [u]; nlinarith only [sq_nonneg y]) h₁ h₂
  have ht₀ : 0 ≤ t := by dsimp only [t]; linarith only [hxhi]
  have ht₁ : t ≤ 3/2 := by dsimp only [t]; linarith only [hxlo]
  have hd : 0 < d := by dsimp only [d]; linarith only [hxhi]
  have hdhi : d ≤ 4 := by dsimp only [d]; linarith only [hxlo]
  have hUlo : (1/4 : ℝ) ≤ U := by
    rw [show U = 1/d from (one_div _).symm]
    exact (le_div_iff₀ hd).mpr (by linarith only [hdhi])
  have hu₀ : 0 ≤ u := by dsimp only [u]; positivity
  have huU : u ≤ U := by
    rw [show U = 1/d from (one_div _).symm]
    exact (le_div_iff₀ hd).mpr h₂
  have hcoef : 0 ≤ 4*U+7/4-2*x := by linarith only [hUlo,hxhi]
  have ht2 := pow_le_pow_left₀ ht₀ ht₁ 2
  have hpoly : 0 ≤ t*(91/8+(7/2)*t-(9/2)*t^2+4*t^3) := by
    apply mul_nonneg ht₀
    have ht3 : 0 ≤ t^3 := pow_nonneg ht₀ 3
    nlinarith only [ht₀,ht2,ht3]
  have hEndpoint : 4*U^2+(7/4-2*x)*U+1/32-x/8-x^2 ≤ 85/32 := by
    have hExpanded :
        (85/32-1/32+x/8+x^2)*d^2-4-(7/4-2*x)*d =
          t*(91/8+(7/2)*t-(9/2)*t^2+4*t^3) := by dsimp only [d,t]; ring
    apply sub_nonneg.mp
    have h :
        (85/32-(4*U^2+(7/4-2*x)*U+1/32-x/8-x^2))*d^2 =
          (85/32-1/32+x/8+x^2)*d^2-4-(7/4-2*x)*d := by
      dsimp only [U]
      field_simp [hd.ne']
      ring
    apply nonneg_of_mul_nonneg_left _ (sq_pos_of_pos hd)
    rw [h,hExpanded]
    exact hpoly
  have hm : u*u ≤ U*u := mul_le_mul_of_nonneg_right huU hu₀
  calc
    _ = 4*u^2+(7/4-2*x)*u+1/32-x/8-x^2 := by dsimp only [u]; ring
    _ ≤ (4*U+7/4-2*x)*u+1/32-x/8-x^2 := by nlinarith only [hm]
    _ ≤ 4*U^2+(7/4-2*x)*U+1/32-x/8-x^2 := by
      have hProd := mul_le_mul_of_nonneg_left huU hcoef
      nlinarith only [hProd]
    _ ≤ _ := hEndpoint

/-- A finite periodic sequence on the unit circle obtained by repeated
squaring satisfies the uniform bound for the joint polynomial. -/
theorem joint_factor_le_on_dyadic_cycle
    (m : ℕ) (hm : 0 < m) (f : ℕ → ℂ)
    (hf : ∀ i < m, ‖f i‖=1)
    (hStep : ∀ i < m, f (i+1)=(f i)^2)
    (hCycle : f m = f 0) :
    let z := (∑ i ∈ Finset.range m, f i)/(m : ℂ)
    (z.re-1/8)^2+z.im^2+
      4*((z.re^2-z.im^2-z.re/4-1/16)^2+(2*z.re*z.im-z.im/4)^2) ≤ 85/32 := by
  let z := (∑ i ∈ Finset.range m, f i)/(m : ℂ)
  have hφ : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hMean : (∑ i ∈ Finset.range m, f i) = ((Finset.range m).card : ℂ)*z := by
    dsimp only [z]
    rw [Finset.card_range,mul_div_cancel₀ _ hφ]
  have hSquare : (∑ i ∈ Finset.range m, (f i)^2) = ∑ i ∈ Finset.range m, f i := by
    have hsum : (∑ i ∈ Finset.range (m+1), f i) = f m + ∑ i ∈ Finset.range m, f i := by
      rw [Finset.sum_range_succ,add_comm]
    rw [Finset.sum_range_succ',hCycle] at hsum
    calc
      _ = ∑ i ∈ Finset.range m, f (i+1) := Finset.sum_congr rfl (fun i hi => (hStep i (Finset.mem_range.mp hi)).symm)
      _ = _ := by
        have h : f 0 + (∑ i ∈ Finset.range m, f (i+1)) = f 0 + ∑ i ∈ Finset.range m, f i := by
          rw [add_comm (f 0) (∑ i ∈ Finset.range m, f (i+1))]
          exact hsum
        exact add_left_cancel h
  obtain ⟨h1,h2⟩ := cyclic_average_region (Finset.range m) f (by simpa using hm)
    (fun i hi => hf i (Finset.mem_range.mp hi)) hSquare z hMean
  apply joint_factor_le_of_cyclic_region
  · rw [← complex_norm_sq_xy]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2 |>.trans_eq (by norm_num)
  · simpa only [complex_norm_sq_xy] using h2

/-- Application to a periodic orbit of a root of unity. -/
theorem joint_factor_le_on_modular_dyadic_orbit
    (q m : ℕ) (hq : 1 < q) (hm : 0 < m) (hPeriod : (2 : ℕ)^m % q = 1)
    (ξ : ℂ) (hRoot : ξ^q = 1) :
    let z := (∑ i ∈ Finset.range m, ξ^((2 : ℕ)^i))/(m : ℂ)
    (z.re-1/8)^2+z.im^2+
      4*((z.re^2-z.im^2-z.re/4-1/16)^2+(2*z.re*z.im-z.im/4)^2) ≤ 85/32 := by
  let f (i : ℕ) : ℂ := ξ^((2 : ℕ)^i)
  have hRootNorm : ‖ξ‖^q = 1 := by rw [← norm_pow,hRoot,norm_one]
  have hNorm : ‖ξ‖=1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega : q≠0)).mp hRootNorm
  have hf (i : ℕ) (_hi : i < m) : ‖f i‖=1 := by simp [f,norm_pow,hNorm]
  have hStep (i : ℕ) (_hi : i < m) : f (i+1)=(f i)^2 := by
    dsimp only [f]
    rw [pow_succ, pow_mul]
  have hCycle : f m = f 0 := by
    have hq' : (2 : ℕ)^m = 1+q*((2 : ℕ)^m/q) := by
      simpa only [hPeriod] using (Nat.mod_add_div ((2 : ℕ)^m) q).symm
    dsimp only [f]
    rw [hq',pow_add,pow_mul,hRoot,one_pow,mul_one,pow_zero]
  exact joint_factor_le_on_dyadic_cycle m hm f hf hStep hCycle

/-- The captured finite savings control the full truncated mixed Gram sum
using only the already available total second-moment cap. -/
theorem joint_gram_le_of_finite_savings {ι : Type*} [DecidableEq ι]
    (R S : Finset ι) (hSR : S ⊆ R) (mass joint : ι → ℝ)
    (hPoint : ∀ i ∈ R, joint i ≤ (85/32 : ℝ)*mass i)
    (hMass : (∑ i ∈ R, mass i) ≤ 1147/4000)
    (hSave : (5243/10000 : ℝ) ≤ ∑ i ∈ S, ((85/32 : ℝ)*mass i-joint i)) :
    (∑ i ∈ R, joint i) ≤ 19/80 := by
  have hExtend := hSave.trans (Finset.sum_le_sum_of_subset_of_nonneg hSR
    (fun i hi _ => sub_nonneg.mpr (hPoint i hi)))
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at hExtend
  have hLimit := mul_le_mul_of_nonneg_left hMass (by norm_num : (0 : ℝ) ≤ 85/32)
  linarith only [hExtend,hLimit]

/-- With the tighter envelope, the corrected Gram cap still gives enough
room at the published pair-sieve constant plus a small error. -/
theorem linnik_energy_budget_cyclic_head :
    (85/32 : ℝ)+(19/80)+(1/32)*(347/500)/4+(53/80)*
      (((679/100-2)/2)*(5147/4000)+(347/500)/4) < 809/160 := by
  norm_num

end GoldbachLinnikResearch

end

section

open Finset

namespace GoldbachLinnikResearch

noncomputable def dyadicGramRoot (q : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ))

noncomputable def dyadicGramMean (q a : ℕ) : ℂ :=
  let e := orderOf (2 : ZMod q)
  let orbit := (List.range e).map (fun j => (2 : ℕ)^j % q)
  listSpectrum (dyadicGramRoot q) a orbit / (e : ℂ)

noncomputable def signedQuadratic (z : ℂ) : ℂ := z^2-z/8
noncomputable def signedCubic (z : ℂ) : ℂ := z^3-z^2/4-z/16

def reducedNumerators (q : ℕ) : Finset ℕ := (Finset.range q).filter (fun a => a.Coprime q)

noncomputable def modulusGramEnergy (q : ℕ) (F : ℂ → ℂ) : ℝ :=
  (∑ a ∈ reducedNumerators q, ‖F (dyadicGramMean q a)‖^2)/(q.totient : ℝ)^2

noncomputable def modulusLinearGram (q : ℕ) : ℝ := modulusGramEnergy q id
noncomputable def modulusJointGram (q : ℕ) : ℝ :=
  modulusGramEnergy q signedQuadratic + 4*modulusGramEnergy q signedCubic

private theorem row_period_eq_order (r : GramRow) (hv : r.Valid) :
    orderOf (2 : ZMod r.modulus) = r.period := by
  obtain ⟨hq,_,he,_,_,_,_,hPeriod,hLeast⟩ := hv
  have hIff (k : ℕ) :
      (2 : ZMod r.modulus)^k = 1 ↔ (2 : ℕ)^k % r.modulus=1 := by
    calc
      _ ↔ (((2 : ℕ)^k : ℕ) : ZMod r.modulus) = ((1 : ℕ) : ZMod r.modulus) := by
        simp only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
      _ ↔ _ := by
        rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hq]
  have hCycle := (hIff r.period).mpr hPeriod
  have hD := orderOf_dvd_of_pow_eq_one hCycle
  refine le_antisymm (Nat.le_of_dvd he hD) ?_
  by_contra! hlt
  have hne : orderOf (2 : ZMod r.modulus) ≠ 0 := by
    intro hz
    rw [hz,zero_dvd_iff] at hD
    omega
  exact hLeast _ (List.mem_range.mpr hlt) hne
    ((hIff _).mp (pow_orderOf_eq_one _))

private theorem get_unpackedGramRows (r : GramRow) {j : ℕ} (hj : j < r.modulus) :
    let l := dyadicOrbitResidues r
    let l₂ := modularAddList r.modulus l l
    let l₃ := modularAddList r.modulus l₂ l
    let H (xs : List ℕ) : ℤ := ((residueHistogram r.modulus xs)[j]?.getD 0 : ℕ)
    (unpackedGramRows r)[j]?.getD (0,0,0) =
      (H l,8*H l₂-(r.period : ℤ)*H l,
        16*H l₃-4*(r.period : ℤ)*H l₂-(r.period : ℤ)^2*H l) := by
  simp only [unpackedGramRows,List.getElem?_toArray,List.getElem?_map,List.getElem?_range hj,
    Option.map_some,Option.getD_some]
  rfl

private theorem unpacked_row_spectra (r : GramRow) (hv : r.Valid) (a : ℕ) :
    let q := r.modulus
    let z := dyadicGramMean q a
    let ξ := dyadicGramRoot q
    let e := (r.period : ℂ)
    let C (j : ℕ) := (unpackedGramRows r)[j]?.getD (0,0,0)
    (∑ j ∈ range q, ((C j).1 : ℂ)*ξ^(a*j))=e*z ∧
    (∑ j ∈ range q, ((C j).2.1 : ℂ)*ξ^(a*j))=8*e^2*signedQuadratic z ∧
    (∑ j ∈ range q, ((C j).2.2 : ℂ)*ξ^(a*j))=16*e^3*signedCubic z := by
  let q := r.modulus
  let ξ := dyadicGramRoot q
  let l := dyadicOrbitResidues r
  let S := listSpectrum ξ a l
  let e : ℂ := r.period
  let z := dyadicGramMean q a
  let C (j : ℕ) := (unpackedGramRows r)[j]?.getD (0,0,0)
  have hq : 0 < q := by change 0 < r.modulus; have := hv.1; omega
  have hp : 0 < r.period := hv.2.2.1
  have he : e≠0 := by
    change (r.period : ℂ) ≠ 0
    exact_mod_cast hp.ne'
  have hξ : IsPrimitiveRoot ξ q := Complex.isPrimitiveRoot_exp q hq.ne'
  have hList : ∀ j ∈ l, j < q := by
    intro j hj
    change j ∈ (List.range r.period).map (fun i => (2 : ℕ)^i %q) at hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    exact Nat.mod_lt _ hq
  have hlen : l.length = r.period := by simp [l,dyadicOrbitResidues]
  have hm : S=e*z := by
    have hp := row_period_eq_order r hv
    change S=(r.period:ℂ)*dyadicGramMean r.modulus a
    unfold dyadicGramMean
    rw [hp]
    change S=e*(S/e)
    field_simp [he]
  have hSpec := signed_histogram_fourier hq hξ a l hList
  dsimp only at hSpec
  rw [hlen] at hSpec
  obtain ⟨h1,h2,h3⟩ := hSpec
  refine ⟨?_,?_,?_⟩
  · calc
      _ = S := by
        refine (Finset.sum_congr rfl (fun j hj => ?_)).trans h1
        change (((unpackedGramRows r)[j]?.getD (0,0,0)).1 : ℂ)*ξ^(a*j)=_
        rw [get_unpackedGramRows r (mem_range.mp hj)]
        rfl
      _ = _ := hm
  · calc
      _ = 8*S^2-e*S := by
        refine (Finset.sum_congr rfl (fun j hj => ?_)).trans h2
        change (((unpackedGramRows r)[j]?.getD (0,0,0)).2.1 : ℂ)*ξ^(a*j)=_
        rw [get_unpackedGramRows r (mem_range.mp hj)]
        simp only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
        rfl
      _ = _ := by rw [hm]; unfold signedQuadratic; ring
  · calc
      _ = 16*S^3-4*e*S^2-e^2*S := by
        refine (Finset.sum_congr rfl (fun j hj => ?_)).trans h3
        change (((unpackedGramRows r)[j]?.getD (0,0,0)).2.2 : ℂ)*ξ^(a*j)=_
        rw [get_unpackedGramRows r (mem_range.mp hj)]
        simp only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_pow]
        rfl
      _ = _ := by rw [hm]; unfold signedCubic; ring

private def divisorWeightedQuadratic (q : ℕ) (c : ℕ → ℤ) : ℤ :=
  ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d * (((q/d) : ℕ) : ℤ)) *
    (∑ i ∈ range q, ∑ j ∈ range q, if q/d ∣ (i+(q-j))%q then c i*c j else 0)

private theorem finite_fourier_norm_eq {q : ℕ} {ξ : ℂ}
    (hq : 0 < q) (hξ : IsPrimitiveRoot ξ q) (c : ℕ → ℤ) :
    (∑ a ∈ reducedNumerators q, ‖∑ j ∈ range q, (c j : ℂ)*ξ^(a*j)‖^2) =
      (divisorWeightedQuadratic q c : ℝ) := by
  have h := primitive_unit_fourier_energy hq hξ c
  have hR : (divisorWeightedQuadratic q c : ℂ) =
      ∑ i ∈ range q, ∑ j ∈ range q, (c i : ℂ)*(c j : ℂ)*
        (∑ d ∈ q.divisors,(ArithmeticFunction.moebius d : ℂ)*
          (if q/d ∣ (i+(q-j))%q then ((q/d : ℕ) : ℂ) else 0)) := by
    unfold divisorWeightedQuadratic
    rw [collect_divisor_quadratic]
    simp only [Int.cast_sum,Int.cast_mul,apply_ite,Int.cast_natCast,Int.cast_zero]
  rw [← hR] at h
  have hReal := congrArg Complex.reAddGroupHom h
  rw [map_sum] at hReal
  simpa only [reducedNumerators,Complex.coe_reAddGroupHom,Complex.ofReal_re,Complex.intCast_re] using hReal

private theorem modulus_gram_eq_of_scaled_row {q : ℕ} {ξ : ℂ}
    (hq : 0 < q) (hξ : IsPrimitiveRoot ξ q) (c : ℕ → ℤ) (F : ℂ → ℂ) (s : ℂ)
    (hs : s ≠ 0)
    (hRow : ∀ a, (∑ j ∈ range q, (c j : ℂ)*ξ^(a*j))=s*F (dyadicGramMean q a)) :
    modulusGramEnergy q F =
      (divisorWeightedQuadratic q c : ℝ)/((q.totient : ℝ)^2*‖s‖^2) := by
  have h := finite_fourier_norm_eq hq hξ c
  simp_rw [hRow,norm_mul,mul_pow] at h
  rw [← Finset.mul_sum] at h
  have hφ : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  have hnorm : ‖s‖ ≠ 0 := (norm_pos_iff.mpr hs).ne'
  rw [modulusGramEnergy,← h]
  field_simp [hφ,hnorm]

/-- The three normalized Fourier energies of a certified row, before
combining them into the joint saving. -/
theorem modulus_gram_values (r : GramRow) (hr : r ∈ jointGramRows)
    (hPacked : gramRowsAt r = unpackedGramRows r) :
    let e := (r.period : ℝ)
    let φ := (r.modulus.totient : ℝ)
    let n := gramNumerators r
    modulusLinearGram r.modulus = (n.1 : ℝ)/(φ^2*e^2) ∧
    modulusGramEnergy r.modulus signedQuadratic = (n.2.1 : ℝ)/(64*φ^2*e^4) ∧
    modulusGramEnergy r.modulus signedCubic = (n.2.2 : ℝ)/(256*φ^2*e^6) := by
  let C (j : ℕ) := (unpackedGramRows r)[j]?.getD (0,0,0)
  let ξ := dyadicGramRoot r.modulus
  let e : ℂ := r.period
  have hv := jointGramRows_valid r hr
  have hq : 0 < r.modulus := by have h := hv.1; omega
  have he : e ≠ 0 := by
    change (r.period : ℂ) ≠ 0
    exact_mod_cast hv.2.2.1.ne'
  have hξ : IsPrimitiveRoot ξ r.modulus := Complex.isPrimitiveRoot_exp _ hq.ne'
  have hN := gramNumerators_eq_of_histograms r hr hPacked
  let c1 := fun j => (C j).1
  let c2 := fun j => (C j).2.1
  let c3 := fun j => (C j).2.2
  have n1 : divisorWeightedQuadratic r.modulus c1 = (gramNumerators r).1 := by
    have h := congrArg Prod.fst hN
    simp only [Prod.fst_sum] at h
    exact h.symm
  have n2 : divisorWeightedQuadratic r.modulus c2 = (gramNumerators r).2.1 := by
    have h := congrArg (fun w : GramVector => w.2.1) hN
    simp only [Prod.snd_sum,Prod.fst_sum] at h
    exact h.symm
  have n3 : divisorWeightedQuadratic r.modulus c3 = (gramNumerators r).2.2 := by
    have h := congrArg (fun w : GramVector => w.2.2) hN
    simp only [Prod.snd_sum] at h
    exact h.symm
  have h1 := modulus_gram_eq_of_scaled_row hq hξ c1 id e he
    (fun a => (unpacked_row_spectra r hv a).1)
  have h2 := modulus_gram_eq_of_scaled_row hq hξ c2 signedQuadratic (8*e^2)
    (mul_ne_zero (by norm_num) (pow_ne_zero _ he)) (fun a => (unpacked_row_spectra r hv a).2.1)
  have h3 := modulus_gram_eq_of_scaled_row hq hξ c3 signedCubic (16*e^3)
    (mul_ne_zero (by norm_num) (pow_ne_zero _ he)) (fun a => (unpacked_row_spectra r hv a).2.2)
  rw [n1] at h1
  rw [n2] at h2
  rw [n3] at h3
  have hNorm : ‖e‖ = (r.period : ℝ) := Complex.norm_natCast _
  have hNorm2 : ‖(8 : ℂ)*e^2‖^2 = 64*(r.period : ℝ)^4 := by
    rw [norm_mul,norm_pow,hNorm]
    norm_num
    ring
  have hNorm3 : ‖(16 : ℂ)*e^3‖^2 = 256*(r.period : ℝ)^6 := by
    rw [norm_mul,norm_pow,hNorm]
    norm_num
    ring
  rw [hNorm] at h1
  rw [hNorm2,mul_left_comm] at h2
  rw [hNorm3,mul_left_comm] at h3
  refine ⟨h1,?_,?_⟩
  · simpa only [mul_assoc] using h2
  · simpa only [mul_assoc] using h3

/-- Identify the rational saving with the actual two- and three-power
orbit energies at this modulus. -/
theorem jointGramSaving_realization (r : GramRow) (hr : r ∈ jointGramRows) :
    (jointGramSaving r : ℝ) =
      (85/32 : ℝ)*modulusLinearGram r.modulus-modulusJointGram r.modulus := by
  obtain ⟨h1,h2,h3⟩ := modulus_gram_values r hr (jointGramRows_histograms r hr)
  have hp : 0 < r.period := (jointGramRows_valid r hr).2.2.1
  have hq : 0 < r.modulus := by have h := (jointGramRows_valid r hr).1; omega
  have hE : (r.period : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hΦ : (r.modulus.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  rw [modulusJointGram,h1,h2,h3,jointGramSaving]
  rw [gramRow_totient_eq r hr]
  rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast]
  push_cast
  field_simp [hE,hΦ]
  ring

private theorem joint_term_eq (z : ℂ) :
    ‖signedQuadratic z‖^2+4*‖signedCubic z‖^2 =
      ‖z‖^2*((z.re-1/8)^2+z.im^2+
        4*((z.re^2-z.im^2-z.re/4-1/16)^2+(2*z.re*z.im-z.im/4)^2)) := by
  have h1 : signedQuadratic z = z*(z-1/8) := by unfold signedQuadratic; ring
  have h2 : signedCubic z = z*(z^2-z/4-1/16) := by unfold signedCubic; ring
  have hSq (w : ℂ) : ‖w‖^2=w.re^2+w.im^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    ring
  rw [h1,h2]
  simp only [norm_mul,mul_pow,hSq (z-1/8),hSq (z^2-z/4-1/16)]
  norm_num [Complex.sub_re,Complex.sub_im,Complex.div_re,Complex.div_im,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im,pow_two]
  ring

private theorem signed_bound_at_modulus (q a : ℕ) (hq : 1 < q) :
    ‖signedQuadratic (dyadicGramMean q a)‖^2+4*‖signedCubic (dyadicGramMean q a)‖^2 ≤
      (85/32 : ℝ)*‖dyadicGramMean q a‖^2 := by
  let e := orderOf (2 : ZMod q)
  let ξ := dyadicGramRoot q
  let z := dyadicGramMean q a
  have hq₀ : q ≠ 0 := by omega
  by_cases he : e=0
  · have hz : z=0 := by simp [z,dyadicGramMean,show orderOf (2:ZMod q)=0 from he,listSpectrum]
    change ‖signedQuadratic z‖^2+4*‖signedCubic z‖^2≤(85/32 : ℝ)*‖z‖^2
    rw [hz]
    simp [signedQuadratic,signedCubic]
  have hξ : IsPrimitiveRoot ξ q := Complex.isPrimitiveRoot_exp _ hq₀
  have hOne : ξ^q=1 := (hξ.pow_eq_one_iff_dvd q).mpr (dvd_refl q)
  have hω : (ξ^a)^q=1 := by rw [← pow_mul,mul_comm a q,pow_mul,hOne,one_pow]
  have hePow : (((2 : ℕ)^e : ℕ) : ZMod q)=((1 : ℕ):ZMod q) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,e] using
      (pow_orderOf_eq_one (2 : ZMod q))
  have hPeriod : (2 : ℕ)^e %q=1 := by
    have h := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hePow
    simpa only [Nat.mod_eq_of_lt hq] using h
  have hAvg : z = (∑ i ∈ range e, (ξ^a)^((2 : ℕ)^i))/(e : ℂ) := by
    dsimp only [z,dyadicGramMean,listSpectrum]
    rw [List.map_map,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
    apply congrArg (fun a : ℂ => a/(e : ℂ))
    apply Finset.sum_congr rfl
    intro i _
    change ξ^(a*((2 : ℕ)^i %q))=(ξ^a)^((2 : ℕ)^i)
    rw [← primitive_pow_mul_mod hξ a _,pow_mul]
  change ‖signedQuadratic z‖^2+4*‖signedCubic z‖^2 ≤ (85/32 : ℝ)*‖z‖^2
  rw [joint_term_eq]
  exact (mul_le_mul_of_nonneg_left (show
    (z.re-1/8)^2+z.im^2+4*((z.re^2-z.im^2-z.re/4-1/16)^2+(2*z.re*z.im-z.im/4)^2) ≤ 85/32 by
      rw [hAvg]
      exact joint_factor_le_on_modular_dyadic_orbit q e hq
        (Nat.pos_of_ne_zero he) hPeriod (ξ^a) hω) (sq_nonneg ‖z‖)).trans_eq (mul_comm _ _)

/-- The cyclic-region bound controls every omitted major-arc modulus. -/
theorem modulus_joint_le_linear (q : ℕ) (hq : 1 < q) :
    modulusJointGram q ≤ (85/32 : ℝ)*modulusLinearGram q := by
  let S := reducedNumerators q
  let z := dyadicGramMean q
  have h : (∑ a ∈ S, (‖signedQuadratic (z a)‖^2+4*‖signedCubic (z a)‖^2)) ≤
      (85/32 : ℝ)*(∑ a ∈ S, ‖z a‖^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun a _ => signed_bound_at_modulus q a hq)
  have hD := div_le_div_of_nonneg_right h (sq_nonneg (q.totient : ℝ))
  simpa only [modulusJointGram,modulusLinearGram,modulusGramEnergy,S,z,id_eq,
    Finset.sum_add_distrib,← Finset.mul_sum,add_div,mul_div_assoc] using hD

end GoldbachLinnikResearch

end

section

namespace GoldbachLinnikResearch

private def jointGramChunk0 : List GramRow :=
  (jointGramRows.drop 0).take 5

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem jointGramChunk0_score :
    (jointGramChunk0.map jointGramSaving).sum =
      (15333759599/43740000000 : ℚ) := by
  decide +kernel

private def jointGramChunk1 : List GramRow :=
  (jointGramRows.drop 5).take 5

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem jointGramChunk1_score :
    (jointGramChunk1.map jointGramSaving).sum =
      (18021417798004010509/195468270849383989248 : ℚ) := by
  decide +kernel

private def jointGramChunk2 : List GramRow :=
  (jointGramRows.drop 10).take 5

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem jointGramChunk2_score :
    (jointGramChunk2.map jointGramSaving).sum =
      (1960618061/58320000000 : ℚ) := by
  decide +kernel

private def jointGramChunk3 : List GramRow :=
  (jointGramRows.drop 15).take 5

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem jointGramChunk3_score :
    (jointGramChunk3.map jointGramSaving).sum =
      (80860658755657493327476582207493/4394693923791217125834424320000000 : ℚ) := by
  decide +kernel

private def jointGramChunk4 : List GramRow :=
  (jointGramRows.drop 20).take 5

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem jointGramChunk4_score :
    (jointGramChunk4.map jointGramSaving).sum =
      (26503618467566207881/1563746166795071913984 : ℚ) := by
  decide +kernel

private def jointGramChunk5 : List GramRow :=
  (jointGramRows.drop 25).take 5

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem jointGramChunk5_score :
    (jointGramChunk5.map jointGramSaving).sum =
      (100821457843777231/9221573329920000000 : ℚ) := by
  decide +kernel

private def jointGramChunk6 : List GramRow :=
  (jointGramRows.drop 30).take 1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem jointGramChunk6_score :
    (jointGramChunk6.map jointGramSaving).sum =
      (16875/8388608 : ℚ) := by
  decide +kernel

private theorem jointGramChunks_cover :
    jointGramRows = jointGramChunk0 ++
      jointGramChunk1 ++
      jointGramChunk2 ++
      jointGramChunk3 ++
      jointGramChunk4 ++
      jointGramChunk5 ++
      jointGramChunk6 := by
  decide +kernel

theorem jointGramLowerBound_exact :
    jointGramLowerBound =
      (179732560021712974730998083876003698860483/342560607942321665717055777641594880000000 : ℚ) := by
  unfold jointGramLowerBound
  rw [jointGramChunks_cover]
  simp only [List.map_append,List.sum_append,jointGramChunk0_score,jointGramChunk1_score,jointGramChunk2_score,jointGramChunk3_score,
    jointGramChunk4_score,jointGramChunk5_score,jointGramChunk6_score]
  norm_num

theorem jointGramLowerBound_certified :
    (5243/10000 : ℚ) ≤ jointGramLowerBound := by
  rw [jointGramLowerBound_exact]
  norm_num

/-- Transfer the certified numerical saving to an actual truncated Gram
sum once its row weights have been identified with the Fourier values. -/
theorem joint_gram_bound_from_certificate_param
    (R : Finset ℕ) (mass joint : ℕ → ℝ)
    (hRows : ∀ r ∈ jointGramRows, r.modulus ∈ R)
    (hPoint : ∀ q ∈ R, joint q ≤ (85/32 : ℝ)*mass q)
    (B : ℝ) (hMass : (∑ q ∈ R, mass q) ≤ B)
    (hRow : ∀ r ∈ jointGramRows, (jointGramSaving r : ℝ) =
      (85/32 : ℝ)*mass r.modulus-joint r.modulus) :
    (∑ q ∈ R, joint q) ≤ (85/32)*B-5243/10000 := by
  classical
  let H := (jointGramRows.map GramRow.modulus).toFinset
  let f (q : ℕ) := (85/32 : ℝ)*mass q-joint q
  have hHR : H ⊆ R := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    exact hRows r hr
  have hEqual : (∑ q ∈ H, f q) = (jointGramLowerBound : ℝ) := by
    calc
      _ = (((jointGramRows.map GramRow.modulus).map f).sum) :=
        List.sum_toFinset f jointGramRows_distinct
      _ = ((jointGramRows.map (fun r => (jointGramSaving r : ℝ))).sum) := by
        rw [List.map_map]
        apply congrArg List.sum
        apply List.map_congr_left
        intro r hr
        exact (hRow r hr).symm
      _ = _ := by
        unfold jointGramLowerBound
        have h := map_list_sum (Rat.castHom ℝ) (jointGramRows.map jointGramSaving)
        have hFun : ((Rat.castHom ℝ : ℚ → ℝ) ∘ jointGramSaving) =
            (fun r => (jointGramSaving r : ℝ)) := by
          funext r
          rfl
        rw [List.map_map,hFun] at h
        exact h.symm
  have hNum : (5243/10000 : ℝ) ≤ (jointGramLowerBound : ℝ) := by
    calc
      _ = ((5243/10000 : ℚ) : ℝ) := by norm_num
      _ ≤ _ := Rat.cast_le.mpr jointGramLowerBound_certified
  have hs := (hNum.trans_eq hEqual.symm).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hHR (fun q hq _ => sub_nonneg.mpr (hPoint q hq)))
  dsimp only [f] at hs
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at hs
  have hb := mul_le_mul_of_nonneg_left hMass (by norm_num : (0:ℝ) ≤ 85/32)
  linarith only [hs,hb]

theorem joint_gram_bound_from_certificate
    (R : Finset ℕ) (mass joint : ℕ → ℝ)
    (hRows : ∀ r ∈ jointGramRows, r.modulus ∈ R)
    (hPoint : ∀ q ∈ R, joint q ≤ (85/32 : ℝ)*mass q)
    (hMass : (∑ q ∈ R, mass q) ≤ 1147/4000)
    (hRow : ∀ r ∈ jointGramRows, (jointGramSaving r : ℝ) =
      (85/32 : ℝ)*mass r.modulus-joint r.modulus) :
    (∑ q ∈ R, joint q) ≤ 19/80 := by
  exact (joint_gram_bound_from_certificate_param R mass joint hRows hPoint _ hMass hRow).trans
    (by norm_num)

end GoldbachLinnikResearch

end

section

open Finset

namespace GoldbachLinnikResearch

/-- Apply the certificate to any finite family of main-arc moduli
containing its explicit head. -/
theorem joint_modulus_gram_bound (R : Finset ℕ)
    (hR : ∀ q ∈ R, 1 < q)
    (hRows : ∀ r ∈ jointGramRows, r.modulus ∈ R)
    (hLinear : (∑ q ∈ R, modulusLinearGram q) ≤ 1147/4000) :
    (∑ q ∈ R, modulusJointGram q) ≤ 19/80 :=
  joint_gram_bound_from_certificate R modulusLinearGram modulusJointGram hRows
    (fun q hq => modulus_joint_le_linear q (hR q hq)) hLinear jointGramSaving_realization

private theorem jointGramRows_in_prefix :
    ∀ r ∈ jointGramRows, r.modulus ∈ (Finset.Icc 2 255).filter (fun q => Odd q ∧ Squarefree q) := by
  decide +kernel

theorem joint_squarefree_prefix_bound (H : ℕ) (hH : 255 ≤ H)
    (hLinear : (∑ q ∈ (Finset.Icc 2 H).filter (fun q => Odd q ∧ Squarefree q),
      modulusLinearGram q) ≤ 1147/4000) :
    (∑ q ∈ (Finset.Icc 2 H).filter (fun q => Odd q ∧ Squarefree q),
      modulusJointGram q) ≤ 19/80 := by
  apply joint_modulus_gram_bound _ (fun q hq => ?_) (fun r hr => ?_) hLinear
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  · obtain ⟨hR,hP⟩ := Finset.mem_filter.mp (jointGramRows_in_prefix r hr)
    obtain ⟨h2,h255⟩ := Finset.mem_Icc.mp hR
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2,h255.trans hH⟩,hP⟩

theorem joint_squarefree_prefix_bound_param (H : ℕ) (hH : 255 ≤ H) (B : ℝ)
    (hLinear : (∑ q ∈ (Finset.Icc 2 H).filter (fun q => Odd q ∧ Squarefree q),
      modulusLinearGram q) ≤ B) :
    (∑ q ∈ (Finset.Icc 2 H).filter (fun q => Odd q ∧ Squarefree q),
      modulusJointGram q) ≤ (85/32)*B-5243/10000 := by
  apply joint_gram_bound_from_certificate_param _ modulusLinearGram modulusJointGram
    (fun r hr => ?_) (fun q hq => ?_) B hLinear jointGramSaving_realization
  · obtain ⟨hR,hP⟩ := Finset.mem_filter.mp (jointGramRows_in_prefix r hr)
    obtain ⟨h2,h255⟩ := Finset.mem_Icc.mp hR
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2,h255.trans hH⟩,hP⟩
  · exact modulus_joint_le_linear q (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1

end GoldbachLinnikResearch

end

section

open Finset

namespace GoldbachLinnikResearch

/-- The residue-list normalization agrees with the standard additive character
averaged over one period starting with the first positive power. -/
theorem dyadicGramMean_eq_standard_period {q : ℕ} [NeZero q]
    (hc : Nat.Coprime 2 q) (a : ℕ) :
    dyadicGramMean q a =
      let t := orderOf (ZMod.unitOfCoprime 2 hc)
      (∑ j ∈ range t, ZMod.stdAddChar ((a : ZMod q) * (2 : ZMod q)^(j+1))) / (t : ℂ) := by
  let u := ZMod.unitOfCoprime 2 hc
  let t := orderOf u
  let f (j : ℕ) : ℂ := ZMod.stdAddChar ((a : ZMod q) * (2 : ZMod q)^j)
  have hOrder : orderOf (2 : ZMod q) = t := by
    simpa only [t,u,Units.coeHom_apply,ZMod.coe_unitOfCoprime,Nat.cast_ofNat] using
      (orderOf_injective (Units.coeHom (ZMod q)) Units.val_injective u)
  have hPeriod : f t = f 0 := by
    dsimp only [f]
    rw [← hOrder,pow_orderOf_eq_one,pow_zero]
  have hShift : (∑ j ∈ range t, f j) = ∑ j ∈ range t, f (j+1) := by
    have h1 := Finset.sum_range_succ f t
    have h2 := Finset.sum_range_succ' f t
    rw [h1,hPeriod] at h2
    exact add_right_cancel h2
  change dyadicGramMean q a = (∑ j ∈ range t, f (j+1)) / (t : ℂ)
  rw [← hShift]
  unfold dyadicGramMean
  rw [hOrder]
  change listSpectrum (dyadicGramRoot q) a ((List.range t).map (fun j => (2 : ℕ)^j %q)) /
    (t : ℂ) = (∑ j ∈ range t, f j) / (t : ℂ)
  apply congrArg (fun w : ℂ => w/(t : ℂ))
  unfold listSpectrum
  rw [List.map_map,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  apply Finset.sum_congr rfl
  intro j _
  have hξ : IsPrimitiveRoot (dyadicGramRoot q) q := Complex.isPrimitiveRoot_exp _ (NeZero.ne q)
  change (dyadicGramRoot q)^(a*((2 : ℕ)^j % q)) = f j
  rw [← primitive_pow_mul_mod hξ a _]
  have hf : f j = ZMod.stdAddChar (((a : ℤ) * (2 : ℤ)^j : ℤ) : ZMod q) := by
    dsimp only [f]
    push_cast
    rfl
  rw [hf,ZMod.stdAddChar_coe,dyadicGramRoot,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

end GoldbachLinnikResearch

end

section

namespace GoldbachLinnikResearch

private def regionWeight : ℚ := 3362/15625
private def stripLeft (i : ℤ) : ℚ := i/200
private def stripRight (i : ℤ) : ℚ := (i+1)/200
private def stripAbsMin (i : ℤ) : ℚ := max 0 (max (stripLeft i) (-stripRight i))
private def stripNormCap (i : ℤ) : ℚ :=
  regionWeight/(1+regionWeight-stripRight i)

private def stripUpper (i : ℤ) : ℚ :=
  4*(stripNormCap i)^2+(7/4-2*stripLeft i)*stripNormCap i+
    1/32-stripLeft i/8-(stripAbsMin i)^2

private theorem strip_ok :
    ∀ i ∈ Finset.Icc (-132 : ℤ) 131,
      stripNormCap i < (stripAbsMin i)^2 ∨ stripUpper i ≤ 47/100 := by
  decide +kernel

/-- Budget for the joint Li–Liu factor on the narrower region used
by the accepted five-power proof. -/
theorem joint_factor_le_of_five_power_region {x y : ℝ}
    (hX : -(82/125:ℝ) ≤ x ∧ x ≤ 82/125)
    (hRegion : (x^2+y^2)*(1+(3362/15625:ℝ)-x) ≤ 3362/15625) :
    (x-1/8)^2+y^2+4*((x^2-y^2-x/4-1/16)^2+(2*x*y-y/4)^2) ≤ 47/100 := by
  let i := ⌊200*x⌋
  have hLow : (-132 : ℤ) ≤ i := by
    apply Int.le_floor.mpr
    norm_num
    linarith only [hX.1]
  have hHigh : i ≤ 131 := by
    have hlt : i < (132 : ℤ) := by
      apply Int.floor_lt.mpr
      norm_num
      linarith only [hX.2]
    omega
  let l : ℝ := stripLeft i
  let h : ℝ := stripRight i
  let m : ℝ := stripAbsMin i
  let U : ℝ := stripNormCap i
  let u : ℝ := x^2+y^2
  have hl : l ≤ x := by
    dsimp only [l,stripLeft]
    push_cast
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<200)).mpr
      (by simpa only [i,mul_comm (200:ℝ) x] using Int.floor_le (200*x))
  have hh : x ≤ h := by
    dsimp only [h,stripRight]
    push_cast
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<200)).mpr
      (by simpa only [i,mul_comm (200:ℝ) x] using (Int.lt_floor_add_one (200*x)).le)
  have hl' : l ≤ 131/200 := by
    dsimp only [l,stripLeft]
    push_cast
    gcongr
    exact_mod_cast hHigh
  have hh' : h ≤ 132/200 := by
    dsimp only [h,stripRight]
    push_cast
    have hh'' : (i : ℝ) ≤ 131 := by exact_mod_cast hHigh
    linarith only [hh'']
  have hm₀ : 0 ≤ m := by
    dsimp only [m,stripAbsMin]
    push_cast
    exact le_max_left _ _
  have hm : m ≤ |x| := by
    dsimp only [m,stripAbsMin]
    push_cast
    exact max_le (abs_nonneg _)
      (max_le (hl.trans (le_abs_self _)) ((neg_le_neg hh).trans (neg_le_abs _)))
  have hm2 : m^2 ≤ x^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hm₀ hm 2
  have hu₀ : 0 ≤ u := by dsimp only [u]; positivity
  have hU : u ≤ U := by
    have hDen : 0 < (1+(3362/15625:ℝ)-h) := by linarith only [hh']
    have heq : U = (3362/15625:ℝ)/(1+(3362/15625:ℝ)-h) := by
      dsimp only [U,stripNormCap,h,regionWeight]
      push_cast
      rfl
    rw [heq]
    apply (le_div_iff₀ hDen).mpr
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hh _) hu₀).trans hRegion
  have hCert : 4*U^2+(7/4-2*l)*U+1/32-l/8-m^2 ≤ 47/100 := by
    rcases strip_ok i (Finset.mem_Icc.mpr ⟨hLow,hHigh⟩) with hImpossible|hOk
    · have hi : ((stripNormCap i : ℚ) : ℝ) < (((stripAbsMin i)^2 : ℚ) : ℝ) := by
        exact_mod_cast hImpossible
      rw [Rat.cast_pow] at hi
      change U < m^2 at hi
      have hu : x^2 ≤ u := by dsimp only [u]; linarith only [sq_nonneg y]
      exact ((hm2.trans (hu.trans hU)).not_gt hi).elim
    · have hr : ((stripUpper i : ℚ) : ℝ) ≤ ((47/100:ℚ):ℝ) := by exact_mod_cast hOk
      unfold stripUpper at hr
      push_cast at hr
      norm_num only [Rat.cast_one] at hr
      exact hr
  have hUU : u^2 ≤ U^2 := pow_le_pow_left₀ hu₀ hU 2
  have hLin : (7/4-2*x)*u ≤ (7/4-2*l)*U :=
    (mul_le_mul_of_nonneg_right (by linarith only [hl]) hu₀).trans
      (mul_le_mul_of_nonneg_left hU (by linarith only [hl']))
  calc
    _ = 4*u^2+(7/4-2*x)*u+1/32-x/8-x^2 := by dsimp only [u]; ring
    _ ≤ 47/100 := by linarith only [hCert,hUU,hLin,hl,hm2]

/-- Joint normalized energy budget with the constant-eight sieve and
the centered five-power estimate, including the model diagonal. -/
theorem support_surplus_five_power_region_budget :
    (85/32 : ℝ)+1/4+(1/32)*(694/1000)/6+
      (47/100)*((694/1000)/3+3*(6602/10000)*(1952/1000)) < 809/160 := by
  norm_num

end GoldbachLinnikResearch

end

section

open Filter MeasureTheory
open scoped Topology

namespace GoldbachLinnikResearch

open Goldbach Goldbach.Linnik Goldbach.Linnik5

noncomputable def jointNorm (z : ℂ) : ℝ :=
  ‖signedQuadratic z‖^2+4*‖signedCubic z‖^2

private theorem jointNorm_eq (z : ℂ) :
    jointNorm z = ‖z‖^2*(‖z-1/8‖^2+4*‖z^2-z/4-1/16‖^2) := by
  have hQ : signedQuadratic z = z*(z-1/8) := by unfold signedQuadratic; ring
  have hC : signedCubic z = z*(z^2-z/4-1/16) := by unfold signedCubic; ring
  rw [jointNorm,hQ,hC]
  simp only [norm_mul,mul_pow]
  ring

theorem jointNorm_le_five_power_region {z : ℂ} (hz : z ∈ region lam) :
    jointNorm z ≤ (47/100:ℝ)*‖z‖^2 := by
  have hNorm := Goldbach.Linnik.RegionA.region_norm_le (by norm_num [lam]) hz
  have hX : -(82/125:ℝ) ≤ z.re ∧ z.re ≤ 82/125 := by
    have hh := (Complex.abs_re_le_norm z).trans hNorm
    exact abs_le.mp (by simpa only [lam] using hh)
  have hCurve := Goldbach.Linnik.RegionA.region_lam_curve hz
  have hBound := joint_factor_le_of_five_power_region hX
    (by simpa only [linear] using hCurve)
  have hId :
      ‖z-1/8‖^2+4*‖z^2-z/4-1/16‖^2 =
        (z.re-1/8)^2+z.im^2+4*((z.re^2-z.im^2-z.re/4-1/16)^2+(2*z.re*z.im-z.im/4)^2) := by
    simp only [Goldbach.Linnik.RegionA.norm_sq_eq]
    norm_num [Complex.sub_re,Complex.sub_im,Complex.div_re,Complex.div_im,Complex.normSq_apply,
      Complex.mul_re,Complex.mul_im,pow_two]
    ring
  rw [jointNorm_eq,hId,mul_comm (47/100:ℝ)]
  exact mul_le_mul_of_nonneg_left hBound (sq_nonneg _)

theorem jointNorm_le_on_unit_disk {z : ℂ} (hz : ‖z‖ ≤ 1) :
    jointNorm z ≤ 9 := by
  have hQ : ‖z-1/8‖ ≤ (9/8:ℝ) := by
    have h := norm_sub_le z (1/8)
    norm_num [norm_div] at h
    linarith only [h,hz]
  have hC : ‖z^2-z/4-1/16‖ ≤ (21/16:ℝ) := by
    have h1 := norm_sub_le (z^2) (z/4)
    have h2 := norm_sub_le (z^2-z/4) (1/16)
    norm_num [norm_div,norm_pow] at h1 h2
    have hz2 : ‖z‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
    linarith only [h1,h2,hz,hz2]
  have hP : ‖z-1/8‖^2+4*‖z^2-z/4-1/16‖^2 ≤ (9:ℝ) := by
    linarith only [
      pow_le_pow_left₀ (norm_nonneg (z-1/8)) hQ 2,
      pow_le_pow_left₀ (norm_nonneg (z^2-z/4-1/16)) hC 2]
  rw [jointNorm_eq]
  have h2 : ‖z‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
  calc
    _ ≤ ‖z‖^2*9 := mul_le_mul_of_nonneg_left hP (sq_nonneg ‖z‖)
    _ ≤ 9 := by linarith only [h2]

noncomputable def jointIntegral (X : ℕ) (V : ℝ → ℂ) : ℝ :=
  ∫ α, ‖V α‖^2*jointNorm (zMean (ell (Y X)) α) ∂haar

private theorem jointResidual_le_pairEnergy (X : ℕ) :
    jointIntegral X (F X) ≤ (47/100:ℝ)*pairEnergy X+9*mass (bad (Y X)) (F X) := by
  have hmeas := Goldbach.LinnikAssembly.measurableSet_bad (Y X)
  let w (α : ℝ) : ℝ := ‖F X α‖^2
  let z (α : ℝ) : ℂ := zMean (ell (Y X)) α
  have hw : Continuous w :=
    (show Continuous (F X) from Goldbach.LinnikAssembly.continuous_expSum _ _).norm.pow 2
  have hz : Continuous z := Goldbach.LinnikAssembly.continuous_zMean _
  have hN : Continuous jointNorm := by
    unfold jointNorm signedQuadratic signedCubic
    fun_prop
  have hint1 : Integrable (fun α => w α*jointNorm (z α)) haar :=
    Goldbach.LinnikAssembly.integrable_haar_real (hw.mul (hN.comp hz))
  have hintP : Integrable (fun α => w α*‖z α‖^2) haar :=
    Goldbach.LinnikAssembly.integrable_haar_real (hw.mul (hz.norm.pow 2))
  have hintW := Goldbach.LinnikAssembly.integrable_haar_real hw
  have hint2 := (hintP.const_mul (47/100:ℝ)).add ((hintW.indicator hmeas).const_mul (9:ℝ))
  have hA : ∀ᵐ α ∂haar, α ∈ circle := ae_restrict_mem measurableSet_Ico
  have hEst : jointIntegral X (F X) ≤
      ∫ α, (47/100:ℝ)*(w α*‖z α‖^2)+9*(bad (Y X)).indicator w α ∂haar := by
    apply integral_mono_ae hint1 hint2
    filter_upwards [hA] with α hα
    change w α*jointNorm (z α) ≤ (47/100:ℝ)*(w α*‖z α‖^2)+9*(bad (Y X)).indicator w α
    have hw₀ : 0 ≤ w α := sq_nonneg _
    by_cases hGood : z α ∈ region lam
    · have hNo : α ∉ bad (Y X) := fun h => h.2 hGood
      rw [Set.indicator_of_notMem hNo,mul_zero,add_zero]
      have h := mul_le_mul_of_nonneg_left (jointNorm_le_five_power_region hGood) hw₀
      linarith only [h]
    · have hBad : α ∈ bad (Y X) := ⟨hα,hGood⟩
      rw [Set.indicator_of_mem hBad]
      have hOne := Goldbach.LinnikAssembly.norm_zMean_le (ell (Y X)) α
      have h := mul_le_mul_of_nonneg_left (jointNorm_le_on_unit_disk hOne) hw₀
      have hPos : 0 ≤ (47/100:ℝ)*(w α*‖z α‖^2) := by positivity
      linarith only [h,hPos]
  refine hEst.trans_eq ?_
  rw [integral_add (hintP.const_mul _) ((hintW.indicator hmeas).const_mul _),
    integral_const_mul,integral_const_mul,integral_indicator hmeas]
  rfl

/-- The constant-eight sieve bounds the centered contribution for the
joint support weights through the accepted five-power residual. -/
theorem joint_residual_eventually (hGRH : DirichletLZerosOnLine) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      jointIntegral X (F X) ≤ ((47/100:ℝ)*pairConstant5+ε)*(Y X : ℝ) := by
  have hSieve := lk5_selberg_pair_bound_of lk5_mass_lower_of lk5_mass_split_of hGRH
  have hPair := lk5_pair_energy_of lk_cutoff_of lk_order_sum_of lk_arithmetic_of hGRH hSieve (ε/2) (half_pos hε)
  obtain ⟨C,hC,hBad⟩ := Goldbach.Lk5H.outside_mass hGRH
  have hε' : 0 < ε/(9*C) := by positivity
  have lim : Tendsto (fun X : ℕ => x X ^ (-saving)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num [saving])).comp tendsto_natCast_atTop_atTop
  filter_upwards [hPair,hBad,lim.eventually_le_const hε',eventually_ge_atTop (1:ℕ)]
    with X hPair' hBad' hGain hX
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hBound : 9*mass (bad (Y X)) (F X) ≤ ε*(x X) := by
    calc
      _ ≤ 9*(C*x X ^ (1-saving)) := mul_le_mul_of_nonneg_left hBad' (by norm_num)
      _ = (9*C)*x X ^ (-saving)*x X := by
        rw [show 1-saving = -saving+1 by ring,Real.rpow_add hx,Real.rpow_one]
        ring
      _ ≤ ε*x X := by
        apply mul_le_mul_of_nonneg_right _ hx.le
        calc
          _ ≤ (9*C)*(ε/(9*C)) := mul_le_mul_of_nonneg_left hGain (by positivity)
          _ = ε := by field_simp
  have hPE := mul_le_mul_of_nonneg_left hPair' (show (0:ℝ) ≤ 47/100 by norm_num)
  have hY : (Y X : ℝ) = 2*x X := by simp [Y,x]
  have hLin := jointResidual_le_pairEnergy X
  rw [hY] at hPE ⊢
  linarith only [hPE,hLin,hBound,mul_nonneg hε.le hx.le]

end GoldbachLinnikResearch

end

section

open Finset Filter MeasureTheory
open scoped Topology ComplexConjugate

namespace GoldbachLinnikResearch

open Goldbach Goldbach.Linnik

noncomputable def centeredFourierCorrelation (V : ℝ → ℂ) (k : ℤ) : ℝ :=
  ∫ α, ‖V α‖^2*(Goldbach.e ((k : ℝ)*α)).re ∂haar

/-- Fourier orthogonality for the correlation of an arbitrary coefficient
sequence on the interval of the accepted residual construction. -/
private theorem integral_subCount_nat (a : ℕ → ℂ) (N h : ℕ) :
    (∫ α, expSum a N α * conj (expSum a N α) * e ((h : ℝ)*α) ∂haar) =
      subCount a a N h := by
  let S := Icc 1 N
  have hS : S.filter (fun i => i+h ≤ N) = Icc 1 (N-h) := by
    ext i
    simp only [S,mem_filter,mem_Icc]
    omega
  calc
    _ = ∫ α, ∑ p ∈ S ×ˢ S, (a p.1 * conj (a p.2)) *
        e ((((p.1 : ℤ)-p.2+h : ℤ) : ℝ)*α) ∂haar := by
      apply integral_congr_ae
      exact Eventually.of_forall fun α => by
        simp only [S,expSum,map_sum,map_mul,Finset.sum_product]
        rw [sum_mul]
        simp only [sum_mul,mul_sum]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        have he : e ((i : ℝ)*α) * e (-((j : ℝ)*α)) * e ((h : ℝ)*α) =
            e ((((i : ℤ)-j+h : ℤ) : ℝ)*α) := by
          rw [← Goldbach.Fourier.e_add,← Goldbach.Fourier.e_add]
          congr 1
          push_cast
          ring
        rw [Goldbach.Fourier.conj_e,← he]
        ring
    _ = ∑ p ∈ S ×ˢ S,
        if (p.1 : ℤ)-p.2+h = 0 then a p.1 * conj (a p.2) else 0 :=
      Goldbach.LinnikAssembly.integral_sum_e _ _ _
    _ = ∑ i ∈ S, if i+h ≤ N then a i * conj (a (i+h)) else 0 := by
      rw [Finset.sum_product]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_Icc.mp hi
      by_cases hih : i+h ≤ N
      · rw [ite_eq_left hih,sum_eq_single (i+h)]
        · rw [ite_eq_left (by omega)]
        · intro j _ hj
          rw [ite_eq_right (by omega)]
        · intro hn
          exact (hn (mem_Icc.mpr ⟨by omega,hih⟩)).elim
      · rw [ite_eq_right hih]
        refine sum_eq_zero fun j hj => ite_eq_right ?_
        have hj' := mem_Icc.mp hj
        omega
    _ = _ := by rw [← sum_filter,hS,subCount]

set_option maxHeartbeats 800000 in
private theorem centeredFourierCorrelation_of_nat (a : ℕ → ℂ) (N h : ℕ) :
    centeredFourierCorrelation (expSum a N) (h : ℤ) = (subCount a a N h).re := by
  rw [← integral_subCount_nat a N h]
  have hFun : ∀ α,
      expSum a N α * conj (expSum a N α) * e ((h : ℝ)*α) =
        ((‖expSum a N α‖^2 : ℝ) : ℂ)*e ((h : ℝ)*α) := by
    intro α
    rw [Complex.mul_conj']
    push_cast
    rfl
  simp_rw [hFun]
  have hCont := Goldbach.LinnikAssembly.continuous_expSum a N
  have hI := Goldbach.LinnikAssembly.integrable_haar
    (show Continuous (fun α : ℝ =>
      ((‖expSum a N α‖^2 : ℝ) : ℂ)*e ((h : ℝ)*α)) from
      (Complex.continuous_ofReal.comp (hCont.norm.pow 2)).mul
        (Goldbach.LinnikAssembly.continuous_e_mul _))
  change _ = RCLike.re (∫ α, ((‖expSum a N α‖^2 : ℝ) : ℂ)*e ((h : ℝ)*α) ∂haar)
  rw [← integral_re hI]
  unfold centeredFourierCorrelation
  refine integral_congr_ae (Eventually.of_forall fun α => ?_)
  change ‖expSum a N α‖^2*(e ((((h : ℕ) : ℤ) : ℝ)*α)).re =
    Complex.re (((‖expSum a N α‖^2 : ℝ) : ℂ)*e ((h : ℝ)*α))
  rw [Complex.re_ofReal_mul,Int.cast_natCast]

private theorem centeredFourierCorrelation_neg (V : ℝ → ℂ) (k : ℤ) :
    centeredFourierCorrelation V (-k) = centeredFourierCorrelation V k := by
  unfold centeredFourierCorrelation
  simp only [Int.cast_neg,neg_mul,← Goldbach.Fourier.conj_e,Complex.conj_re]

theorem centeredFourierCorrelation_eq_subCount (a : ℕ → ℂ) (N : ℕ) (k : ℤ) :
    centeredFourierCorrelation (expSum a N) k = (subCount a a N k.natAbs).re := by
  cases k with
  | ofNat h => exact centeredFourierCorrelation_of_nat a N h
  | negSucc h =>
    rw [show Int.negSucc h = -((h+1 : ℕ) : ℤ) by omega,centeredFourierCorrelation_neg,
      Int.natAbs_neg]
    exact centeredFourierCorrelation_of_nat a N (h+1)

/-- Uniform correlation replacement, for both signs and the zero frequency.
The right side is the actual finite Ramanujan model from the accepted proof. -/
theorem joint_centering_correlation_eventually (hGRH : DirichletLZerosOnLine)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℤ, k.natAbs ≤ Y X →
      |centeredFourierCorrelation (S X) k - centeredFourierCorrelation (F X) k -
        ((Y X : ℝ)-k.natAbs)*Goldbach.ModelCount.sing (Q₀ X) k.natAbs| ≤ ε*(Y X : ℝ) := by
  filter_upwards [Goldbach.LinnikPairs.centered_to_model hGRH hε] with X hX
  intro k hk
  rw [S,F,centeredFourierCorrelation_eq_subCount,centeredFourierCorrelation_eq_subCount]
  rw [show (subCount vM vM (Y X) k.natAbs).re - (subCount (f X) (f X) (Y X) k.natAbs).re -
      ((Y X : ℝ)-k.natAbs)*Goldbach.ModelCount.sing (Q₀ X) k.natAbs =
      -((subCount (f X) (f X) (Y X) k.natAbs).re - (subCount vM vM (Y X) k.natAbs).re +
        ((Y X : ℝ)-k.natAbs)*Goldbach.ModelCount.sing (Q₀ X) k.natAbs) by ring,abs_neg]
  exact hX _ hk

end GoldbachLinnikResearch

end

section

open Finset Filter
open scoped Topology

namespace GoldbachLinnikResearch

open Goldbach Goldbach.Linnik

theorem modelCutoff_tendsto : Tendsto Q₀ atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop
    (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop)

theorem exponentCutoff_tendsto : Tendsto (fun X : ℕ => ell (Y X)) atTop atTop :=
  lk_cutoff_of.1.comp Goldbach.LinnikPairs.y_atTop

private theorem abs_ram_le_totient {q : ℕ} (hq : Squarefree q) (n : ℕ) :
    |Goldbach.ModelCount.ram q n| ≤ (q.totient : ℝ) := by
  let d := q.gcd n
  let r := q/d
  have hd := Nat.gcd_dvd_left q n
  have hqr : d*r=q := Nat.mul_div_cancel' hd
  have hMul := Goldbach.ModelCount.ram_mul d r n (hqr ▸ hq)
    (show (d*r).gcd n=d from by rw [hqr])
  rw [hqr] at hMul
  have hμ : |((ArithmeticFunction.moebius r : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := r))
  have hφ : (d.totient : ℝ) ≤ (q.totient : ℝ) := by
    exact_mod_cast (Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq.ne_zero))
      (Nat.totient_dvd_of_dvd hd))
  rw [hMul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  calc _ ≤ (d.totient : ℝ)*1 := mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg _)
       _ ≤ _ := by simpa only [mul_one] using hφ

theorem abs_model_sing_le (Q n : ℕ) :
    |Goldbach.ModelCount.sing Q n| ≤ selbergG Q := by
  rw [Goldbach.ModelCount.sing_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold selbergG
  apply sum_le_sum
  intro q hq
  by_cases h : Squarefree q
  · have hφ : (0 : ℝ) < q.totient := by
      exact_mod_cast (Nat.totient_pos.mpr (Finset.mem_Icc.mp hq).1)
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (abs_ram_le_totient h n) (sq_nonneg _)).trans_eq ?_
    field_simp
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]

theorem model_sing_le_log {X : ℕ} (hX : 1 ≤ X) (n : ℕ) :
    |Goldbach.ModelCount.sing (Q₀ X) n| ≤ 3+Real.log (Y X : ℝ) := by
  have hQ := Goldbach.PowerSavingShell.cutoff_pos hX
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hLog := Real.log_le_log (show (0:ℝ) < Q₀ X by exact_mod_cast hQ)
    (Goldbach.PowerSavingShell.cutoff_le X)
  rw [Real.log_rpow hx] at hLog
  have hLogY := Real.log_le_log hx
    (show x X ≤ (Y X : ℝ) by rw [Goldbach.LinnikPairs.y_cast]; linarith)
  exact (abs_model_sing_le _ _).trans ((Goldbach.ModelCount.selbergG_le _ hQ).trans
    (by linarith only [hLog,hLogY]))

/-- Replacing N - |h| by N costs o(N) uniformly for the Fourier
frequencies from products of up to four of the dyadic powers. -/
theorem short_shift_joint_centering_eventually (hGRH : DirichletLZerosOnLine)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℤ, k.natAbs ≤ 4*2^(ell (Y X)) →
      |centeredFourierCorrelation (S X) k - centeredFourierCorrelation (F X) k -
        (Y X : ℝ)*Goldbach.ModelCount.sing (Q₀ X) k.natAbs| ≤ ε*(Y X : ℝ) := by
  have hc := joint_centering_correlation_eventually hGRH (half_pos hε)
  have hcut := Goldbach.LinnikPairs.y_atTop.eventually lk_cutoff_of.2.2.1
  have hLog := Goldbach.LinnikPairs.log_y_atTop.eventually_ge_atTop (max 1 (2/ε))
  filter_upwards [hc,hcut,hLog,eventually_ge_atTop (1:ℕ)] with X hCX hCut hL hX
  intro k hk
  let ℓ := ell (Y X)
  let L := Real.log (Y X : ℝ)
  let A := Goldbach.ModelCount.sing (Q₀ X) k.natAbs
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hLpos : 0 < L := by linarith
  have hLY : 0 ≤ (Y X : ℝ) := Nat.cast_nonneg _
  have hkR : (k.natAbs : ℝ) ≤ 4*(2:ℝ)^ℓ := by exact_mod_cast hk
  have hkCut : (k.natAbs : ℝ) ≤ (Y X : ℝ)/(4*L^2) := by
    calc
      _ ≤ 4 * ((Y X : ℝ)/(16*L^2)) :=
        hkR.trans (mul_le_mul_of_nonneg_left hCut (by norm_num))
      _ = _ := by ring
  have hkN : k.natAbs ≤ Y X := by
    have hKR : (k.natAbs : ℝ) ≤ (Y X : ℝ) :=
      hkCut.trans ((div_le_iff₀ (by positivity : (0:ℝ)<4*L^2)).mpr (by
        exact le_mul_of_one_le_right hLY (by nlinarith only [hL1,sq_nonneg (L-1)])))
    exact_mod_cast hKR
  have hEntry := hCX k hkN
  have hAbs := model_sing_le_log hX k.natAbs
  have hProd : |(k.natAbs : ℝ)*A| ≤ (ε/2)*(Y X : ℝ) := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      _ ≤ ((Y X : ℝ)/(4*L^2))*(3+L) :=
        mul_le_mul hkCut hAbs (abs_nonneg _) (by positivity)
      _ ≤ ((Y X : ℝ)/(4*L^2))*(4*L) :=
        mul_le_mul_of_nonneg_left (by linarith only [hL1]) (by positivity)
      _ = (Y X : ℝ)/L := by field_simp
      _ ≤ _ := by
        rw [div_eq_inv_mul]
        apply mul_le_mul_of_nonneg_right _ hLY
        apply (inv_le_iff_one_le_mul₀ hLpos).mpr
        have hL' : 2/ε ≤ L := le_trans (le_max_right _ _) hL
        have h := (div_le_iff₀ hε).mp hL'
        nlinarith only [h]
  have hSplit :
      centeredFourierCorrelation (S X) k-centeredFourierCorrelation (F X) k-(Y X : ℝ)*A =
        (centeredFourierCorrelation (S X) k-centeredFourierCorrelation (F X) k-
          ((Y X : ℝ)-k.natAbs)*A)-(k.natAbs : ℝ)*A := by ring
  rw [hSplit]
  have hTri := abs_sub_le
    (centeredFourierCorrelation (S X) k-centeredFourierCorrelation (F X) k-
      ((Y X : ℝ)-k.natAbs)*A) (0:ℝ) ((k.natAbs : ℝ)*A)
  simp only [sub_zero,zero_sub,abs_neg] at hTri
  exact hTri.trans (by linarith only [hEntry,hProd])

private theorem model_log_cutoff_ratio :
    Tendsto (fun X : ℕ => Real.log (Q₀ X : ℝ)/Real.log (Y X : ℝ)) atTop (𝓝 (1/3:ℝ)) := by
  have hroot : Tendsto (fun X : ℕ => x X ^ (1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hLog := Goldbach.LinnikPairs.log_y_atTop
  have hLim (c : ℝ) : Tendsto (fun X : ℕ => (1/3:ℝ)+c/Real.log (Y X : ℝ))
      atTop (𝓝 (1/3:ℝ)) := by
    simpa only [add_zero] using tendsto_const_nhds.add (hLog.const_div_atTop c)
  have hBr : ∀ᶠ X : ℕ in atTop,
      0 < Real.log (Y X : ℝ) ∧
      (1/3:ℝ)*Real.log (Y X : ℝ)-(4/3)*Real.log 2 ≤ Real.log (Q₀ X : ℝ) ∧
      Real.log (Q₀ X : ℝ) ≤ (1/3:ℝ)*Real.log (Y X : ℝ) := by
    filter_upwards [hroot.eventually_ge_atTop 2,hLog.eventually_gt_atTop 0,
      eventually_ge_atTop (1:ℕ)] with X hr hy hX
    have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
    have hp : (0:ℝ) < (x X)^(1/3:ℝ)/2 := by positivity
    have hf : x X^(1/3:ℝ) < (Q₀ X:ℝ)+1 := Nat.lt_floor_add_one _
    have hq : x X^(1/3:ℝ)/2 ≤ (Q₀ X:ℝ) := by linarith only [hr,hf]
    have hlo := Real.log_le_log hp hq
    have hhi := Real.log_le_log (hp.trans_le hq) (Goldbach.PowerSavingShell.cutoff_le X)
    have hY : Real.log (Y X:ℝ) = Real.log 2+Real.log (x X) := by
      rw [Goldbach.LinnikPairs.y_cast,Real.log_mul (by norm_num) hx.ne']
    rw [Real.log_div (Real.rpow_pos_of_pos hx _).ne' (by norm_num),Real.log_rpow hx] at hlo
    rw [Real.log_rpow hx] at hhi
    have hln : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    exact ⟨hy,by linarith only [hlo,hY],by linarith only [hhi,hY,hln]⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hLim (-(4/3)*Real.log 2)) (hLim 0) ?_ ?_
  · filter_upwards [hBr] with X hX
    obtain ⟨hPos,hLo,_⟩ := hX
    calc
      _ = (((1/3:ℝ)*Real.log (Y X:ℝ)-(4/3)*Real.log 2)/Real.log (Y X:ℝ)) := by
        field_simp
        ring
      _ ≤ _ := div_le_div_of_nonneg_right hLo hPos.le
  · filter_upwards [hBr] with X hX
    obtain ⟨hPos,_,hHi⟩ := hX
    calc
      _ ≤ (((1/3:ℝ)*Real.log (Y X:ℝ))/Real.log (Y X:ℝ)) :=
        div_le_div_of_nonneg_right hHi hPos.le
      _ = _ := by rw [mul_div_cancel_right₀ _ hPos.ne',zero_div,add_zero]

/-- The diagonal of the accepted model, scaled by the dyadic length. -/
theorem model_diagonal_scaled_tendsto :
    Tendsto (fun X : ℕ => selbergG (Q₀ X)/(ell (Y X):ℝ)) atTop (𝓝 (Real.log 2/3)) := by
  have h1 := Goldbach.LinnikPairs.selbergG_div_log.comp modelCutoff_tendsto
  have h3 := lk_cutoff_of.2.1.comp Goldbach.LinnikPairs.y_atTop
  have ht : Tendsto (fun X => (selbergG (Q₀ X)/Real.log (Q₀ X:ℝ)) *
      (Real.log (Q₀ X:ℝ)/Real.log (Y X:ℝ)) *
      (Real.log (Y X:ℝ)/(ell (Y X):ℝ))) atTop (𝓝 (Real.log 2/3)) := by
    simpa only [Function.comp_apply,show (1:ℝ)*(1/3)*Real.log 2 = Real.log 2/3 by ring] using
      (h1.mul model_log_cutoff_ratio).mul h3
  refine ht.congr' ?_
  filter_upwards [modelCutoff_tendsto.eventually_ge_atTop 2,
    Goldbach.LinnikPairs.y_atTop.eventually_ge_atTop 2,
    exponentCutoff_tendsto.eventually_ge_atTop 1] with X hQ hY hL
  have hQ' : (1:ℝ) < Q₀ X := by exact_mod_cast (show 1 < Q₀ X by omega)
  have hY' : (1:ℝ) < Y X := by exact_mod_cast (show 1 < Y X by omega)
  have hL' : (0:ℝ) < ell (Y X) := by exact_mod_cast (show 0 < ell (Y X) by omega)
  field_simp [(Real.log_pos hQ').ne',(Real.log_pos hY').ne',hL'.ne']

end GoldbachLinnikResearch

end

section

/-!
The finite Fourier and denominator-tail lemmas below are adapted from
Conjectures.Cuts.Task6fd7a6e0b05b27520b40eae8, Git blob 7b89d8c282d81cddc5b88de43640cb1486032045.
Source https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/de423746b/lean/Conjectures/Cuts/Task6fd7a6e0b05b27520b40eae8.lean
Apache License, Version 2.0. The totient estimate is taken from the compatible
community module above. Only the finite Fourier and tail estimates are used.
-/

open scoped Classical

open Finset Filter
open scoped Topology

namespace GoldbachLiLiuUniformDivisorTail

noncomputable section

def primeWeight (p : ℕ) : ℝ := if 2 < p then 1 / ((p : ℝ) - 2) else 0

def divisorWeight (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, primeWeight p

private theorem primeWeight_nonneg (p : ℕ) : 0 ≤ primeWeight p := by
  unfold primeWeight
  split_ifs with hp
  · exact one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast hp.le))
  · exact le_rfl

/-- Nonnegative weights of a family of squarefree divisors are bounded by its Euler product. -/
private theorem squarefree_divisor_sum {m : ℕ}
    (hm : 0 < m) (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hs : ∀ d ∈ s, Squarefree d ∧ d ∣ m) :
    (∑ d ∈ s, ∏ p ∈ d.primeFactors, w p) ≤ ∏ p ∈ m.primeFactors, (1 + w p) := by
  let W (P : Finset ℕ) := ∏ p ∈ P, w p
  have hinj : Set.InjOn Nat.primeFactors s := by
    intro a ha b hb hab
    simpa only [Nat.prod_primeFactors_of_squarefree (hs a ha).1,
      Nat.prod_primeFactors_of_squarefree (hs b hb).1] using
      congrArg (fun P : Finset ℕ => ∏ p ∈ P, p) hab
  have hsub : s.image Nat.primeFactors ⊆ m.primeFactors.powerset := by
    intro P hP
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hP
    exact mem_powerset.mpr (Nat.primeFactors_mono (hs d hd).2 hm.ne')
  rw [prod_one_add]
  calc
    _ = ∑ P ∈ s.image Nat.primeFactors, W P := by
      rw [sum_image hinj]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun P _ _ => prod_nonneg (fun p _ => hw p))

private theorem nat_prod_rpow (s : Finset ℕ) (e : ℝ) :
    (((∏ p ∈ s, p : ℕ) : ℝ) ^ e) = ∏ p ∈ s, (p : ℝ) ^ e := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
      rw [prod_insert hp, prod_insert hp, Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg _), ih]

private theorem rankin_one {V e : ℝ} (he : 0 ≤ e) {d : ℕ}
    (hd : Real.exp V ≤ (d : ℝ)) : 1 ≤ Real.exp (-e * V) * (d : ℝ) ^ e := by
  have hpow := Real.rpow_le_rpow (Real.exp_pos V).le hd he
  rw [← Real.exp_mul] at hpow
  have h := mul_le_mul_of_nonneg_left hpow (Real.exp_pos (-e * V)).le
  have h1 : Real.exp (-e * V) * Real.exp (V * e) = 1 := by
    rw [← Real.exp_add, show -e * V + V * e = 0 by ring, Real.exp_zero]
  rwa [h1] at h

/-- The Rankin bound for squarefree divisors of a single positive integer. -/
theorem squarefree_divisor_rankin {m : ℕ} (hm : 0 < m)
    (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p)
    {V e : ℝ} (he : 0 ≤ e)
    (hs : ∀ d ∈ s, Squarefree d ∧ d ∣ m ∧ Real.exp V ≤ (d : ℝ)) :
    (∑ d ∈ s, ∏ p ∈ d.primeFactors, w p) ≤
      Real.exp (-e * V) * ∏ p ∈ m.primeFactors, (1 + w p * (p : ℝ) ^ e) := by
  let v (p : ℕ) := w p * (p : ℝ) ^ e
  have hv (p : ℕ) : 0 ≤ v p := mul_nonneg (hw p) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  calc
    _ ≤ ∑ d ∈ s, Real.exp (-e * V) * ∏ p ∈ d.primeFactors, v p := by
      refine sum_le_sum (fun d hd => ?_)
      have hW : 0 ≤ ∏ p ∈ d.primeFactors, w p := prod_nonneg fun p _ => hw p
      dsimp only [v]
      rw [prod_mul_distrib, ← nat_prod_rpow, Nat.prod_primeFactors_of_squarefree (hs d hd).1]
      calc
        _ = (∏ p ∈ d.primeFactors, w p) * 1 := by rw [mul_one]
        _ ≤ (∏ p ∈ d.primeFactors, w p) * (Real.exp (-e * V) * (d : ℝ) ^ e) :=
          mul_le_mul_of_nonneg_left (rankin_one he (hs d hd).2.2) hW
        _ = _ := by ring
    _ = Real.exp (-e * V) * ∑ d ∈ s, ∏ p ∈ d.primeFactors, v p := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (squarefree_divisor_sum hm s v hv (fun d hd => ⟨(hs d hd).1, (hs d hd).2.1⟩))
      (Real.exp_pos _).le

private theorem factor_count {L m : ℕ} (hm : 0 < m) (hmL : m ≤ 4 * 2 ^ L) :
    m.primeFactors.card ≤ L + 1 := by
  by_contra! hc
  have hbig : 2 ≤ m.primeFactors.card := by omega
  have hpr : ∃ p ∈ m.primeFactors, 2 < p := by
    by_contra! hh
    have hs : m.primeFactors ⊆ ({2}:Finset ℕ) := by
      intro p hp
      have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
      exact mem_singleton.mpr (le_antisymm (hh p hp) h2)
    have he := card_le_card hs
    simp at he
    omega
  have hs : (2:ℕ)^m.primeFactors.card < ∏ p ∈ m.primeFactors,p := by
    simpa using prod_lt_prod₀ (s := m.primeFactors) (f := fun _ => (2:ℕ)) (g := id)
      (fun _ _ => by decide) (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le) hpr
  have hpow : 4*2^L ≤ (2:ℕ)^m.primeFactors.card := by
    rw [show 4*2^L=(2:ℕ)^(L+2) by rw [pow_add]; ring]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (not_lt_of_ge hmL) (hpow.trans_lt (hs.trans_le (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd _))))

private theorem small_local_sum {L : ℕ} {e : ℝ} (he : 0 ≤ e)
    (hL : 2 ≤ L) (hpow : ((L : ℝ) + 1) ^ e ≤ 2)
    (s : Finset ℕ) (hs : ∀ p ∈ s, 2 < p ∧ p ≤ L + 1) :
    (∑ p ∈ s, primeWeight p * (p : ℝ) ^ e) ≤ 2 * (1 + Real.log (L : ℝ)) := by
  let t := s.image (fun p : ℕ => p - 2)
  have ht : t ⊆ Icc 1 L := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    obtain ⟨h₂, hL'⟩ := hs p hp
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hinj : Set.InjOn (fun p : ℕ => p - 2) s := by
    intro a ha b hb hab
    have ha' := (hs a ha).1
    have hb' := (hs b hb).1
    change a - 2 = b - 2 at hab
    omega
  calc
    _ ≤ ∑ p ∈ s, 2 * (((p - 2 : ℕ) : ℝ)⁻¹) := by
      refine sum_le_sum (fun p hp => ?_)
      have h₂ : 2 < p := (hs p hp).1
      have hpL : (p : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast (hs p hp).2
      have hpow' := (Real.rpow_le_rpow (Nat.cast_nonneg p) hpL he).trans hpow
      have heq : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by
        simp [Nat.cast_sub h₂.le]
      have h₂R : (2 : ℝ) < p := by exact_mod_cast h₂
      rw [primeWeight, if_pos h₂, heq, one_div, mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left hpow' (inv_nonneg.mpr (sub_nonneg.mpr h₂R.le))
    _ = ∑ a ∈ t, 2 * (a : ℝ)⁻¹ := by
      dsimp only [t]
      rw [sum_image hinj]
    _ ≤ ∑ a ∈ Icc 1 L, 2 * (a : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => by positivity)
    _ = 2 * (harmonic L : ℝ) := by
      rw [← mul_sum, harmonic_eq_sum_Icc]
      simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log L) (by norm_num)

private theorem large_local_bound {L p : ℕ} {e : ℝ} (he : e ≤ 1)
    (hL : 4 ≤ L + 1) (hp : L + 1 < p) (hpow : ((L : ℝ) + 1) ^ e ≤ 2) :
    primeWeight p * (p : ℝ) ^ e ≤ 4 / ((L : ℝ) + 1) := by
  have hp4 : (4 : ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p by omega)
  have hp₂ : (2 : ℝ) < p := by linarith
  have hp₀ : (0 : ℝ) < p := by linarith
  have hB : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hpB : (L : ℝ) + 1 ≤ p := by exact_mod_cast hp.le
  rw [primeWeight, if_pos (show 2 < p by omega)]
  calc
    _ ≤ (2 / (p : ℝ)) * (p : ℝ) ^ e := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hp₀.le e)
      apply (div_le_div_iff₀ (sub_pos.mpr hp₂) hp₀).mpr
      linarith
    _ = 2 * (p : ℝ) ^ (e - 1) := by rw [Real.rpow_sub_one hp₀.ne']; ring
    _ ≤ 2 * (((L : ℝ) + 1) ^ (e - 1)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hB hpB (by linarith)) (by norm_num)
    _ ≤ _ := by
      rw [Real.rpow_sub_one hB.ne']
      calc
        _ ≤ 2 * (2 / ((L : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow hB.le) (by norm_num)
        _ = _ := by ring

private theorem local_sum_le {L m : ℕ} (hL : 4 ≤ L)
    (hm : 0 < m) (hmL : m ≤ 4 * 2 ^ L)
    {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (hpow : ((L : ℝ) + 1) ^ e ≤ 2) :
    (∑ p ∈ m.primeFactors, primeWeight p * (p : ℝ) ^ e) ≤ 4 + 8 * Real.log (L : ℝ) := by
  let S := m.primeFactors.filter (fun p => 2 < p)
  let w (p : ℕ) := primeWeight p * (p : ℝ) ^ e
  have hS (p : ℕ) (hp : p ∈ S) : 2 < p := (mem_filter.mp hp).2
  have hfilter : (∑ p ∈ S, w p) = ∑ p ∈ m.primeFactors, w p := by
    dsimp only [S]
    rw [sum_filter]
    refine sum_congr rfl (fun p _ => ?_)
    by_cases hp : 2 < p <;> simp [w, primeWeight, hp]
  have hsmall := small_local_sum he (show 2 ≤ L by omega) hpow
    (S.filter (fun p => p ≤ L + 1))
    (fun p hp => ⟨hS p (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩)
  have hcard : (S.filter (fun p => ¬ p ≤ L + 1)).card ≤ L + 1 :=
    ((card_filter_le S _).trans (card_filter_le m.primeFactors _)).trans (factor_count hm hmL)
  have hbig : (∑ p ∈ S.filter (fun p => ¬ p ≤ L + 1), w p) ≤ 4 := by
    calc
      _ ≤ ∑ _p ∈ S.filter (fun p => ¬ p ≤ L + 1), 4 / ((L : ℝ) + 1) := by
        refine sum_le_sum (fun p hp => ?_)
        exact large_local_bound he1 (by omega) (lt_of_not_ge (mem_filter.mp hp).2) hpow
      _ ≤ 4 := by
        simp only [sum_const, nsmul_eq_mul]
        have hc : (((S.filter (fun p => ¬ p ≤ L + 1)).card : ℕ) : ℝ) ≤ (L : ℝ) + 1 := by
          exact_mod_cast hcard
        have hb : (0 : ℝ) < (L : ℝ) + 1 := by positivity
        calc
          _ ≤ ((L : ℝ) + 1) * (4 / ((L : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hc (by positivity)
          _ = 4 := by field_simp [hb.ne']
  have hsplit := sum_filter_add_sum_filter_not S (fun p => p ≤ L + 1) w
  have hlog : (1 / 2 : ℝ) ≤ Real.log (L : ℝ) := by
    have h' : Real.log 2 ≤ Real.log (L : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ L by omega))
    linarith only [h', Real.log_two_gt_d9]
  change (∑ p ∈ m.primeFactors, w p) ≤ _
  rw [← hfilter, ← hsplit]
  change (∑ p ∈ S.filter (fun p => p ≤ L + 1), primeWeight p * (p : ℝ) ^ e) +
    (∑ p ∈ S.filter (fun p => ¬ p ≤ L + 1), w p) ≤ _
  linarith only [hsmall, hbig, hlog]

def scale (L : ℕ) : ℝ := Real.sqrt (Real.sqrt (L : ℝ))

theorem scale_pow (L : ℕ) : (scale L) ^ 4 = (L : ℝ) := by
  calc
    _ = ((scale L) ^ 2) ^ 2 := by ring
    _ = _ := by rw [scale, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]

private theorem scale_ge {L : ℕ} (hL : 2 ^ 20 ≤ L) : 32 ≤ scale L := by
  apply le_of_not_gt
  intro h
  have hp := pow_lt_pow_left₀ h (Real.sqrt_nonneg _) (by decide : (4 : ℕ) ≠ 0)
  rw [scale_pow] at hp
  have hL' : (2 : ℝ) ^ 20 ≤ (L : ℝ) := by exact_mod_cast hL
  norm_num at hp hL'
  linarith only [hp, hL']

private theorem rpow_scale_bound {L : ℕ} (hL : 2 ^ 20 ≤ L) :
    ((L : ℝ) + 1) ^ (1 / (scale L) ^ 2) ≤ 2 := by
  let X := scale L
  have hX32 : 32 ≤ X := scale_ge hL
  have hX : 0 < X := by linarith only [hX32]
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL0 : (0 : ℝ) < L := by linarith only [hL1]
  have hlog : Real.log ((L : ℝ) + 1) ≤ 1 + 4 * X := by
    calc
      _ ≤ Real.log (2 * (L : ℝ)) := Real.log_le_log (by positivity) (by linarith only [hL1])
      _ = Real.log 2 + 4 * Real.log X := by
        rw [Real.log_mul (by norm_num) hL0.ne', ← scale_pow L, Real.log_pow]
        norm_num [X]
      _ ≤ _ := by linarith only [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos hX]
  have hq : 1 + 4 * X ≤ X ^ 2 / 2 := by
    have hprod := mul_nonneg (show 0 ≤ X - 32 by linarith only [hX32])
      (show 0 ≤ X + 24 by linarith only [hX32])
    nlinarith only [hprod]
  rw [Real.rpow_def_of_pos (show 0 < (L : ℝ) + 1 by positivity), ← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  change Real.log ((L : ℝ) + 1) * (1 / X ^ 2) ≤ Real.log 2
  rw [mul_one_div]
  have hhalf : Real.log ((L : ℝ) + 1) / X ^ 2 ≤ 1 / 2 :=
    (div_le_iff₀ (pow_pos hX 2)).2 (by linarith only [hlog, hq])
  linarith only [hhalf, Real.log_two_gt_d9]

open scoped Classical in
/-- A uniform bound for the large squarefree divisor tail, with the odd-prime singular-series
weight. An even divisor has weight zero, so an explicit odd filter can be added by monotonicity. -/
theorem divisor_tail_le {L m : ℕ} (hL : 2 ^ 20 ≤ L)
    (hm : 0 < m) (hmL : m ≤ 4 * 2 ^ L) :
    (∑ d ∈ m.divisors.filter (fun d : ℕ => Squarefree d ∧ Real.exp (scale L ^ 3) < (d : ℝ)),
      divisorWeight d) ≤ Real.exp 4 * (scale L) ^ 32 * Real.exp (-scale L) := by
  let X := scale L
  let e : ℝ := 1 / X ^ 2
  let s : Finset ℕ := m.divisors.filter (fun d : ℕ => Squarefree d ∧ Real.exp (X ^ 3) < (d : ℝ))
  have hX32 : 32 ≤ X := scale_ge hL
  have hX : 0 < X := by linarith only [hX32]
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have he1 : e ≤ 1 := by
    dsimp only [e]
    apply (div_le_one (pow_pos hX 2)).mpr
    simpa only [one_div, one_mul] using (one_le_pow₀ (by linarith only [hX32] : 1 ≤ X) (n := 2))
  have hpow : ((L : ℝ) + 1) ^ e ≤ 2 := rpow_scale_bound hL
  have hs (d : ℕ) (hd : d ∈ s) : Squarefree d ∧ d ∣ m ∧ Real.exp (X ^ 3) ≤ (d : ℝ) := by
    obtain ⟨hdm, hsq, hlarge⟩ := mem_filter.mp hd
    exact ⟨hsq, (Nat.mem_divisors.mp hdm).1, hlarge.le⟩
  have hprod : (∏ p ∈ m.primeFactors, (1 + primeWeight p * (p : ℝ) ^ e))
      ≤ Real.exp (4 + 8 * Real.log (L : ℝ)) := by
    calc
      _ ≤ ∏ p ∈ m.primeFactors, Real.exp (primeWeight p * (p : ℝ) ^ e) := by
        apply prod_le_prod₀
        · intro p _
          have h := mul_nonneg (primeWeight_nonneg p) (Real.rpow_nonneg (Nat.cast_nonneg p) e)
          linarith only [h]
        · intro p _
          simpa only [add_comm (1 : ℝ)] using Real.add_one_le_exp (primeWeight p * (p : ℝ) ^ e)
      _ = Real.exp (∑ p ∈ m.primeFactors, primeWeight p * (p : ℝ) ^ e) := (Real.exp_sum _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (local_sum_le (by omega) hm hmL he he1 hpow)
  have hExponent : -e * X ^ 3 = -X := by
    dsimp only [e]
    field_simp [hX.ne'] <;> ring
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hLogPower : Real.exp (8 * Real.log (L : ℝ)) = X ^ 32 := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hL0]
    rw [← scale_pow L]
    change (X ^ 4) ^ 8 = X ^ 32
    ring
  change (∑ d ∈ s, ∏ p ∈ d.primeFactors, primeWeight p) ≤ _
  calc
    _ ≤ Real.exp (-e * X ^ 3) *
        ∏ p ∈ m.primeFactors, (1 + primeWeight p * (p : ℝ) ^ e) :=
      squarefree_divisor_rankin hm s primeWeight primeWeight_nonneg he hs
    _ ≤ Real.exp (-e * X ^ 3) * Real.exp (4 + 8 * Real.log (L : ℝ)) :=
      mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ = _ := by
      rw [hExponent, Real.exp_add, hLogPower]
      change Real.exp (-X) * (Real.exp 4 * X ^ 32) = Real.exp 4 * X ^ 32 * Real.exp (-X)
      ring

theorem tail_envelope_tendsto :
    Tendsto (fun L : ℕ => Real.exp 4 * (scale L) ^ 32 * Real.exp (-scale L))
      atTop (𝓝 0) := by
  have hScale : Tendsto scale atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 32).comp hScale).const_mul (Real.exp 4)
  simpa only [Function.comp_apply, mul_zero, mul_assoc] using h

end

end GoldbachLiLiuUniformDivisorTail



/- Append after GoldbachLiLiuUniformDivisorTail. Uses only Mathlib. -/

open Finset Filter
open scoped Topology

namespace GoldbachLiLiuDivisorPrefix

open GoldbachLiLiuUniformDivisorTail

noncomputable section
open scoped Classical

/-- Squarefree, odd part of the singular-series divisor weight. -/
def weight (d : ℕ) : ℝ :=
  if Squarefree d ∧ ¬ 2 ∣ d then divisorWeight d else 0

private def step (p : ℕ) : ℝ :=
  if 2 < p then 2 / ((p : ℝ) - 2) else 0

private def localCorrection (p : ℕ) : ℝ := step p / (p : ℝ)

private def correction (d : ℕ) : ℝ :=
  if Squarefree d then ∏ p ∈ d.primeFactors, localCorrection p else 0

private theorem step_nonneg (p : ℕ) : 0 ≤ step p := by
  unfold step
  split_ifs with hp
  · exact div_nonneg (by norm_num) (sub_nonneg.mpr (by exact_mod_cast hp.le))
  · exact le_rfl

private theorem localCorrection_nonneg (p : ℕ) : 0 ≤ localCorrection p :=
  div_nonneg (step_nonneg p) (Nat.cast_nonneg _)

private theorem correction_nonneg (d : ℕ) : 0 ≤ correction d := by
  unfold correction
  split_ifs
  · exact prod_nonneg fun p _ => localCorrection_nonneg p
  · exact le_rfl

theorem weight_nonneg (d : ℕ) : 0 ≤ weight d := by
  unfold weight
  split_ifs
  · unfold divisorWeight primeWeight
    apply prod_nonneg
    intro p _
    split_ifs with hp
    · exact one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast hp.le))
    · exact le_rfl
  · exact le_rfl

private theorem factors_subset {D d : ℕ} (hd : d ≤ D) :
    d.primeFactors ⊆ Icc 1 D := by
  intro p hp
  obtain ⟨hp', hpd, hd'⟩ := Nat.mem_primeFactors.mp hp
  exact mem_Icc.mpr ⟨hp'.one_lt.le, (Nat.le_of_dvd (Nat.pos_of_ne_zero hd') hpd).trans hd⟩

private theorem step_sum (D : ℕ) : (∑ p ∈ Icc 1 D, localCorrection p) ≤ 2 := by
  let u (p : ℕ) : ℝ := 2 / ((p : ℝ) - 2)
  have htel (n : ℕ) :
      (∑ p ∈ Ico 3 (3+n), (u p - u (p+1))) = u 3 - u (3+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
        change (∑ p ∈ Ico 3 ((3+n)+1), (u p - u (p+1))) = _
        rw [sum_Ico_succ_top (Nat.le_add_right 3 n), ih]
        change u 3 - u (3+n) + (u (3+n) - u ((3+n)+1)) = u 3 - u ((3+n)+1)
        ring
  by_cases hsmall : D < 3
  · have hz (p : ℕ) (hp : p ∈ Icc 1 D) : localCorrection p = 0 := by
      have hD := (mem_Icc.mp hp).2
      simp [localCorrection, step, show ¬ 2 < p by omega]
    rw [sum_eq_zero hz]
    norm_num
  have hD : 3 ≤ D := by omega
  have hset : (Icc 1 D).filter (fun p : ℕ => 2 < p) = Ico 3 (D+1) := by
    ext p
    simp only [mem_filter, mem_Icc, mem_Ico]
    omega
  calc
    _ = ∑ p ∈ Ico 3 (D+1), 2 / ((p : ℝ) - 2) / (p : ℝ) := by
      rw [← hset, sum_filter]
      refine sum_congr rfl (fun p _ => ?_)
      by_cases hp : 2 < p <;> simp [localCorrection, step, hp]
    _ ≤ ∑ p ∈ Ico 3 (D+1), (u p - u (p+1)) := by
      refine sum_le_sum (fun p hp => ?_)
      have hpR : (2 : ℝ) < p := by
        exact_mod_cast (show 2 < p from (mem_Ico.mp hp).1)
      have h0 : 0 < (p : ℝ) := by linarith
      have h1 : 0 < (p : ℝ) - 1 := by linarith
      have h2 : 0 < (p : ℝ) - 2 := by linarith
      have hu : u p - u (p+1) = (2 / ((p : ℝ)-2)) / ((p : ℝ)-1) := by
        dsimp [u]
        push_cast
        rw [show (p : ℝ) + 1 - 2 = (p : ℝ) - 1 by ring]
        field_simp [h1.ne', h2.ne'] <;> ring
      rw [hu]
      exact div_le_div_of_nonneg_left (div_nonneg (by norm_num) h2.le) h1 (by linarith)
    _ = u 3 - u (D+1) := by
      have h := htel (D+1-3)
      rwa [show 3 + (D+1-3) = D+1 by omega] at h
    _ ≤ 2 := by
      have hDp : (2 : ℝ) < (D+1 : ℕ) := by
        exact_mod_cast (show 2 < D+1 by omega)
      have hu0 : 0 ≤ u (D+1) := div_nonneg (by norm_num) (sub_nonneg.mpr hDp.le)
      have hu3 : u 3 = 2 := by norm_num [u]
      linarith only [hu0, hu3]

private theorem correction_prefix_le (D : ℕ) :
    (∑ d ∈ Icc 1 D, correction d) ≤ Real.exp 2 := by
  let S := (Icc 1 D).filter Squarefree
  have hs : (∑ d ∈ Icc 1 D, correction d) =
      ∑ d ∈ S, ∏ p ∈ d.primeFactors, localCorrection p := by
    rw [sum_filter]
    rfl
  let T := Icc 1 D
  have Hsub : S.image Nat.primeFactors ⊆ T.powerset := by
    intro P hP
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hP
    exact mem_powerset.mpr (factors_subset (mem_Icc.mp (mem_filter.mp hd).1).2)
  have Hinj : Set.InjOn Nat.primeFactors S := by
    intro a ha b hb heq
    simpa only [Nat.prod_primeFactors_of_squarefree (mem_filter.mp ha).2,
      Nat.prod_primeFactors_of_squarefree (mem_filter.mp hb).2] using
      congrArg (fun P : Finset ℕ => ∏ p ∈ P, p) heq
  calc
    _ = ∑ P ∈ S.image Nat.primeFactors, ∏ p ∈ P, localCorrection p := by
      rw [hs, sum_image Hinj]
    _ ≤ ∑ P ∈ T.powerset, ∏ p ∈ P, localCorrection p :=
      sum_le_sum_of_subset_of_nonneg Hsub (fun P _ _ => prod_nonneg fun p _ => localCorrection_nonneg p)
    _ = ∏ p ∈ T, (1 + localCorrection p) := by rw [prod_one_add]
    _ ≤ ∏ p ∈ T, Real.exp (localCorrection p) := by
      refine prod_le_prod₀ (fun p _ => by linarith [localCorrection_nonneg p]) (fun p _ => ?_)
      simpa only [add_comm] using Real.add_one_le_exp (localCorrection p)
    _ = Real.exp (∑ p ∈ T, localCorrection p) := (Real.exp_sum _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (step_sum D)

private theorem powerset_to_divisors {d : ℕ} (hd : Squarefree d) :
    (∑ P ∈ d.primeFactors.powerset, ∏ p ∈ P, step p) =
      ∑ e ∈ d.divisors, ∏ p ∈ e.primeFactors, step p := by
  apply sum_nbij' (fun P : Finset ℕ => ∏ p ∈ P, p) Nat.primeFactors
  · intro P hP
    refine Nat.mem_divisors.mpr ⟨?_, hd.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hd]
    exact prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hP)
  · intro e he
    exact mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors he) hd.ne_zero)
  · intro P hP
    exact Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hP hp))
  · intro e he
    exact Nat.prod_primeFactors_of_squarefree (hd.squarefree_of_dvd (Nat.dvd_of_mem_divisors he))
  · intro P hP
    rw [Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hP hp))]

private theorem convolution_weight {d : ℕ} (h : Squarefree d ∧ ¬ 2 ∣ d) :
    weight d = ∑ e ∈ d.divisors, correction e * (((d/e : ℕ) : ℝ)⁻¹) := by
  rcases h with ⟨hds, hdo⟩
  rw [weight, if_pos ⟨hds,hdo⟩]
  have hf (p : ℕ) (hp : p ∈ d.primeFactors) :
      primeWeight p = (1 + step p) / (p : ℝ) := by
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hpne : p ≠ 2 := fun h => hdo (h ▸ hpd)
    have h2 : 2 < p := lt_of_le_of_ne hp'.two_le (Ne.symm hpne)
    have hpR : (2 : ℝ) < p := by exact_mod_cast h2
    have h1 : (p : ℝ) ≠ 0 := by linarith
    have h2' : (p : ℝ)-2 ≠ 0 := by linarith
    simp only [primeWeight, step, h2, if_true]
    field_simp [h1,h2'] <;> ring
  have hp : (∏ p ∈ d.primeFactors, (p : ℝ)) = (d : ℝ) := by
    rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hds]
  calc
    _ = (∏ p ∈ d.primeFactors, (1+step p)) / (d : ℝ) := by
      unfold divisorWeight
      simp_rw [show (∏ p ∈ d.primeFactors, primeWeight p) =
        ∏ p ∈ d.primeFactors, (1+step p)/(p : ℝ) from prod_congr rfl hf]
      rw [prod_div_distrib, hp]
    _ = (∑ e ∈ d.divisors, ∏ p ∈ e.primeFactors, step p) / (d : ℝ) := by
      rw [prod_one_add, powerset_to_divisors hds]
    _ = _ := by
      rw [sum_div]
      refine sum_congr rfl fun e he => ?_
      have hde := Nat.dvd_of_mem_divisors he
      have hes := hds.squarefree_of_dvd hde
      have hmul : (e : ℝ) * ((d/e : ℕ) : ℝ) = (d : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hde)
      rw [correction, if_pos hes]
      simp only [localCorrection, prod_div_distrib]
      rw [show (∏ p ∈ e.primeFactors, (p : ℝ)) = (e : ℝ) by
        rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hes]]
      rw [← hmul, div_mul_eq_div_div, div_eq_mul_inv]

/-- The positive cutoff initial segment is bounded by an absolute constant times the harmonic sum. -/
theorem prefix_le (D : ℕ) :
    (∑ d ∈ Iic D, weight d) ≤ Real.exp 2 * (1 + Real.log (D : ℝ)) := by
  let T := Icc 1 D
  let S := (Iic D).filter (fun d => Squarefree d ∧ ¬ 2 ∣ d)
  let U := S.sigma Nat.divisors
  let pack (z : Σ _ : ℕ, ℕ) : ℕ × ℕ := (z.2, z.1 / z.2)
  let val (z : ℕ × ℕ) : ℝ := correction z.1 * (z.2 : ℝ)⁻¹
  have h0 : ∑ d ∈ Iic D, weight d = ∑ d ∈ S, weight d := by
    rw [sum_filter]
    refine sum_congr rfl (fun d _ => ?_)
    by_cases h : Squarefree d ∧ ¬ 2 ∣ d
    · rw [if_pos h]
    · rw [if_neg h,weight,if_neg h]
  have hcard : Set.InjOn pack U := by
    rintro ⟨d,e⟩ hd ⟨u,v⟩ hu hp
    obtain ⟨_, hde⟩ := mem_sigma.mp hd
    obtain ⟨_, huv⟩ := mem_sigma.mp hu
    have hEV : e = v := congrArg Prod.fst hp
    have hK : d/e = u/v := congrArg Prod.snd hp
    subst v
    have hd' := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hde)
    have hu' := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors huv)
    have hdu : d = u := hd'.symm.trans ((congrArg (e * ·) hK).trans hu')
    subst u
    rfl
  have hT : U.image pack ⊆ T ×ˢ T := by
    intro z hz
    obtain ⟨⟨d,e⟩, hmem, hEq⟩ := mem_image.mp hz
    rw [← hEq]
    obtain ⟨hSd, hde⟩ := mem_sigma.mp hmem
    have hD := mem_Iic.mp (mem_filter.mp hSd).1
    have hd := (mem_filter.mp hSd).2.1.ne_zero
    have he := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hde) (Nat.pos_of_ne_zero hd)
    have heD := (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (Nat.dvd_of_mem_divisors hde)).trans hD
    have hdDiv : 0 < d/e := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd)
      (Nat.dvd_of_mem_divisors hde)) he
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨he, heD⟩,
      mem_Icc.mpr ⟨hdDiv, (Nat.div_le_self d e).trans hD⟩⟩
  have hharm : (∑ d ∈ T, (d : ℝ)⁻¹) ≤ 1 + Real.log (D : ℝ) := by
    simpa only [T, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      using harmonic_le_one_add_log D
  calc
    _ = ∑ d ∈ S, ∑ e ∈ d.divisors, correction e * (((d/e : ℕ) : ℝ)⁻¹) := by
      rw [h0]
      exact sum_congr rfl (fun d hd => convolution_weight (mem_filter.mp hd).2)
    _ = ∑ z ∈ U, val (pack z) := (sum_sigma S Nat.divisors (fun z => val (pack z))).symm
    _ = ∑ z ∈ U.image pack, val z := by rw [sum_image hcard]
    _ ≤ ∑ z ∈ T ×ˢ T, val z :=
      sum_le_sum_of_subset_of_nonneg hT (fun z _ _ =>
        mul_nonneg (correction_nonneg z.1) (inv_nonneg.mpr (Nat.cast_nonneg _)))
    _ = (∑ e ∈ T, correction e) * ∑ d ∈ T, (d : ℝ)⁻¹ := by
      rw [sum_product]
      simp only [val]
      rw [sum_mul]
      apply sum_congr rfl
      intro e _
      rw [mul_sum]
    _ ≤ _ := mul_le_mul (correction_prefix_le D) hharm
      (sum_nonneg fun d _ => inv_nonneg.mpr (Nat.cast_nonneg _)) (Real.exp_pos _).le


def cutoff (L : ℕ) : ℕ := ⌊Real.exp (scale L ^ 3)⌋₊

private theorem scale_tendsto : Tendsto scale atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem cutoff_tendsto : Tendsto cutoff atTop atTop := by
  have hc : Tendsto (fun L : ℕ => Real.exp (scale L ^ 3)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp scale_tendsto)
  refine tendsto_atTop.2 (fun n => ?_)
  filter_upwards [hc.eventually_ge_atTop (n : ℝ)] with L hL
  exact Nat.le_floor hL

theorem tendsto_prefix_ratio : Tendsto
    (fun L : ℕ => (∑ d ∈ Iic (cutoff L), weight d) / (L : ℝ)) atTop (𝓝 0) := by
  have hN : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hX := (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp scale_tendsto
  have hR := (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp hN
  have ha : Tendsto (fun L : ℕ => Real.exp 2 * ((L : ℝ)⁻¹ + (scale L)⁻¹)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, add_zero, mul_zero] using (hR.add hX).const_mul (Real.exp 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ha ?_ ?_
  · exact Eventually.of_forall fun L => div_nonneg
      (sum_nonneg fun d _ => weight_nonneg d) (Nat.cast_nonneg L)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
    have hL' : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have hX0 : 0 < scale L := by unfold scale; positivity
    have hD : 0 < cutoff L := by
      change 1 ≤ ⌊Real.exp (scale L ^ 3)⌋₊
      apply Nat.le_floor
      simpa only [Nat.cast_one] using Real.one_le_exp_iff.mpr (pow_nonneg hX0.le 3)
    have hlog : Real.log (cutoff L : ℝ) ≤ scale L ^ 3 := by
      have hd : 0 < (cutoff L : ℝ) := by exact_mod_cast hD
      rw [← Real.log_exp (scale L ^ 3)]
      exact Real.log_le_log hd (Nat.floor_le (Real.exp_pos _).le)
    calc
      _ ≤ (Real.exp 2 * (1 + Real.log (cutoff L : ℝ))) / (L : ℝ) :=
        div_le_div_of_nonneg_right (prefix_le (cutoff L)) hL'.le
      _ ≤ (Real.exp 2 * (1 + scale L ^ 3)) / (L : ℝ) := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith only [hlog]) (Real.exp_pos 2).le) hL'.le
      _ = _ := by
        rw [← scale_pow L]
        field_simp [hX0.ne'] <;> ring

end
end GoldbachLiLiuDivisorPrefix



open Finset

namespace GoldbachLiLiuCongruence

theorem head_residue_card {α β : Type*} [Fintype α] [DecidableEq β]
    (L k : ℕ) (f : ℕ → β) (target : α → β)
    (sameRemainder : ∀ i j, f i = f j → i % k = j % k) :
    ((Finset.univ : Finset (Fin L × α)).filter
      (fun z => f (z.1.val + 1) = target z.2)).card ≤
      (L / k + 1) * Fintype.card α := by
  classical
  let S := (Finset.univ : Finset (Fin L × α)).filter
    (fun z => f (z.1.val + 1) = target z.2)
  let pack : S → Fin (L / k + 1) × α := fun z =>
    (⟨(z.val.1.val + 1) / k, Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.succ_le_of_lt z.val.1.isLt))⟩, z.val.2)
  have hinj : Function.Injective pack := by
    intro a b he
    have hq : (a.val.1.val + 1) / k = (b.val.1.val + 1) / k := by
      exact congrArg (fun q : Fin (L / k + 1) × α => q.1.val) he
    have hg : a.val.2 = b.val.2 := congrArg (fun z : Fin (L / k + 1) × α => z.2) he
    have hmA : f (a.val.1.val + 1) = target a.val.2 := (Finset.mem_filter.mp a.property).2
    have hmB : f (b.val.1.val + 1) = target b.val.2 := (Finset.mem_filter.mp b.property).2
    have hr := sameRemainder _ _ (hmA.trans ((congrArg target hg).trans hmB.symm))
    have hA := Nat.mod_add_div (a.val.1.val + 1) k
    have hB := Nat.mod_add_div (b.val.1.val + 1) k
    have hhead : a.val.1.val = b.val.1.val := by
      rw [hq, hr] at hA
      omega
    exact Subtype.ext (Prod.ext (Fin.ext hhead) hg)
  have hcard := Fintype.card_le_of_injective pack hinj
  simpa only [S, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using hcard

theorem pow_head_count {d : ℕ} (hcop : Nat.Coprime 2 d)
    {α : Type*} [Fintype α] (L : ℕ) (target : α → ZMod d) :
    ((Finset.univ : Finset (Fin L × α)).filter
      (fun z => (2 : ZMod d) ^ (z.1.val + 1) = target z.2)).card ≤
      (L / orderOf (ZMod.unitOfCoprime 2 hcop) + 1) * Fintype.card α := by
  let base := ZMod.unitOfCoprime 2 hcop
  refine head_residue_card L (orderOf base) (fun n => (2 : ZMod d)^n) target ?_
  intro i j h
  have hs : base^i = base^j := by
    apply Units.ext
    simpa only [base, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using h
  exact pow_eq_pow_iff_modEq.mp hs

end GoldbachLiLiuCongruence

open Finset
open scoped BigOperators

namespace GoldbachLiLiuCongruence

/-- Modular coincidence of two sums of binary powers, counted by fixing one exponent. -/
theorem mixed_power_congruence {d : ℕ} (hcop : Nat.Coprime 2 d) (L i j : ℕ) :
    ((Finset.univ : Finset ((Fin (i+1) → Fin L) × (Fin j → Fin L))).filter
      (fun z => (∑ k : Fin (i+1), (2 : ZMod d) ^ (z.1 k).val.succ) =
        ∑ k : Fin j, (2 : ZMod d) ^ (z.2 k).val.succ)).card ≤
      (L / orderOf (ZMod.unitOfCoprime 2 hcop) + 1) * (L^(i+j)) := by
  classical
  let residual (v : (Fin i → Fin L) × (Fin j → Fin L)) : ZMod d :=
    (∑ k : Fin j, (2 : ZMod d) ^ (v.2 k).val.succ) -
      ∑ k : Fin i, (2 : ZMod d) ^ (v.1 k).val.succ
  let pack (v : (Fin (i+1) → Fin L) × (Fin j → Fin L)) :
      Fin L × ((Fin i → Fin L) × (Fin j → Fin L)) :=
    (v.1 0, (fun k => v.1 k.succ, v.2))
  have hpack : Function.Injective pack := by
    intro a b hp
    apply Prod.ext
    · funext k
      refine Fin.cases ?_ (fun u => ?_) k
      · exact congrArg (fun v : Fin L × ((Fin i → Fin L) × (Fin j → Fin L)) => v.1) hp
      · exact congrArg (fun v : Fin L × ((Fin i → Fin L) × (Fin j → Fin L)) => v.2.1 u) hp
    · exact congrArg (fun v : Fin L × ((Fin i → Fin L) × (Fin j → Fin L)) => v.2.2) hp
  have hcount := pow_head_count hcop L residual
  have hcard :
      Fintype.card ((Fin i → Fin L) × (Fin j → Fin L)) = L^(i+j) := by
    simp [pow_add]
  rw [hcard] at hcount
  refine (Finset.card_le_card_of_injOn pack ?_ hpack.injOn).trans hcount
  intro v hv
  obtain ⟨_, hsum⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hv)
  rw [Fin.sum_univ_succ] at hsum
  refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
  change (2 : ZMod d) ^ (v.1 0).val.succ = residual ((fun k => v.1 k.succ), v.2)
  exact eq_sub_iff_add_eq.mpr hsum

end GoldbachLiLiuCongruence




open Finset Filter
open scoped Topology

namespace GoldbachLiLiuPeriodicAverage

private theorem periodic_mul_shift {f : ℕ → ℂ} {k : ℕ}
    (hf : Function.Periodic f k) (m j : ℕ) : f (j + m * k) = f j := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, hf, ih]
private theorem sum_period_blocks {f : ℕ → ℂ} {k : ℕ}
    (hf : Function.Periodic f k) (m : ℕ) :
    (∑ j ∈ range (m * k), f j) = (m : ℂ) * ∑ j ∈ range k, f j := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hshift : (∑ j ∈ range k, f (m * k + j)) = ∑ j ∈ range k, f j := by
      refine sum_congr rfl (fun j _ => ?_)
      simpa only [Nat.add_comm (m * k) j] using periodic_mul_shift hf m j
    rw [Nat.succ_mul, sum_range_add, ih, hshift, Nat.cast_succ, add_mul, one_mul]

/-- A periodic initial sum is a sum of complete periods and one remainder. -/
theorem sum_periodic_div_mod {f : ℕ → ℂ} {k : ℕ}
    (hf : Function.Periodic f k) (L : ℕ) :
    (∑ j ∈ range L, f j) =
      ((L / k : ℕ) : ℂ) * (∑ j ∈ range k, f j) + ∑ j ∈ range (L % k), f j := by
  have hsplit : L / k * k + L % k = L := calc
    _ = L % k + k * (L / k) := by ac_rfl
    _ = _ := Nat.mod_add_div L k
  calc
    _ = ∑ j ∈ range (L / k * k + L % k), f j := by rw [hsplit]
    _ = _ := by
      rw [sum_range_add, sum_period_blocks hf]
      apply congrArg (fun w : ℂ => ((L / k : ℕ) : ℂ) * (∑ j ∈ range k, f j) + w)
      refine sum_congr rfl (fun j _ => ?_)
      simpa only [Nat.add_comm (L / k * k) j] using periodic_mul_shift hf (L / k) j

/-- The averages of initial segments of a periodic sequence converge to its period average. -/
theorem tendsto_periodic_average {f : ℕ → ℂ} {k : ℕ} (hk : 0 < k)
    (hf : Function.Periodic f k) :
    Tendsto (fun L : ℕ => (∑ j ∈ range L, f j) / (L : ℂ)) atTop
      (𝓝 ((∑ j ∈ range k, f j) / (k : ℂ))) := by
  let c : ℂ := (∑ j ∈ range k, f j) / (k : ℂ)
  let g (j : ℕ) : ℂ := f j - c
  let M : ℝ := ∑ j ∈ range k, ‖g j‖
  have hg : Function.Periodic g k := by
    intro j
    change f (j + k) - c = f j - c
    rw [hf j]
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hzero : (∑ j ∈ range k, g j) = 0 := by
    simp only [g, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, c]
    field_simp [hkC] <;> ring
  have hnorm (L : ℕ) : ‖∑ j ∈ range L, g j‖ ≤ M := by
    rw [sum_periodic_div_mod hg, hzero, mul_zero, zero_add]
    refine (norm_sum_le _ _).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.mod_lt L hk).le)
      (fun j _ _ => norm_nonneg (g j))
  change Tendsto (fun L : ℕ => (∑ j ∈ range L, f j) / (L : ℂ)) atTop (𝓝 c)
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  have hNTop : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hNTop.eventually_gt_atTop (M / ε), eventually_ge_atTop (1 : ℕ)]
    with L hL hpos
  have hLNat : 0 < L := by omega
  have hLC : (L : ℂ) ≠ 0 := by exact_mod_cast hLNat.ne'
  have hLReal : (0 : ℝ) < L := by exact_mod_cast hLNat
  have hcenter : (∑ j ∈ range L, f j) / (L : ℂ) - c =
      (∑ j ∈ range L, g j) / (L : ℂ) := by
    simp only [g, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    field_simp [hLC] <;> ring
  change dist ((∑ j ∈ range L, f j) / (L : ℂ)) c < ε
  rw [dist_eq_norm, hcenter, norm_div, Complex.norm_natCast]
  calc
    _ ≤ M / (L : ℝ) := div_le_div_of_nonneg_right (hnorm L) hLReal.le
    _ < ε := (div_lt_iff₀ hLReal).2 (by
      have h := (div_lt_iff₀ hε).mp (show M / ε < (L : ℝ) from hL)
      simpa only [mul_comm] using h)

end GoldbachLiLiuPeriodicAverage



open scoped BigOperators
open Finset

namespace GoldbachLiLiuResidueFourier

private theorem character_sum {d : ℕ} [NeZero d] (t : ZMod d) :
    (∑ a : ZMod d, ZMod.stdAddChar (a * t)) = if t = 0 then (d : ℂ) else 0 := by
  by_cases ht : t = 0
  · simp only [ht, mul_zero, AddChar.map_zero_eq_one, sum_const, card_univ,
      ZMod.card, nsmul_eq_mul, mul_one, if_true]
  · rw [if_neg ht]
    simpa only [AddChar.mulShift_apply, mul_comm] using
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar d ht)

private theorem character_map_sum {d : ℕ} [NeZero d] {ι : Type*}
    (s : Finset ι) (v : ι → ZMod d) :
    ZMod.stdAddChar (∑ k ∈ s, v k) = ∏ k ∈ s, ZMod.stdAddChar (v k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, prod_empty, AddChar.map_zero_eq_one]
  | insert k s hk ih =>
    rw [sum_insert hk, prod_insert hk, AddChar.map_add_eq_mul, ih]

private theorem character_sum_pow {d : ℕ} [NeZero d] {α : Type*} [Fintype α]
    (w : α → ZMod d) (a : ZMod d) (i : ℕ) :
    (∑ k : α, ZMod.stdAddChar (a * w k)) ^ i =
      ∑ u : Fin i → α, ZMod.stdAddChar (a * ∑ k : Fin i, w (u k)) := by
  classical
  rw [Fintype.sum_pow]
  refine sum_congr rfl (fun u _ => ?_)
  rw [mul_sum, character_map_sum]

def equalSumCount {d : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (w : α → ZMod d) (v : β → ZMod d) (i j : ℕ) : ℕ :=
  ((univ : Finset ((Fin i → α) × (Fin j → β))).filter
    (fun p => (∑ k : Fin i, w (p.1 k)) = ∑ k : Fin j, v (p.2 k))).card

theorem equalSumCount_fourier {d : ℕ} [NeZero d] {α β : Type*} [Fintype α] [Fintype β]
    (w : α → ZMod d) (v : β → ZMod d) (i j : ℕ) :
    (equalSumCount w v i j : ℂ) =
      (d : ℂ)⁻¹ * ∑ a : ZMod d, (∑ k : α, ZMod.stdAddChar (a * w k)) ^ i *
        (∑ k : β, ZMod.stdAddChar (-a * v k)) ^ j := by
  classical
  let R (p : (Fin i → α) × (Fin j → β)) : ZMod d :=
    (∑ k : Fin i, w (p.1 k)) - (∑ k : Fin j, v (p.2 k))
  have hpair (a : ZMod d) :
      (∑ k : α, ZMod.stdAddChar (a * w k)) ^ i *
          (∑ k : β, ZMod.stdAddChar (-a * v k)) ^ j =
        ∑ p : (Fin i → α) × (Fin j → β), ZMod.stdAddChar (a * R p) := by
    rw [character_sum_pow, character_sum_pow, sum_mul_sum, Fintype.sum_prod_type]
    refine sum_congr rfl (fun u _ => sum_congr rfl (fun z _ => ?_))
    rw [← AddChar.map_add_eq_mul]
    congr 1
    dsimp only [R]
    ring
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  symm
  simp_rw [hpair]
  rw [sum_comm, mul_sum]
  simp_rw [character_sum, mul_ite, inv_mul_cancel₀ hd, mul_zero]
  simp only [R, sub_eq_zero]
  rw [← sum_filter]
  simp only [equalSumCount, sum_const, nsmul_eq_mul, mul_one]

theorem normalized_binary_equalSumCount {d : ℕ} [NeZero d] (L i j : ℕ) :
    (equalSumCount (fun k : Fin L => (2 : ZMod d) ^ (k.val + 1))
        (fun k : Fin L => (2 : ZMod d) ^ (k.val + 1)) i j : ℂ) / (L : ℂ) ^ (i+j) =
      (d : ℂ)⁻¹ * ∑ a : ZMod d,
        ((∑ k : Fin L, ZMod.stdAddChar (a * (2 : ZMod d) ^ (k.val + 1))) / (L : ℂ)) ^ i *
        ((∑ k : Fin L, ZMod.stdAddChar (-a * (2 : ZMod d) ^ (k.val + 1))) / (L : ℂ)) ^ j := by
  simp_rw [div_pow, div_mul_div_comm, ← pow_add]
  rw [← sum_div, ← mul_div_assoc, equalSumCount_fourier]

end GoldbachLiLiuResidueFourier


open Finset Filter
open scoped Topology

namespace GoldbachLiLiuResidueLimits

private noncomputable def sequence {d : ℕ} [NeZero d] (a : ZMod d) (k : ℕ) : ℂ :=
  ZMod.stdAddChar (a * (2 : ZMod d) ^ (k + 1))

private theorem sequence_periodic {d : ℕ} [NeZero d] (hcop : Nat.Coprime 2 d)
    (a : ZMod d) :
    Function.Periodic (sequence a) (orderOf (ZMod.unitOfCoprime 2 hcop)) := by
  let u := ZMod.unitOfCoprime 2 hcop
  have h := congrArg (fun v : (ZMod d)ˣ => (v : ZMod d)) (pow_orderOf_eq_one u)
  have hu : (2 : ZMod d) ^ orderOf u = 1 := by
    simpa only [u, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Nat.cast_ofNat,
      Units.val_one] using h
  intro k
  unfold sequence
  change ZMod.stdAddChar (a * (2 : ZMod d)^(k + orderOf u + 1)) = _
  rw [Nat.add_right_comm k (orderOf u) 1, pow_add, hu, mul_one]

noncomputable def periodAverage {d : ℕ} [NeZero d] (hcop : Nat.Coprime 2 d) (a : ZMod d) : ℂ :=
  let t := orderOf (ZMod.unitOfCoprime 2 hcop)
  (∑ k ∈ Finset.range t, sequence a k) / (t : ℂ)

theorem tendsto_normalized_binary_coincidence {d : ℕ} [NeZero d]
    (hcop : Nat.Coprime 2 d) (i j : ℕ) :
    Tendsto (fun L : ℕ =>
      (GoldbachLiLiuResidueFourier.equalSumCount
        (fun k : Fin L => (2 : ZMod d) ^ (k.val + 1))
        (fun k : Fin L => (2 : ZMod d) ^ (k.val + 1)) i j : ℂ) / (L : ℂ) ^ (i+j))
      atTop (𝓝 ((d : ℂ)⁻¹ * ∑ a : ZMod d, periodAverage hcop a ^ i *
        periodAverage hcop (-a) ^ j)) := by
  classical
  let u := ZMod.unitOfCoprime 2 hcop
  have hu : 0 < orderOf u := orderOf_pos u
  have hconv (a : ZMod d) :
      Tendsto (fun L : ℕ => (∑ k : Fin L, sequence a k.val) / (L : ℂ))
        atTop (𝓝 (periodAverage hcop a)) := by
    change Tendsto _ atTop (𝓝 ((∑ k ∈ range (orderOf u), sequence a k) / (orderOf u : ℂ)))
    simpa only [Fin.sum_univ_eq_sum_range] using
      (GoldbachLiLiuPeriodicAverage.tendsto_periodic_average hu (sequence_periodic hcop a))
  have hsum : Tendsto (fun L : ℕ => ∑ a : ZMod d,
      ((∑ k : Fin L, sequence a k.val) / (L : ℂ)) ^ i *
      ((∑ k : Fin L, sequence (-a) k.val) / (L : ℂ)) ^ j) atTop
      (𝓝 (∑ a : ZMod d, periodAverage hcop a ^ i * periodAverage hcop (-a) ^ j)) :=
    tendsto_finsetSum _ (fun a _ => ((hconv a).pow i).mul ((hconv (-a)).pow j))
  simpa only [GoldbachLiLiuResidueFourier.normalized_binary_equalSumCount, sequence] using
    (tendsto_const_nhds.mul hsum : Tendsto _ atTop (𝓝 (_ : ℂ)))

end GoldbachLiLiuResidueLimits



open Finset
open scoped BigOperators

namespace GoldbachLiLiuZeroGap

def total {L j : ℕ} (a : Fin j → Fin L) : ℕ :=
  ∑ t : Fin j, (2 : ℕ) ^ ((a t).val + 1)

def presentations (L j m : ℕ) : Finset (Fin j → Fin L) :=
  univ.filter fun a => total a = m

def zeroPairs (L i j : ℕ) : Finset ((Fin i → Fin L) × (Fin j → Fin L)) :=
  univ.filter fun a => total a.1 = total a.2

private theorem max_exponent {L j m : ℕ} {a : Fin (j + 1) → Fin L} (ha : total a = m) :
    ∃ p : Fin (j + 1), (a p).val + 1 ∈ Icc (Nat.log 2 m - j) (Nat.log 2 m) := by
  let powers := (univ : Finset (Fin (j + 1))).image fun t => (a t).val + 1
  have hpowers : powers.Nonempty := ⟨(a 0).val + 1, mem_image.mpr ⟨0, mem_univ _, rfl⟩⟩
  let e := powers.max' hpowers
  obtain ⟨p, _, hp⟩ := mem_image.mp (powers.max'_mem hpowers)
  change (a p).val + 1 = e at hp
  have hlo : (2 : ℕ) ^ e ≤ m := by
    rw [← ha, ← hp]
    exact single_le_sum (fun t _ => Nat.zero_le ((2 : ℕ) ^ ((a t).val + 1))) (mem_univ p)
  have hpow : 0 < (2 : ℕ) ^ e := by positivity
  have hm : m ≠ 0 := by omega
  have hsum : m ≤ (j + 1) * (2 : ℕ) ^ e := by
    rw [← ha]
    calc
      total a ≤ ∑ _ : Fin (j + 1), (2 : ℕ) ^ e := by
        apply sum_le_sum
        intro t _
        apply Nat.pow_le_pow_right (by decide)
        exact powers.le_max' _ (mem_image.mpr ⟨t, mem_univ _, rfl⟩)
      _ = _ := by simp
  have hstrict : m < (2 : ℕ) ^ (e + (j + 1)) := by
    rw [pow_add, Nat.mul_comm]
    exact hsum.trans_lt (Nat.mul_lt_mul_of_pos_right (j + 1).lt_two_pow_self (by positivity))
  have helo : e ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide) hlo
  have hehi : Nat.log 2 m < e + (j + 1) := Nat.log_lt_of_lt_pow hm hstrict
  exact ⟨p, mem_Icc.mpr ⟨by omega, by omega⟩⟩

theorem presentations_bound (L j m : ℕ) :
    (presentations L j m).card ≤ j.factorial ^ 2 := by
  classical
  induction j generalizing m with
  | zero =>
    unfold presentations
    exact (card_filter_le _ _).trans (by simp)
  | succ j ih =>
    let E := Icc (Nat.log 2 m - j) (Nat.log 2 m)
    let S := (univ : Finset (Fin (j + 1))).product E
    let block (k : Fin (j + 1) × ℕ) :=
      (presentations L (j + 1) m).filter fun a => (a k.1).val + 1 = k.2
    have hcover : presentations L (j + 1) m ⊆ S.biUnion block := by
      intro a ha
      have ha' := (mem_filter.mp ha).2
      obtain ⟨p, hp⟩ := max_exponent ha'
      exact mem_biUnion.mpr
        ⟨(p, (a p).val + 1), mem_product.mpr ⟨mem_univ p, hp⟩, mem_filter.mpr ⟨ha, rfl⟩⟩
    have hb (k : Fin (j + 1) × ℕ) : (block k).card ≤ j.factorial ^ 2 := by
      apply le_trans ?_ (ih (m - (2 : ℕ) ^ k.2))
      apply card_le_card_of_injOn (fun a => k.1.removeNth a)
      · intro a ha
        obtain ⟨ha₁, ha₂⟩ := mem_filter.mp ha
        have ha₃ := (mem_filter.mp ha₁).2
        have hsum : (2 : ℕ)^k.2 + total (k.1.removeNth a) = total a := by
          simpa only [total, Fin.removeNth_apply, ha₂] using
            Fin.add_sum_removeNth k.1 (fun t => (2 : ℕ) ^ ((a t).val + 1))
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        change total (k.1.removeNth a) = m - (2 : ℕ)^k.2
        rw [ha₃] at hsum
        omega
      · intro a ha b hb hrem
        change k.1.removeNth a = k.1.removeNth b at hrem
        have hap := (mem_filter.mp ha).2
        have hbp := (mem_filter.mp hb).2
        have he : a k.1 = b k.1 := Fin.ext (by omega)
        calc
          a = k.1.insertNth (a k.1) (k.1.removeNth a) :=
            (Fin.insertNth_self_removeNth _ _).symm
          _ = k.1.insertNth (b k.1) (k.1.removeNth b) := by rw [he, hrem]
          _ = b := Fin.insertNth_self_removeNth _ _
    have hE : E.card ≤ j + 1 := by
      dsimp [E]
      rw [Nat.card_Icc]
      omega
    have hS : S.card ≤ (j + 1) * (j + 1) := by
      dsimp [S]
      rw [card_product, card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ hE
    calc
      _ ≤ (S.biUnion block).card := card_le_card hcover
      _ ≤ S.card * j.factorial ^ 2 :=
        card_biUnion_le_card_mul S block _ fun k _ => hb k
      _ ≤ ((j + 1) * (j + 1)) * j.factorial ^ 2 := Nat.mul_le_mul_right _ hS
      _ = (j + 1).factorial ^ 2 := by rw [Nat.factorial_succ]; ring

theorem zeroPairs_left_bound (L i j : ℕ) :
    (zeroPairs L i j).card ≤ L ^ i * j.factorial ^ 2 := by
  classical
  let fiber (a : Fin i → Fin L) :=
    (presentations L j (total a)).map
      ⟨Prod.mk a, fun _ _ he => congrArg Prod.snd he⟩
  have hcover : zeroPairs L i j ⊆ (univ : Finset (Fin i → Fin L)).biUnion fiber := by
    rintro ⟨a, b⟩ hab
    have he := (mem_filter.mp hab).2
    refine mem_biUnion.mpr ⟨a, mem_univ a, mem_map.mpr ⟨b, ?_, rfl⟩⟩
    exact mem_filter.mpr ⟨mem_univ b, he.symm⟩
  calc
    _ ≤ ((univ : Finset (Fin i → Fin L)).biUnion fiber).card := card_le_card hcover
    _ ≤ (univ : Finset (Fin i → Fin L)).card * j.factorial ^ 2 := by
      apply card_biUnion_le_card_mul
      intro a _
      dsimp only [fiber]
      rw [card_map]
      exact presentations_bound _ _ _
    _ = _ := by simp

theorem zeroPairs_swap (L i j : ℕ) :
    (zeroPairs L i j).card = (zeroPairs L j i).card := by
  have hs (s t : ℕ) : (zeroPairs L s t).card ≤ (zeroPairs L t s).card := by
    apply card_le_card_of_injOn Prod.swap
    · intro w hw
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2.symm⟩
    · intro w _ w' _ h
      simpa using congrArg Prod.swap h
  exact le_antisymm (hs i j) (hs j i)

theorem zeroPairs_bound {L i j : ℕ} (hi : i ≤ 4) (hj : j ≤ 4) :
    (zeroPairs L i j).card ≤ 576 * L ^ min i j := by
  have hid : i.factorial ^ 2 ≤ 576 := (Nat.pow_le_pow_left (Nat.factorial_le hi) 2).trans (by decide)
  have hjd : j.factorial ^ 2 ≤ 576 := (Nat.pow_le_pow_left (Nat.factorial_le hj) 2).trans (by decide)
  by_cases hij : i ≤ j
  · rw [min_eq_left hij, Nat.mul_comm]
    exact (zeroPairs_left_bound L i j).trans (Nat.mul_le_mul_left _ hjd)
  · have hji : j ≤ i := Nat.le_of_lt (Nat.lt_of_not_ge hij)
    rw [zeroPairs_swap L i j, min_eq_right hji, Nat.mul_comm]
    exact (zeroPairs_left_bound L j i).trans (Nat.mul_le_mul_left _ hid)

theorem zeroPairs_one_one (L : ℕ) : (zeroPairs L 1 1).card = L := by
  have hupper := zeroPairs_left_bound L 1 1
  have hlower : L ≤ (zeroPairs L 1 1).card := by
    have h : (univ : Finset (Fin 1 → Fin L)).card ≤ (zeroPairs L 1 1).card := by
      apply card_le_card_of_injOn (fun a => (a, a))
      · intro a _
        exact mem_filter.mpr ⟨mem_univ _, rfl⟩
      · intro a _ b _ h
        exact congrArg Prod.fst h
    simpa [Fintype.card_fun] using h
  exact le_antisymm (by simpa using hupper) hlower

end GoldbachLiLiuZeroGap



/-!
Qualitative Romanoff convergence with the weighted Euler product.
The finite divisor sums and order bands adapt Goldbach.OrderTail in
Conjectures.Goldbach.BinaryShiftOrderTail.
-/

open Finset Real

namespace GoldbachLiLiuRomanoffConvergence

open Goldbach.OrderTail

noncomputable def primeWeight (p : ℕ) : ℝ :=
  if 2 < p then 1 / ((p : ℝ) - 2) else 0

noncomputable def divisorWeight (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, primeWeight p

theorem primeWeight_nonneg (p : ℕ) : 0 ≤ primeWeight p := by
  unfold primeWeight
  split_ifs with hp
  · exact one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast hp.le))
  · exact le_rfl

theorem divisorWeight_nonneg (d : ℕ) : 0 ≤ divisorWeight d :=
  prod_nonneg fun p _ => primeWeight_nonneg p

private theorem divisorSum (s : Finset ℕ) {m : ℕ} (hm : 0 < m)
    (hs : ∀ d ∈ s, Squarefree d ∧ d ∣ m) :
    (∑ d ∈ s, divisorWeight d) ≤ ∏ p ∈ m.primeFactors, (1 + primeWeight p) := by
  let W (P : Finset ℕ) := ∏ p ∈ P, primeWeight p
  have hinj : Set.InjOn Nat.primeFactors s := by
    intro a ha b hb hab
    simpa only [Nat.prod_primeFactors_of_squarefree (hs a ha).1,
      Nat.prod_primeFactors_of_squarefree (hs b hb).1] using
      congrArg (fun P : Finset ℕ => ∏ p ∈ P, p) hab
  have hsub : s.image Nat.primeFactors ⊆ m.primeFactors.powerset := by
    intro P hP
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hP
    exact mem_powerset.mpr (Nat.primeFactors_mono (hs d hd).2 hm.ne')
  rw [prod_one_add]
  calc
    _ = ∑ P ∈ s.image Nat.primeFactors, W P := by
      rw [sum_image hinj]
      simp only [divisorWeight, W]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun P _ _ =>
      prod_nonneg fun p _ => primeWeight_nonneg p

private noncomputable def reciprocalStep (p : ℕ) : ℝ := 2 / ((p : ℝ) - 2)

private noncomputable def correction (p : ℕ) : ℝ :=
  if 2 < p then reciprocalStep p - reciprocalStep (p + 1) else 0

private theorem reciprocalStep_mono {p : ℕ} (hp : 2 < p) :
    0 ≤ reciprocalStep p - reciprocalStep (p + 1) := by
  have hp' : (2 : ℝ) < p := by exact_mod_cast hp
  unfold reciprocalStep
  push_cast
  apply sub_nonneg.mpr
  apply div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
  · linarith
  · linarith

private theorem correction_sum (s : Finset ℕ) : (∑ p ∈ s, correction p) ≤ 2 := by
  let m := max 3 (s.sup id)
  have hm : 3 ≤ m := le_max_left _ _
  have hsub : s.filter (fun p => 2 < p) ⊆ Ico 3 (m + 1) := by
    intro p hp
    have hmem := mem_filter.mp hp
    have hsup : p ≤ s.sup id := le_sup (f := id) hmem.1
    exact mem_Ico.mpr ⟨by omega, Nat.lt_succ_of_le (hsup.trans (le_max_right _ _))⟩
  simp only [correction, ← sum_filter]
  calc
    _ ≤ ∑ p ∈ Ico 3 (m + 1), (reciprocalStep p - reciprocalStep (p + 1)) := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro p hp _
      exact reciprocalStep_mono (by have h := (mem_Ico.mp hp).1; omega)
    _ = reciprocalStep 3 - reciprocalStep (m + 1) :=
      ErdosStraus.PrimeEstimates.sum_Ico_weight_differences reciprocalStep (by omega)
    _ ≤ 2 := by
      have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
      have hl : 0 ≤ reciprocalStep (m + 1) := by
        unfold reciprocalStep
        push_cast
        exact div_nonneg (by norm_num) (by linarith)
      have heq : reciprocalStep 3 = 2 := by norm_num [reciprocalStep]
      linarith

private theorem factorsComparison (p : ℕ) :
    1 + primeWeight p ≤ (1 + 1 / (p : ℝ)) * Real.exp (correction p) := by
  by_cases hp : 2 < p
  · have hp' : (2 : ℝ) < p := by exact_mod_cast hp
    have hp₀ : 0 < (p : ℝ) := by linarith
    have hp₁ : 0 < (p : ℝ) - 1 := by linarith
    have hp₂ : 0 < (p : ℝ) - 2 := by linarith
    have hfirst : 1 + primeWeight p ≤ (1 + 1 / (p : ℝ)) * (1 + correction p) := by
      simp only [primeWeight, correction, hp, ite_true, reciprocalStep]
      push_cast
      rw [show (p : ℝ) + 1 - 2 = (p : ℝ) - 1 by ring]
      field_simp [hp₀, hp₁, hp₂]
      nlinarith
    exact hfirst.trans <| mul_le_mul_of_nonneg_left
      (by simpa only [add_comm] using Real.add_one_le_exp (correction p)) (by positivity)
  · simp only [primeWeight, correction, hp, ite_false, Real.exp_zero, mul_one, add_zero]
    exact le_add_of_nonneg_right (by positivity)

theorem weightedEuler : ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, 2 ≤ k →
    (∏ p ∈ (common k).primeFactors, (1 + primeWeight p)) ≤ A * Real.log (2 * (k : ℝ)) := by
  obtain ⟨A, hA, hEuler⟩ := euler_bound
  refine ⟨A * Real.exp 2, by positivity, ?_⟩
  intro k hk
  let S := (common k).primeFactors
  have hcomp : (∏ p ∈ S, (1 + primeWeight p)) ≤
      (∏ p ∈ S, (1 + 1 / (p : ℝ))) * Real.exp 2 := calc
    _ ≤ ∏ p ∈ S, ((1 + 1 / (p : ℝ)) * Real.exp (correction p)) := by
      apply prod_le_prod₀
      · intro p _
        linarith [primeWeight_nonneg p]
      · exact fun p _ => factorsComparison p
    _ = (∏ p ∈ S, (1 + 1 / (p : ℝ))) * Real.exp (∑ p ∈ S, correction p) := by
      rw [prod_mul_distrib, Real.exp_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (correction_sum S)) (by positivity)
  calc
    _ ≤ _ := hcomp
    _ ≤ (A * Real.log (2 * (k : ℝ))) * Real.exp 2 :=
      mul_le_mul_of_nonneg_right (hEuler k hk) (Real.exp_pos _).le
    _ = _ := by ring

theorem orderBand (t : ℕ) (ht : 2 ≤ t) (s : Finset ℕ)
    (hs : ∀ d ∈ s, Squarefree d ∧ t < ord d ∧ ord d ≤ 2 * t)
    (A : ℝ) (hEuler : ∀ k : ℕ, 2 ≤ k →
      (∏ p ∈ (common k).primeFactors, (1 + primeWeight p)) ≤ A * Real.log (2 * (k : ℝ))) :
    (∑ d ∈ s, divisorWeight d / (ord d : ℝ)) ≤
      A * Real.log (2 * (2 * (t : ℝ))) / (t : ℝ) := by
  have hdiv := divisorSum s (common_pos (2 * t)) (fun d hd =>
    ⟨(hs d hd).1, dvd_common (by have h := (hs d hd).2.1; omega) (hs d hd).2.2⟩)
  have hb := hdiv.trans (hEuler (2 * t) (by omega))
  push_cast at hb
  calc
    _ ≤ ∑ d ∈ s, divisorWeight d / (t : ℝ) := by
      apply sum_le_sum
      intro d hd
      apply div_le_div_of_nonneg_left (divisorWeight_nonneg d)
      · exact_mod_cast (show 0 < t by omega)
      · exact_mod_cast (hs d hd).2.1.le
    _ ≤ _ := by rw [← sum_div]; exact div_le_div_of_nonneg_right hb (Nat.cast_nonneg _)

theorem weightedTail : ∃ C : ℝ, 0 < C ∧ ∀ (t : ℕ) (s : Finset ℕ), 2 ≤ t →
    (∀ d ∈ s, Squarefree d ∧ t < ord d) →
    (∑ d ∈ s, divisorWeight d / (ord d : ℝ)) ≤
      C * Real.log (2 * (t : ℝ)) / (t : ℝ) := by
  classical
  obtain ⟨A, hA, hEuler⟩ := weightedEuler
  let w (d : ℕ) := divisorWeight d / (ord d : ℝ)
  have window (t : ℕ) (ht : 2≤t) (s : Finset ℕ)
      (hs : ∀ d ∈ s, Squarefree d ∧ t < ord d ∧ ord d ≤ 2*t) :
      (∑ d ∈ s, w d) ≤ A*Real.log (2*(2*(t:ℝ)))/t :=
    orderBand t ht s hs A hEuler
  have iter (j t : ℕ) (ht : 2≤t) (s : Finset ℕ)
      (hs : ∀ d ∈ s, Squarefree d ∧ t < ord d ∧ ord d ≤ 2^j*t) :
      (∑ d ∈ s, w d) ≤ (6*A)*log (2*(t:ℝ))/t := by
    induction j generalizing s t with
    | zero =>
      have emp : s=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro d hd
        obtain ⟨_,a,b⟩ := hs d hd
        simp only [pow_zero,one_mul] at b
        omega
      rw [emp,sum_empty]
      have h : 0 < (t:ℝ) := by exact_mod_cast (show 0<t by omega)
      exact div_nonneg (mul_nonneg (by positivity) (log_nonneg (by linarith [show (2:ℝ)≤t by exact_mod_cast ht]))) h.le
    | succ j ih =>
      let P := fun d => ord d ≤ 2*t
      have hlow := window t ht (s.filter P) (fun d hd =>
        ⟨(hs d (mem_filter.mp hd).1).1,(hs d (mem_filter.mp hd).1).2.1,(mem_filter.mp hd).2⟩)
      have hhigh := ih (2*t) (by omega) (s.filter (fun d => ¬P d)) (by
        intro d hd
        obtain ⟨hmem,hh⟩ := mem_filter.mp hd
        obtain ⟨hsq,_,hle⟩ := hs d hmem
        exact ⟨hsq,lt_of_not_ge hh,by simpa only [pow_succ,mul_assoc] using hle⟩)
      have hsplit := sum_filter_add_sum_filter_not s P w
      have htr : (2:ℝ)≤t := by exact_mod_cast ht
      have htpos : (0:ℝ)<t := by linarith
      have hlog : 2 * log 2 ≤ log (2*(t:ℝ)) := by
        rw [log_mul (by norm_num) htpos.ne']
        linarith only [log_le_log (by norm_num : (0:ℝ)<2) htr]
      have hlog' : log (2*(2*(t:ℝ))) = log 2 + log (2*t) := log_mul (by norm_num) (by positivity)
      push_cast at hhigh
      rw [le_div_iff₀ htpos] at hlow ⊢
      rw [le_div_iff₀ (by positivity : 0 < 2*(t:ℝ))] at hhigh
      rw [hlog'] at hlow hhigh
      rw [← hsplit,add_mul]
      nlinarith only [hlow,hhigh,mul_le_mul_of_nonneg_left hlog hA.le]
  refine ⟨6 * A, by positivity, ?_⟩
  intro t s ht hs
  apply iter (s.sup ord) t ht s
  intro d hd
  refine ⟨(hs d hd).1, (hs d hd).2, ?_⟩
  have h : ord d ≤ s.sup ord := le_sup hd
  refine h.trans ?_
  exact (Nat.le_of_lt (Nat.lt_two_pow_self)).trans (Nat.le_mul_of_pos_right _ (by omega))

noncomputable def term (d : ℕ) : ℝ := by
  classical
  exact if Squarefree d ∧ 0 < ord d then divisorWeight d / (ord d : ℝ) else 0

theorem term_nonneg (d : ℕ) : 0 ≤ term d := by
  unfold term
  split_ifs
  · exact div_nonneg (divisorWeight_nonneg d) (Nat.cast_nonneg _)
  · exact le_rfl

theorem summable_term : Summable term := by
  classical
  obtain ⟨A, hA, hEuler⟩ := weightedEuler
  obtain ⟨C, hC, hTail⟩ := weightedTail
  refine summable_of_sum_le (c := A * Real.log 4 + C * Real.log 4 / 2) term_nonneg ?_
  intro s
  let S := s.filter (fun d => Squarefree d ∧ 0 < ord d)
  let w (d : ℕ) := divisorWeight d / (ord d : ℝ)
  have hsum : (∑ d ∈ s, term d) = ∑ d ∈ S, w d := by
    rw [show S = s.filter (fun d => Squarefree d ∧ 0 < ord d) from rfl, sum_filter]
    exact sum_congr rfl fun d _ => rfl
  let L := S.filter (fun d => ord d ≤ 2)
  let H := S.filter (fun d => ¬ ord d ≤ 2)
  have hlow : (∑ d ∈ L, w d) ≤ A * Real.log 4 := by
    have hdiv := divisorSum L (common_pos 2) (fun d hd => by
      have hd' := mem_filter.mp hd
      obtain ⟨hsq, hpos⟩ := (mem_filter.mp hd'.1).2
      exact ⟨hsq, dvd_common hpos hd'.2⟩)
    have he := (hdiv.trans (hEuler 2 (by decide)))
    norm_num at he
    refine (sum_le_sum ?_).trans he
    intro d hd
    have hpos := (mem_filter.mp (mem_filter.mp hd).1).2.2
    exact (div_le_self (divisorWeight_nonneg d)
      (by exact_mod_cast (Nat.succ_le_of_lt hpos)) : w d ≤ divisorWeight d)
  have hhigh : (∑ d ∈ H, w d) ≤ C * Real.log 4 / 2 := by
    have hb := hTail 2 H (by decide) (fun d hd => by
      have hd' := mem_filter.mp hd
      exact ⟨(mem_filter.mp hd'.1).2.1, lt_of_not_ge hd'.2⟩)
    norm_num at hb
    exact hb
  rw [hsum, ← sum_filter_add_sum_filter_not S (fun d => ord d ≤ 2) w]
  exact add_le_add hlow hhigh

end GoldbachLiLiuRomanoffConvergence



open Finset Filter
open scoped Topology

namespace GoldbachLiLiuDivisorConvergence

/-- Termwise convergence with a summable bound and two errors from the divisor truncation. -/
theorem tendsto_divisor_averages
    (f : ℕ → ℕ → ℝ) (v w g : ℕ → ℝ) (D : ℕ → ℕ)
    (hD : Tendsto D atTop atTop) (hv : Summable v)
    (hf0 : ∀ L d, 0 ≤ f L d) (hv0 : ∀ d, 0 ≤ v d)
    (hw0 : ∀ d, 0 ≤ w d) (hf : ∀ L, Summable (f L))
    (hpoint : ∀ d, Tendsto (fun L => f L d) atTop (𝓝 (g d)))
    (hg : ∀ d, g d ≤ v d)
    (hcap : ∀ L d, f L d ≤ v d + w d/(L:ℝ))
    (hprefix : Tendsto (fun L => (∑ d ∈ Iic (D L), w d)/(L:ℝ)) atTop (𝓝 0))
    (htail : Tendsto (fun L => ∑' d : {d : ℕ // d ∉ Iic (D L)}, f L d) atTop (𝓝 0)) :
    Tendsto (fun L => ∑' d, f L d) atTop (𝓝 (∑' d, g d)) := by
  classical
  let F (L d : ℕ) : ℝ := if d ≤ D L then min (f L d) (v d) else 0
  have hFpoint (d : ℕ) : Tendsto (fun L => F L d) atTop (𝓝 (g d)) := by
    have hconv : Tendsto (fun L => min (f L d) (v d)) atTop (𝓝 (g d)) := by
      simpa only [min_eq_left (hg d)] using (hpoint d).min
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => v d) atTop (𝓝 (v d)))
    apply hconv.congr'
    filter_upwards [hD.eventually_ge_atTop d] with L hL
    simp [F,hL]
  have hFbound (L d : ℕ) : ‖F L d‖ ≤ v d := by
    by_cases hd : d ≤ D L
    · simp [F,hd, Real.norm_eq_abs, abs_of_nonneg (le_min (hf0 L d) (hv0 d))]
    · simpa [F,hd] using hv0 d
  have hF := tendsto_tsum_of_dominated_convergence hv hFpoint
    (Eventually.of_forall hFbound)
  let E (L : ℕ) : ℝ := (∑' d, f L d) - ∑' d, F L d
  have hgap (L : ℕ) :
      E L = (∑ d ∈ Iic (D L), (f L d - min (f L d) (v d))) +
        ∑' d : {d : ℕ // d ∉ Iic (D L)}, f L d := by
    have hsumF : (∑' d, F L d) = ∑ d ∈ Iic (D L), min (f L d) (v d) := by
      rw [tsum_eq_sum (s := Iic (D L))]
      · apply sum_congr rfl
        intro d hd
        simp [F, mem_Iic.mp hd]
      · intro d hd
        have hd' : ¬ d ≤ D L := fun h => hd (mem_Iic.mpr h)
        simp only [F,hd',if_false]
    dsimp only [E]
    rw [← (hf L).sum_add_tsum_compl (s := Iic (D L)), hsumF, sum_sub_distrib]
    change (∑ d ∈ Iic (D L), f L d) +
        (∑' d : {d : ℕ // d ∉ Iic (D L)}, f L d) -
          (∑ d ∈ Iic (D L), min (f L d) (v d)) = _
    ring
  have hlow (L : ℕ) : 0 ≤ E L := by
    rw [hgap]
    exact add_nonneg (sum_nonneg fun d _ => sub_nonneg.mpr (min_le_left ..))
      (tsum_nonneg fun d => hf0 L d)
  have hupp (L : ℕ) : E L ≤ (∑ d ∈ Iic (D L), w d)/(L:ℝ) +
        ∑' d : {d : ℕ // d ∉ Iic (D L)}, f L d := by
    rw [hgap, sum_div]
    refine add_le_add ?_ le_rfl
    apply sum_le_sum
    intro d _
    rcases le_or_gt (f L d) (v d) with h | h
    · rw [min_eq_left h, sub_self]
      exact div_nonneg (hw0 d) (Nat.cast_nonneg L)
    · rw [min_eq_right h.le]
      linarith only [hcap L d]
  have hE : Tendsto E atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hlow hupp
    simpa only [add_zero] using hprefix.add htail
  have hresult := hE.add hF
  simp only [E, sub_add_cancel, zero_add] at hresult
  exact hresult

end GoldbachLiLiuDivisorConvergence



/- Append after DivisorPrefix, MixedCongruence, ResidueLimits, and ZeroGap.
The major-arc residue formula here stays over all numerators of each odd modulus. -/

open Finset Filter
open scoped Topology

namespace GoldbachLiLiuWeightedCongruence

open GoldbachLiLiuDivisorPrefix
open GoldbachLiLiuResidueFourier
open GoldbachLiLiuResidueLimits
open GoldbachLiLiuZeroGap

noncomputable section
open scoped Classical

abbrev TuplePair (L i j : ℕ) := (Fin i → Fin L) × (Fin j → Fin L)

def gap {L i j : ℕ} (a : TuplePair L i j) : ℤ := (total a.2 : ℤ) - total a.1

def goodPairs (L i j d : ℕ) : Finset (TuplePair L i j) :=
  univ.filter (fun a => gap a ≠ 0 ∧ d ∣ (gap a).natAbs)

def term (i j L d : ℕ) : ℝ :=
  weight d * ((goodPairs L i j d).card : ℝ) / (L : ℝ) ^ (i+j)

def limitTerm (i j d : ℕ) : ℝ :=
  if h : Squarefree d ∧ ¬ 2 ∣ d then
    letI : NeZero d := ⟨h.1.ne_zero⟩
    let hcop : Nat.Coprime 2 d := Nat.coprime_two_left.mpr
      (Nat.not_even_iff_odd.mp (fun he => h.2 (even_iff_two_dvd.mp he)))
    weight d * (((d : ℂ)⁻¹ * ∑ a : ZMod d, periodAverage hcop a ^ i *
        periodAverage hcop (-a) ^ j)).re
  else 0

private theorem is_coprime {d : ℕ} (h : ¬ 2 ∣ d) : Nat.Coprime 2 d :=
  Nat.coprime_two_left.mpr (Nat.not_even_iff_odd.mp (fun he => h (even_iff_two_dvd.mp he)))

private theorem total_le {L r : ℕ} (x : Fin r → Fin L) : total x ≤ r * 2 ^ L := by
  unfold total
  calc
    _ ≤ ∑ _ : Fin r, (2 : ℕ)^L := by
      refine sum_le_sum (fun t _ => ?_)
      exact Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt (x t).isLt)
    _ = _ := by simp

theorem gap_le {L i j : ℕ} (hi : i ≤ 4) (hj : j ≤ 4) (a : TuplePair L i j) :
    (gap a).natAbs ≤ 4 * 2 ^ L := by
  have h1 : total a.1 ≤ 4*2^L := (total_le _).trans (Nat.mul_le_mul_right _ hi)
  have h2 : total a.2 ≤ 4*2^L := (total_le _).trans (Nat.mul_le_mul_right _ hj)
  have hb : (0 : ℤ) ≤ (total a.2 : ℤ) := Int.natCast_nonneg _
  have ha : (0 : ℤ) ≤ (total a.1 : ℤ) := Int.natCast_nonneg _
  have h1' : (total a.1 : ℤ) ≤ ((4*2^L : ℕ) : ℤ) := by exact_mod_cast h1
  have h2' : (total a.2 : ℤ) ≤ ((4*2^L : ℕ) : ℤ) := by exact_mod_cast h2
  rcases Int.natAbs_eq (gap a) with h | h
  · have hg : gap a ≤ ((4*2^L : ℕ) : ℤ) := by unfold gap; linarith
    rw [h] at hg
    exact_mod_cast hg
  · have hg : -(gap a) ≤ ((4*2^L : ℕ) : ℤ) := by unfold gap; linarith
    rw [h, neg_neg] at hg
    exact_mod_cast hg

private theorem gap_dvd_iff (d L i j : ℕ) (a : TuplePair L i j) :
    d ∣ (gap a).natAbs ↔
      (∑ k : Fin i, (2 : ZMod d)^((a.1 k).val+1)) =
        ∑ k : Fin j, (2 : ZMod d)^((a.2 k).val+1) := by
  rw [← Int.natCast_dvd, gap, ← Nat.modEq_iff_dvd,
    ← ZMod.natCast_eq_natCast_iff]
  simp [total, Nat.cast_sum, Nat.cast_pow]

private theorem equal_card_split (L i j d : ℕ) :
    equalSumCount (fun k : Fin L => (2 : ZMod d)^(k.val+1))
      (fun k : Fin L => (2 : ZMod d)^(k.val+1)) i j =
    (goodPairs L i j d).card + (zeroPairs L i j).card := by
  let T : Finset (TuplePair L i j) := univ.filter (fun a => d ∣ (gap a).natAbs)
  have hdiv : T = goodPairs L i j d ∪ zeroPairs L i j := by
    ext a
    simp only [T, goodPairs, zeroPairs, mem_filter, mem_univ, true_and, mem_union]
    by_cases h : gap a = 0
    · have ha : total a.1 = total a.2 := by unfold gap at h; exact_mod_cast (sub_eq_zero.mp h).symm
      simp [h, ha]
    · have ha : total a.1 ≠ total a.2 := fun ht => h (by simp [gap, ht])
      simp [h, ha]
  have hdis : Disjoint (goodPairs L i j d) (zeroPairs L i j) := by
    rw [disjoint_left]
    intro a ha hb
    have hz := (mem_filter.mp hb).2
    exact (mem_filter.mp ha).2.1 (by simp [gap, hz])
  unfold equalSumCount
  have hT : (univ.filter (fun a : TuplePair L i j =>
      (∑ k : Fin i, (2 : ZMod d)^((a.1 k).val+1)) =
        ∑ k : Fin j, (2 : ZMod d)^((a.2 k).val+1))) = T := by
    ext a
    simpa only [T, mem_filter, mem_univ, true_and] using (gap_dvd_iff d L i j a).symm
  rw [hT, hdiv, card_union_of_disjoint hdis]

private theorem order_of_coprime {d : ℕ} (h : Nat.Coprime 2 d) :
    orderOf (2 : ZMod d) = orderOf (ZMod.unitOfCoprime 2 h) := by
  simpa only [Units.coeHom_apply, ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using
    orderOf_injective (Units.coeHom (ZMod d)) Units.val_injective (ZMod.unitOfCoprime 2 h)

theorem term_nonneg (i j L d : ℕ) : 0 ≤ term i j L d :=
  div_nonneg (mul_nonneg (weight_nonneg d) (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _)

theorem term_cap (i j L d : ℕ) :
    term (i+1) j L d ≤ weight d / (orderOf (2 : ZMod d) : ℝ) + weight d / (L : ℝ) := by
  by_cases h : Squarefree d ∧ ¬ 2 ∣ d
  · letI : NeZero d := ⟨h.1.ne_zero⟩
    have hcop := is_coprime h.2
    let k := orderOf (ZMod.unitOfCoprime 2 hcop)
    have hk : 0 < k := orderOf_pos _
    have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    rw [order_of_coprime hcop]
    by_cases hL : L = 0
    · subst L
      simpa [term, show i+1+j ≠ 0 by omega] using
        (div_nonneg (weight_nonneg d) hkR.le)
    have hL0 : 0 < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
    have hcnt : (goodPairs L (i+1) j d).card ≤ (L/k+1)*L^(i+j) := by
      have hone := GoldbachLiLiuCongruence.mixed_power_congruence hcop L i j
      change equalSumCount (fun k : Fin L => (2 : ZMod d)^(k.val+1))
        (fun k : Fin L => (2 : ZMod d)^(k.val+1)) (i+1) j ≤ _ at hone
      rw [equal_card_split] at hone
      change (goodPairs L (i+1) j d).card+(zeroPairs L (i+1) j).card ≤ (L/k+1)*L^(i+j) at hone
      omega
    have hc : (((L/k : ℕ) : ℝ) + 1) ≤ (L:ℝ)/(k:ℝ)+1 := by
      have hh : ((L/k:ℕ):ℝ) ≤ (L:ℝ)/(k:ℝ) := (le_div_iff₀ hkR).2
        (by exact_mod_cast Nat.div_mul_le_self L k)
      linarith only [hh]
    have hcnt' : ((goodPairs L (i+1) j d).card : ℝ) ≤
        ((L:ℝ)/(k:ℝ)+1)*(L:ℝ)^(i+j) := by
      apply le_trans ?_ (mul_le_mul_of_nonneg_right hc (pow_nonneg hL0.le _))
      exact_mod_cast hcnt
    calc
      _ ≤ weight d * (((L:ℝ)/(k:ℝ)+1)*(L:ℝ)^(i+j)) /
          (L:ℝ)^((i+1)+j) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcnt' (weight_nonneg d))
          (pow_nonneg hL0.le _)
      _ = _ := by
        change _ = weight d / (k:ℝ) + weight d / (L:ℝ)
        rw [show i+1+j = i+j+1 by omega, pow_succ]
        field_simp [hkR.ne', hL0.ne', pow_ne_zero _ hL0.ne'] <;> ring
  · unfold term weight
    rw [if_neg h]
    simp

private theorem tendsto_zero_count (i j : ℕ) (hi : i+1 ≤ 4) (hj : j ≤ 4) :
    Tendsto (fun L : ℕ => ((zeroPairs L (i+1) j).card : ℝ)/(L:ℝ)^((i+1)+j))
      atTop (𝓝 0) := by
  have hN : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hinv := (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp hN
  have hB : Tendsto (fun L : ℕ => (576 : ℝ)/(L:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, div_eq_mul_inv] using hinv.const_mul (576 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB ?_ ?_
  · exact Eventually.of_forall fun L => div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
    have hL0 : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hc : ((zeroPairs L (i+1) j).card : ℝ) ≤ 576 * (L:ℝ)^(i+j) := by
      exact_mod_cast (zeroPairs_bound (L := L) hi hj).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL ((min_le_right (i+1) j).trans (by omega))))
    calc
      _ ≤ (576 * (L:ℝ)^(i+j))/(L:ℝ)^(i+1+j) :=
        div_le_div_of_nonneg_right hc (pow_nonneg hL0.le _)
      _ = _ := by
        rw [show i+1+j = i+j+1 by omega, pow_succ]
        field_simp [hL0.ne', pow_ne_zero _ hL0.ne'] <;> ring

theorem term_limit (i j : ℕ) (hi : i+1 ≤ 4) (hj : j ≤ 4) (d : ℕ) :
    Tendsto (fun L => term (i+1) j L d) atTop (𝓝 (limitTerm (i+1) j d)) := by
  by_cases h : Squarefree d ∧ ¬ 2 ∣ d
  · letI : NeZero d := ⟨h.1.ne_zero⟩
    let hcop := is_coprime h.2
    let c : ℂ := (d : ℂ)⁻¹ * ∑ a : ZMod d, periodAverage hcop a ^ (i+1) * periodAverage hcop (-a) ^ j
    let A (L : ℕ) : ℕ := equalSumCount (fun k : Fin L => (2 : ZMod d)^(k.val+1))
      (fun k : Fin L => (2 : ZMod d)^(k.val+1)) (i+1) j
    have hA : Tendsto (fun L : ℕ => (A L : ℂ)/(L:ℂ)^(i+1+j)) atTop (𝓝 c) :=
      tendsto_normalized_binary_coincidence hcop (i+1) j
    have hRe := (Complex.continuous_re.continuousAt : ContinuousAt Complex.re c).tendsto.comp hA
    have hC : Tendsto (fun L : ℕ => (A L : ℝ)/(L:ℝ)^(i+1+j)) atTop (𝓝 c.re) := by
      apply hRe.congr
      intro L
      change ((A L : ℂ)/(L:ℂ)^(i+1+j)).re = _
      calc
        _ = (((A L : ℝ)/(L : ℝ)^(i+1+j) : ℝ) : ℂ).re := by
          simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
        _ = _ := Complex.ofReal_re _
    have hmain := (hC.sub (tendsto_zero_count i j hi hj)).const_mul (weight d)
    have hlim : limitTerm (i+1) j d = weight d * c.re := by simp [limitTerm, h, c, hcop, is_coprime]
    rw [hlim]
    apply (by simpa only [sub_zero] using hmain : Tendsto _ atTop (𝓝 (weight d * c.re))).congr
    intro L
    dsimp only [A]
    rw [equal_card_split, Nat.cast_add, add_div, add_sub_cancel_right, term, mul_div_assoc]
  · simpa only [term,limitTerm,weight,if_neg h,dif_neg h,zero_mul,zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))


def averageOn (L i j : ℕ) (S : Finset ℕ) : ℝ :=
  (∑ a ∈ (univ : Finset (TuplePair L i j)).filter (fun a => gap a ≠ 0),
    ∑ d ∈ S.filter (fun d => d ∣ (gap a).natAbs), weight d) / (L : ℝ) ^ (i+j)

theorem sum_term_eq_averageOn (L i j : ℕ) (S : Finset ℕ) :
    (∑ d ∈ S, term i j L d) = averageOn L i j S := by
  unfold term averageOn
  rw [← sum_div]
  apply congrArg (fun x : ℝ => x / (L : ℝ) ^ (i+j))
  have hlabel (d : ℕ) : weight d * ((goodPairs L i j d).card : ℝ) =
      ∑ a : TuplePair L i j, if gap a ≠ 0 ∧ d ∣ (gap a).natAbs then weight d else 0 := by
    rw [← sum_filter]
    simp [goodPairs, nsmul_eq_mul, mul_comm]
  simp_rw [hlabel]
  rw [sum_comm]
  simp only [sum_filter]
  refine sum_congr rfl (fun a _ => ?_)
  by_cases ha : gap a ≠ 0 <;> simp [ha]

private theorem term_outside {L i j d : ℕ} (hi : i ≤ 4) (hj : j ≤ 4)
    (hd : 4*2^L < d) : term i j L d = 0 := by
  have he : goodPairs L i j d = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨hna, hda⟩ := (mem_filter.mp ha).2
    have hA : 0 < (gap a).natAbs := Nat.pos_of_ne_zero (by simpa using hna)
    exact (not_lt_of_ge ((Nat.le_of_dvd hA hda).trans (gap_le hi hj a))) hd
  simp [term, he]

theorem term_summable {i j : ℕ} (hi : i ≤ 4) (hj : j ≤ 4) (L : ℕ) :
    Summable (term i j L) := by
  apply summable_of_ne_finset_zero (s := Iic (4*2^L))
  intro d hd
  apply term_outside hi hj
  simpa only [mem_Iic, not_le] using hd

theorem tsum_term_eq_average {L i j : ℕ} (hi : i ≤ 4) (hj : j ≤ 4) :
    (∑' d, term i j L d) = averageOn L i j (Iic (4*2^L)) := by
  rw [tsum_eq_sum (s := Iic (4*2^L)), sum_term_eq_averageOn]
  intro d hd
  apply term_outside hi hj
  simpa only [mem_Iic, not_le] using hd

private theorem tail_average_limit (i j : ℕ) (hi : i+1 ≤ 4) (hj : j ≤ 4) :
    Tendsto (fun L : ℕ => ∑' d : {d : ℕ // d ∉ Iic (cutoff L)}, term (i+1) j L d)
      atTop (𝓝 0) := by
  let B (L : ℕ) : ℝ :=
    let X := GoldbachLiLiuUniformDivisorTail.scale L
    Real.exp 4 * X ^ 32 * Real.exp (-X)
  have hB : Tendsto B atTop (𝓝 0) := GoldbachLiLiuUniformDivisorTail.tail_envelope_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB ?_ ?_
  · exact Eventually.of_forall fun L => tsum_nonneg (fun d => term_nonneg (i+1) j L d.val)
  · filter_upwards [eventually_ge_atTop (2^20 : ℕ)] with L hL
    let S := (Iic (4*2^L)).filter (fun d => d ∉ Iic (cutoff L))
    have htsum : (∑' d : {d : ℕ // d ∉ Iic (cutoff L)}, term (i+1) j L d) =
        averageOn L (i+1) j S := by
      calc
        _ = ∑ d ∈ Iic (4*2^L), if d ∉ Iic (cutoff L) then term (i+1) j L d else 0 := by
          rw [show (∑' d : {d : ℕ // d ∉ Iic (cutoff L)}, term (i+1) j L d) =
            (∑' d : ℕ, ({d : ℕ | d ∉ Iic (cutoff L)} : Set ℕ).indicator (term (i+1) j L) d) from
              tsum_subtype ({d : ℕ | d ∉ Iic (cutoff L)} : Set ℕ) (term (i+1) j L), tsum_eq_sum (s := Iic (4*2^L))]
          · refine sum_congr rfl (fun d _ => ?_)
            simp only [Set.indicator_apply, Set.mem_setOf_eq]
          · intro d hd
            have hd' : 4*2^L < d := by simpa only [mem_Iic, not_le] using hd
            simp [Set.indicator, term_outside hi hj hd']
        _ = _ := by
          rw [← sum_filter, sum_term_eq_averageOn]
    rw [htsum]
    let U := (univ : Finset (TuplePair L (i+1) j)).filter (fun a => gap a ≠ 0)
    have hlocal (a : TuplePair L (i+1) j) (ha : a ∈ U) :
        (∑ d ∈ S.filter (fun d => d ∣ (gap a).natAbs), weight d) ≤ B L := by
      let m := (gap a).natAbs
      have hm : 0 < m := Nat.pos_of_ne_zero (by
        simpa only [m,Int.natAbs_ne_zero] using (mem_filter.mp ha).2)
      let P := (S.filter (fun d => d ∣ m)).filter (fun d => Squarefree d ∧ ¬ 2 ∣ d)
      let Q := m.divisors.filter (fun d : ℕ => Squarefree d ∧
        Real.exp (GoldbachLiLiuUniformDivisorTail.scale L ^ 3) < (d : ℝ))
      have hP : P ⊆ Q := by
        intro d hd
        obtain ⟨hd₀, hdS, _⟩ := mem_filter.mp hd
        obtain ⟨hd₁, hdm⟩ := mem_filter.mp hd₀
        have hlarge : cutoff L < d := by simpa only [mem_Iic, not_le] using (mem_filter.mp hd₁).2
        have hlargeR : ((cutoff L : ℕ) : ℝ) + 1 ≤ (d : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hlarge
        exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdm, hm.ne'⟩, hdS,
          (Nat.lt_floor_add_one _).trans_le hlargeR⟩
      calc
        _ = ∑ d ∈ P, GoldbachLiLiuUniformDivisorTail.divisorWeight d := by
          exact (sum_filter (s := S.filter (fun d => d ∣ m))
            (p := fun d => Squarefree d ∧ ¬ 2 ∣ d) (f := GoldbachLiLiuUniformDivisorTail.divisorWeight)).symm
        _ ≤ ∑ d ∈ Q, GoldbachLiLiuUniformDivisorTail.divisorWeight d := by
          apply sum_le_sum_of_subset_of_nonneg hP
          intro d hd _
          have h := (mem_filter.mp hd).2.1
          by_cases hodd : 2 ∣ d
          · have h2 : 2 ∈ d.primeFactors := Nat.mem_primeFactors.mpr
              ⟨Nat.prime_two, hodd, h.ne_zero⟩
            unfold GoldbachLiLiuUniformDivisorTail.divisorWeight
            rw [prod_eq_zero h2 (by norm_num [GoldbachLiLiuUniformDivisorTail.primeWeight])]
          · have hh : Squarefree d ∧ ¬2 ∣ d := ⟨h,hodd⟩
            simpa only [weight, if_pos hh] using weight_nonneg d
        _ ≤ _ := GoldbachLiLiuUniformDivisorTail.divisor_tail_le hL hm (gap_le hi hj a)
    have hcard : (U.card : ℝ) ≤ (L : ℝ)^(i+1+j) := by
      have hcard' : U.card ≤ L^(i+1+j) := by
        simpa [U, Fintype.card_fun, pow_add] using
          card_filter_le (s := (univ : Finset (TuplePair L (i+1) j))) (p := fun a => gap a ≠ 0)
      exact_mod_cast hcard'
    have hB0 : 0 ≤ B L := by dsimp only [B]; positivity
    have hL0 : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    calc
      _ ≤ (∑ _ ∈ U, B L) / (L : ℝ)^(i+1+j) := by
        exact div_le_div_of_nonneg_right (sum_le_sum hlocal) (pow_nonneg hL0.le _)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact (div_le_iff₀ (pow_pos hL0 _)).2 (by linarith only [mul_le_mul_of_nonneg_right hcard hB0])

def orderTerm (d : ℕ) : ℝ := weight d / (orderOf (2 : ZMod d) : ℝ)

private theorem orderTerm_nonneg (d : ℕ) : 0 ≤ orderTerm d :=
  div_nonneg (weight_nonneg d) (Nat.cast_nonneg _)

private theorem orderTerm_summable : Summable orderTerm := by
  apply Summable.of_nonneg_of_le orderTerm_nonneg _ GoldbachLiLiuRomanoffConvergence.summable_term
  intro d
  by_cases h : Squarefree d ∧ ¬ 2 ∣ d
  · letI : NeZero d := ⟨h.1.ne_zero⟩
    have horder : 0 < Goldbach.OrderTail.ord d := by
      unfold Goldbach.OrderTail.ord
      rw [order_of_coprime (is_coprime h.2)]
      exact orderOf_pos _
    have hh : Squarefree d ∧ 0 < Goldbach.OrderTail.ord d := ⟨h.1,horder⟩
    unfold orderTerm weight GoldbachLiLiuRomanoffConvergence.term
    rw [if_pos h,if_pos hh]
    rfl
  · simpa only [orderTerm, weight, if_neg h, zero_div] using
      GoldbachLiLiuRomanoffConvergence.term_nonneg d

theorem weighted_coincidence_tendsto (i j : ℕ) (hi : i+1 ≤ 4) (hj : j ≤ 4) :
    Tendsto (fun L : ℕ => averageOn L (i+1) j (Iic (4*2^L))) atTop
      (𝓝 (∑' d, limitTerm (i+1) j d)) := by
  simp_rw [← tsum_term_eq_average hi hj]
  have hN : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hiN := (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp hN
  have hcapLimit (d : ℕ) : Tendsto
      (fun L : ℕ => orderTerm d + weight d/(L:ℝ)) atTop (𝓝 (orderTerm d)) := by
    simpa only [Function.comp_apply, mul_zero, add_zero, div_eq_mul_inv] using
      (hiN.const_mul (weight d)).const_add (orderTerm d)
  apply GoldbachLiLiuDivisorConvergence.tendsto_divisor_averages (fun L => term (i+1) j L)
    orderTerm weight (limitTerm (i+1) j) cutoff cutoff_tendsto orderTerm_summable (term_nonneg _ _)
    orderTerm_nonneg weight_nonneg (term_summable hi hj) (term_limit i j hi hj)
  · intro d
    exact le_of_tendsto_of_tendsto' (term_limit i j hi hj d) (hcapLimit d)
      (fun L => term_cap i j L d)
  · exact term_cap i j
  · exact tendsto_prefix_ratio
  · exact tail_average_limit i j hi hj

end
end GoldbachLiLiuWeightedCongruence



open Finset

namespace GoldbachLiLiuRamanujanTail

/-- Off-diagonal terms with large denominators are bounded by a convolution
    over a divisor of the nonzero shift and a square-summable cofactor. -/
theorem weighted_divisor_tail (qmax H m : ℕ) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, H < q ∧ q ≤ qmax ∧ Squarefree q) :
    (∑ q ∈ Q, ∑ d ∈ q.divisors ∩ m.divisors, (d:ℝ)/(q.totient:ℝ)^2) ≤
      ∑ d ∈ m.divisors.filter Squarefree, ((d:ℝ)/(d.totient:ℝ)^2)*
        ∑ e ∈ (Icc 1 qmax).filter (fun e => H < d*e), 1/(e.totient:ℝ)^2 := by
  classical
  let S := Q.sigma (fun q => q.divisors ∩ m.divisors)
  let T := (m.divisors.filter Squarefree).sigma (fun d => (Icc 1 qmax).filter (fun e => H < d*e))
  let f (z : (Σ _ : ℕ, ℕ)) : (Σ _ : ℕ, ℕ) := ⟨z.snd,z.fst/z.snd⟩
  have hpack (z : (Σ _ : ℕ, ℕ)) (hz : z ∈ S) : z.snd*(z.fst/z.snd)=z.fst := by
    exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_inter.mp (mem_sigma.mp hz).2).1)
  have hMap : Set.MapsTo f S T := by
    rintro ⟨q,d⟩ hz
    obtain ⟨hq,hd⟩ := mem_sigma.mp hz
    obtain ⟨hdq,hdm⟩ := mem_inter.mp hd
    obtain ⟨hH,hqmax,hSq⟩ := hQ q hq
    have hdp := Nat.pos_of_mem_divisors hdq
    have hqpos : 0 < q := Nat.zero_lt_of_lt hH
    have hdle := Nat.le_of_dvd hqpos (Nat.dvd_of_mem_divisors hdq)
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨hdm,hSq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hdq)⟩,mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.div_pos hdle hdp,(Nat.div_le_self ..).trans hqmax⟩,?_⟩⟩
    exact (hpack ⟨q,d⟩ hz).symm ▸ hH
  have hInj : Set.InjOn f S := by
    rintro ⟨q,d⟩ hz ⟨q',d'⟩ hz' h
    have h₁ : d=d' := congrArg Sigma.fst h
    have h₂ : q/d=q'/d' := congrArg (fun z : (Σ _ : ℕ, ℕ) => z.snd) h
    subst d'
    have hq : q=q' := (hpack ⟨q,d⟩ hz).symm.trans
      ((congrArg (fun x => d*x) h₂).trans (hpack ⟨q',d⟩ hz'))
    subst q'
    rfl
  let valS (z : (Σ _ : ℕ, ℕ)) : ℝ := (z.snd:ℝ)/(z.fst.totient:ℝ)^2
  let valT (z : (Σ _ : ℕ, ℕ)) : ℝ := (z.fst:ℝ)/(z.fst.totient:ℝ)^2*(1/(z.snd.totient:ℝ)^2)
  have hval (z : (Σ _ : ℕ, ℕ)) (hz : z ∈ S) : valS z = valT (f z) := by
    obtain ⟨q,d⟩ := z
    have hp : d*(q/d)=q := hpack ⟨q,d⟩ hz
    have hCop : d.Coprime (q/d) := by
      apply Nat.coprime_of_squarefree_mul
      rw [hp]
      exact (hQ q (mem_sigma.mp hz).1).2.2
    have hφ := Nat.totient_mul hCop
    rw [hp] at hφ
    simp only [valS,valT,f,hφ,Nat.cast_mul,mul_pow,div_mul_div_comm,mul_one]
  calc
    _ = ∑ z ∈ S, valS z := by rw [Finset.sum_sigma]
    _ ≤ ∑ z ∈ T, valT z := by
      have hImage : S.image f ⊆ T := by
        intro w hw
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
        exact hMap hz
      refine sum_le_sum_of_injOn f hInj hImage (fun z hz => (hval z hz).le)
        (fun z _ _ => ?_)
      unfold valT
      positivity
    _ = _ := by
      rw [Finset.sum_sigma]
      apply sum_congr rfl
      intro d _
      simp only [valT,Finset.mul_sum]

end GoldbachLiLiuRamanujanTail


open Filter Finset
open scoped Topology

namespace GoldbachLiLiuWeightedCongruence

open GoldbachLiLiuDivisorPrefix

theorem limitTerm_le_orderTerm (i j : ℕ) (hi : i+1 ≤ 4) (hj : j ≤ 4) (d : ℕ) :
    limitTerm (i+1) j d ≤ orderTerm d := by
  have hN : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hiN := (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp hN
  have hcap : Tendsto (fun L : ℕ => orderTerm d + weight d/(L:ℝ)) atTop
      (𝓝 (orderTerm d)) := by
    simpa only [Function.comp_apply, mul_zero, add_zero, div_eq_mul_inv] using
      (hiN.const_mul (weight d)).const_add (orderTerm d)
  exact le_of_tendsto_of_tendsto' (term_limit i j hi hj d) hcap (fun L => term_cap i j L d)

theorem limitTerm_summable (i j : ℕ) (hi : i+1 ≤ 4) (hj : j ≤ 4) :
    Summable (limitTerm (i+1) j) := by
  apply Summable.of_nonneg_of_le _ (limitTerm_le_orderTerm i j hi hj) orderTerm_summable
  intro d
  simpa using le_of_tendsto_of_tendsto' tendsto_const_nhds (term_limit i j hi hj d)
    (fun L => term_nonneg (i+1) j L d)

/-- A fixed divisor cutoff controls all sufficiently long tuple averages. -/
theorem weighted_tail_tight (i j : ℕ) (hi : i+1 ≤ 4) (hj : j ≤ 4)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ᶠ L : ℕ in atTop,
      (∑' d : ℕ, term (i+1) j L (d+D)) ≤ ε := by
  let F := limitTerm (i+1) j
  have hF : Summable F := limitTerm_summable i j hi hj
  have hs : Tendsto (fun D : ℕ => ∑' d : ℕ, F (d+D)) atTop (𝓝 0) := by
    convert tendsto_const_nhds.sub hF.hasSum.tendsto_sum_nat using 1
    · ext D
      have hh := hF.sum_add_tsum_nat_add D
      linarith only [hh]
    · simp
  obtain ⟨D,hD⟩ := (hs.eventually (gt_mem_nhds (half_pos hε))).exists
  refine ⟨D, ?_⟩
  have hsum : Tendsto (fun L : ℕ => ∑' d, term (i+1) j L d) atTop (𝓝 (∑' d,F d)) := by
    simpa only [tsum_term_eq_average hi hj] using weighted_coincidence_tendsto i j hi hj
  have hhead : Tendsto (fun L : ℕ => ∑ d ∈ range D, term (i+1) j L d) atTop
      (𝓝 (∑ d ∈ range D,F d)) :=
    tendsto_finsetSum _ (fun d _ => term_limit i j hi hj d)
  have ht : Tendsto (fun L : ℕ => ∑' d : ℕ, term (i+1) j L (d+D)) atTop
      (𝓝 (∑' d : ℕ, F (d+D))) := by
    convert hsum.sub hhead using 1
    · ext L
      have hh := (term_summable hi hj L).sum_add_tsum_nat_add D
      linarith only [hh]
    · congr 1
      have hh := hF.sum_add_tsum_nat_add D
      linarith only [hh]
  exact (ht.eventually (gt_mem_nhds (hD.trans (half_lt_self hε)))).mono (fun _ h => h.le)

/-- The total weighted divisor mass of the nonzero tuple shifts stays bounded. -/
theorem weighted_total_bounded (i j : ℕ) (hi : i+1 ≤ 4) (hj : j ≤ 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop,
      (∑' d, term (i+1) j L d) ≤ C := by
  let c := ∑' d, limitTerm (i+1) j d
  refine ⟨max 1 (c+1), zero_lt_one.trans_le (le_max_left ..), ?_⟩
  have hc : c < max 1 (c+1) := lt_of_lt_of_le (by linarith only) (le_max_right ..)
  have ht : Tendsto (fun L : ℕ => ∑' d, term (i+1) j L d) atTop (𝓝 c) := by
    simpa only [tsum_term_eq_average hi hj] using weighted_coincidence_tendsto i j hi hj
  exact (ht.eventually (gt_mem_nhds hc)).mono (fun _ h => h.le)

end GoldbachLiLiuWeightedCongruence

namespace GoldbachLiLiuRamanujanTail

noncomputable def totientSquare (q : ℕ) : ℝ := 1/(q.totient:ℝ)^2

theorem totientSquare_nonneg (q : ℕ) : 0 ≤ totientSquare q := by
  unfold totientSquare
  positivity

theorem totientSquare_summable : Summable totientSquare := by
  have hsum : Summable (fun d : ℕ => (d:ℝ)^(-(3/2):ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  obtain ⟨C,hC,hRatio⟩ := GoldbachDensity.totient_ratio_bound (show (0:ℝ)<1/4 by norm_num)
  apply Summable.of_nonneg_of_le totientSquare_nonneg _ (hsum.mul_left (C^2))
  intro d
  by_cases hd : d = 0
  · simp [hd,totientSquare]
  have hdN := Nat.pos_of_ne_zero hd
  have h := hRatio d hdN
  have dp : (0:ℝ)<d := by exact_mod_cast hdN
  have hp : (0:ℝ)<d.totient := by exact_mod_cast Nat.totient_pos.mpr hdN
  have hr : 1/(d.totient:ℝ) ≤ C*(d:ℝ)^(-(3/4):ℝ) := by
    calc
      _ = ((d:ℝ)/d.totient)/d := by field_simp
      _ ≤ (C*(d:ℝ)^(1/4:ℝ))/d := div_le_div_of_nonneg_right h dp.le
      _ = _ := by
        rw [show (-(3/4):ℝ)=1/4-1 by norm_num,Real.rpow_sub dp,Real.rpow_one]
        ring
  have hw := pow_le_pow_left₀ (by positivity : (0:ℝ)≤1/d.totient) hr 2
  rw [div_pow,one_pow,mul_pow,← Real.rpow_mul_natCast dp.le] at hw
  norm_num at hw
  simpa [totientSquare] using hw

end GoldbachLiLiuRamanujanTail

open Finset Filter

namespace GoldbachLiLiuRamanujanTail

open GoldbachLiLiuDivisorPrefix GoldbachLiLiuUniformDivisorTail

private theorem odd_divisorRatio_le {d : ℕ} (h : Squarefree d) (ho : ¬2∣d) :
    (d:ℝ)/(d.totient:ℝ)^2 ≤ weight d := by
  have hφN : d.totient = ∏ p ∈ d.primeFactors, (p-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul d, Nat.prod_primeFactors_of_squarefree h,
      Nat.div_self (Nat.pos_of_ne_zero h.ne_zero), one_mul]
  have hφ : (d.totient : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ)-1) := by
    rw [hφN,Nat.cast_prod]
    refine prod_congr rfl (fun p hp => ?_)
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le,Nat.cast_one]
  have hd : (d:ℝ) = ∏ p ∈ d.primeFactors, (p:ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree h]
  rw [hφ,← prod_pow,weight,if_pos ⟨h,ho⟩,divisorWeight]
  conv_lhs => rw [hd,← prod_div_distrib]
  apply Finset.prod_le_prod₀
  · intro p hp
    positivity
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hp2 : 2 < p := lt_of_le_of_ne hp'.two_le
      (fun he => ho (by simpa only [he] using Nat.dvd_of_mem_primeFactors hp))
    have hR : (2:ℝ) < p := by exact_mod_cast hp2
    rw [primeWeight,if_pos hp2]
    apply (div_le_div_iff₀ (sq_pos_of_pos (by linarith only [hR])) (by linarith only [hR])).mpr
    nlinarith only

/-- Separate the possible factor two from a squarefree divisor. -/
theorem squarefree_divisor_mass {m : ℕ} (W : ℕ → ℝ) (hW : ∀ d, 0 ≤ W d) :
    (∑ d ∈ m.divisors.filter Squarefree,
      (d:ℝ)/(d.totient:ℝ)^2 * W (if 2 ∣ d then d/2 else d)) ≤
      3*(∑ d ∈ m.divisors, weight d * W d) := by
  classical
  let S := m.divisors.filter Squarefree
  let A := S.filter (fun d => ¬2∣d)
  let B := S.filter (fun d => 2∣d)
  let v (d : ℕ) : ℝ := (d:ℝ)/(d.totient:ℝ)^2 * W (if 2 ∣ d then d/2 else d)
  let b := ∑ d ∈ m.divisors, weight d * W d
  have hsplit : (∑ d ∈ S,v d) = (∑ d ∈ A,v d)+(∑ d ∈ B,v d) := by
    unfold A B
    rw [add_comm,sum_filter_add_sum_filter_not]
  have hA : (∑ d ∈ A,v d) ≤ b := by
    calc
      _ ≤ ∑ d ∈ A,weight d * W d := by
        apply sum_le_sum
        intro d hd
        obtain ⟨hS,ho⟩ := mem_filter.mp hd
        unfold v
        rw [if_neg ho]
        exact mul_le_mul_of_nonneg_right (odd_divisorRatio_le (mem_filter.mp hS).2 ho) (hW d)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun d hd => (mem_filter.mp (mem_filter.mp hd).1).1)
        (fun d _ _ => mul_nonneg (weight_nonneg _) (hW _))
  have hBdata (d : ℕ) (hd : d ∈ B) :
      d ∈ m.divisors ∧ d = 2*(d/2) ∧ Squarefree (d/2) ∧ ¬ 2 ∣ d/2 := by
    obtain ⟨hS,he⟩ := mem_filter.mp hd
    obtain ⟨hm,hSq⟩ := mem_filter.mp hS
    have heq := Nat.mul_div_cancel' he
    have hprod : Squarefree (2*(d/2)) := by simpa only [heq] using hSq
    have hc := Nat.coprime_of_squarefree_mul hprod
    refine ⟨hm,heq.symm,hSq.squarefree_of_dvd (Nat.div_dvd_of_dvd he),?_⟩
    exact fun h => Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) (dvd_refl 2) h hc
  have hB : (∑ d ∈ B,v d) ≤ 2*b := by
    rw [show 2*b=∑ d ∈ m.divisors,2*(weight d * W d) by unfold b; rw [Finset.mul_sum]]
    have hMap : Set.MapsTo (fun d : ℕ => d/2) B m.divisors := by
      intro d hd
      obtain ⟨hmd,heq,_,_⟩ := hBdata d hd
      have he : d/2 ∣ d := ⟨2,by simpa [mul_comm] using heq⟩
      exact Nat.mem_divisors.mpr ⟨he.trans (Nat.dvd_of_mem_divisors hmd),(Nat.mem_divisors.mp hmd).2⟩
    have hInj : Set.InjOn (fun d : ℕ => d/2) B := by
      intro d hd e he h
      exact ((hBdata d hd).2.1.trans (congrArg (fun k => 2*k) h)).trans (hBdata e he).2.1.symm
    have hImg : B.image (fun d : ℕ => d/2) ⊆ m.divisors := by
      intro e he
      obtain ⟨d,hd,rfl⟩ := mem_image.mp he
      exact hMap hd
    refine sum_le_sum_of_injOn _ hInj hImg (fun d hd => ?_) (fun d _ _ => ?_)
    · obtain ⟨_,hEq,hSq,ho⟩ := hBdata d hd
      have hφ : d.totient = (d/2).totient := by
        have hc : Nat.Coprime 2 (d/2) := Nat.coprime_two_left.mpr
          (Nat.not_even_iff_odd.mp (fun he => ho (even_iff_two_dvd.mp he)))
        conv_lhs => rw [hEq]
        rw [Nat.totient_mul hc]
        norm_num
      have heqR : (d:ℝ) = 2*((d/2:ℕ):ℝ) := by exact_mod_cast hEq
      have hval := odd_divisorRatio_le hSq ho
      unfold v
      rw [if_pos (mem_filter.mp hd).2,hφ,heqR,mul_div_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hval (hW _)) (by norm_num)
    · exact mul_nonneg (by norm_num) (mul_nonneg (weight_nonneg _) (hW _))
  change (∑ d ∈ S,v d) ≤ 3*b
  rw [hsplit]
  linarith only [hA,hB]

end GoldbachLiLiuRamanujanTail

open Filter Finset
open scoped Topology

namespace GoldbachLiLiuRamanujanTail

open GoldbachLiLiuDivisorPrefix GoldbachLiLiuWeightedCongruence

private theorem sum_ge_le_tsum_add {F : ℕ → ℝ} (hF0 : ∀ d, 0 ≤ F d)
    (hF : Summable F) {S : Finset ℕ} {E : ℕ} (hS : ∀ d ∈ S, E ≤ d) :
    (∑ d ∈ S,F d) ≤ ∑' d : ℕ,F (d+E) := by
  have hinj : Set.InjOn (fun d : ℕ => d-E) S := by
    intro d hd e he hEq
    change d-E=e-E at hEq
    have h1 := Nat.sub_add_cancel (hS d hd)
    have h2 := Nat.sub_add_cancel (hS e he)
    omega
  calc
    _ = ∑ k ∈ S.image (fun d : ℕ => d-E), F (k+E) := by
      rw [sum_image hinj]
      exact sum_congr rfl (fun d hd => by rw [Nat.sub_add_cancel (hS d hd)])
    _ ≤ _ := ((summable_nat_add_iff E).mpr hF).sum_le_tsum _ (fun d _ => hF0 _)

/-- A large squarefree denominator forces a large odd divisor or a large cofactor. -/
theorem principal_tail_le {qmax D E m : ℕ} (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, 2*D*E < q ∧ q ≤ qmax ∧ Squarefree q) :
    (∑ q ∈ Q,∑ d ∈ q.divisors ∩ m.divisors,(d:ℝ)/(q.totient:ℝ)^2) ≤
      3*(∑ d ∈ m.divisors, weight d *
        (if d < D then ∑' e : ℕ,totientSquare (e+E) else ∑' e,totientSquare e)) := by
  let W (d : ℕ) : ℝ :=
    if d < D then ∑' e : ℕ,totientSquare (e+E) else ∑' e,totientSquare e
  have hW (d : ℕ) : 0 ≤ W d := by
    unfold W
    split_ifs <;> exact tsum_nonneg (fun _ => totientSquare_nonneg _)
  apply (weighted_divisor_tail qmax (2*D*E) m Q hQ).trans
  apply (sum_le_sum (fun d hd => ?_)).trans (squarefree_divisor_mass W hW)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let eSet := (Icc 1 qmax).filter (fun e => 2*D*E < d*e)
  let o := if 2∣d then d/2 else d
  change (∑ e ∈ eSet,totientSquare e) ≤ W o
  by_cases hD : o < D
  · rw [show W o = ∑' e : ℕ,totientSquare (e+E) by exact if_pos hD]
    apply sum_ge_le_tsum_add totientSquare_nonneg totientSquare_summable
    intro e he
    have hde := (mem_filter.mp he).2
    have hdD : d ≤ 2*D := by
      by_cases h : 2∣d
      · have heq := Nat.mul_div_cancel' h
        simp only [o,if_pos h] at hD
        omega
      · simp only [o,if_neg h] at hD
        omega
    by_contra! hE
    exact (not_lt_of_ge
      ((Nat.mul_le_mul_right e hdD).trans (Nat.mul_le_mul_left (2*D) hE.le))) hde
  · rw [show W o = ∑' e,totientSquare e by exact if_neg hD]
    exact totientSquare_summable.sum_le_tsum _ (fun e _ => totientSquare_nonneg e)

private theorem average_divisor_function_eq {i j L : ℕ} (W : ℕ → ℝ)
    (hi : i ≤ 4) (hj : j ≤ 4) :
    (∑ a ∈ (univ : Finset (TuplePair L i j)).filter (fun a => gap a ≠ 0),
      ∑ d ∈ (gap a).natAbs.divisors,weight d*W d)/(L:ℝ)^(i+j) =
      ∑' d, W d * term i j L d := by
  classical
  let S := Iic (4*2^L)
  let T := (univ : Finset (TuplePair L i j)).filter (fun a => gap a ≠ 0)
  have hS (a : TuplePair L i j) (ha : a ∈ T) :
      (gap a).natAbs.divisors = S.filter (fun d => d ∣ (gap a).natAbs) := by
    have hm : 0 < (gap a).natAbs :=
      Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (mem_filter.mp ha).2)
    ext d
    simp only [S,mem_filter,mem_Iic]
    exact ⟨fun hd => ⟨(Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd)).trans (gap_le hi hj a),
        Nat.dvd_of_mem_divisors hd⟩,fun hd => Nat.mem_divisors.mpr ⟨hd.2,hm.ne'⟩⟩
  rw [tsum_eq_sum (s := S)]
  · have hcard (d : ℕ) :
        (∑ a ∈ T, if d∣(gap a).natAbs then weight d * W d else 0) =
          W d * (weight d * ((goodPairs L i j d).card:ℝ)) := by
      rw [← sum_filter]
      have hSet : T.filter (fun a => d∣(gap a).natAbs) = goodPairs L i j d := by
        ext a
        simp [T,goodPairs,and_assoc]
      rw [hSet,sum_const,nsmul_eq_mul]
      ring
    calc
      _ = (∑ a ∈ T,∑ d ∈ S,if d∣(gap a).natAbs then weight d*W d else 0)/
          (L:ℝ)^(i+j) := by
        congr 1
        refine sum_congr rfl (fun a ha => ?_)
        rw [hS a ha,sum_filter]
      _ = _ := by
        rw [sum_comm,Finset.sum_div]
        refine sum_congr rfl (fun d _ => ?_)
        rw [hcard, term, mul_div_assoc]
  · intro d hd
    have hd' : 4*2^L < d := by simpa only [S,mem_Iic,not_le] using hd
    rw [term_outside hi hj hd',mul_zero]

/-- The large-denominator contribution tends to zero uniformly once the cutoff is
    chosen sufficiently large. The normalization averages only nonzero shifts. -/
theorem principal_denominator_tight (i j : ℕ) (hi : i+1 ≤ 4) (hj : j ≤ 4)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℕ, ∀ᶠ L : ℕ in atTop, ∀ qmax : ℕ,
      (∑ a ∈ (univ : Finset (TuplePair L (i+1) j)).filter (fun a => gap a ≠ 0),
        ∑ q ∈ (Ioc H qmax).filter Squarefree,
          ∑ d ∈ q.divisors ∩ (gap a).natAbs.divisors, (d : ℝ)/(q.totient : ℝ)^2) /
        (L:ℝ)^(i+1+j) ≤ ε := by
  let K := ∑' e : ℕ,totientSquare e
  have hK : 0 ≤ K := tsum_nonneg totientSquare_nonneg
  obtain ⟨C,hC,hL1⟩ := weighted_total_bounded i j hi hj
  obtain ⟨D,hL2⟩ := weighted_tail_tight i j hi hj
    (show 0 < ε/(6*(K+1)) by positivity)
  have hE0 : Tendsto (fun E : ℕ => ∑' e : ℕ,totientSquare (e+E)) atTop (𝓝 0) := by
    convert tendsto_const_nhds.sub totientSquare_summable.hasSum.tendsto_sum_nat using 1
    · ext E
      have hh := totientSquare_summable.sum_add_tsum_nat_add E
      linarith only [hh]
    · simp
  obtain ⟨E,hE⟩ := (hE0.eventually (gt_mem_nhds
    (show 0 < ε/(6*C) by positivity))).exists
  let k := ∑' e : ℕ,totientSquare (e+E)
  have hk : 0 ≤ k := tsum_nonneg (fun _ => totientSquare_nonneg _)
  refine ⟨2*D*E,?_⟩
  filter_upwards [hL1,hL2] with L hL1 hL2 qmax
  let W (d : ℕ) : ℝ := if d < D then k else K
  have hL0 : 0 ≤ (L:ℝ)^(i+1+j) := by positivity
  have hT := term_summable hi hj L
  let F := term (i+1) j L
  have hF (d : ℕ) : 0 ≤ F d := term_nonneg .. 
  have hhead : (∑ d ∈ range D,F d) ≤ ∑' d,F d :=
    hT.sum_le_tsum _ (fun d _ => hF d)
  have hW : Summable (fun d : ℕ => W d * F d) := by
    apply Summable.of_nonneg_of_le _ _ (hT.mul_left (k+K))
    · intro d
      exact mul_nonneg (by unfold W; split_ifs <;> assumption) (hF d)
    · intro d
      exact mul_le_mul_of_nonneg_right (by unfold W; split_ifs <;> linarith) (hF d)
  have hsplit : (∑' d,W d*F d) = k*(∑ d ∈ range D,F d) + K*(∑' d,F (d+D)) := by
    rw [← hW.sum_add_tsum_nat_add D,Finset.mul_sum,← tsum_mul_left]
    congr 1
    · refine sum_congr rfl (fun d hd => ?_)
      rw [show W d=k by exact if_pos (mem_range.mp hd)]
    · exact tsum_congr (fun d => by rw [show W (d+D)=K by exact if_neg (by omega)])
  have hh : k * (∑ d ∈ range D,F d) ≤ ε/6 := by
    calc
      _ ≤ k*C := mul_le_mul_of_nonneg_left (hhead.trans hL1) hk
      _ ≤ _ := by
        have H := mul_le_mul_of_nonneg_right hE.le hC.le
        field_simp [hC.ne'] at H
        linarith only [H]
  have ht : K*(∑' d,F (d+D)) ≤ ε/6 := by
    calc
      _ ≤ K*(ε/(6*(K+1))) := mul_le_mul_of_nonneg_left hL2 hK
      _ ≤ (K+1)*(ε/(6*(K+1))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by field_simp
  calc
    _ ≤ (∑ a ∈ (univ : Finset (TuplePair L (i+1) j)).filter (fun a => gap a ≠ 0),
        3*(∑ d ∈ (gap a).natAbs.divisors,weight d*W d))/(L:ℝ)^(i+1+j) := by
      apply div_le_div_of_nonneg_right (sum_le_sum (fun a _ => ?_)) hL0
      apply principal_tail_le
      intro q hq
      exact ⟨(mem_Ioc.mp (mem_filter.mp hq).1).1,(mem_Ioc.mp (mem_filter.mp hq).1).2,
        (mem_filter.mp hq).2⟩
    _ = 3*(∑' d,W d*F d) := by
      rw [← Finset.mul_sum,mul_div_assoc,average_divisor_function_eq W hi hj]
    _ ≤ ε := by rw [hsplit]; linarith only [hh,ht]

end GoldbachLiLiuRamanujanTail

namespace GoldbachLiLiuFourier

noncomputable def phase (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

noncomputable def wave (N : ℕ) (c : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (N + 1), (c k : ℂ) * phase ((k : ℝ) * t)

noncomputable def dyadic (L : ℕ) (t : ℝ) : ℂ :=
  ∑ k : Fin L, phase (((2 ^ (k.val + 1) : ℕ) : ℝ) * t)

private theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_sum {α : Type*} (s : Finset α) (x : α → ℝ) :
    phase (∑ i ∈ s, x i) = ∏ i ∈ s, phase (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, phase_add, ih]

private theorem dyadic_pow (L j : ℕ) (t : ℝ) :
    dyadic L t ^ j = ∑ a : Fin j → Fin L, phase (((GoldbachLiLiuZeroGap.total a : ℕ) : ℝ) * t) := by
  unfold dyadic
  rw [Finset.sum_pow']
  simp only [Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro a _
  rw [GoldbachLiLiuZeroGap.total, Nat.cast_sum, Finset.sum_mul, phase_sum]


open scoped ComplexConjugate

private theorem phase_conj (t : ℝ) : conj (phase t) = phase (-t) := by
  unfold phase
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring


end GoldbachLiLiuFourier

open Finset MeasureTheory
open scoped ComplexConjugate

namespace GoldbachLiLiuMixedResidual

def moment (i j : ℕ) (z : ℂ) : ℝ := (z^i*(conj z)^j).re

theorem norm_sq_eq_moment (z : ℂ) : ‖z‖^2 = moment 1 1 z := by
  rw [Complex.sq_norm]
  simp [moment,Complex.normSq_apply,Complex.mul_re]


end GoldbachLiLiuMixedResidual

namespace GoldbachLiLiuFourier

open GoldbachLiLiuMixedResidual GoldbachLiLiuWeightedCongruence GoldbachLiLiuZeroGap

noncomputable def realCorrelation (F : ℝ → ℝ) (A : Set ℝ) (k : ℤ) : ℝ :=
  ∫ t in A, F t * (phase ((k:ℝ)*t)).re

private theorem phase_unit_norm (x : ℝ) : ‖phase x‖ = 1 := by
  unfold phase
  rw [Complex.norm_exp,Complex.mul_re]
  simp

private theorem phase_zero_real : (phase 0).re = 1 := by simp [phase]

private theorem gap_zero_iff {L i j : ℕ} (a : TuplePair L i j) :
    gap a = 0 ↔ total a.1 = total a.2 := by
  unfold gap
  omega

theorem normalized_moment_expansion (L i j : ℕ) (t : ℝ) :
    moment i j (dyadic L t/(L:ℂ)) =
      (∑ a : TuplePair L i j,(phase (-((gap a:ℝ)*t))).re)/(L:ℝ)^(i+j) := by
  classical
  simp only [moment,div_pow,map_div₀,map_natCast]
  rw [div_mul_div_comm,← pow_add]
  rw [show (L:ℂ)^(i+j) = (((L:ℝ)^(i+j):ℝ):ℂ) by norm_cast,Complex.div_ofReal_re]
  congr 1
  rw [dyadic_pow L i,← map_pow,dyadic_pow L j,map_sum,Finset.sum_mul_sum]
  simp only [Complex.re_sum, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [phase_conj,← phase_add]
  congr 2
  simp only [gap,GoldbachLiLiuZeroGap.total,total,Int.cast_sub,Int.cast_natCast]
  ring

/-- Fourier moments separate the zero frequency from genuinely shifted terms. -/
theorem integrate_normalized_moment {F : ℝ → ℝ} {A : Set ℝ} (hF : IntegrableOn F A)
    (L i j : ℕ) :
    (∫ t in A, F t*moment i j (dyadic L t/(L:ℂ))) =
      (((zeroPairs L i j).card:ℝ)*realCorrelation F A 0 +
        ∑ a ∈ (univ : Finset (TuplePair L i j)).filter (fun a => gap a ≠ 0),
          realCorrelation F A (-gap a))/(L:ℝ)^(i+j) := by
  classical
  have hCont (a : TuplePair L i j) : Continuous
      (fun t : ℝ => (phase (-((gap a:ℝ)*t))).re) := by unfold phase; fun_prop
  have hI (a : TuplePair L i j) : IntegrableOn
      (fun t : ℝ => F t*(phase (-((gap a:ℝ)*t))).re) A := by
    apply hF.mul_bdd (hCont a).aestronglyMeasurable (c := 1)
    exact Filter.Eventually.of_forall (fun t => (Complex.abs_re_le_norm _).trans (by rw [phase_unit_norm]))
  simp_rw [normalized_moment_expansion,← mul_div_assoc,Finset.mul_sum]
  rw [integral_div,integral_finsetSum _ (fun a _ => hI a)]
  congr 1
  have hSplit := (sum_filter_add_sum_filter_not (univ : Finset (TuplePair L i j))
      (fun a => gap a = 0) (fun a => realCorrelation F A (-gap a)))
  simp only [realCorrelation,Int.cast_neg,neg_mul] at hSplit ⊢
  rw [← hSplit]
  have hz :
      (univ : Finset (TuplePair L i j)).filter (fun a => gap a = 0) = zeroPairs L i j := by
    ext a
    simp only [mem_filter,mem_univ,true_and,zeroPairs,gap_zero_iff]
  rw [hz]
  congr 1
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl (fun a ha => ?_)
  have hz' := (gap_zero_iff a).mpr (mem_filter.mp ha).2
  simp [hz']

theorem normalized_diagonal_one (L : ℕ) (hL : 0 < L) :
    ((zeroPairs L 1 1).card:ℝ)/(L:ℝ)^(1+1) = (L:ℝ)⁻¹ := by
  have hL0 : (L:ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [zeroPairs_one_one]
  norm_num
  field_simp

theorem normalized_diagonal_higher {L i j : ℕ} (hL : 0 < L)
    (hi : i ≤ 4) (hj : j ≤ 4) (hij : 2 ≤ max i j) :
    ((zeroPairs L i j).card:ℝ)/(L:ℝ)^(i+j) ≤ 576/(L:ℝ)^2 := by
  have hc : ((zeroPairs L i j).card:ℝ) ≤ 576*(L:ℝ)^(min i j) := by
    exact_mod_cast zeroPairs_bound (L := L) hi hj
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hi' : i+j=min i j+max i j := by omega
  calc
    _ ≤ 576*(L:ℝ)^(min i j)/(L:ℝ)^(i+j) :=
      div_le_div_of_nonneg_right hc (by positivity)
    _ = 576/(L:ℝ)^(max i j) := by
      rw [hi',pow_add]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ hL1 hij)

end GoldbachLiLiuFourier

open Filter Finset
open scoped Topology

namespace GoldbachLiLiuFourier

def reducedNumerators (q : ℕ) : Finset ℕ := (range q).filter (fun a => a.Coprime q)

private def oddLift (d a : ℕ) : ℕ := if Odd a then a else a+d

theorem sum_even_denominator {R : Type*} [AddCommMonoid R] {d : ℕ} (ho : Odd d) (F : ℕ → R) :
    (∑ a ∈ reducedNumerators (2*d),F (a % d)) = ∑ a ∈ reducedNumerators d,F a := by
  classical
  have hd : 0 < d := by rcases ho with ⟨k,h⟩; omega
  have hp : d % 2 = 1 := Nat.odd_iff.mp ho
  refine sum_bij (fun a _ => a % d) ?_ ?_ ?_ (fun a _ => rfl)
  · intro a ha
    have haC := (mem_filter.mp ha).2
    have haD : Nat.Coprime a d := (Nat.coprime_mul_iff_right.mp haC).2
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd),by simpa using haD⟩
  · intro a ha b hb hm
    have haLt := mem_range.mp (mem_filter.mp ha).1
    have hbLt := mem_range.mp (mem_filter.mp hb).1
    have haO := Nat.coprime_two_right.mp (Nat.coprime_mul_iff_right.mp (mem_filter.mp ha).2).1
    have hbO := Nat.coprime_two_right.mp (Nat.coprime_mul_iff_right.mp (mem_filter.mp hb).2).1
    have haP : a % 2=1 := Nat.odd_iff.mp haO
    have hbP : b % 2=1 := Nat.odd_iff.mp hbO
    have hA : a % d = a ∨ a % d+d=a := by
      by_cases h : a < d
      · exact Or.inl (Nat.mod_eq_of_lt h)
      · have h' : a-d < d := by omega
        right
        rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt h),Nat.mod_eq_of_lt h']
        omega
    have hB : b % d = b ∨ b % d+d=b := by
      by_cases h : b < d
      · exact Or.inl (Nat.mod_eq_of_lt h)
      · have h' : b-d < d := by omega
        right
        rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt h),Nat.mod_eq_of_lt h']
        omega
    rcases hA with hA|hA <;> rcases hB with hB|hB <;> omega
  · intro a ha
    obtain ⟨haLt,haC⟩ := mem_filter.mp ha
    have haLt' := mem_range.mp haLt
    refine ⟨oddLift d a,mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩,?_⟩
    · unfold oddLift
      split_ifs <;> omega
    · apply Nat.coprime_mul_iff_right.mpr
      constructor
      · apply Nat.coprime_two_right.mpr
        unfold oddLift
        split_ifs with h
        · exact h
        · exact (Nat.not_odd_iff_even.mp h).add_odd ho
      · unfold oddLift
        split_ifs with h
        · exact haC
        · simpa using haC
    · unfold oddLift
      split_ifs <;> simp [Nat.mod_eq_of_lt haLt']

theorem even_denominator_arc_phase {d a n : ℕ} (hd : 0 < d) :
    phase (((2^(n+1):ℕ):ℝ)*((a:ℝ)/(2*(d:ℝ)))) =
      phase (((2^n:ℕ):ℝ)*(((a % d:ℕ):ℝ)/(d:ℝ))) := by
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have ha : (a:ℝ) = (d:ℝ) * ((a/d:ℕ):ℝ) + ((a % d:ℕ):ℝ) := by
    exact_mod_cast (Nat.mod_add_div a d).symm.trans (Nat.add_comm ..)
  have hh : ((2^(n+1):ℕ):ℝ)*((a:ℝ)/(2*(d:ℝ))) =
      ((2^n:ℕ):ℝ)*(((a % d:ℕ):ℝ)/(d:ℝ)) + ((2^n*(a/d):ℕ):ℝ) := by
    rw [pow_succ,Nat.cast_mul,Nat.cast_mul,ha]
    push_cast
    field_simp [hd'] <;> ring
  rw [hh,phase_add]
  have hnat (k : ℕ) : phase (k:ℝ) = 1 := by
    unfold phase
    rw [show (((2*Real.pi*(k:ℝ):ℝ):ℂ)*Complex.I) =
      (k:ℂ)*(2*Real.pi*Complex.I) by push_cast; ring]
    exact Complex.exp_nat_mul_two_pi_mul_I k
  rw [hnat,mul_one]

end GoldbachLiLiuFourier

open Filter Finset MeasureTheory
open scoped Topology

namespace GoldbachLiLiuResidueLimits

theorem dyadic_at_rational_tendsto (q a : ℕ) [NeZero q] (hcop : Nat.Coprime 2 q) :
    Tendsto (fun L : ℕ => GoldbachLiLiuFourier.dyadic L ((a:ℝ)/q)/(L:ℂ)) atTop
      (𝓝 (periodAverage hcop (a:ZMod q))) := by
  have hphase (p : ℕ) :
      GoldbachLiLiuFourier.phase ((p:ℝ)*((a:ℝ)/q)) =
        ZMod.stdAddChar ((a:ZMod q)*(p:ZMod q)) := by
    rw [show (a:ZMod q)*(p:ZMod q)=(((a:ℤ)*(p:ℤ):ℤ):ZMod q) by push_cast; rfl,
      ZMod.stdAddChar_coe]
    unfold GoldbachLiLiuFourier.phase
    congr 1
    push_cast
    ring
  have heq (L : ℕ) : GoldbachLiLiuFourier.dyadic L ((a:ℝ)/q) =
      ∑ k ∈ range L, sequence (a:ZMod q) k := by
    unfold GoldbachLiLiuFourier.dyadic
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    rw [hphase]
    simp [sequence,Nat.cast_pow]
  simp_rw [heq]
  exact GoldbachLiLiuPeriodicAverage.tendsto_periodic_average
    (orderOf_pos (ZMod.unitOfCoprime 2 hcop)) (sequence_periodic hcop (a:ZMod q))

end GoldbachLiLiuResidueLimits

open Filter Finset
open scoped Topology

namespace GoldbachLiLiuFourier

open GoldbachLiLiuWeightedCongruence GoldbachLiLiuMixedResidual GoldbachLiLiuZeroGap

noncomputable section

def offDiagonalMoment (L i j : ℕ) (C : ℤ → ℝ) : ℝ :=
  (∑ p ∈ (univ : Finset (TuplePair L i j)).filter (fun p => gap p ≠ 0),
    C (-gap p))/(L:ℝ)^(i+j)

private theorem diagonal_ratio_tendsto {i j : ℕ} (hi : i ≤ 4) (hj : j ≤ 4) (hij : 0 < i) :
    Tendsto (fun L : ℕ => ((zeroPairs L i j).card:ℝ)/(L:ℝ)^(i+j)) atTop (𝓝 0) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hij.ne'
  exact tendsto_zero_count a j hi hj

theorem offDiagonalMoment_phase_eq (L i j : ℕ) (t : ℝ) :
    offDiagonalMoment L i j (fun h => (phase ((h:ℝ)*t)).re) =
      moment i j (dyadic L t/(L:ℂ))-((zeroPairs L i j).card:ℝ)/(L:ℝ)^(i+j) := by
  classical
  rw [normalized_moment_expansion,← sub_div]
  have hfilter :
      (univ : Finset (TuplePair L i j)).filter (fun p => gap p = 0) = zeroPairs L i j := by
    ext p
    simp [zeroPairs,gap_zero_iff]
  let F (p : TuplePair L i j) := (phase (-((gap p:ℝ)*t))).re
  have hsum := sum_filter_add_sum_filter_not (univ : Finset (TuplePair L i j))
    (fun p => gap p=0) F
  have hdiag : (∑ p ∈ zeroPairs L i j,F p) = ((zeroPairs L i j).card:ℝ) := by
    have hP : ∀ p ∈ zeroPairs L i j,F p = 1 := by
      intro p hp
      have h := (gap_zero_iff p).mpr (mem_filter.mp hp).2
      simp [F,h,phase_zero_real]
    rw [sum_congr rfl hP]
    simp
  rw [hfilter,hdiag] at hsum
  unfold offDiagonalMoment
  simp only [Int.cast_neg,neg_mul]
  change (∑ p ∈ (univ : Finset (TuplePair L i j)).filter (fun p => gap p≠0),F p)/(L:ℝ)^(i+j)=_
  rw [← hsum]
  congr 1
  ring

theorem offDiagonalMoment_reduced_tendsto {ι : Type*} (Q : Finset ι)
    (θ : ι → ℝ) (c : ι → ℝ) (Z : ι → ℂ)
    {i j : ℕ} (hi : i ≤ 4) (hj : j ≤ 4) (hij : 0 < i)
    (hz : ∀ a ∈ Q, Tendsto (fun L : ℕ => dyadic L (θ a)/(L:ℂ)) atTop (𝓝 (Z a))) :
    Tendsto (fun L => offDiagonalMoment L i j
      (fun h => ∑ a ∈ Q,c a*(phase ((h:ℝ)*θ a)).re)) atTop
      (𝓝 (∑ a ∈ Q,c a*moment i j (Z a))) := by
  have h : ∀ L : ℕ, offDiagonalMoment L i j
      (fun h => ∑ a ∈ Q,c a*(phase ((h:ℝ)*θ a)).re) =
      ∑ a ∈ Q,c a * (moment i j (dyadic L (θ a)/(L:ℂ))
        -((zeroPairs L i j).card:ℝ)/(L:ℝ)^(i+j)) := by
    intro L
    simp_rw [← offDiagonalMoment_phase_eq]
    unfold offDiagonalMoment
    rw [Finset.sum_comm,Finset.sum_div]
    apply sum_congr rfl
    intro a _
    rw [← Finset.mul_sum,← mul_div_assoc]
  simp_rw [h]
  refine tendsto_finsetSum _ (fun a ha => ?_)
  have hC : Continuous (moment i j) := by unfold moment; fun_prop
  have ha' := ((hC.continuousAt : ContinuousAt (moment i j) (Z a)).tendsto.comp (hz a ha)).sub
    (diagonal_ratio_tendsto hi hj hij)
  simpa only [Function.comp_apply,sub_zero] using ha'.const_mul (c a)

theorem offDiagonalMoment_uniform_bound {L i j : ℕ} (hL : 0 < L)
    {F G : ℤ → ℝ} {e : ℝ} (he : 0 ≤ e)
    (h : ∀ a : TuplePair L i j, gap a ≠ 0 → |F (-gap a)-G (-gap a)| ≤ e) :
    |offDiagonalMoment L i j F-offDiagonalMoment L i j G| ≤ e := by
  let T := (univ : Finset (TuplePair L i j)).filter (fun p => gap p ≠ 0)
  have hL0 : (0:ℝ)<L := by exact_mod_cast hL
  have hp : 0 < (L:ℝ)^(i+j) := pow_pos hL0 _
  have hcard : (T.card:ℝ) ≤ (L:ℝ)^(i+j) := by
    have hc : T.card ≤ L^(i+j) := by
      simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,card_univ,pow_add] using
        card_filter_le (s := (univ : Finset (TuplePair L i j))) (p := fun p => gap p ≠ 0)
    exact_mod_cast hc
  unfold offDiagonalMoment
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ ∑ a ∈ T,|F (-gap a)-G (-gap a)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ T,e := sum_le_sum fun a ha => h a (mem_filter.mp ha).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_comm e]
      exact mul_le_mul_of_nonneg_right hcard he

end
end GoldbachLiLiuFourier

namespace GoldbachLiLiuCanonicalPrefix

open Finset
open scoped ComplexConjugate

noncomputable section

def crossPhase (t : ℝ) : ℂ :=
  Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)

private theorem crossPhase_conj (t : ℝ) : conj (crossPhase t) = crossPhase (-t) := by
  unfold crossPhase
  rw [← Complex.exp_conj]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  push_cast
  ring

def openNumerators (q : ℕ) : Finset ℕ := (range q).filter (fun a => a.Coprime q)

def principalBase (q : ℕ) : ℂ :=
  (ArithmeticFunction.moebius q : ℂ)/(q.totient : ℂ)

def reducedTwist (q : ℕ) (h : ℤ) : ℂ :=
  ∑ a ∈ openNumerators q, crossPhase ((h:ℝ)*((a:ℝ)/q))

end

end GoldbachLiLiuCanonicalPrefix

namespace GoldbachLiLiuCanonicalPrefix

open Complex Finset MeasureTheory
open scoped Classical ComplexConjugate ArithmeticFunction.Moebius

noncomputable section

private theorem reducedTwist_neg (q : ℕ) (h : ℤ) :
    reducedTwist q (-h) = conj (reducedTwist q h) := by
  unfold reducedTwist
  rw [map_sum]
  refine sum_congr rfl (fun a _ => ?_)
  rw [Int.cast_neg,neg_mul,crossPhase_conj]

theorem reducedTwist_squarefree {q : ℕ} (hq : Squarefree q) (h : ℤ) :
    reducedTwist q h = ∏ p ∈ q.primeFactors, ((if p ∣ h.natAbs then (p:ℂ) else 0)-1) := by
  let m := h.natAbs
  let product := ∏ p ∈ q.primeFactors, ((if p ∣ m then (p:ℂ) else 0)-1)
  have hproduct : conj product = product := by
    unfold product
    rw [map_prod]
    refine prod_congr rfl (fun p _ => ?_)
    by_cases hp : p∣m <;> simp [hp]
  have hNeg : reducedTwist q (-(m:ℤ)) = product := by
    have h := GoldbachDensity.squarefree_ramanujan_sum q.primeFactors
      (fun p hp => Nat.prime_of_mem_primeFactors hp) m
    rw [Nat.prod_primeFactors_of_squarefree hq] at h
    unfold product
    rw [← h]
    unfold reducedTwist openNumerators
    apply sum_congr rfl
    intro a _
    unfold crossPhase GoldbachDensity.rationalPhase
    congr 1
    push_cast
    ring
  change reducedTwist q h=product
  rcases Int.natAbs_eq h with hh|hh
  · change h=(m:ℤ) at hh
    rw [hh,← neg_neg (m:ℤ),reducedTwist_neg,hNeg,hproduct]
  · change h=-(m:ℤ) at hh
    rw [hh,hNeg]

theorem reducedTwist_norm_le_divisors {q : ℕ} (hq : Squarefree q) {h : ℤ} (hh : h ≠ 0) :
    ‖reducedTwist q h‖ ≤ ∑ d ∈ q.divisors∩h.natAbs.divisors,(d:ℝ) := by
  let m := h.natAbs
  have hm : m ≠ 0 := Int.natAbs_ne_zero.mpr hh
  let S := q.primeFactors.filter (fun p => p∣m)
  let d := ∏ p ∈ S,p
  have hSq : S ⊆ q.primeFactors := filter_subset ..
  have hSm : S ⊆ m.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1,
      (mem_filter.mp hp).2,hm⟩
  have hdM : d ∈ q.divisors∩m.divisors := by
    refine mem_inter.mpr ⟨Nat.mem_divisors.mpr ⟨?_,hq.ne_zero⟩,
      Nat.mem_divisors.mpr ⟨?_,hm⟩⟩
    · exact (prod_dvd_prod_of_subset _ _ _ hSq).trans (Nat.prod_primeFactors_dvd q)
    · exact (prod_dvd_prod_of_subset _ _ _ hSm).trans (Nat.prod_primeFactors_dvd m)
  rw [reducedTwist_squarefree hq,norm_prod]
  calc
    _ ≤ ∏ p ∈ q.primeFactors, if p∣m then (p:ℝ) else 1 := by
      apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro p hp
      by_cases hp' : p∣m
      · have hP : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
        rw [if_pos hp',if_pos hp',← Complex.ofReal_natCast,← Complex.ofReal_one,
          ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hP)]
        linarith
      · simp [hp',m]
    _ = d := by
      unfold d S
      rw [Nat.cast_prod,prod_filter]
    _ ≤ _ := single_le_sum (fun i _ => Nat.cast_nonneg i) hdM

theorem principalBase_norm_sq {q : ℕ} (hq : Squarefree q) :
    ‖principalBase q‖^2 = 1/(q.totient:ℝ)^2 := by
  unfold principalBase
  rw [norm_div,div_pow,Complex.norm_intCast,Complex.norm_natCast,sq_abs]
  exact congrArg (fun x : ℝ => x/(q.totient:ℝ)^2)
    (by exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hq)

theorem principalBase_zero {q : ℕ} (hq : ¬Squarefree q) : principalBase q = 0 := by
  simp [principalBase,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]

end
end GoldbachLiLiuCanonicalPrefix

namespace GoldbachLiLiuCanonicalPrefix

open Complex Finset MeasureTheory Filter

open scoped Classical ComplexConjugate Topology

noncomputable section

def ramanujanCoefficient (q : ℕ) (h : ℤ) : ℂ :=
  (↑(‖principalBase q‖^2:ℝ):ℂ)*reducedTwist q h

end

end GoldbachLiLiuCanonicalPrefix

open Filter Finset
open scoped Topology

namespace GoldbachLiLiuFourier

open GoldbachLiLiuWeightedCongruence GoldbachLiLiuRamanujanTail GoldbachLiLiuCanonicalPrefix

theorem gap_even {L i j : ℕ} (a : TuplePair L i j) : Even (gap a) := by
  have ht {k : ℕ} (x : Fin k → Fin L) : Even (GoldbachLiLiuZeroGap.total x) := by
    refine ⟨∑ i, 2^(x i).val, ?_⟩
    unfold GoldbachLiLiuZeroGap.total
    simp only [pow_succ]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by omega)
  unfold gap
  exact ((Int.even_natCast _).mpr (ht a.2)).sub ((Int.even_natCast _).mpr (ht a.1))

private theorem ramanujanCoefficient_abs_le {q : ℕ} (hq : Squarefree q) {h : ℤ} (hh : h ≠ 0) :
    ‖ramanujanCoefficient q h‖ ≤ ∑ d ∈ q.divisors∩h.natAbs.divisors,(d:ℝ)/(q.totient:ℝ)^2 := by
  unfold ramanujanCoefficient
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    principalBase_norm_sq hq]
  have hr := mul_le_mul_of_nonneg_left (reducedTwist_norm_le_divisors hq hh)
    (show 0 ≤ 1/(q.totient:ℝ)^2 by positivity)
  convert hr using 1
  rw [Finset.mul_sum]
  exact sum_congr rfl (fun d _ => by ring)

private theorem sum_averaged_tail_le {L i j H M : ℕ} (hL : 0 < L)
    (hBound : (∑ a ∈ (univ : Finset (TuplePair L i j)).filter (fun a => gap a ≠ 0),
      ∑ q ∈ (Ioc H M).filter Squarefree,∑ d ∈ q.divisors ∩ (gap a).natAbs.divisors,
        (d:ℝ)/(q.totient:ℝ)^2)/(L:ℝ)^(i+j) ≤ ε)
      {Q : Finset ℕ} (hQ : Q ⊆ (Ioc H M).filter Squarefree)
      (W : ℕ → ℤ → ℂ) (hW : ∀ q ∈ Q,∀ a : TuplePair L i j, gap a ≠ 0 → ‖W q (-gap a)‖ ≤ 1) :
    |offDiagonalMoment L i j (fun h => (∑ q ∈ Q,ramanujanCoefficient q h * W q h).re)| ≤ ε := by
  let A := (univ : Finset (TuplePair L i j)).filter (fun a => gap a ≠ 0)
  have hL0 : (0:ℝ)<L := by exact_mod_cast hL
  have hPow := pow_pos hL0 (i+j)
  calc
    _ = |∑ a ∈ A,(∑ q ∈ Q,ramanujanCoefficient q (-gap a) * W q (-gap a)).re|/(L:ℝ)^(i+j) := by
      rw [offDiagonalMoment,abs_div,abs_of_pos hPow]
    _ ≤ (∑ a ∈ A,∑ q ∈ (Ioc H M).filter Squarefree,
        ∑ d ∈ q.divisors∩(gap a).natAbs.divisors,(d:ℝ)/(q.totient:ℝ)^2)/(L:ℝ)^(i+j) := by
      apply div_le_div_of_nonneg_right _ hPow.le
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro a ha
      have hA := (mem_filter.mp ha).2

      refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
      calc
        _ ≤ ∑ q ∈ Q,∑ d ∈ q.divisors∩(gap a).natAbs.divisors,(d:ℝ)/(q.totient:ℝ)^2 := by
          apply sum_le_sum
          intro q hq
          rw [norm_mul]
          have hq' := (mem_filter.mp (hQ hq)).2
          have he := ramanujanCoefficient_abs_le hq' (neg_ne_zero.mpr hA)
          rw [Int.natAbs_neg] at he
          exact (mul_le_of_le_one_right (norm_nonneg _) (hW q hq a hA)).trans he
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hQ (fun j _ _ => sum_nonneg (fun d _ => by positivity))
    _ ≤ ε := hBound

theorem averaged_ramanujan_tail_eventually (i j : ℕ) (hi : i+1 ≤ 4) (hj : j ≤ 4)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℕ, ∀ᶠ L : ℕ in atTop, ∀ M : ℕ, ∀ Q ⊆ (Ioc H M).filter Squarefree,
      ∀ W : ℕ → ℤ → ℂ,
        (∀ q ∈ Q,∀ a : TuplePair L (i+1) j, gap a ≠ 0 → ‖W q (-gap a)‖ ≤ 1) →
        |offDiagonalMoment L (i+1) j
          (fun h => (∑ q ∈ Q,ramanujanCoefficient q h * W q h).re)| ≤ ε := by
  obtain ⟨H,hH⟩ := principal_denominator_tight i j hi hj hε
  refine ⟨H, ?_⟩
  filter_upwards [hH,eventually_ge_atTop (1:ℕ)] with L hL hL' M Q hQ W hW
  exact sum_averaged_tail_le (by omega) (hL M) hQ W hW

end GoldbachLiLiuFourier

open Filter Finset
open scoped Topology

namespace GoldbachLiLiuFourier

open GoldbachLiLiuResidueLimits

theorem dyadic_even_denominator_gap {d : ℕ} (hd : 0 < d) (a L : ℕ) :
    ‖dyadic L ((a:ℝ)/(2*(d:ℝ))) - dyadic L (((a % d:ℕ):ℝ)/(d:ℝ))‖ ≤ 2 := by
  let T (k : ℕ) : ℂ := phase (((2^k:ℕ):ℝ)*(((a % d:ℕ):ℝ)/(d:ℝ)))
  have hEven : dyadic L ((a:ℝ)/(2*(d:ℝ))) = ∑ k ∈ range L,T k := by
    unfold dyadic
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => phase (((2^(k+1):ℕ):ℝ)*((a:ℝ)/(2*(d:ℝ)))))]
    refine sum_congr rfl (fun k hk => ?_)
    have h' := even_denominator_arc_phase (a:=a) (n:=k) hd
    simpa [T,mem_range.mp hk] using h'
  have hOdd : dyadic L (((a % d:ℕ):ℝ)/(d:ℝ)) = ∑ k ∈ range L,T (k+1) := by
    unfold dyadic
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => T (k+1))]
  rw [hEven,hOdd]
  have H : (∑ k ∈ range L,T k) - (∑ k ∈ range L,T (k+1)) = T 0-T L := by
    have h1 := sum_range_succ T L
    have h2 := sum_range_succ' T L
    rw [h1] at h2
    apply sub_eq_sub_iff_add_eq_add.mpr
    simpa only [add_comm,add_left_comm,add_assoc] using h2
  rw [H]
  refine (norm_sub_le _ _).trans_eq ?_
  simp only [T,phase_unit_norm,one_add_one_eq_two]

theorem dyadic_at_even_rational_tendsto {d : ℕ} [NeZero d] (hcop : Nat.Coprime 2 d) (a : ℕ) :
    Tendsto (fun L : ℕ => dyadic L ((a:ℝ)/(2*(d:ℝ)))/(L:ℂ)) atTop
      (𝓝 (periodAverage hcop ((a % d:ℕ):ZMod d))) := by
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  have hOdd := dyadic_at_rational_tendsto d (a % d) hcop
  let E (L : ℕ) := dyadic L ((a:ℝ)/(2*(d:ℝ)))/(L:ℂ)
  let O (L : ℕ) := dyadic L (((a % d:ℕ):ℝ)/(d:ℝ))/(L:ℂ)
  have hinv : Tendsto (fun L : ℕ => (L:ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h2 : Tendsto (fun L : ℕ => 2/(L:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using hinv.const_mul (2:ℝ)
  have hDiff : Tendsto (fun L : ℕ => E L-O L) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ h2
    filter_upwards [eventually_ge_atTop (1:ℕ)] with L hL
    unfold E O
    rw [← sub_div,norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (dyadic_even_denominator_gap hd a L) (Nat.cast_nonneg _)
  have h := hDiff.add hOdd
  simpa only [E,O,zero_add,sub_add_cancel] using h

def oddSquarefreeDenominators (H : ℕ) : Finset ℕ :=
  (Icc 1 H).filter (fun q => Squarefree q ∧ Odd q)

def pairedDenominators (H : ℕ) : Finset ℕ :=
  oddSquarefreeDenominators H ∪ (oddSquarefreeDenominators H).image (fun q => 2*q)

theorem pairedDenominators_squarefree {H q : ℕ} (h : q ∈ pairedDenominators H) : Squarefree q := by
  rcases mem_union.mp h with hs|hs
  · exact (mem_filter.mp hs).2.1
  · obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
    obtain ⟨hs,ho⟩ := (mem_filter.mp hd).2
    exact Nat.squarefree_mul_iff.mpr ⟨Nat.coprime_two_left.mpr ho,Nat.prime_two.squarefree,hs⟩

theorem pairedDenominators_cover {H q : ℕ} (hq : q ≤ H) (hs : Squarefree q) :
    q ∈ pairedDenominators H := by
  have hp := Nat.pos_of_ne_zero hs.ne_zero
  by_cases he : 2 ∣ q
  · have hEq := Nat.mul_div_cancel' he
    have hs' : Squarefree (2*(q/2)) := by simpa only [hEq] using hs
    obtain ⟨hc,_,hsd⟩ := Nat.squarefree_mul_iff.mp hs'
    refine mem_union.mpr (Or.inr (mem_image.mpr ⟨q/2,?_,hEq⟩))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hsd.ne_zero,(Nat.div_le_self ..).trans hq⟩,
      hsd,Nat.coprime_two_left.mp hc⟩
  · refine mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hq⟩,hs,?_⟩))
    exact Nat.not_even_iff_odd.mp (fun h => he (even_iff_two_dvd.mp h))

theorem sum_pairedDenominators {R : Type*} [AddCommMonoid R] (H : ℕ) (F : ℕ → R) :
    ∑ q ∈ pairedDenominators H,F q =
      (∑ q ∈ oddSquarefreeDenominators H,F q) + (∑ q ∈ oddSquarefreeDenominators H,F (2*q)) := by
  have hd : Disjoint (oddSquarefreeDenominators H)
      ((oddSquarefreeDenominators H).image (fun q => 2*q)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨q,_,rfl⟩ := mem_image.mp hb
    exact (mem_filter.mp ha).2.2.not_two_dvd_nat (dvd_mul_right ..)
  rw [pairedDenominators,sum_union hd,sum_image]
  intro a ha b hb h
  change 2*a=2*b at h
  omega

end GoldbachLiLiuFourier

open scoped Topology

namespace GoldbachLiLiuFourier

open GoldbachLiLiuMixedResidual GoldbachLiLiuResidueLimits GoldbachLiLiuCanonicalPrefix
open GoldbachLiLiuWeightedCongruence

noncomputable section

def oddOrbitLimit (q a : ℕ) : ℂ :=
  if h : 0 < q ∧ Nat.Coprime 2 q then
    letI : NeZero q := ⟨h.1.ne'⟩
    periodAverage h.2 (a:ZMod q)
  else 0

def pairedOrbitLimit (q a : ℕ) : ℂ :=
  if Odd q then oddOrbitLimit q a else oddOrbitLimit (q/2) (a % (q/2))

def oddGramMoment (H i j : ℕ) : ℝ :=
  ∑ q ∈ oddSquarefreeDenominators H,∑ a ∈ openNumerators q,
    (1/(q.totient:ℝ)^2)*moment i j (oddOrbitLimit q a)

private theorem limit_oddOrbit {q : ℕ} (hq : 0 < q) (ho : Odd q) (a : ℕ) :
    Tendsto (fun L : ℕ => dyadic L ((a:ℝ)/(q:ℝ))/(L:ℂ)) atTop (𝓝 (oddOrbitLimit q a)) := by
  letI : NeZero q := ⟨hq.ne'⟩
  let hc := Nat.coprime_two_left.mpr ho
  simpa only [oddOrbitLimit,dif_pos (show 0<q ∧ Nat.Coprime 2 q from ⟨hq,hc⟩)] using
    dyadic_at_rational_tendsto q a hc

set_option maxHeartbeats 1200000 in
private theorem limit_pairedOrbit {H q : ℕ} (hq : q ∈ pairedDenominators H) (a : ℕ) :
    Tendsto (fun L : ℕ => dyadic L ((a:ℝ)/(q:ℝ))/(L:ℂ)) atTop (𝓝 (pairedOrbitLimit q a)) := by
  rcases mem_union.mp hq with h|h
  · obtain ⟨hI,hSq,hO⟩ := mem_filter.mp h
    exact (by simpa only [pairedOrbitLimit,if_pos hO] using limit_oddOrbit (mem_Icc.mp hI).1 hO a)
  · obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    obtain ⟨hI,hSq,hO⟩ := mem_filter.mp hd
    have hd0 : 0 < d := (mem_Icc.mp hI).1
    letI : NeZero d := ⟨hd0.ne'⟩
    let hc := Nat.coprime_two_left.mpr hO
    have h2 : ¬ Odd (2*d) := fun h => h.not_two_dvd_nat (dvd_mul_right ..)
    have he : (2*d)/2=d := by omega
    rw [pairedOrbitLimit,if_neg h2,he,oddOrbitLimit,
      dif_pos (show 0<d ∧ Nat.Coprime 2 d from ⟨hd0,hc⟩),Nat.cast_mul,Nat.cast_ofNat]
    change Tendsto (fun L : ℕ => dyadic L ((a:ℝ)/(2*(d:ℝ)))/(L:ℂ)) atTop
      (𝓝 (periodAverage hc ((a % d:ℕ):ZMod d)))
    exact dyadic_at_even_rational_tendsto hc a

/-- The stable principal head contains the odd denominators and their even
    partners. Both rows carry the same limiting moments. -/
theorem pairedGramMoment_tendsto (H : ℕ) {i j : ℕ} (hi : i ≤ 4) (hj : j ≤ 4) (hi0 : 0 < i) :
    Tendsto (fun L => offDiagonalMoment L i j
      (fun h => (∑ q ∈ pairedDenominators H,ramanujanCoefficient q h).re)) atTop
      (𝓝 (2*oddGramMoment H i j)) := by
  let Q := pairedDenominators H
  let T := Q.sigma openNumerators
  let θ (a : Σ _ : ℕ,ℕ) : ℝ := (a.2:ℝ)/(a.1:ℝ)
  let W (a : Σ _ : ℕ,ℕ) : ℝ := 1/(a.1.totient:ℝ)^2
  let Z (a : Σ _ : ℕ,ℕ) : ℂ := pairedOrbitLimit a.1 a.2
  have hLimit (a : Σ _ : ℕ,ℕ) (ha : a ∈ T) :
      Tendsto (fun L : ℕ => dyadic L (θ a)/(L:ℂ)) atTop (𝓝 (Z a)) :=
    limit_pairedOrbit (mem_sigma.mp ha).1 a.2
  have hC (h : ℤ) :
      (∑ a ∈ T,W a*(phase ((h:ℝ)*θ a)).re) =
        (∑ q ∈ Q,ramanujanCoefficient q h).re := by
    unfold T
    rw [Finset.sum_sigma,Complex.re_sum]
    apply sum_congr rfl
    intro q hq
    unfold ramanujanCoefficient reducedTwist
    rw [principalBase_norm_sq (pairedDenominators_squarefree hq),Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum,Finset.mul_sum]
    congr 1
  have hZ : ∑ a ∈ T,W a*moment i j (Z a) = 2*oddGramMoment H i j := by
    unfold T
    rw [Finset.sum_sigma,sum_pairedDenominators]
    unfold oddGramMoment
    have hOdd :
        (∑ q ∈ oddSquarefreeDenominators H,∑ a ∈ openNumerators q,W ⟨q,a⟩*moment i j (Z ⟨q,a⟩)) =
          ∑ q ∈ oddSquarefreeDenominators H,∑ a ∈ openNumerators q,
            (1/(q.totient:ℝ)^2)*moment i j (oddOrbitLimit q a) := by
      apply sum_congr rfl
      intro q hq
      apply sum_congr rfl
      intro a ha
      simp only [W,Z,pairedOrbitLimit,if_pos (mem_filter.mp hq).2.2]
    have hEven :
        (∑ q ∈ oddSquarefreeDenominators H,∑ a ∈ openNumerators (2*q),
          W ⟨2*q,a⟩*moment i j (Z ⟨2*q,a⟩)) =
          ∑ q ∈ oddSquarefreeDenominators H,∑ a ∈ openNumerators q,
            (1/(q.totient:ℝ)^2)*moment i j (oddOrbitLimit q a) := by
      apply sum_congr rfl
      intro q hq
      have hO := (mem_filter.mp hq).2.2
      have he : ¬ Odd (2*q) := fun h => h.not_two_dvd_nat (dvd_mul_right ..)
      have hφ : (2*q).totient=q.totient := by rw [Nat.totient_mul (Nat.coprime_two_left.mpr hO)]; norm_num
      have h2 : (2*q)/2=q := by omega
      simp only [W,Z,pairedOrbitLimit,if_neg he,hφ,h2]
      exact sum_even_denominator hO (fun a => (1/(q.totient:ℝ)^2)*moment i j (oddOrbitLimit q a))
    rw [hOdd,hEven,two_mul]
  have h := offDiagonalMoment_reduced_tendsto T θ W Z hi hj hi0 hLimit
  simpa only [hC,hZ] using h

end
end GoldbachLiLiuFourier

namespace GoldbachLiLiuFourier

open Finset GoldbachLiLiuMixedResidual GoldbachLiLiuCanonicalPrefix GoldbachLiLiuResidueLimits

noncomputable def modulusBinaryGram (q : ℕ) : ℝ :=
  ∑ a ∈ openNumerators q, (1/(q.totient:ℝ)^2)*‖oddOrbitLimit q a‖^2


theorem modulusBinaryGram_nonneg (q : ℕ) : 0 ≤ modulusBinaryGram q := by
  unfold modulusBinaryGram
  exact sum_nonneg (fun _ _ => by positivity)


theorem oddOrbitLimit_one : oddOrbitLimit 1 0 = 1 := by
  unfold oddOrbitLimit
  rw [dif_pos (by decide : 0 < (1:ℕ) ∧ Nat.Coprime 2 1)]
  unfold periodAverage
  have he : ZMod.unitOfCoprime 2 (show Nat.Coprime 2 1 by decide) = 1 := Subsingleton.elim _ _
  rw [he,orderOf_one]
  simp [GoldbachLiLiuResidueLimits.sequence]


theorem oddGramMoment_one_one (H : ℕ) :
    oddGramMoment H 1 1 = ∑ q ∈ oddSquarefreeDenominators H,modulusBinaryGram q := by
  simp only [oddGramMoment,modulusBinaryGram,norm_sq_eq_moment]

end GoldbachLiLiuFourier

end

section

open Finset Filter
open scoped Topology ComplexConjugate

namespace GoldbachLinnikResearch

open Goldbach Goldbach.Linnik GoldbachLiLiuCanonicalPrefix

private theorem crossPhase_eq_droll (t : ℝ) : crossPhase t = Goldbach.e t := by
  unfold crossPhase Goldbach.e
  congr 1
  push_cast
  rfl

private theorem real_reducedTwist_neg (q : ℕ) (h : ℤ) :
    (reducedTwist q (-h)).re = (reducedTwist q h).re := by
  simp only [reducedTwist,Complex.re_sum,Int.cast_neg,neg_mul,crossPhase_eq_droll,
    ← Goldbach.Fourier.conj_e,Complex.conj_re]

private theorem reducedTwist_nat_eq_model_ram {q : ℕ} (hq : 0 < q) (h : ℕ) :
    (reducedTwist q (h : ℤ)).re = Goldbach.ModelCount.ram q h := by
  have hξ : IsPrimitiveRoot (dyadicGramRoot q) q := Complex.isPrimitiveRoot_exp q hq.ne'
  have hFour : reducedTwist q (h : ℤ) =
      ∑ a ∈ reducedNumerators q,(dyadicGramRoot q)^(a*h) := by
    unfold reducedTwist openNumerators reducedNumerators
    apply sum_congr rfl
    intro a _
    rw [crossPhase_eq_droll,dyadicGramRoot,← Complex.exp_nat_mul]
    unfold Goldbach.e
    congr 1
    push_cast
    ring
  rw [hFour]
  unfold reducedNumerators
  rw [primitive_unit_gram_kernel hq hξ]
  unfold Goldbach.ModelCount.ram
  rw [Nat.sum_divisorsAntidiagonal
    (fun d e => ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (if e ∣ h then (e : ℝ) else 0))]
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro d _
  by_cases hd : q/d ∣ h <;> simp [hd,Complex.mul_re]

private theorem reducedTwist_eq_model_ram {q : ℕ} (hq : 0 < q) (h : ℤ) :
    (reducedTwist q h).re = Goldbach.ModelCount.ram q h.natAbs := by
  rcases Int.natAbs_eq h with hh|hh
  · calc
      _ = (reducedTwist q (h.natAbs : ℤ)).re := congrArg (fun k => (reducedTwist q k).re) hh
      _ = _ := reducedTwist_nat_eq_model_ram hq _
  · calc
      _ = (reducedTwist q (-(h.natAbs : ℤ))).re := congrArg (fun k => (reducedTwist q k).re) hh
      _ = _ := (real_reducedTwist_neg _ _).trans (reducedTwist_nat_eq_model_ram hq _)

/-- Both accepted Linnik proofs use the same actual truncated Ramanujan
series, including the zero-frequency value. -/
theorem model_sing_eq_ramanujan_sum (Q : ℕ) (h : ℤ) :
    Goldbach.ModelCount.sing Q h.natAbs =
      (∑ q ∈ (Icc 1 Q).filter Squarefree,ramanujanCoefficient q h).re := by
  rw [Goldbach.ModelCount.sing_eq,Complex.re_sum,Finset.sum_filter]
  apply sum_congr rfl
  intro q hq
  by_cases hSq : Squarefree q
  · have hμ : (((ArithmeticFunction.moebius q : ℤ) : ℝ)^2) = 1 := by
      exact_mod_cast (ArithmeticFunction.moebius_sq (n := q)).trans (ite_eq_left hSq)
    rw [ite_eq_left hSq,ramanujanCoefficient,principalBase_norm_sq hSq,
      Complex.re_ofReal_mul,reducedTwist_eq_model_ram (mem_Icc.mp hq).1,div_pow,hμ]
  · simp [hSq,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hSq]

end GoldbachLinnikResearch

end

section

open Finset Filter
open scoped Topology

namespace GoldbachLinnikResearch

open Goldbach Goldbach.Linnik GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open GoldbachLiLiuWeightedCongruence GoldbachLiLiuZeroGap

private theorem pairedDenominators_le {H q : ℕ} (hq : q ∈ pairedDenominators H) :
    q ≤ 2*H := by
  rcases mem_union.mp hq with h|h
  · have h' := (mem_Icc.mp (mem_filter.mp h).1).2
    omega
  · obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    exact Nat.mul_le_mul_left _ (mem_Icc.mp (mem_filter.mp hd).1).2

theorem model_head_close (i j : ℕ) (hi : i ≤ 4) (hj : j ≤ 4) (hi₀ : 0 < i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H₀ : ℕ, ∀ H ≥ H₀, ∀ᶠ X : ℕ in atTop,
      |offDiagonalMoment (ell (Y X)) i j (fun h => ModelCount.sing (Q₀ X) h.natAbs)-
        offDiagonalMoment (ell (Y X)) i j
          (fun h => (∑ q ∈ pairedDenominators H,ramanujanCoefficient q h).re)| ≤ ε := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi₀.ne'
  obtain ⟨H₀,hH₀⟩ := averaged_ramanujan_tail_eventually k j hi hj hε
  refine ⟨H₀,fun H hH => ?_⟩
  filter_upwards [exponentCutoff_tendsto.eventually hH₀,
    modelCutoff_tendsto.eventually_ge_atTop (2*H)] with X hTail hQ
  let A := (Icc 1 (Q₀ X)).filter Squarefree
  let B := pairedDenominators H
  have hBA : B ⊆ A := by
    intro q hq
    have hSq := pairedDenominators_squarefree hq
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hSq.ne_zero,
      (pairedDenominators_le hq).trans hQ⟩,hSq⟩
  have hR : A \ B ⊆ (Ioc H₀ (Q₀ X)).filter Squarefree := by
    intro q hq
    obtain ⟨hA,hB⟩ := mem_sdiff.mp hq
    obtain ⟨hI,hSq⟩ := mem_filter.mp hA
    have hh : H₀ < q := lt_of_not_ge (fun he => hB (pairedDenominators_cover (he.trans hH) hSq))
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hh,(mem_Icc.mp hI).2⟩,hSq⟩
  have hR' := hTail (Q₀ X) (A \ B) hR (fun _ _ => 1) (fun _ _ _ _ => by simp)
  simp only [mul_one] at hR'
  have heq (h : ℤ) : ModelCount.sing (Q₀ X) h.natAbs-
      (∑ q ∈ B,ramanujanCoefficient q h).re = (∑ q ∈ A \ B,ramanujanCoefficient q h).re := by
    rw [model_sing_eq_ramanujan_sum,← Complex.sub_re]
    congr 1
    have ht := sum_sdiff (f := fun q => ramanujanCoefficient q h) hBA
    change (∑ q ∈ A,ramanujanCoefficient q h)-(∑ q ∈ B,ramanujanCoefficient q h) = _
    exact sub_eq_iff_eq_add.mpr ht.symm
  change |offDiagonalMoment _ _ _ _-offDiagonalMoment _ _ _ (fun h =>
    (∑ q ∈ B,ramanujanCoefficient q h).re)| ≤ _
  simp only [offDiagonalMoment,← sub_div,← sum_sub_distrib,heq]
  exact hR'

private theorem one_one_offDiagonal_sum (L : ℕ) (g : ℕ → ℝ) :
    offDiagonalMoment L 1 1 (fun h => g h.natAbs) =
      (∑ n ∈ Icc 1 L,∑ m ∈ (Icc 1 L).erase n,g (Nat.dist ((2:ℕ)^n) (2^m)))/(L:ℝ)^2 := by
  unfold offDiagonalMoment
  congr 1
  rw [← Finset.sum_sigma (Icc 1 L) (fun n => (Icc 1 L).erase n)
    (fun p : Σ _ : ℕ,ℕ => g (Nat.dist ((2:ℕ)^p.1) (2^p.2)))]
  refine sum_bij (fun p _ => (⟨(p.1 0).val+1,(p.2 0).val+1⟩ : Σ _ : ℕ,ℕ)) ?_ ?_ ?_ ?_
  · intro p hp
    have he : (p.2 0).val+1 ≠ (p.1 0).val+1 := by
      intro h
      have hZero : gap p = 0 := by
        simp only [gap,GoldbachLiLiuZeroGap.total,Fin.sum_univ_one,h,sub_self]
      exact (mem_filter.mp hp).2 hZero
    refine mem_sigma.mpr ?_
    change (p.1 0).val+1 ∈ Icc 1 L ∧ (p.2 0).val+1 ∈ (Icc 1 L).erase ((p.1 0).val+1)
    exact ⟨mem_Icc.mpr ⟨by omega,by have := (p.1 0).isLt; omega⟩,
      mem_erase.mpr ⟨he,mem_Icc.mpr ⟨by omega,by have := (p.2 0).isLt; omega⟩⟩⟩
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ h
    apply Prod.ext
    · funext k
      fin_cases k
      apply Fin.ext
      exact Nat.add_right_cancel (congrArg Sigma.fst h)
    · funext k
      fin_cases k
      apply Fin.ext
      exact Nat.add_right_cancel (congrArg (fun p : Σ _ : ℕ,ℕ => p.2) h)
  · rintro ⟨n,m⟩ h
    obtain ⟨hn,hm⟩ := mem_sigma.mp h
    change n ∈ Icc 1 L at hn
    change m ∈ (Icc 1 L).erase n at hm
    obtain ⟨hn1,hnL⟩ := mem_Icc.mp hn
    obtain ⟨hmn,hm⟩ := mem_erase.mp hm
    obtain ⟨hm1,hmL⟩ := mem_Icc.mp hm
    let a : Fin L := ⟨n-1,by omega⟩
    let b : Fin L := ⟨m-1,by omega⟩
    have ha : a.val+1=n := by dsimp [a]; omega
    have hb : b.val+1=m := by dsimp [b]; omega
    refine ⟨(fun _ => a,fun _ => b),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · intro hg
      simp only [gap,GoldbachLiLiuZeroGap.total,Fin.sum_univ_one,ha,hb,sub_eq_zero] at hg
      exact hmn (Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ)) (by exact_mod_cast hg))
    · change (⟨a.val+1,b.val+1⟩ : Σ _ : ℕ,ℕ) = ⟨n,m⟩
      rw [ha,hb]
  · intro p _
    change g (-gap p).natAbs = g (Nat.dist ((2:ℕ)^((p.1 0).val+1)) (2^((p.2 0).val+1)))
    apply congrArg g
    let a := (2:ℕ)^((p.1 0).val+1)
    let b := (2:ℕ)^((p.2 0).val+1)
    simp only [gap,GoldbachLiLiuZeroGap.total,Fin.sum_univ_one]
    change (-((b:ℤ)-(a:ℤ))).natAbs = a.dist b
    rcases le_total a b with h|h
    · rw [Int.natAbs_neg,Nat.dist_eq_sub_of_le h,← Int.ofNat_sub h]
      rfl
    · rw [neg_sub,Nat.dist_eq_sub_of_le_right h,← Int.ofNat_sub h]
      rfl

private theorem series_binary_moment_le {l : ℕ} (hl : 0 < l) :
    offDiagonalMoment l 1 1 (fun h => series h.natAbs) ≤ 2*C₂*sigma := by
  rw [one_one_offDiagonal_sum]
  have hL : (0:ℝ)<l := by exact_mod_cast hl
  have hDist {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hne : b ≠ a) :
      0 < Nat.dist ((2:ℕ)^a) (2^b) ∧ Even (Nat.dist ((2:ℕ)^a) (2^b)) := by
    have hneq : (2:ℕ)^a ≠ 2^b := fun h => hne ((Nat.pow_right_injective (by decide) h).symm)
    have hpa : Even ((2:ℕ)^a) := even_two.pow_of_ne_zero (by omega)
    have hpb : Even ((2:ℕ)^b) := even_two.pow_of_ne_zero (by omega)
    obtain ⟨x,hx⟩ := hpa
    obtain ⟨y,hy⟩ := hpb
    rw [hx,hy] at hneq ⊢
    constructor
    · exact Nat.dist_pos_of_ne hneq
    · rcases le_total (x+x) (y+y) with h|h
      · rw [Nat.dist_eq_sub_of_le h]
        exact ⟨y-x,by omega⟩
      · rw [Nat.dist_eq_sub_of_le_right h]
        exact ⟨x-y,by omega⟩
  have hS : (∑ n ∈ Icc 1 l,∑ m ∈ (Icc 1 l).erase n,series (Nat.dist ((2:ℕ)^n) (2^m))) =
      (2*C₂)*(∑ n ∈ Icc 1 l,∑ m ∈ (Icc 1 l).erase n,localMass (Nat.dist ((2:ℕ)^n) (2^m))) := by
    simp only [Finset.mul_sum]
    apply sum_congr rfl
    intro n hn
    apply sum_congr rfl
    intro m hm
    obtain ⟨hPos,hEven⟩ := hDist (mem_Icc.mp hn).1 (mem_Icc.mp (mem_erase.mp hm).2).1 (mem_erase.mp hm).1
    unfold series
    rw [ite_eq_left ⟨hPos,hEven⟩]
  rw [hS]
  apply (div_le_iff₀ (sq_pos_of_pos hL)).mpr
  have h₂ : 0 ≤ 2*C₂ := by linarith only [lk_twin_of.2.1]
  have h₃ := mul_le_mul_of_nonneg_left (lk_order_average_of lk_order_sum_of l hl) h₂
  linarith only [show (2*C₂)*((l:ℝ)^2*sigma) = (2*C₂*sigma)*(l:ℝ)^2 by ring,h₃]

private theorem model_binary_moment_eventually_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, offDiagonalMoment (ell (Y X)) 1 1
      (fun h => ModelCount.sing (Q₀ X) h.natAbs) ≤ 2*C₂*sigma+ε := by
  have hApprox := lk_arithmetic_of.2.2 ε hε
  have hC := Goldbach.LinnikPairs.y_atTop.eventually lk_cutoff_of.2.2.1
  filter_upwards [hApprox,exponentCutoff_tendsto.eventually_ge_atTop 1,hC,
    Goldbach.LinnikPairs.log_y_atTop.eventually_ge_atTop 1] with X hA hl hCut hLog
  let l := ell (Y X)
  have h4 : 4*2^l ≤ Y X := by
    have hYR : (0:ℝ) ≤ Y X := Nat.cast_nonneg _
    have hB : (1:ℝ) ≤ 16*Real.log (Y X:ℝ)^2 := by nlinarith only [hLog]
    have hD : (4:ℝ) ≤ 16*Real.log (Y X:ℝ)^2 := by nlinarith only [hLog]
    have h : (4:ℝ)*(2:ℝ)^l ≤ (Y X:ℝ) := by
      calc
        _ ≤ 4*((Y X:ℝ)/(16*Real.log (Y X:ℝ)^2)) := by gcongr
        _ = (Y X:ℝ)/(4*Real.log (Y X:ℝ)^2) := by ring
        _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (le_mul_of_one_le_right hYR (by linarith only [hD]))
    exact_mod_cast h
  have hU := offDiagonalMoment_uniform_bound (L:=l) (i:=1) (j:=1)
    (F:=fun h => ModelCount.sing (Q₀ X) h.natAbs) (G:=fun h => series h.natAbs)
    hl hε.le (fun a ha => by
      rw [Int.natAbs_neg,Goldbach.GeneralTargets.sing_eq_singularTrunc]
      exact hA (gap a).natAbs (Int.natAbs_pos.mpr ha)
        ((gap_le (by decide) (by decide) a).trans h4)
        (by
          obtain ⟨z,hz⟩ := gap_even a
          have h2 : gap a=2*z := by rw [hz]; ring
          rw [h2,Int.natAbs_mul]
          exact ⟨z.natAbs,by change 2*z.natAbs=z.natAbs+z.natAbs; omega⟩))
  linarith only [(abs_le.mp hU).2,series_binary_moment_le hl]

/-- The sharper accepted five-power Romanoff constant already controls
every fixed odd binary Gram head. -/
theorem odd_binary_gram_head_le (H : ℕ) : oddGramMoment H 1 1 ≤ C₂*sigma := by
  by_contra! h
  let ε := (oddGramMoment H 1 1-C₂*sigma)/2
  have hε : 0 < ε := by dsimp [ε]; linarith only [h]
  obtain ⟨H₀,hH₀⟩ := model_head_close 1 1 (by decide) (by decide) (by decide) hε
  let K := max H H₀
  have hLim := (pairedGramMoment_tendsto K (i:=1) (j:=1) (by decide) (by decide)
    (by decide)).comp exponentCutoff_tendsto
  have hh : ∀ᶠ X : ℕ in atTop, offDiagonalMoment (ell (Y X)) 1 1
      (fun t => (∑ q ∈ pairedDenominators K,ramanujanCoefficient q t).re) ≤ 2*C₂*sigma+2*ε := by
    filter_upwards [hH₀ K (le_max_right _ _),model_binary_moment_eventually_le hε] with X hQ hModel
    linarith only [(abs_le.mp hQ).1,hModel]
  have hLimit := le_of_tendsto_of_tendsto hLim tendsto_const_nhds hh
  have hMono : oddGramMoment H 1 1 ≤ oddGramMoment K 1 1 := by
    rw [oddGramMoment_one_one,oddGramMoment_one_one]
    apply sum_le_sum_of_subset_of_nonneg _ (fun q _ _ => modulusBinaryGram_nonneg q)
    intro q hq
    obtain ⟨hI,hP⟩ := mem_filter.mp hq
    obtain ⟨h1,h2⟩ := mem_Icc.mp hI
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,h2.trans (le_max_left _ _)⟩,hP⟩
  dsimp only [ε] at hLimit
  linarith only [h,hLimit,hMono]

end GoldbachLinnikResearch

end

section

open Finset Filter MeasureTheory
open scoped Topology ComplexConjugate

namespace GoldbachLinnikResearch

open GoldbachLiLiuMixedResidual GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open GoldbachLiLiuWeightedCongruence GoldbachLiLiuZeroGap
open Goldbach Goldbach.Linnik

def jointMomentPowers : Fin 6 → ℕ × ℕ :=
  ![(1,1),(2,2),(3,3),(2,1),(3,1),(3,2)]

noncomputable def jointMomentWeights : Fin 6 → ℝ :=
  ![1/32,5/4,4,-1/8,-1/2,-2]

theorem jointNorm_eq_moments (z : ℂ) :
    jointNorm z = ∑ k : Fin 6, jointMomentWeights k *
      GoldbachLiLiuMixedResidual.moment (jointMomentPowers k).1 (jointMomentPowers k).2 z := by
  unfold jointNorm signedQuadratic signedCubic
  rw [Complex.sq_norm,Complex.sq_norm]
  simp [Fin.sum_univ_succ,jointMomentPowers,jointMomentWeights,GoldbachLiLiuMixedResidual.moment,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    pow_succ]
  ring

theorem jointMomentPowers_ranges (k : Fin 6) :
    1 ≤ (jointMomentPowers k).1 ∧ (jointMomentPowers k).1 ≤ 3 ∧
      1 ≤ (jointMomentPowers k).2 ∧ (jointMomentPowers k).2 ≤ 3 ∧
      (k ≠ 0 → 2 ≤ max (jointMomentPowers k).1 (jointMomentPowers k).2) := by
  fin_cases k <;> decide

theorem jointMomentWeights_abs_le : ∑ k : Fin 6, |jointMomentWeights k| ≤ 8 := by
  norm_num [Fin.sum_univ_succ,jointMomentWeights]

theorem droll_zMean_eq_dyadic (L : ℕ) (t : ℝ) :
    zMean L t = dyadic L t/(L:ℂ) := by
  unfold zMean
  congr 1
  unfold G dyadic
  refine Finset.sum_bij (fun n hn => (⟨n-1,by have := mem_Icc.mp hn; omega⟩ : Fin L)) ?_ ?_ ?_ ?_
  · intro n hn
    exact mem_univ _
  · intro n hn m hm he
    have hn1 := (mem_Icc.mp hn).1
    have hm1 := (mem_Icc.mp hm).1
    have he' := congrArg Fin.val he
    change n-1=m-1 at he'
    omega
  · intro m _
    refine ⟨m.val+1,mem_Icc.mpr ⟨by omega,by have := m.isLt; omega⟩,?_⟩
    apply Fin.ext
    change m.val+1-1=m.val
    omega
  · intro n hn
    have hh : n-1+1=n := by have := (mem_Icc.mp hn).1; omega
    change Goldbach.e ((2 : ℝ)^n*t) =
      GoldbachLiLiuFourier.phase (((2^(n-1+1) : ℕ) : ℝ)*t)
    rw [hh]
    unfold Goldbach.e GoldbachLiLiuFourier.phase
    congr 1
    push_cast
    ring

theorem oddOrbitLimit_eq_dyadicGramMean {q : ℕ} (hq : 0 < q) (ho : Odd q) (a : ℕ) :
    oddOrbitLimit q a = dyadicGramMean q a := by
  let _ : NeZero q := ⟨hq.ne'⟩
  have hc := Nat.coprime_two_left.mpr ho
  rw [oddOrbitLimit,dite_eq_left (show 0 < q ∧ Nat.Coprime 2 q from ⟨hq,hc⟩)]
  exact (dyadicGramMean_eq_standard_period hc a).symm

private theorem modulusBinaryGram_matches (q : ℕ) (hq : 1 < q) (ho : Odd q) :
    modulusBinaryGram q = modulusLinearGram q := by
  unfold modulusBinaryGram modulusLinearGram modulusGramEnergy openNumerators reducedNumerators
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  rw [oddOrbitLimit_eq_dyadicGramMean (by omega) ho,id_eq]
  ring

private theorem oddSquarefreeDenominators_insert {H : ℕ} (hH : 1 ≤ H) :
    oddSquarefreeDenominators H = insert 1 ((Icc 2 H).filter (fun q => Odd q ∧ Squarefree q)) := by
  ext q
  simp only [oddSquarefreeDenominators,mem_filter,mem_Icc,mem_insert]
  by_cases hq : q=1
  · subst q
    norm_num [hH,Squarefree,Odd]
  · constructor
    · rintro ⟨⟨h1,hH⟩,hSq,hOdd⟩
      exact Or.inr ⟨⟨by omega,hH⟩,hOdd,hSq⟩
    · simp only [hq,false_or]
      rintro ⟨⟨h2,hH⟩,hOdd,hSq⟩
      exact ⟨⟨by omega,hH⟩,hSq,hOdd⟩

theorem verified_linear_gram_prefix (H : ℕ) (hH : 1 ≤ H) :
    (∑ q ∈ ((Icc 2 H).filter (fun q => Odd q ∧ Squarefree q)), modulusLinearGram q) ≤ 2888/10000 := by
  let Q := (Icc 2 H).filter (fun q => Odd q ∧ Squarefree q)
  have hN : 1 ∉ Q := by simp [Q]
  have h1 : modulusBinaryGram 1 = 1 := by
    have hN' : openNumerators 1 = {0} := by decide
    norm_num [modulusBinaryGram,hN',oddOrbitLimit_one]
  have hMatch : (∑ q ∈ Q,modulusBinaryGram q) = ∑ q ∈ Q,modulusLinearGram q := by
    apply sum_congr rfl
    intro q hq
    obtain ⟨hI,hP⟩ := mem_filter.mp hq
    exact modulusBinaryGram_matches q (mem_Icc.mp hI).1 hP.1
  have hHead := odd_binary_gram_head_le H
  rw [oddGramMoment_one_one,oddSquarefreeDenominators_insert hH,sum_insert hN,h1,hMatch] at hHead
  have hC := Goldbach.lk_twin_of.2.1
  have hC' := Goldbach.lk_twin_of.2.2.1
  have hSigma := Goldbach.lk_order_sum_of.2
  have hProd : C₂*sigma ≤ (6602/10000:ℝ)*(1952/1000) :=
    (mul_le_mul_of_nonneg_left hSigma.le (by linarith only [hC])).trans
      (mul_le_mul_of_nonneg_right hC'.le (by norm_num))
  change (∑ q ∈ Q,modulusLinearGram q) ≤ _
  linarith only [hHead,hProd]

noncomputable def actualModulusJointGram (q : ℕ) : ℝ :=
  ∑ a ∈ openNumerators q,(1/(q.totient:ℝ)^2)*jointNorm (oddOrbitLimit q a)

private theorem actualModulusJointGram_matches (q : ℕ) (hq : 1 < q) (ho : Odd q) :
    actualModulusJointGram q = modulusJointGram q := by
  unfold actualModulusJointGram jointNorm modulusJointGram modulusGramEnergy
    openNumerators reducedNumerators
  simp only [Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [oddOrbitLimit_eq_dyadicGramMean (by omega) ho]
  ring

theorem actual_joint_gram_head_le (H : ℕ) (hH : 255 ≤ H) :
    (∑ q ∈ oddSquarefreeDenominators H,actualModulusJointGram q) ≤ 85/32+1/4 := by
  let Q := (Icc 2 H).filter (fun q => Odd q ∧ Squarefree q)
  have hOne : actualModulusJointGram 1 = 85/32 := by
    have hN : openNumerators 1 = {0} := by decide
    norm_num [actualModulusJointGram,hN,oddOrbitLimit_one,jointNorm,signedQuadratic,signedCubic,
      Complex.norm_real,← Complex.ofReal_div]
  have hNot : 1 ∉ Q := by simp [Q]
  have hQ : oddSquarefreeDenominators H = insert 1 Q :=
    oddSquarefreeDenominators_insert (by omega)
  have hsum : (∑ q ∈ Q,actualModulusJointGram q) = ∑ q ∈ Q,modulusJointGram q := by
    apply Finset.sum_congr rfl
    intro q hq
    obtain ⟨hI,hP⟩ := mem_filter.mp hq
    exact actualModulusJointGram_matches q (mem_Icc.mp hI).1 hP.1
  rw [hQ,sum_insert hNot,hOne,hsum]
  have h := joint_squarefree_prefix_bound_param H hH _ (verified_linear_gram_prefix H (by omega))
  linarith only [h]

theorem actual_joint_gram_eq_moments (H : ℕ) :
    (∑ q ∈ oddSquarefreeDenominators H, actualModulusJointGram q) =
      ∑ k : Fin 6, jointMomentWeights k *
        oddGramMoment H (jointMomentPowers k).1 (jointMomentPowers k).2 := by
  simp only [actualModulusJointGram,oddGramMoment,jointNorm_eq_moments,Finset.mul_sum]
  rw [show (∑ q ∈ oddSquarefreeDenominators H,
      ∑ a ∈ openNumerators q,∑ k : Fin 6,(1/(q.totient:ℝ)^2)*
        (jointMomentWeights k*GoldbachLiLiuMixedResidual.moment (jointMomentPowers k).1 (jointMomentPowers k).2
          (oddOrbitLimit q a))) = _ from Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro a _
  ring

end GoldbachLinnikResearch

end

section

open Finset Filter
open scoped Topology

namespace GoldbachLinnikResearch

open Goldbach Goldbach.Linnik GoldbachLiLiuZeroGap

noncomputable def zeroMomentWeight (L i j : ℕ) : ℝ :=
  ((zeroPairs L i j).card:ℝ)/(L:ℝ)^(i+j)

noncomputable def modelDiagonal (X : ℕ) : ℝ :=
  selbergG (Q₀ X) * ∑ k : Fin 6, jointMomentWeights k *
    zeroMomentWeight (ell (Y X)) (jointMomentPowers k).1 (jointMomentPowers k).2

private theorem higher_zeroMoment_scaled_vanishes {i j : ℕ} (hi : i ≤ 4) (hj : j ≤ 4)
    (hM : 2 ≤ max i j) :
    Tendsto (fun L : ℕ => (L:ℝ)*zeroMomentWeight L i j) atTop (𝓝 0) := by
  have hlim : Tendsto (fun L : ℕ => (576:ℝ)/(L:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply squeeze_zero' (Eventually.of_forall fun L => by unfold zeroMomentWeight; positivity) _ hlim
  filter_upwards [eventually_ge_atTop (1:ℕ)] with L hL
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hL₀ : (0:ℝ) < L := by linarith
  have hCard : ((zeroPairs L i j).card : ℝ) ≤ 576*(L:ℝ)^(min i j) := by
    exact_mod_cast (zeroPairs_bound (L:=L) hi hj)
  have hAdd : i+j = min i j+max i j := (min_add_max i j).symm
  have hPow : (L:ℝ)^2 ≤ (L:ℝ)^(max i j) := pow_le_pow_right₀ hL1 hM
  unfold zeroMomentWeight
  calc
    _ ≤ (L:ℝ)*(576*(L:ℝ)^(min i j)/(L:ℝ)^(i+j)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hCard (by positivity)) hL₀.le
    _ = (576*(L:ℝ))/(L:ℝ)^(max i j) := by
      rw [hAdd,pow_add]
      field_simp
    _ ≤ (576*(L:ℝ))/(L:ℝ)^2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hPow
    _ = _ := by field_simp

private theorem scaled_diagonal_sum_tendsto :
    Tendsto (fun L : ℕ => (L:ℝ) * ∑ k : Fin 6, jointMomentWeights k *
      zeroMomentWeight L (jointMomentPowers k).1 (jointMomentPowers k).2) atTop (𝓝 (1/32:ℝ)) := by
  let T (L : ℕ) (k : Fin 6) :=
    jointMomentWeights k*((L:ℝ)*zeroMomentWeight L (jointMomentPowers k).1 (jointMomentPowers k).2)
  let V (k : Fin 6) : ℝ := if k=0 then 1/32 else 0
  have hv (k : Fin 6) : Tendsto (fun L => T L k) atTop (𝓝 (V k)) := by
    by_cases hk : k=0
    · subst k
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (1:ℕ)] with L hL
      have hL₀ : (L:ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
      change (1/32:ℝ) = (1/32)*((L:ℝ)*(((zeroPairs L 1 1).card:ℝ)/(L:ℝ)^2))
      rw [zeroPairs_one_one]
      field_simp
    · obtain ⟨_,hi,_,hj,hM⟩ := jointMomentPowers_ranges k
      simpa only [V,ite_eq_right hk,mul_zero] using
        (higher_zeroMoment_scaled_vanishes (hi.trans (by decide)) (hj.trans (by decide)) (hM hk)).const_mul
          (jointMomentWeights k)
  have hV : (∑ k : Fin 6,V k) = 1/32 := by simp [V]
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin 6)) (fun k _ => hv k)
  rw [hV] at h
  convert h using 1
  funext L
  rw [Finset.mul_sum]
  exact sum_congr rfl (fun _ _ => by unfold T; ring)

theorem modelDiagonal_tendsto :
    Tendsto modelDiagonal atTop (𝓝 ((1/32:ℝ)*Real.log 2/3)) := by
  have h := model_diagonal_scaled_tendsto.mul
    (scaled_diagonal_sum_tendsto.comp exponentCutoff_tendsto)
  have ht : Tendsto (fun X => (selbergG (Q₀ X)/(ell (Y X):ℝ)) *
      ((ell (Y X):ℝ)*∑ k : Fin 6, jointMomentWeights k *
        zeroMomentWeight (ell (Y X)) (jointMomentPowers k).1 (jointMomentPowers k).2))
      atTop (𝓝 ((1/32:ℝ)*Real.log 2/3)) := by
    simpa only [Function.comp_apply,show (Real.log 2/3)*(1/32:ℝ) = (1/32)*Real.log 2/3 by ring] using h
  refine ht.congr' ?_
  filter_upwards [exponentCutoff_tendsto.eventually_ge_atTop 1] with X hX
  have he : (ell (Y X):ℝ) ≠ 0 := by exact_mod_cast (show ell (Y X) ≠ 0 by omega)
  unfold modelDiagonal
  field_simp

end GoldbachLinnikResearch

end

section

open Finset Filter
open scoped Topology

namespace GoldbachLinnikResearch

open Goldbach Goldbach.Linnik GoldbachLiLiuFourier
open GoldbachLiLiuCanonicalPrefix GoldbachLiLiuWeightedCongruence

noncomputable def modelOffDiagonal (X : ℕ) : ℝ :=
  ∑ k : Fin 6, jointMomentWeights k *
    offDiagonalMoment (ell (Y X)) (jointMomentPowers k).1 (jointMomentPowers k).2
      (fun h => ModelCount.sing (Q₀ X) h.natAbs)

private theorem pairedLimit_for_joint_moment (k : Fin 6) (H : ℕ) :
    Tendsto (fun X => offDiagonalMoment (ell (Y X))
      (jointMomentPowers k).1 (jointMomentPowers k).2
      (fun h => (∑ q ∈ pairedDenominators H,ramanujanCoefficient q h).re))
      atTop (𝓝 (2*oddGramMoment H (jointMomentPowers k).1 (jointMomentPowers k).2)) := by
  obtain ⟨hi,hi',_,hj',_⟩ := jointMomentPowers_ranges k
  exact (pairedGramMoment_tendsto H (hi'.trans (by decide)) (hj'.trans (by decide))
    (Nat.succ_le_iff.mp hi)).comp exponentCutoff_tendsto

/-- The product of the finite Ramanujan model and the six signed moments
has the same off-diagonal limit as the odd-modulus Gram head, doubled
for its even partners. -/
theorem modelOffDiagonal_eventually_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, modelOffDiagonal X ≤ 2*(85/32+1/4)+ε := by
  let δ := ε/16
  have hδ : 0 < δ := by positivity
  have hTail (k : Fin 6) :=
    model_head_close (jointMomentPowers k).1 (jointMomentPowers k).2
      ((jointMomentPowers_ranges k).2.1.trans (by decide))
      ((jointMomentPowers_ranges k).2.2.2.1.trans (by decide))
      (Nat.succ_le_iff.mp (jointMomentPowers_ranges k).1) hδ
  choose H₀ hH₀ using hTail
  let H := max 255 ((Finset.univ : Finset (Fin 6)).sup H₀)
  have hH (k : Fin 6) : H₀ k ≤ H :=
    (Finset.le_sup (f := H₀) (Finset.mem_univ k)).trans (le_max_right _ _)
  have hAll := eventually_all.mpr (fun k : Fin 6 => hH₀ k H (hH k))
  have hConverges := eventually_all.mpr (fun k : Fin 6 =>
    (Metric.tendsto_nhds.mp (pairedLimit_for_joint_moment k H)) δ hδ)
  filter_upwards [hAll,hConverges] with X hClose hLimit
  let l := ell (Y X)
  let B := pairedDenominators H
  let U (k : Fin 6) := offDiagonalMoment l (jointMomentPowers k).1 (jointMomentPowers k).2
    (fun h => ModelCount.sing (Q₀ X) h.natAbs)
  let V (k : Fin 6) := 2*oddGramMoment H (jointMomentPowers k).1 (jointMomentPowers k).2
  have hu (k : Fin 6) : |U k-V k| ≤ 2*δ := by
    let D := offDiagonalMoment l (jointMomentPowers k).1 (jointMomentPowers k).2
      (fun h => (∑ q ∈ B,ramanujanCoefficient q h).re)
    have hU : |U k-D| ≤ δ := hClose k
    have hV : |D-V k| ≤ δ := by
      have h := (hLimit k).le
      rw [Real.dist_eq] at h
      exact h
    exact (abs_sub_le (U k) D (V k)).trans (by linarith only [hU,hV])
  have hs := calc
    (∑ k : Fin 6, jointMomentWeights k*(U k-V k)) ≤
        ∑ k : Fin 6, |jointMomentWeights k*(U k-V k)| :=
      sum_le_sum fun k _ => le_abs_self _
    _ ≤ ∑ k : Fin 6, |jointMomentWeights k| *(2*δ) := by
      apply sum_le_sum
      intro k _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hu k) (abs_nonneg _)
    _ ≤ ε := by
      rw [← Finset.sum_mul]
      have h := mul_le_mul_of_nonneg_right jointMomentWeights_abs_le
        (show 0 ≤ 2*δ by positivity)
      dsimp only [δ] at h ⊢
      linarith only [h]
  have hGram := actual_joint_gram_head_le H (le_max_left _ _)
  rw [actual_joint_gram_eq_moments] at hGram
  have hVsum : (∑ k : Fin 6, jointMomentWeights k*V k) =
      2*(∑ k : Fin 6, jointMomentWeights k *
        oddGramMoment H (jointMomentPowers k).1 (jointMomentPowers k).2) := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    unfold V
    ring
  simp only [mul_sub,sum_sub_distrib,hVsum] at hs
  change (∑ k : Fin 6, jointMomentWeights k*U k) ≤ _
  linarith only [hs,hGram]

end GoldbachLinnikResearch

end

section

open Finset Filter MeasureTheory
open scoped Topology

namespace GoldbachLinnikResearch

open Goldbach Goldbach.Linnik Goldbach.Linnik5 GoldbachLiLiuFourier
open GoldbachLiLiuMixedResidual GoldbachLiLiuWeightedCongruence GoldbachLiLiuZeroGap

private noncomputable def fullMoment (L i j : ℕ) (C : ℤ → ℝ) : ℝ :=
  (∑ p : TuplePair L i j,C (-gap p))/(L:ℝ)^(i+j)

private theorem fullMoment_sub (L i j : ℕ) (C D : ℤ → ℝ) :
    fullMoment L i j (fun h => C h-D h) = fullMoment L i j C-fullMoment L i j D := by
  simp only [fullMoment,Finset.sum_sub_distrib,sub_div]

private theorem fullMoment_scale (L i j : ℕ) (c : ℝ) (C : ℤ → ℝ) :
    fullMoment L i j (fun h => c*C h) = c*fullMoment L i j C := by
  simp only [fullMoment,← Finset.mul_sum,mul_div_assoc]

private theorem fullMoment_split (L i j : ℕ) (C : ℤ → ℝ) :
    fullMoment L i j C = zeroMomentWeight L i j*C 0+offDiagonalMoment L i j C := by
  have hZ : (Finset.univ : Finset (TuplePair L i j)).filter (fun p => gap p = 0) =
      zeroPairs L i j := by
    ext p
    have hp : gap p=0 ↔ total p.1=total p.2 := by unfold gap; omega
    simp only [zeroPairs,mem_filter,mem_univ,true_and,hp]
  have hS := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (TuplePair L i j))
    (fun p => gap p=0) (fun p => C (-gap p))
  rw [hZ] at hS
  have hD : (∑ p ∈ zeroPairs L i j,C (-gap p)) = ((zeroPairs L i j).card:ℝ)*C 0 := by
    calc
      _ = ∑ _p ∈ zeroPairs L i j,C 0 := by
        apply sum_congr rfl
        intro p hp
        have hz := (mem_filter.mp (hZ ▸ hp)).2
        rw [hz,neg_zero]
      _ = _ := by simp
  rw [fullMoment,← hS,hD,add_div,zeroMomentWeight,offDiagonalMoment]
  ring

private theorem fullMoment_abs_le {L i j : ℕ} {C : ℤ → ℝ} {E : ℝ}
    (hL : 0 < L) (hi : i ≤ 4) (hj : j ≤ 4)
    (hE : ∀ k : ℤ, k.natAbs ≤ 4*2^L → |C k| ≤ E) :
    |fullMoment L i j C| ≤ E := by
  unfold fullMoment
  have hPow : 0 < (L:ℝ)^(i+j) := by positivity
  rw [abs_div,abs_of_pos hPow]
  apply (div_le_iff₀ hPow).mpr
  calc
    _ ≤ ∑ p : TuplePair L i j, |C (-gap p)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : TuplePair L i j,E := by
      refine sum_le_sum fun p _ => hE _ ?_
      rw [Int.natAbs_neg]
      exact gap_le hi hj p
    _ = _ := by
      simp [TuplePair,Fintype.card_prod,pow_add,mul_comm]

private theorem phase_eq_droll (t : ℝ) : GoldbachLiLiuFourier.phase t = Goldbach.e t := by
  unfold GoldbachLiLiuFourier.phase Goldbach.e
  congr 1
  push_cast
  rfl

private theorem jointIntegral_as_moments (X : ℕ) {V : ℝ → ℂ} (hV : Continuous V) :
    jointIntegral X V = ∑ k : Fin 6, jointMomentWeights k *
      fullMoment (ell (Y X)) (jointMomentPowers k).1 (jointMomentPowers k).2
        (centeredFourierCorrelation V) := by
  let l := ell (Y X)
  let f (t : ℝ) := ‖V t‖^2
  let z (t : ℝ) := zMean l t
  let g (k : Fin 6) (t : ℝ) :=
    f t*GoldbachLiLiuMixedResidual.moment (jointMomentPowers k).1 (jointMomentPowers k).2 (z t)
  have hF : Continuous f := hV.norm.pow 2
  have hZ := Goldbach.LinnikAssembly.continuous_zMean l
  have hG (k : Fin 6) : Integrable (g k) haar := by
    apply Goldbach.LinnikAssembly.integrable_haar_real
    refine hF.mul ?_
    unfold GoldbachLiLiuMixedResidual.moment
    exact Complex.continuous_re.comp ((hZ.pow _).mul ((Complex.continuous_conj.comp hZ).pow _))
  have hMain (k : Fin 6) : (∫ t, g k t ∂haar) =
      fullMoment l (jointMomentPowers k).1 (jointMomentPowers k).2 (centeredFourierCorrelation V) := by
    have hFI : IntegrableOn f circle := Goldbach.LinnikAssembly.integrable_haar_real hF
    have hC : realCorrelation f circle = centeredFourierCorrelation V := by
      funext h
      unfold realCorrelation centeredFourierCorrelation haar f
      simp only [phase_eq_droll]
    unfold g z
    simp_rw [droll_zMean_eq_dyadic]
    change (∫ t in circle, f t*GoldbachLiLiuMixedResidual.moment _ _ _) = _
    rw [integrate_normalized_moment hFI,hC,fullMoment_split,offDiagonalMoment,zeroMomentWeight,add_div]
    ring
  change (∫ t,f t*jointNorm (z t) ∂haar) = _
  simp_rw [jointNorm_eq_moments,Finset.mul_sum,show ∀ t k,
    f t*(jointMomentWeights k*GoldbachLiLiuMixedResidual.moment (jointMomentPowers k).1 (jointMomentPowers k).2 (z t)) =
      jointMomentWeights k*g k t by intro t k; unfold g; ring]
  rw [integral_finsetSum _ (fun k _ => (hG k).const_mul _)]
  apply sum_congr rfl
  intro k _
  rw [integral_const_mul,hMain]

private theorem joint_model_replacement_eventually (hGRH : DirichletLZerosOnLine)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      jointIntegral X (S X)-jointIntegral X (F X) ≤
        (Y X : ℝ)*(modelDiagonal X+modelOffDiagonal X+ε) := by
  have h := short_shift_joint_centering_eventually hGRH (show 0 < ε/8 by positivity)
  filter_upwards [h,exponentCutoff_tendsto.eventually_ge_atTop 1] with X hX hL
  let l := ell (Y X)
  let g (k : ℤ) := ModelCount.sing (Q₀ X) k.natAbs
  let C := centeredFourierCorrelation (S X)
  let D := centeredFourierCorrelation (F X)
  let E (k : ℤ) := C k-D k-(Y X : ℝ)*g k
  have hD₀ : g 0 = selbergG (Q₀ X) := ModelCount.sing_zero _
  have hEst := calc
    (∑ k : Fin 6,jointMomentWeights k*
        fullMoment l (jointMomentPowers k).1 (jointMomentPowers k).2 E) ≤
      ∑ k : Fin 6, |jointMomentWeights k| *(ε/8*(Y X : ℝ)) := by
        apply sum_le_sum
        intro k _
        obtain ⟨_,hi,_,hj,_⟩ := jointMomentPowers_ranges k
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (fullMoment_abs_le hL (hi.trans (by decide)) (hj.trans (by decide)) hX) (abs_nonneg _)
    _ ≤ ε*(Y X : ℝ) := by
      rw [← Finset.sum_mul]
      have hW := mul_le_mul_of_nonneg_right jointMomentWeights_abs_le
        (show 0 ≤ ε/8*(Y X:ℝ) by positivity)
      linarith only [hW]
  have hModel : (∑ k : Fin 6, jointMomentWeights k*
      fullMoment l (jointMomentPowers k).1 (jointMomentPowers k).2 g) =
      modelDiagonal X+modelOffDiagonal X := by
    simp only [fullMoment_split,mul_add,Finset.sum_add_distrib,hD₀,modelDiagonal,modelOffDiagonal]
    rw [Finset.mul_sum]
    congr 1
    exact sum_congr rfl (fun _ _ => by ring)
  simp only [E,fullMoment_sub,fullMoment_scale,mul_sub,sum_sub_distrib] at hEst
  have hFactor : (∑ k : Fin 6,jointMomentWeights k*((Y X : ℝ)*
      fullMoment l (jointMomentPowers k).1 (jointMomentPowers k).2 g)) =
      (Y X : ℝ)*(modelDiagonal X+modelOffDiagonal X) := by
    rw [← hModel,Finset.mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [hFactor] at hEst
  rw [jointIntegral_as_moments (V:=S X) X
      (Goldbach.LinnikAssembly.continuous_expSum _ _),
    jointIntegral_as_moments (V:=F X) X
      (Goldbach.LinnikAssembly.continuous_expSum _ _)]
  change (∑ k : Fin 6,_*fullMoment l _ _ C)-(∑ k : Fin 6,_*fullMoment l _ _ D) ≤ _
  nlinarith only [hEst]

private theorem pairConstant5_le :
    pairConstant5 ≤ (2/3:ℝ)*(694/1000)+6*(6602/10000)*(1952/1000) := by
  obtain ⟨_,hC₂lo,hC₂hi,hlog⟩ := lk_twin_of
  have hσ := lk_order_sum_of.2
  have hProd : C₂*sigma ≤ (6602/10000:ℝ)*(1952/1000) :=
    (mul_le_mul_of_nonneg_left hσ.le (by linarith only [hC₂lo])).trans
      (mul_le_mul_of_nonneg_right hC₂hi.le (by norm_num))
  unfold pairConstant5 selbergCs selbergC₁
  linarith only [hProd,hlog]

/-- The two signed moments for the full Mangoldt sum have a uniform
strict margin below that needed for the support-surplus lemma. -/
theorem joint_mangoldt_energy_eventually (hGRH : DirichletLZerosOnLine) :
    ∀ᶠ X : ℕ in atTop, jointIntegral X (S X) ≤ (49/10:ℝ)*(2*(Y X : ℝ)) := by
  let δ : ℝ := 1/1000
  have hd : 0 < δ := by norm_num [δ]
  have hDiag := modelDiagonal_tendsto.eventually_le_const
    (show (1/32:ℝ)*Real.log 2/3 < (1/32)*(694/1000)/3+δ from
      by linarith only [lk_twin_of.2.2.2,hd])
  filter_upwards [joint_residual_eventually hGRH hd,joint_model_replacement_eventually hGRH hd,
    modelOffDiagonal_eventually_le hd,hDiag] with X hF hSF hOff hZero
  have hY : 0 ≤ (Y X:ℝ) := Nat.cast_nonneg _
  have hNum : (47/100:ℝ)*pairConstant5+δ+
      ((1/32)*(694/1000)/3+δ+(2*(85/32+1/4)+δ)+δ) ≤ (49/10)*2 := by
    dsimp only [δ]
    linarith only [pairConstant5_le]
  have hB : modelDiagonal X+modelOffDiagonal X+δ ≤
      (1/32)*(694/1000)/3+δ+(2*(85/32+1/4)+δ)+δ := by linarith only [hZero,hOff]
  have hParts := hSF.trans (mul_le_mul_of_nonneg_left hB hY)
  have hFinal := mul_le_mul_of_nonneg_right hNum hY
  nlinarith only [hF,hParts,hFinal]

end GoldbachLinnikResearch

end

section

open Finset Filter Asymptotics
open scoped BigOperators Classical

namespace LinnikSupportResearch

/-- Give the two supports separate labels, so an integer may contribute
to both exactly as in the frozen support-surplus inequality. -/
theorem mass_sq_le_card_sum_mul_energy {α : Type*} (U A B : Finset α)
    (hA : A ⊆ U) (hB : B ⊆ U) (f g : α → ℝ)
    (hf : ∀ n ∈ U, f n ≠ 0 → n ∈ A) (hg : ∀ n ∈ U, g n ≠ 0 → n ∈ B) :
    ((∑ n ∈ U, f n) + ∑ n ∈ U, g n) ^ 2 ≤
      ((A.card : ℝ) + B.card) * ((∑ n ∈ U, (f n) ^ 2) + ∑ n ∈ U, (g n) ^ 2) := by
  classical
  let S := A.disjSum B
  let w : α ⊕ α → ℝ := Sum.elim f g
  have hmassA : (∑ n ∈ A, f n) = ∑ n ∈ U, f n :=
    sum_subset hA fun n hn hnot => not_ne_iff.mp (fun h => hnot (hf n hn h))
  have hmassB : (∑ n ∈ B, g n) = ∑ n ∈ U, g n :=
    sum_subset hB fun n hn hnot => not_ne_iff.mp (fun h => hnot (hg n hn h))
  have hCS : ((∑ n ∈ A, f n) + ∑ n ∈ B, g n) ^ 2 ≤
      ((A.card : ℝ) + B.card) * ((∑ n ∈ A, f n ^ 2) + ∑ n ∈ B, g n ^ 2) := by
    simpa [S, w, Finset.sum_disjSum] using
      (Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) w)
  have hEA : (∑ n ∈ A, f n ^ 2) ≤ ∑ n ∈ U, f n ^ 2 :=
    sum_le_sum_of_subset_of_nonneg hA fun _ _ _ => sq_nonneg _
  have hEB : (∑ n ∈ B, g n ^ 2) ≤ ∑ n ∈ U, g n ^ 2 :=
    sum_le_sum_of_subset_of_nonneg hB fun _ _ _ => sq_nonneg _
  rw [hmassA, hmassB] at hCS
  exact hCS.trans (mul_le_mul_of_nonneg_left (add_le_add hEA hEB) (by positivity))

def onePrimePowers (k n : ℕ) : Prop :=
  ∃ (p : ℕ) (e : Fin k → ℕ), Nat.Prime p ∧ n = p + ∑ i, 2 ^ (e i + 1)

def oddTargets (N : ℕ) : Finset ℕ := (Ioo 0 N).filter Odd

theorem oddTargets_card {N : ℕ} : (oddTargets N).card = N / 2 := by
  rw [← card_range (N / 2)]
  symm
  refine card_bij (fun j _ => 2 * j + 1) ?_ ?_ ?_
  · intro j hj
    have hj' := mem_range.mp hj
    refine mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, ?_⟩, ⟨j, rfl⟩⟩
    omega
  · intro j _ k _ h
    omega
  · intro n hn
    obtain ⟨hnI, hnO⟩ := mem_filter.mp hn
    obtain ⟨hn0, hnN⟩ := mem_Ioo.mp hnI
    obtain ⟨j, hj⟩ := hnO
    exact ⟨j, mem_range.mpr (by omega), by omega⟩

/-- Ordered shifts with positive exponents. The weight can be a clipped
prime-log weight without any change in the support argument. -/
noncomputable def shiftMass (w : ℕ → ℝ) (L k n : ℕ) : ℝ :=
  ∑ e : Fin k → Fin L, w (n - ∑ i : Fin k, 2 ^ ((e i : ℕ) + 1))

private theorem shiftMass_nonneg (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (L k n : ℕ) :
    0 ≤ shiftMass w L k n := sum_nonneg fun _ _ => hw _

theorem onePrimePowers_of_shiftMass_pos (w : ℕ → ℝ)
    (hw : ∀ n, w n ≠ 0 → Nat.Prime n) {L k n : ℕ} (h : 0 < shiftMass w L k n) :
    onePrimePowers k n := by
  classical
  by_contra hNo
  have hZero (e : Fin k → Fin L) :
      w (n - ∑ i : Fin k, 2 ^ ((e i : ℕ) + 1)) = 0 := by
    by_contra hne
    let s := ∑ i : Fin k, (2 : ℕ) ^ ((e i : ℕ) + 1)
    have hp : Nat.Prime (n - s) := hw _ hne
    have hs : s ≤ n := by
      by_contra! hlt
      have hzero : n - s = 0 := Nat.sub_eq_zero_of_le hlt.le
      rw [hzero] at hp
      exact Nat.not_prime_zero hp
    exact hNo ⟨n - s, fun i => (e i : ℕ), hp, (Nat.sub_add_cancel hs).symm⟩
  have hz : shiftMass w L k n = 0 := by simp [shiftMass, hZero]
  linarith only [h, hz]

noncomputable def twiceWeight (w : ℕ → ℝ) (L n : ℕ) : ℝ :=
  (L : ℝ) * max 0 (shiftMass w L 2 n - (L : ℝ) / 8 * shiftMass w L 1 n)

noncomputable def thriceWeight (w : ℕ → ℝ) (L n : ℕ) : ℝ :=
  2 * max 0 (shiftMass w L 3 n - (L : ℝ) / 4 * shiftMass w L 2 n
    - (L : ℝ) ^ 2 / 16 * shiftMass w L 1 n)

private theorem twiceWeight_supported (w : ℕ → ℝ) (hw₀ : ∀ n, 0 ≤ w n)
    (hw : ∀ n, w n ≠ 0 → Nat.Prime n) {L n : ℕ}
    (hne : twiceWeight w L n ≠ 0) : onePrimePowers 2 n := by
  apply onePrimePowers_of_shiftMass_pos w hw (L := L)
  by_contra! hn
  have hb : shiftMass w L 2 n - (L : ℝ) / 8 * shiftMass w L 1 n ≤ 0 := by
    exact sub_nonpos.mpr (hn.trans (mul_nonneg (by positivity)
      (shiftMass_nonneg w hw₀ L 1 n)))
  exact hne (by simp [twiceWeight, max_eq_left hb])

private theorem thriceWeight_supported (w : ℕ → ℝ) (hw₀ : ∀ n, 0 ≤ w n)
    (hw : ∀ n, w n ≠ 0 → Nat.Prime n) {L n : ℕ}
    (hne : thriceWeight w L n ≠ 0) : onePrimePowers 3 n := by
  apply onePrimePowers_of_shiftMass_pos w hw (L := L)
  by_contra! hn
  have h2 := mul_nonneg (show 0 ≤ (L : ℝ) / 4 by positivity) (shiftMass_nonneg w hw₀ L 2 n)
  have h1 := mul_nonneg (show 0 ≤ (L : ℝ) ^ 2 / 16 by positivity) (shiftMass_nonneg w hw₀ L 1 n)
  have hb : shiftMass w L 3 n - (L : ℝ) / 4 * shiftMass w L 2 n
      - (L : ℝ) ^ 2 / 16 * shiftMass w L 1 n ≤ 0 := by linarith only [hn, h2, h1]
  exact hne (by simp [thriceWeight, max_eq_left hb])

set_option maxHeartbeats 1000000 in
/-- The weighted budgets from Li–Liu imply a fixed surplus in the
sum of support cardinalities, before reflecting either support. -/
theorem surplus_of_weighted_budgets {N L : ℕ} (hN : 0 < N) (hEven : Even N) (hL : 0 < L)
    (w : ℕ → ℝ) (hw₀ : ∀ n, 0 ≤ w n) (hw : ∀ n, w n ≠ 0 → Nat.Prime n)
    (hMass : (9 / 4 - 1 / 2000 : ℝ) * (N : ℝ) * (L : ℝ) ^ 3 ≤
      (∑ n ∈ oddTargets N, twiceWeight w L n) + ∑ n ∈ oddTargets N, thriceWeight w L n)
    (hEnergy :
      (∑ n ∈ oddTargets N, (twiceWeight w L n) ^ 2) +
        ∑ n ∈ oddTargets N, (thriceWeight w L n) ^ 2 ≤
      (809 / 160 + 1 / 10000 : ℝ) * (2 * (N : ℝ)) * (L : ℝ) ^ 6) :
    (1 + 1 / 2000 : ℝ) * ((oddTargets N).card : ℝ) ≤
      (((oddTargets N).filter (onePrimePowers 2)).card : ℝ) +
        (((oddTargets N).filter (onePrimePowers 3)).card : ℝ) := by
  classical
  let U := oddTargets N
  let A := U.filter (onePrimePowers 2)
  let B := U.filter (onePrimePowers 3)
  let cardSum : ℝ := (A.card : ℝ) + B.card
  let scale : ℝ := (N : ℝ) * (L : ℝ) ^ 3
  let energy : ℝ := (809 / 160 + 1 / 10000 : ℝ) * (2 * (N : ℝ)) * (L : ℝ) ^ 6
  have hscale : 0 < scale := by dsimp [scale]; positivity
  have henergy : 0 < energy := by dsimp [energy]; positivity
  have hU : (U.card : ℝ) = (N : ℝ) / 2 := by
    rw [show U.card = N / 2 from oddTargets_card]
    have hc : (N / 2) * 2 = N := by
      obtain ⟨k, h⟩ := hEven
      omega
    have hc' : ((N / 2 : ℕ) : ℝ) * 2 = (N : ℝ) := by exact_mod_cast hc
    linarith
  have hCS := mass_sq_le_card_sum_mul_energy U A B (filter_subset _ _) (filter_subset _ _)
    (twiceWeight w L) (thriceWeight w L)
    (fun n hn hn' => mem_filter.mpr ⟨hn, twiceWeight_supported w hw₀ hw hn'⟩)
    (fun n hn hn' => mem_filter.mpr ⟨hn, thriceWeight_supported w hw₀ hw hn'⟩)
  have hscaleMass : 0 ≤ (9 / 4 - 1 / 2000 : ℝ) * scale :=
    mul_nonneg (by norm_num) hscale.le
  have hcards : 0 ≤ cardSum := by dsimp [cardSum]; positivity
  have hsq : ((9 / 4 - 1 / 2000 : ℝ) * scale) ^ 2 ≤ cardSum * energy := by
    calc
      _ ≤ ((∑ n ∈ U, twiceWeight w L n) + ∑ n ∈ U, thriceWeight w L n) ^ 2 :=
        pow_le_pow_left₀ hscaleMass (by simpa only [scale, mul_assoc] using hMass) 2
      _ ≤ _ := hCS.trans (mul_le_mul_of_nonneg_left hEnergy hcards)
  have hc : (1 + 1 / 2000 : ℝ) * (N : ℝ) / 2 * energy ≤
      ((9 / 4 - 1 / 2000 : ℝ) * scale) ^ 2 := by
    calc
      _ = ((1 + 1 / 2000) * (809 / 160 + 1 / 10000) : ℝ) * scale ^ 2 := by
        dsimp [energy, scale]
        ring
      _ ≤ ((9 / 4 - 1 / 2000 : ℝ) ^ 2) * scale ^ 2 :=
        mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      _ = _ := by ring
  have hd := le_of_mul_le_mul_right (hc.trans hsq) henergy
  change (1 + 1 / 2000 : ℝ) * (U.card : ℝ) ≤ cardSum
  rw [hU]
  simpa only [mul_div_assoc] using hd

private theorem sum_odd_shift (w : ℕ → ℝ) (hw : w 0 = 0) {N s : ℕ} (hs : Even s) :
    (∑ n ∈ oddTargets N, w (n - s)) = ∑ p ∈ oddTargets (N - s), w p := by
  classical
  let V := (oddTargets N).filter (fun n => s ≤ n)
  have hv : (∑ n ∈ V, w (n - s)) = ∑ n ∈ oddTargets N, w (n - s) := by
    apply sum_subset (filter_subset _ _)
    intro n hn hnV
    have h : ¬ s ≤ n := fun hle => hnV (mem_filter.mpr ⟨hn, hle⟩)
    rw [Nat.sub_eq_zero_of_le (by omega : n ≤ s), hw]
  rw [← hv]
  symm
  obtain ⟨s0, hs0⟩ := hs
  refine sum_bij (fun p _ => p + s) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hpI, hpOdd⟩ := mem_filter.mp hp
    obtain ⟨hp0, hpN⟩ := mem_Ioo.mp hpI
    obtain ⟨p0, hp0'⟩ := hpOdd
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
    exact ⟨p0 + s0, by omega⟩
  · intro p _ q _ h
    omega
  · intro n hn
    obtain ⟨hnU, hsn⟩ := mem_filter.mp hn
    obtain ⟨hnI, hnO⟩ := mem_filter.mp hnU
    obtain ⟨hn0, hnN⟩ := mem_Ioo.mp hnI
    obtain ⟨n0, hn0'⟩ := hnO
    refine ⟨n - s, mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
    exact ⟨n0 - s0, by omega⟩
  · intro p _
    congr 1
    omega

private theorem shift_even_le {k L : ℕ} (e : Fin k → Fin L) :
    Even (∑ i : Fin k, (2 : ℕ) ^ ((e i : ℕ) + 1)) ∧
      (∑ i : Fin k, (2 : ℕ) ^ ((e i : ℕ) + 1)) ≤ k * 2 ^ L := by
  constructor
  · refine ⟨∑ i : Fin k, (2 : ℕ) ^ (e i : ℕ), ?_⟩
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [pow_succ, mul_two]
  · calc
      _ ≤ ∑ _i : Fin k, (2 : ℕ) ^ L :=
        sum_le_sum fun i _ => Nat.pow_le_pow_right (by decide) (e i).isLt
      _ = _ := by simp

theorem sum_shiftMass_eq_odd_prefixes (w : ℕ → ℝ) (hw : w 0 = 0) (N L k : ℕ) :
    (∑ n ∈ oddTargets N, shiftMass w L k n) =
      ∑ e : Fin k → Fin L, ∑ p ∈ oddTargets (N - ∑ i : Fin k, 2 ^ ((e i : ℕ) + 1)), w p := by
  unfold shiftMass
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  exact sum_odd_shift w hw (shift_even_le e).1

set_option maxHeartbeats 1000000 in
/-- Two bounds on the prime-log sums suffice for the combined first moment.
All exponent tuples use the same two endpoints, even when powers repeat. -/
theorem weighted_mass_of_odd_prefix_bounds (N L : ℕ) (w : ℕ → ℝ)
    (hw₀ : ∀ n, 0 ≤ w n) (hw0 : w 0 = 0)
    (hLower : (9999 / 10000 : ℝ) * (N : ℝ) ≤ ∑ p ∈ oddTargets (N - 3 * 2^L), w p)
    (hUpper : (∑ p ∈ oddTargets N, w p) ≤ (10001 / 10000 : ℝ) * (N : ℝ)) :
    (9 / 4 - 1 / 2000 : ℝ) * (N : ℝ) * (L : ℝ) ^ 3 ≤
      (∑ n ∈ oddTargets N, twiceWeight w L n) + ∑ n ∈ oddTargets N, thriceWeight w L n := by
  classical
  let R (k : ℕ) := ∑ n ∈ oddTargets N, shiftMass w L k n
  have hmono {a b : ℕ} (hab : a ≤ b) :
      (∑ n ∈ oddTargets a, w n) ≤ ∑ n ∈ oddTargets b, w n := by
    apply sum_le_sum_of_subset_of_nonneg _ fun n _ _ => hw₀ n
    intro n hn
    obtain ⟨hnI, hnO⟩ := mem_filter.mp hn
    obtain ⟨hn0, hnA⟩ := mem_Ioo.mp hnI
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨hn0, hnA.trans_le hab⟩, hnO⟩
  have lower (k : ℕ) (hk : k ≤ 3) :
      (9999 / 10000 : ℝ) * (N : ℝ) * (L : ℝ) ^ k ≤ R k := by
    unfold R
    rw [sum_shiftMass_eq_odd_prefixes w hw0]
    calc
      _ = ∑ _e : Fin k → Fin L, (9999 / 10000 : ℝ) * (N : ℝ) := by
        simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
          Nat.cast_pow]
        ring
      _ ≤ _ := by
        apply sum_le_sum
        intro e _
        have hs := (shift_even_le e).2.trans (Nat.mul_le_mul_right _ hk)
        exact hLower.trans (hmono (Nat.sub_le_sub_left hs N))
  have upper (k : ℕ) :
      R k ≤ (10001 / 10000 : ℝ) * (N : ℝ) * (L : ℝ) ^ k := by
    unfold R
    rw [sum_shiftMass_eq_odd_prefixes w hw0]
    calc
      _ ≤ ∑ _e : Fin k → Fin L, (10001 / 10000 : ℝ) * (N : ℝ) := by
        apply sum_le_sum
        intro e _
        exact (hmono (Nat.sub_le _ _)).trans hUpper
      _ = _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
          Nat.cast_pow]
        ring
  have twoMass : (L : ℝ) * (R 2 - (L : ℝ) / 8 * R 1) ≤
      ∑ n ∈ oddTargets N, twiceWeight w L n := by
    calc
      _ = ∑ n ∈ oddTargets N, (L : ℝ) *
          (shiftMass w L 2 n - (L : ℝ) / 8 * shiftMass w L 1 n) := by
        simp only [R, mul_sub, mul_sum, sum_sub_distrib]
      _ ≤ _ := by
        apply sum_le_sum
        intro n _
        unfold twiceWeight
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)
  have threeMass : 2 * (R 3 - (L : ℝ) / 4 * R 2 - (L : ℝ)^2 / 16 * R 1) ≤
      ∑ n ∈ oddTargets N, thriceWeight w L n := by
    calc
      _ = ∑ n ∈ oddTargets N, 2 *
          (shiftMass w L 3 n - (L : ℝ) / 4 * shiftMass w L 2 n
            - (L : ℝ)^2 / 16 * shiftMass w L 1 n) := by
        simp only [R, mul_sub, mul_sum, sum_sub_distrib]
      _ ≤ _ := by
        apply sum_le_sum
        intro n _
        unfold thriceWeight
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  have hOne := mul_le_mul_of_nonneg_left (upper 1) (show 0 ≤ (L : ℝ)^2 / 4 by positivity)
  have hTwo := mul_le_mul_of_nonneg_left (lower 2 (by decide)) (show 0 ≤ (L : ℝ) / 2 by positivity)
  have hThree := mul_le_mul_of_nonneg_left (lower 3 (by decide)) (show (0 : ℝ) ≤ 2 by norm_num)
  have hscale : 0 ≤ (N : ℝ) * (L : ℝ)^3 := by positivity
  change (9 / 4 - 1 / 2000 : ℝ) * (N : ℝ) * (L : ℝ) ^ 3 ≤ _
  nlinarith only [hOne, hTwo, hThree, hscale, twoMass, threeMass]

private theorem psi_nat_eq_range (n : ℕ) :
    Chebyshev.psi n = ∑ k ∈ range (n + 1), ArithmeticFunction.vonMangoldt k := by
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
  have hRange : Icc 0 n = range (n + 1) := by
    ext k
    simp only [mem_range, mem_Icc]
    omega
  rw [hRange]

set_option maxHeartbeats 1000000 in
theorem eventual_theta_close_of_verified_grh (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ n ≥ T, |Chebyshev.theta n - (n : ℝ)| ≤ ε * (n : ℝ) := by
  obtain ⟨C, hC, hAP⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  let D : ℝ := 4 * C + 2
  have hD : 0 < D := by dsimp [D]; linarith
  have hlog : ∀ᶠ x : ℝ in atTop, (Real.log x)^2 ≤ ε / D * Real.sqrt x := by
    have hsmall := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
      (show (0 : ℝ) < 1/2 by norm_num)).bound (div_pos hε hD)
    filter_upwards [hsmall] with x hx
    have hx' : |(Real.log x)^2| ≤ ε / D * Real.sqrt x := by
      simpa only [Real.rpow_two, Real.norm_eq_abs, ← Real.sqrt_eq_rpow,
        abs_of_nonneg (Real.sqrt_nonneg _)] using hx
    simpa only [abs_of_nonneg (sq_nonneg (Real.log x))] using hx' 
  have hAtTop := (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlog1 := (Real.tendsto_log_atTop.comp hAtTop).eventually_ge_atTop (1 : ℝ)
  have hNat : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 ≤ ε / D * Real.sqrt n :=
    hAtTop.eventually hlog
  apply Filter.eventually_atTop.mp
  filter_upwards [hNat, hlog1, eventually_ge_atTop (2 : ℕ)] with n hsmall hnlog hn
  change 1 ≤ Real.log (n : ℝ) at hnlog
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hAP1 := hAP 1 0 n Nat.one_pos (by decide) hn
  have hPsi : |Chebyshev.psi n - (n : ℝ)| ≤ C * Real.sqrt n * (Real.log (2 * (n : ℝ)))^2 := by
    simpa [Nat.mod_one, psi_nat_eq_range] using hAP1
  have hLog : Real.log (2 * (n : ℝ)) ≤ 2 * Real.log n := by
    rw [Real.log_mul (by norm_num) hnpos.ne']
    linarith only [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hnR]
  have hLogSq := pow_le_pow_left₀ (Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ 2 * (n : ℝ)))
    hLog 2
  have hLogLinear : Real.log n ≤ (Real.log (n : ℝ)) ^ 2 := by
    simpa only [mul_one, pow_two] using
      mul_le_mul_of_nonneg_left hnlog (by linarith : 0 ≤ Real.log (n : ℝ))
  have hRest : |Chebyshev.theta n - Chebyshev.psi n| ≤
      2 * Real.sqrt n * Real.log n := by
    rw [abs_sub_comm]
    exact Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith)
  calc
    _ = |(Chebyshev.theta n - Chebyshev.psi n) + (Chebyshev.psi n - (n : ℝ))| := by
      congr 1
      ring
    _ ≤ |Chebyshev.theta n - Chebyshev.psi n| + |Chebyshev.psi n - (n : ℝ)| :=
      abs_add_le _ _
    _ ≤ (2 * Real.sqrt n) * (Real.log n)^2 + (C * Real.sqrt n) * (2 * Real.log n)^2 := by
      exact add_le_add
        (hRest.trans (mul_le_mul_of_nonneg_left hLogLinear (by positivity)))
        (hPsi.trans (mul_le_mul_of_nonneg_left hLogSq (by positivity)))
    _ = D * Real.sqrt n * (Real.log n)^2 := by dsimp [D]; ring
    _ ≤ D * Real.sqrt n * (ε / D * Real.sqrt n) :=
      mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = ε * (n : ℝ) := by
      conv_lhs => rw [show D * Real.sqrt n * (ε / D * Real.sqrt n) =
          D * (ε / D) * (Real.sqrt n)^2 by ring,
        show D * (ε / D) = ε by field_simp, Real.sq_sqrt hnpos.le]

noncomputable def clippedPrimeLog (B n : ℕ) : ℝ :=
  if Nat.Prime n ∧ B < n then Real.log n else 0

theorem clippedPrimeLog_nonneg (B n : ℕ) : 0 ≤ clippedPrimeLog B n := by
  unfold clippedPrimeLog
  split
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem clippedPrimeLog_support (B n : ℕ) (h : clippedPrimeLog B n ≠ 0) : Nat.Prime n := by
  by_contra hn
  exact h (by simp [clippedPrimeLog, hn])

private theorem clipped_prefix_eq_theta_sub {B V : ℕ} (hB : 2 ≤ B) (hBV : B ≤ V) :
    (∑ n ∈ oddTargets (V + 1), clippedPrimeLog B n) =
      Chebyshev.theta V - Chebyshev.theta B := by
  rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc,
    Nat.floor_natCast, Nat.floor_natCast]
  let A : Finset ℕ := (Icc 0 B).filter Nat.Prime
  let F : Finset ℕ := (Icc 0 V).filter Nat.Prime
  have hAF : A ⊆ F := by
    intro n hn
    simp only [A, F, mem_filter, mem_Icc] at hn ⊢
    exact ⟨⟨hn.1.1, hn.1.2.trans hBV⟩, hn.2⟩
  have hFilt : (oddTargets (V + 1)).filter (fun n => Nat.Prime n ∧ B < n) = F \ A := by
    ext n
    simp only [oddTargets, A, F, Finset.mem_sdiff, mem_filter, mem_Ioo, mem_Icc]
    constructor
    · rintro ⟨⟨⟨hn0, hnV⟩, hnOdd⟩, hp, hBn⟩
      exact ⟨⟨⟨by omega, by omega⟩, hp⟩, fun h => by omega⟩
    · rintro ⟨⟨hnV, hp⟩, hNot⟩
      have hnB : B < n := by
        by_contra nh
        exact hNot ⟨⟨by omega, by omega⟩, hp⟩
      exact ⟨⟨⟨hp.pos, by omega⟩, hp.odd_of_ne_two (by omega)⟩, hp, hnB⟩
  change (∑ n ∈ oddTargets (V + 1), clippedPrimeLog B n) =
    (∑ n ∈ F, Real.log n) - (∑ n ∈ A, Real.log n)
  simp only [clippedPrimeLog, ← sum_filter, hFilt]
  have h := Finset.sum_sdiff hAF (f := fun n : ℕ => Real.log (n : ℝ))
  linarith only [h]

set_option maxHeartbeats 1000000 in
/-- Reuse the station's proved GRH progression estimate at modulus one.
Once the chosen cutoff and total shift take at most a millionth of N,
the resulting odd-prime mass supplies the paper's combined first moment. -/
theorem eventual_weighted_mass_of_verified_grh :
    ∃ T : ℕ, ∀ N ≥ T, ∀ (L B : ℕ), 2 ≤ B → B + 3 * 2^L + 1 ≤ N / 1000000 →
      (9 / 4 - 1 / 2000 : ℝ) * (N : ℝ) * (L : ℝ) ^ 3 ≤
        (∑ n ∈ oddTargets N, twiceWeight (clippedPrimeLog B) L n) +
          ∑ n ∈ oddTargets N, thriceWeight (clippedPrimeLog B) L n := by
  obtain ⟨T, hT⟩ := eventual_theta_close_of_verified_grh (1 / 100000) (by norm_num)
  refine ⟨max (2 * T + 2) 2, ?_⟩
  intro N hN L B hB hclip
  let s : ℕ := 3 * 2^L
  let V : ℕ := N - s - 1
  have hLarge : 2 * T + 2 ≤ N := (le_max_left _ _).trans hN
  have hHalf : B + s + 1 ≤ N / 2 := by
    exact hclip.trans (Nat.div_le_div_left (by decide : 2 ≤ 1000000) (by decide : 0 < 2))
  have hV : T ≤ V := by dsimp [V]; omega
  have hBV : B ≤ V := by dsimp [V]; omega
  have hBt : B ≤ N - 1 := by omega
  have hLast : T ≤ N - 1 := by omega
  have hE₁ : V + 1 = N - s := by dsimp [V]; omega
  have hE₂ : N - 1 + 1 = N := by omega
  have hEqV : (V : ℝ) = (N : ℝ) - (s : ℝ) - 1 := by
    have hc : V + s + 1 = N := by dsimp [V]; omega
    have hc' : (V : ℝ) + (s : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hc
    linarith
  have hNclip : (B : ℝ) + (s : ℝ) + 1 ≤ (N : ℝ) / 1000000 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000)).2
    exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0 < 1000000)).mp hclip
  have hLog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hThetaB : Chebyshev.theta B ≤ 2 * (B : ℝ) :=
    (Chebyshev.theta_le_log4_mul_x (by positivity : 0 ≤ (B : ℝ))).trans
      (mul_le_mul_of_nonneg_right hLog4 (by positivity))
  have hLow : (9999 / 10000 : ℝ) * (N : ℝ) ≤
      (∑ n ∈ oddTargets (N - s), clippedPrimeLog B n) := by
    rw [← hE₁, clipped_prefix_eq_theta_sub hB hBV]
    have hv := (abs_le.mp (hT V hV)).1
    linarith only [hv, hEqV, hThetaB, hNclip,
      (Nat.cast_nonneg (α := ℝ) B), (Nat.cast_nonneg (α := ℝ) s),
      (Nat.cast_nonneg (α := ℝ) N)]
  have hUpper : (∑ n ∈ oddTargets N, clippedPrimeLog B n) ≤
      (10001 / 10000 : ℝ) * (N : ℝ) := by
    have hprefix : (∑ n ∈ oddTargets N, clippedPrimeLog B n) =
        Chebyshev.theta (N - 1 : ℕ) - Chebyshev.theta B := by
      simpa only [hE₂] using clipped_prefix_eq_theta_sub hB hBt
    rw [hprefix]
    have hθ := (abs_le.mp (hT (N - 1) hLast)).2
    have hNV : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    have hB0 := Chebyshev.theta_nonneg (B : ℝ)
    linarith only [hθ, hNV, hB0, (Nat.cast_nonneg (α := ℝ) N)]
  exact weighted_mass_of_odd_prefix_bounds N L (clippedPrimeLog B)
    (clippedPrimeLog_nonneg B) (by simp [clippedPrimeLog]) hLow hUpper

/-- An eventual analytic budget implies exactly the official frozen statement. -/
theorem frozen_of_eventual_weighted_budgets
    (h : ∃ T : ℕ, ∀ N ≥ T, Even N → ∃ (L : ℕ) (w : ℕ → ℝ),
      0 < L ∧ (∀ n, 0 ≤ w n) ∧ (∀ n, w n ≠ 0 → Nat.Prime n) ∧
      (9 / 4 - 1 / 2000 : ℝ) * (N : ℝ) * (L : ℝ) ^ 3 ≤
        (∑ n ∈ oddTargets N, twiceWeight w L n) + (∑ n ∈ oddTargets N, thriceWeight w L n) ∧
      (∑ n ∈ oddTargets N, (twiceWeight w L n) ^ 2) +
        ∑ n ∈ oddTargets N, (thriceWeight w L n) ^ 2 ≤
          (809 / 160 + 1 / 10000 : ℝ) * (2 * (N : ℝ)) * (L : ℝ) ^ 6) :
    by
      classical
      exact let W := fun (k n : ℕ) => ∃ (p : ℕ) (e : Fin k → ℕ), Nat.Prime p ∧ n = p + ∑ i, 2^(e i+1); ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ N ≥ T, Even N → let U := (Finset.Ioo 0 N).filter Odd; (1+c)*(U.card:ℝ) ≤ ((U.filter (W 2)).card:ℝ)+((U.filter (W 3)).card:ℝ) := by
  classical
  obtain ⟨T, hT⟩ := h
  refine ⟨1 / 2000, by norm_num, max 1 T, ?_⟩
  intro N hN hEven
  obtain ⟨L, w, hL, hw₀, hw, hMass, hEnergy⟩ := hT N ((le_max_right 1 T).trans hN) hEven
  exact surplus_of_weighted_budgets
    (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 T).trans hN)) hEven hL w hw₀ hw hMass hEnergy

/-- The exact frozen goal follows from the single joint quadratic-energy
bound for the same clipped prime weights and the same exponent cutoff. -/
theorem frozen_of_verified_grh_and_clipped_energy
    (h : ∃ T : ℕ, ∀ N ≥ T, Even N → ∃ (L B : ℕ),
      0 < L ∧ 2 ≤ B ∧ B + 3 * 2^L + 1 ≤ N / 1000000 ∧
      (∑ n ∈ oddTargets N, (twiceWeight (clippedPrimeLog B) L n) ^ 2) +
        (∑ n ∈ oddTargets N, (thriceWeight (clippedPrimeLog B) L n) ^ 2) ≤
          (809 / 160 + 1 / 10000 : ℝ) * (2 * (N : ℝ)) * (L : ℝ) ^ 6) :
    by
      classical
      exact let W := fun (k n : ℕ) => ∃ (p : ℕ) (e : Fin k → ℕ), Nat.Prime p ∧ n = p + ∑ i, 2^(e i+1); ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ N ≥ T, Even N → let U := (Finset.Ioo 0 N).filter Odd; (1+c)*(U.card:ℝ) ≤ ((U.filter (W 2)).card:ℝ)+((U.filter (W 3)).card:ℝ) := by
  apply frozen_of_eventual_weighted_budgets
  obtain ⟨T, hT⟩ := h
  obtain ⟨S, hS⟩ := eventual_weighted_mass_of_verified_grh
  refine ⟨max T S, ?_⟩
  intro N hN hEven
  obtain ⟨L, B, hL, hB, hClip, hEnergy⟩ := hT N ((le_max_left T S).trans hN) hEven
  exact ⟨L, clippedPrimeLog B, hL, clippedPrimeLog_nonneg B, clippedPrimeLog_support B,
    hS N ((le_max_right T S).trans hN) L B hB hClip, hEnergy⟩

end LinnikSupportResearch

end

section

open Finset Filter MeasureTheory
open scoped Topology ComplexConjugate

namespace GoldbachLinnikResearch

open Goldbach Goldbach.Linnik

noncomputable def supportedPrimeWeight := LinnikSupportResearch.clippedPrimeLog 2

noncomputable def primeWave (N : ℕ) : ℝ → ℂ :=
  expSum (fun n => (supportedPrimeWeight n : ℂ)) N

private noncomputable def removedWeight (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n-supportedPrimeWeight n

private theorem primeWave_sub (X : ℕ) :
    S X-primeWave (Y X) = expSum (fun n => (removedWeight n:ℂ)) (Y X) := by
  funext t
  unfold S primeWave expSum removedWeight vM
  simp only [Pi.sub_apply,Complex.ofReal_sub,sub_mul,Finset.sum_sub_distrib]

private theorem removed_weight_sq_sum_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, removedWeight n ^ 2) ≤
      4*Real.sqrt N*(Real.log N)^2+(Real.log 2)^2 := by
  let T := Icc 1 N
  let E := T.filter (fun n => ¬ n.Prime)
  have hSet := Goldbach.Exc.pair_sum_le hN E id
    (fun n hn => mem_Icc.mp (mem_filter.mp hn).1)
    (fun n hn => mem_Icc.mp (mem_filter.mp hn).1)
    (fun _ _ _ _ h => h) (fun n hn hp => (mem_filter.mp hn).2 hp.1)
  have hNot : (∑ n ∈ T, if ¬ n.Prime then ArithmeticFunction.vonMangoldt n^2 else 0) ≤
      4*Real.sqrt N*(Real.log N)^2 := by
    rw [← Finset.sum_filter]
    simpa only [E,id_eq,pow_two] using hSet
  have hTwo :
      (∑ n ∈ T, if n=2 then (Real.log 2)^2 else 0) ≤ (Real.log 2)^2 := by
    rw [Finset.sum_ite_eq']
    split_ifs <;> first | exact le_rfl | positivity
  have hEntry (n : ℕ) :
      removedWeight n^2 =
        (if ¬ n.Prime then ArithmeticFunction.vonMangoldt n^2 else 0)+
        (if n=2 then (Real.log 2)^2 else 0) := by
    by_cases hp : n.Prime
    · rw [removedWeight,supportedPrimeWeight,LinnikSupportResearch.clippedPrimeLog,
        ArithmeticFunction.vonMangoldt_apply_prime hp]
      by_cases hn : 2 < n
      · have hne : n ≠ 2 := by omega
        simp [hp,hn,hne]
      · have hn' : n=2 := by have := hp.two_le; omega
        subst n
        norm_num [Nat.prime_two]
    · have hn : n ≠ 2 := fun h => hp (h.symm ▸ Nat.prime_two)
      simp [removedWeight,supportedPrimeWeight,LinnikSupportResearch.clippedPrimeLog,hp,hn]
  change (∑ n ∈ T, removedWeight n^2) ≤ _
  simp only [hEntry,Finset.sum_add_distrib]
  exact add_le_add hNot hTwo

private theorem removedWave_norm_sq (X : ℕ) :
    (∫ t, ‖S X t-primeWave (Y X) t‖^2 ∂haar) =
      ∑ n ∈ Icc 1 (Y X), removedWeight n ^ 2 := by
  have hr := centeredFourierCorrelation_eq_subCount (fun n => (removedWeight n:ℂ)) (Y X) 0
  have hW (t : ℝ) : S X t-primeWave (Y X) t =
      expSum (fun n => (removedWeight n:ℂ)) (Y X) t :=
    congrFun (primeWave_sub X) t
  simp_rw [hW]
  unfold centeredFourierCorrelation subCount at hr
  simpa [Goldbach.e,Complex.re_sum,Complex.re_ofReal_mul,Complex.conj_ofReal,pow_two] using hr

private theorem removedWave_norm_sq_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (∫ t, ‖S X t-primeWave (Y X) t‖^2 ∂haar) ≤ ε*(Y X : ℝ) := by
  have hP := Goldbach.Linnik5Pairs.eventually_prime_power_error (half_pos hε)
  have hY : Tendsto (fun X : ℕ => (Y X:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Goldbach.LinnikPairs.y_atTop
  have hE := hY.eventually_ge_atTop ((Real.log 2)^2/(ε/2))
  filter_upwards [hP,hE,Goldbach.LinnikPairs.y_atTop.eventually_ge_atTop 1] with X hP' hE' hN
  rw [removedWave_norm_sq]
  have h2 := (div_le_iff₀ (half_pos hε)).mp hE'
  exact (removed_weight_sq_sum_le hN).trans (by linarith only [hP',h2])

/-- Removing all proper prime powers and the prime two costs a vanishing
fraction of the normalized joint energy. -/
theorem prime_energy_eventually_of_mangoldt
    (hE : ∀ᶠ X : ℕ in atTop, jointIntegral X (S X) ≤ (49/10:ℝ)*(2*(Y X : ℝ))) :
    ∀ᶠ X : ℕ in atTop, jointIntegral X (primeWave (Y X)) ≤ 5*(2*(Y X : ℝ)) := by
  filter_upwards [hE,removedWave_norm_sq_eventually (show (0:ℝ)<1/100000 by norm_num)] with X hX hErr
  let P := primeWave (Y X)
  let V := S X
  let Z := zMean (ell (Y X))
  have hPC : Continuous P := Goldbach.LinnikAssembly.continuous_expSum _ _
  have hVC : Continuous V := Goldbach.LinnikAssembly.continuous_expSum _ _
  have hZC : Continuous Z := Goldbach.LinnikAssembly.continuous_zMean _
  have hJ : Continuous jointNorm := by unfold jointNorm signedQuadratic signedCubic; fun_prop
  have hPI : Integrable (fun t => ‖P t‖^2*jointNorm (Z t)) haar :=
    Goldbach.LinnikAssembly.integrable_haar_real ((hPC.norm.pow 2).mul (hJ.comp hZC))
  have hVI : Integrable (fun t => ‖V t‖^2*jointNorm (Z t)) haar :=
    Goldbach.LinnikAssembly.integrable_haar_real ((hVC.norm.pow 2).mul (hJ.comp hZC))
  have hDI : Integrable (fun t => ‖V t-P t‖^2) haar :=
    Goldbach.LinnikAssembly.integrable_haar_real ((hVC.sub hPC).norm.pow 2)
  have hComp (t : ℝ) :
      ‖P t‖^2*jointNorm (Z t) ≤
        (101/100:ℝ)*(‖V t‖^2*jointNorm (Z t))+(101*9)*‖V t-P t‖^2 := by
    have hTri : ‖P t‖ ≤ ‖V t‖+‖V t-P t‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (V t) (V t-P t)
    have hY := pow_le_pow_left₀ (norm_nonneg _) hTri 2
    have hSq : ‖P t‖^2 ≤ (101/100:ℝ)*‖V t‖^2+101*‖V t-P t‖^2 := by
      nlinarith only [hY,sq_nonneg (‖V t‖/10-10*‖V t-P t‖)]
    have hJ₀ : 0 ≤ jointNorm (Z t) := by unfold jointNorm; positivity
    have hJ₉ := jointNorm_le_on_unit_disk (Goldbach.LinnikAssembly.norm_zMean_le (ell (Y X)) t)
    have hA := mul_le_mul_of_nonneg_right hSq hJ₀
    have hB := mul_le_mul_of_nonneg_left hJ₉ (show 0 ≤ 101*‖V t-P t‖^2 by positivity)
    linarith only [hA,hB]
  have hInt := integral_mono hPI
    ((hVI.const_mul (101/100:ℝ)).add (hDI.const_mul (101*9))) hComp
  change jointIntegral X P ≤
    ∫ t,(101/100:ℝ)*(‖V t‖^2*jointNorm (Z t))+(101*9)*‖V t-P t‖^2 ∂haar at hInt
  rw [integral_add (hVI.const_mul _) (hDI.const_mul _),integral_const_mul,integral_const_mul] at hInt
  change jointIntegral X P ≤
    (101/100:ℝ)*jointIntegral X (S X)+(101*9)*(∫ t, ‖S X t-primeWave (Y X) t‖^2 ∂haar) at hInt
  linarith only [hInt,hX,hErr,(Nat.cast_nonneg (α := ℝ) (Y X))]

end GoldbachLinnikResearch

end

section

open Finset Filter MeasureTheory
open scoped Topology

namespace GoldbachLinnikResearch

open Goldbach Goldbach.Linnik LinnikSupportResearch

private noncomputable def rawWave (M : ℕ) (w : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ n ∈ range (M+1),(w n:ℂ)*e ((n:ℝ)*t)

private noncomputable def cutAt (N : ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n ≤ N then w n else 0

private theorem rawWave_shift (N M s : ℕ) (hM : N+s ≤ M) (w : ℕ → ℝ) (hw : w 0=0) (t : ℝ) :
    rawWave M (fun n => cutAt N w (n-s)) t =
      expSum (fun n => (w n:ℂ)) N t * e ((s:ℝ)*t) := by
  let A := (Icc 1 N).image (fun p => p+s)
  have hA : A ⊆ range (M+1) := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (by have := (mem_Icc.mp hp).2; omega)
  unfold rawWave
  rw [← sum_subset hA]
  · unfold A expSum
    rw [sum_image,Finset.sum_mul]
    · apply sum_congr rfl
      intro p hp
      simp only [Nat.add_sub_cancel,cutAt,ite_eq_left (mem_Icc.mp hp).2,Nat.cast_add,add_mul,
        Goldbach.Fourier.e_add,mul_assoc]
    · intro p _ q _ h
      exact Nat.add_right_cancel h
  · intro n hn hnot
    have hZero : cutAt N w (n-s)=0 := by
      by_cases h : s < n
      · have hn' : ¬ n-s ≤ N := by
          intro hp
          exact hnot (mem_image.mpr ⟨n-s,mem_Icc.mpr ⟨by omega,hp⟩,by omega⟩)
        simp only [cutAt,ite_eq_right hn']
      · have hs : n-s=0 := by omega
        simp [hs,cutAt,hw]
    change (cutAt N w (n-s):ℂ)*e ((n:ℝ)*t)=0
    rw [hZero,Complex.ofReal_zero,zero_mul]

private theorem shiftMass_wave (N M L k : ℕ) (hM : N+k*2^L ≤ M)
    (w : ℕ → ℝ) (hw : w 0=0) (t : ℝ) :
    rawWave M (shiftMass (cutAt N w) L k) t =
      expSum (fun n => (w n:ℂ)) N t*G L t ^ k := by
  rw [Goldbach.LinnikAssembly.G_pow,mul_sum]
  unfold rawWave shiftMass
  simp only [Complex.ofReal_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro a _
  exact rawWave_shift N M (powSum a)
    ((Nat.add_le_add_left (Goldbach.LkG.powSum_le a) N).trans hM) w hw t

private theorem rawWave_sub (M : ℕ) (v w : ℕ → ℝ) (t : ℝ) :
    rawWave M (fun n => v n-w n) t = rawWave M v t-rawWave M w t := by
  simp only [rawWave,Complex.ofReal_sub,sub_mul,Finset.sum_sub_distrib]

private theorem rawWave_scale (M : ℕ) (c : ℝ) (w : ℕ → ℝ) (t : ℝ) :
    rawWave M (fun n => c*w n) t = (c:ℂ)*rawWave M w t := by
  simp only [rawWave,Complex.ofReal_mul,mul_assoc,Finset.mul_sum]

private noncomputable def quadraticWeight (N L n : ℕ) : ℝ :=
  let W := cutAt N supportedPrimeWeight
  (L:ℝ)*(shiftMass W L 2 n-(L:ℝ)/8*shiftMass W L 1 n)

private noncomputable def cubicWeight (N L n : ℕ) : ℝ :=
  let W := cutAt N supportedPrimeWeight
  2*(shiftMass W L 3 n-(L:ℝ)/4*shiftMass W L 2 n-(L:ℝ)^2/16*shiftMass W L 1 n)

private theorem quadraticWeight_wave {N M L : ℕ} (hM : N+3*2^L ≤ M)
    (hL : 0 < L) (t : ℝ) :
    rawWave M (quadraticWeight N L) t =
      (L:ℂ)^3*primeWave N t*signedQuadratic (zMean L t) := by
  let W := cutAt N supportedPrimeWeight
  have h0 : supportedPrimeWeight 0=0 := by simp [supportedPrimeWeight,clippedPrimeLog]
  have h (k : ℕ) (hk : k ≤ 3) :=
    shiftMass_wave N M L k (by
      exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) N).trans hM)
      supportedPrimeWeight h0 t
  change rawWave M (fun n => (L:ℝ)*(shiftMass W L 2 n-(L:ℝ)/8*shiftMass W L 1 n)) t = _
  rw [rawWave_scale,rawWave_sub,rawWave_scale,h 2 (by decide),h 1 (by decide)]
  unfold signedQuadratic zMean primeWave
  push_cast
  have hℓ : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  field_simp

private theorem cubicWeight_wave {N M L : ℕ} (hM : N+3*2^L ≤ M)
    (hL : 0 < L) (t : ℝ) :
    rawWave M (cubicWeight N L) t =
      2*(L:ℂ)^3*primeWave N t*signedCubic (zMean L t) := by
  let W := cutAt N supportedPrimeWeight
  have h0 : supportedPrimeWeight 0=0 := by simp [supportedPrimeWeight,clippedPrimeLog]
  have h (k : ℕ) (hk : k ≤ 3) :=
    shiftMass_wave N M L k (by
      exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) N).trans hM)
      supportedPrimeWeight h0 t
  change rawWave M (fun n => 2*(shiftMass W L 3 n-(L:ℝ)/4*shiftMass W L 2 n-
    (L:ℝ)^2/16*shiftMass W L 1 n)) t = _
  rw [rawWave_scale,rawWave_sub,rawWave_sub,rawWave_scale,rawWave_scale,
    h 3 (by decide),h 2 (by decide),h 1 (by decide)]
  unfold signedCubic zMean primeWave
  push_cast
  have hℓ : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  field_simp

private theorem rawWave_parseval (M : ℕ) (w : ℕ → ℝ) :
    (∫ t, ‖rawWave M w t‖^2 ∂haar) = ∑ n ∈ range (M+1),w n^2 := by
  unfold haar circle
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have hE (t : ℝ) : Goldbach.e t = Complex.exp ((((2*Real.pi*t:ℝ):ℂ) * Complex.I)) := by
    unfold Goldbach.e
    congr 1
    push_cast
    rfl
  simpa only [rawWave,hE] using (Conjectures.Goldbach.ContinuousParseval M w)

private theorem max_zero_sq_le (v : ℝ) : (max 0 v)^2 ≤ v^2 := by
  rcases le_total 0 v with hv|hv
  · simp only [max_eq_right hv,le_refl]
  · simpa only [max_eq_left hv,zero_pow (by decide : 2 ≠ 0)] using sq_nonneg v

set_option maxHeartbeats 1200000 in
/-- Parseval and positivity turn the integrated joint budget into the
energy bound on the two signed positive parts in the exact support problem. -/
theorem prime_support_energy_le_integral (X : ℕ) (hL : 0 < ell (Y X)) :
    (∑ n ∈ oddTargets (Y X),(twiceWeight supportedPrimeWeight (ell (Y X)) n)^2)+
      (∑ n ∈ oddTargets (Y X),(thriceWeight supportedPrimeWeight (ell (Y X)) n)^2) ≤
      (ell (Y X):ℝ)^6*jointIntegral X (primeWave (Y X)) := by
  let N := Y X
  let L := ell N
  let M := N+3*2^L
  let w := supportedPrimeWeight
  have hClip (k n : ℕ) (hn : n ≤ N) :
      shiftMass (cutAt N w) L k n = shiftMass w L k n := by
    unfold shiftMass
    apply sum_congr rfl
    intro a _
    exact ite_eq_left ((Nat.sub_le _ _).trans hn)
  have hU (n : ℕ) (hn : n ∈ oddTargets N) :
      (twiceWeight w L n)^2 ≤ (quadraticWeight N L n)^2 := by
    have hN := (mem_Ioo.mp (mem_filter.mp hn).1).2.le
    change ((L:ℝ)*max 0 (shiftMass w L 2 n-(L:ℝ)/8*shiftMass w L 1 n))^2 ≤
      ((L:ℝ)*(shiftMass (cutAt N w) L 2 n-(L:ℝ)/8*shiftMass (cutAt N w) L 1 n))^2
    rw [hClip 2 n hN,hClip 1 n hN,mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_left (max_zero_sq_le _) (sq_nonneg _)
  have hV (n : ℕ) (hn : n ∈ oddTargets N) :
      (thriceWeight w L n)^2 ≤ (cubicWeight N L n)^2 := by
    have hN := (mem_Ioo.mp (mem_filter.mp hn).1).2.le
    change (2*max 0 (shiftMass w L 3 n-(L:ℝ)/4*shiftMass w L 2 n-
      (L:ℝ)^2/16*shiftMass w L 1 n))^2 ≤
      (2*(shiftMass (cutAt N w) L 3 n-(L:ℝ)/4*shiftMass (cutAt N w) L 2 n-
        (L:ℝ)^2/16*shiftMass (cutAt N w) L 1 n))^2
    rw [hClip 3 n hN,hClip 2 n hN,hClip 1 n hN,mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_left (max_zero_sq_le _) (sq_nonneg _)
  have hI : oddTargets N ⊆ range (M+1) := by
    intro n hn
    have hN := (mem_Ioo.mp (mem_filter.mp hn).1).2
    exact mem_range.mpr (by dsimp [M]; omega)
  have hSQ := (sum_le_sum hU).trans (sum_le_sum_of_subset_of_nonneg hI (fun n _ _ => sq_nonneg _))
  have hSC := (sum_le_sum hV).trans (sum_le_sum_of_subset_of_nonneg hI (fun n _ _ => sq_nonneg _))
  refine (add_le_add hSQ hSC).trans_eq ?_
  rw [← rawWave_parseval,← rawWave_parseval]
  have hInt (v : ℕ → ℝ) : Integrable (fun t => ‖rawWave M v t‖^2) haar := by
    apply Goldbach.LinnikAssembly.integrable_haar_real
    apply Continuous.pow (Continuous.norm ?_) 2
    unfold rawWave
    exact continuous_finsetSum _ (fun n _ =>
      continuous_const.mul (Goldbach.LinnikAssembly.continuous_e_mul _))
  rw [← integral_add (hInt _) (hInt _)]
  unfold jointIntegral
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    change ‖rawWave M (quadraticWeight N L) t‖^2+‖rawWave M (cubicWeight N L) t‖^2 =
      (L:ℝ)^6*(‖primeWave N t‖^2*jointNorm (zMean L t))
    rw [quadraticWeight_wave (le_refl M) hL,cubicWeight_wave (le_refl M) hL]
    simp only [jointNorm,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_ofNat]
    ring

private theorem cutoff_fits_support_eventually :
    ∀ᶠ X : ℕ in atTop, 2+3*2^(ell (Y X))+1 ≤ Y X/1000000 := by
  have hC := Goldbach.LinnikPairs.y_atTop.eventually lk_cutoff_of.2.2.1
  filter_upwards [hC,Goldbach.LinnikPairs.y_atTop.eventually_ge_atTop 6000000,
    Goldbach.LinnikPairs.log_y_atTop.eventually_ge_atTop (1000:ℝ)] with X hCut hLarge hLog
  have hR : (3:ℝ)*(2:ℝ)^(ell (Y X)) ≤ (Y X:ℝ)/2000000 := by
    have h := mul_le_mul_of_nonneg_left hCut (show (0:ℝ)≤3 by norm_num)
    refine h.trans ?_
    have ht : (0:ℝ) < 16*Real.log (Y X:ℝ)^2 := by positivity
    rw [← mul_div_assoc,div_le_div_iff₀ ht (by norm_num)]
    have hBig : (6000000:ℝ) ≤ 16*Real.log (Y X:ℝ)^2 := by nlinarith only [hLog]
    nlinarith only [mul_le_mul_of_nonneg_left hBig (Nat.cast_nonneg (α:=ℝ) (Y X))]
  have hY : (6000000:ℝ) ≤ Y X := by exact_mod_cast hLarge
  have hN : ((2+3*2^(ell (Y X))+1 : ℕ) : ℝ)*1000000 ≤ (Y X:ℝ) := by
    push_cast
    linarith only [hR,hY]
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 1000000)).mpr
  exact_mod_cast hN

/-- Close the published frozen problem once the genuinely joint
prime-wave energy budget is established on the even values Y X. -/
theorem frozen_of_prime_energy
    (hE : ∀ᶠ X : ℕ in atTop, jointIntegral X (primeWave (Y X)) ≤ 5*(2*(Y X:ℝ))) :
    by
      classical
      exact let W := fun (k n : ℕ) => ∃ (p : ℕ) (e : Fin k → ℕ), Nat.Prime p ∧ n = p + ∑ i, 2^(e i+1);
        ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ N ≥ T, Even N →
          let U := (Finset.Ioo 0 N).filter Odd;
          (1+c)*(U.card:ℝ) ≤ ((U.filter (W 2)).card:ℝ)+((U.filter (W 3)).card:ℝ) := by
  apply LinnikSupportResearch.frozen_of_verified_grh_and_clipped_energy
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (hE.and (cutoff_fits_support_eventually.and (exponentCutoff_tendsto.eventually_ge_atTop 1)))
  refine ⟨2*T,?_⟩
  intro N hN hEven
  obtain ⟨X,hX⟩ := hEven
  have hY : N=Y X := by unfold Y; omega
  have hTX := hT X (by rw [hY] at hN; unfold Y at hN; omega)
  rw [hY]
  obtain ⟨hEnergy,hClip,hL⟩ := hTX
  refine ⟨ell (Y X),2,by omega,le_rfl,hClip,?_⟩
  have hLp : 0 < ell (Y X) := by omega
  have h1 := prime_support_energy_le_integral X hLp
  refine h1.trans ?_
  have h2 := mul_le_mul_of_nonneg_left hEnergy
    (show 0 ≤ (ell (Y X):ℝ)^6 by positivity)
  refine h2.trans ?_
  rw [mul_comm]
  gcongr
  norm_num

end GoldbachLinnikResearch

end

theorem Conjectures.Goldbach.LinnikAsymmetricSupportSurplus :
  by
    classical
    exact let W := fun (k n : ℕ) => ∃ (p : ℕ) (e : Fin k → ℕ), Nat.Prime p ∧ n = p + ∑ i, 2^(e i+1); ∃ c : ℝ, 0 < c ∧ ∃ T : ℕ, ∀ N ≥ T, Even N → let U := (Finset.Ioo 0 N).filter Odd; (1+c)*(U.card:ℝ) ≤ ((U.filter (W 2)).card:ℝ)+((U.filter (W 3)).card:ℝ)
  := GoldbachLinnikResearch.frozen_of_prime_energy
      (GoldbachLinnikResearch.prime_energy_eventually_of_mangoldt
        (GoldbachLinnikResearch.joint_mangoldt_energy_eventually LFunction_eq_zero_re))
