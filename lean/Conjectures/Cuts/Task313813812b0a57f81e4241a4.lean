import Mathlib
import Conjectures.Cuts.Task15427979739773da697a0459
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Main

/-!
The dyadic reduction and the choice of the eighth moment follow
Althöfer, Chen, Perelli and Pintz, arXiv:2611.09386v1, Sections 3 and 4.
The sparse collision count follows Hughes and Wooley, Theorem 4.1,
with the divisor estimates adapted from the verified B13 arithmetic cuts.
The prime estimates use the signed exponentially damped model from
Conjectures.Goldbach.GrhGoldbachExceptionDensity. The character integral
is from Conjectures.Cuts.Task15427979739773da697a0459.
-/

/-! Arithmetic fibre bounds for the sparse eighth moment of Hughes and Wooley,
Theorem 4.1, specialised to quartic integer polynomials. -/

open Finset Polynomial

namespace QuarticSparseFibres

def value (a b c d e t : ℤ) : ℤ :=
  a*t^4 + b*t^3 + c*t^2 + d*t + e

theorem eval_value (P : Polynomial ℤ) (hP : P.natDegree = 4) (t : ℤ) :
    P.eval t = value (P.coeff 4) (P.coeff 3) (P.coeff 2) (P.coeff 1) (P.coeff 0) t := by
  rw [Polynomial.eval_eq_sum_range' (n := 5) (by omega : P.natDegree < 5)]
  simp [Finset.sum_range_succ, value]
  ring

private theorem roots_card_le {A : Finset ℤ} {P : Polynomial ℤ}
    (hP : P ≠ 0) {d : ℕ} (hd : P.natDegree ≤ d) :
    (A.filter fun t => P.eval t = 0).card ≤ d := by
  refine (Polynomial.card_le_degree_of_subset_roots ?_).trans hd
  intro t ht
  exact (Polynomial.mem_roots hP).2 (Finset.mem_filter.mp ht).2

private theorem natDegree_add_bound {P Q : Polynomial ℤ} {d : ℕ}
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) : (P+Q).natDegree ≤ d :=
  (Polynomial.natDegree_add_le P Q).trans (max_le hP hQ)

theorem single_value_count (A : Finset ℤ) {a b c d e : ℤ} (ha : a ≠ 0) (l : ℤ) :
    (A.filter fun t => value a b c d e t = l).card ≤ 4 := by
  let P : Polynomial ℤ := C a * X^4 + C b * X^3 + C c * X^2 + C d * X + C (e-l)
  have hcoeff : P.coeff 4 = a := by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  have hne : P ≠ 0 := by intro h; exact ha (by simpa [h] using hcoeff.symm)
  have hdeg : P.natDegree ≤ 4 := by
    unfold P
    apply natDegree_add_bound
    · apply natDegree_add_bound
      · apply natDegree_add_bound
        · exact natDegree_add_bound
            (Polynomial.natDegree_C_mul_X_pow_le _ _)
            ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by decide))
        · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by decide)
      · simpa only [pow_one] using
          ((Polynomial.natDegree_C_mul_X_pow_le d 1).trans (by decide : 1 ≤ 4))
    · rw [Polynomial.natDegree_C]
      omega
  apply (Finset.card_le_card ?_).trans (roots_card_le (A := A) hne hdeg)
  intro t ht
  obtain ⟨htA, ht⟩ := Finset.mem_filter.mp ht
  refine Finset.mem_filter.mpr ⟨htA, ?_⟩
  have heval : P.eval t = value a b c d e t - l := by simp [P, value]; ring
  rw [heval, ht, sub_self]

theorem reflected_value_count (A : Finset ℤ) {a b c d e : ℤ} (ha : a ≠ 0) (s l : ℤ) :
    (A.filter fun t => value a b c d e t + value a b c d e (s-t) = l).card ≤ 4 := by
  have ha' : 2*a ≠ 0 := mul_ne_zero (by decide) ha
  have h := single_value_count A ha' (l := l)
    (b := -4*a*s) (c := 6*a*s^2 + 3*b*s + 2*c)
    (d := -4*a*s^3 - 3*b*s^2 - 2*c*s) (e := a*s^4 + b*s^3 + c*s^2 + d*s + 2*e)
  convert h using 2
  apply Finset.filter_congr
  intro t _
  unfold value
  ring

theorem first_difference_count (A : Finset ℤ) {a b c d e u : ℤ}
    (ha : a ≠ 0) (hu : u ≠ 0) (l : ℤ) :
    (A.filter fun t => value a b c d e (t+u) - value a b c d e t = l).card ≤ 3 := by
  let P : Polynomial ℤ :=
    C (4*a*u) * X^3 + C (6*a*u^2+3*b*u)*X^2 + C (4*a*u^3+3*b*u^2+2*c*u)*X +
      C (a*u^4+b*u^3+c*u^2+d*u-l)
  have hcoeff : P.coeff 3 = 4*a*u := by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  have hc : 4*a*u ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) ha) hu
  have hne : P ≠ 0 := by intro h; exact hc (by simpa only [h, Polynomial.coeff_zero] using hcoeff.symm)
  have hdeg : P.natDegree ≤ 3 := by
    unfold P
    apply natDegree_add_bound
    · apply natDegree_add_bound
      · exact natDegree_add_bound
          (Polynomial.natDegree_C_mul_X_pow_le _ _)
          ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by decide))
      · simpa only [pow_one] using
          ((Polynomial.natDegree_C_mul_X_pow_le (4*a*u^3+3*b*u^2+2*c*u) 1).trans (by decide : 1 ≤ 3))
    · rw [Polynomial.natDegree_C]
      omega
  apply (Finset.card_le_card ?_).trans (roots_card_le (A := A) hne hdeg)
  intro t ht
  obtain ⟨htA, ht⟩ := Finset.mem_filter.mp ht
  refine Finset.mem_filter.mpr ⟨htA, ?_⟩
  have heval : P.eval t = value a b c d e (t+u) - value a b c d e t - l := by
    simp [P, value]
    ring
  rw [heval, ht, sub_self]

def mixed (a b c d e u v t : ℤ) : ℤ :=
  value a b c d e (t+u) + value a b c d e (t+v) -
    value a b c d e t - value a b c d e (t+u+v)

theorem mix_dvd (a b c d e u v t : ℤ) : u*v ∣ mixed a b c d e u v t := by
  refine ⟨-12*a*t^2 + (-12*a*(u+v)-6*b)*t -
    a*(4*u^2+6*u*v+4*v^2) - 3*b*(u+v) - 2*c, ?_⟩
  unfold mixed value
  ring

theorem mixed_value_count (A : Finset ℤ) {a b c d e u v : ℤ}
    (ha : a ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (l : ℤ) :
    (A.filter fun t => mixed a b c d e u v t = l).card ≤ 2 := by
  let P : Polynomial ℤ :=
    C (-12*a*u*v)*X^2 + C (-12*a*u*v*(u+v)-6*b*u*v)*X +
      C (-a*(4*u^3*v+6*u^2*v^2+4*u*v^3)-3*b*u*v*(u+v)-2*c*u*v-l)
  have hcoeff : P.coeff 2 = -12*a*u*v := by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num
  have hc : -12*a*u*v ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) ha) hu) hv
  have hne : P ≠ 0 := by intro h; exact hc (by simpa only [h, Polynomial.coeff_zero] using hcoeff.symm)
  have hdeg : P.natDegree ≤ 2 := by
    unfold P
    apply natDegree_add_bound
    · apply natDegree_add_bound
      · exact Polynomial.natDegree_C_mul_X_pow_le _ _
      · simpa only [pow_one] using
          ((Polynomial.natDegree_C_mul_X_pow_le (-12*a*u*v*(u+v)-6*b*u*v) 1).trans (by decide : 1 ≤ 2))
    · rw [Polynomial.natDegree_C]
      omega
  apply (Finset.card_le_card ?_).trans (roots_card_le (A := A) hne hdeg)
  intro t ht
  obtain ⟨htA, ht⟩ := Finset.mem_filter.mp ht
  refine Finset.mem_filter.mpr ⟨htA, ?_⟩
  have heval : P.eval t = mixed a b c d e u v t - l := by
    simp [P, mixed, value]
    ring
  rw [heval, ht, sub_self]

def signedDivisors (l : ℤ) : Finset ℤ :=
  (l.natAbs.divisors.image fun u : ℕ => (u : ℤ)) ∪
    (l.natAbs.divisors.image fun u : ℕ => -(u : ℤ))

theorem signedDivisors_card (l : ℤ) :
    (signedDivisors l).card ≤ 2*l.natAbs.divisors.card := by
  unfold signedDivisors
  refine (Finset.card_union_le _ _).trans ?_
  rw [two_mul]
  exact Nat.add_le_add Finset.card_image_le Finset.card_image_le

theorem mem_signedDivisors {u l : ℤ} (hl : l ≠ 0) (hd : u ∣ l) :
    u ∈ signedDivisors l := by
  have h := Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hd, by simpa⟩
  unfold signedDivisors
  rcases Int.natAbs_eq u with hu | hu
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u.natAbs, h, hu.symm⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u.natAbs, h, hu.symm⟩)

theorem difference_dvd (a b c d e u t : ℤ) :
    u ∣ value a b c d e (t+u) - value a b c d e t := by
  refine ⟨4*a*t^3 + (6*a*u+3*b)*t^2 + (4*a*u^2+3*b*u+2*c)*t +
    a*u^3+b*u^2+c*u+d, ?_⟩
  unfold value
  ring

def pairs (A : Finset ℤ) (f : ℤ → ℤ) (l : ℤ) : Finset (ℤ × ℤ) :=
  (A.product A).filter fun z => f z.1 - f z.2 = l

theorem pairs_zero_card (A : Finset ℤ) {a b c d e : ℤ} (ha : a ≠ 0) :
    (pairs A (value a b c d e) 0).card ≤ 4*A.card := by
  let f := value a b c d e
  let G := fun x => A.filter fun y => f y = f x
  have hj : (pairs A f 0).card ≤ (A.sigma G).card := by
    refine Finset.card_le_card_of_injOn (fun z => (⟨z.1,z.2⟩ : Σ _ : ℤ, ℤ)) ?_ ?_
    · intro z hz
      obtain ⟨hzA,hz⟩ := Finset.mem_filter.mp hz
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hzA
      exact Finset.mem_sigma.mpr ⟨hx,Finset.mem_filter.mpr ⟨hy,(sub_eq_zero.mp hz).symm⟩⟩
    · intro x _ y _ h
      exact Prod.ext (congrArg (fun z : Σ _ : ℤ, ℤ => z.1) h)
        (congrArg (fun z : Σ _ : ℤ, ℤ => z.2) h)
  refine hj.trans ?_
  rw [Finset.card_sigma]
  calc
    _ ≤ ∑ _ ∈ A, 4 := Finset.sum_le_sum fun x _ => single_value_count A ha (f x)
    _ = _ := by simp [Nat.mul_comm]

theorem pairs_nonzero_card (A : Finset ℤ) {a b c d e : ℤ} (ha : a ≠ 0)
    {l : ℤ} (hl : l ≠ 0) :
    (pairs A (value a b c d e) l).card ≤ 6*l.natAbs.divisors.card := by
  let f := value a b c d e
  let G := fun u : ℤ => A.filter fun t => f (t+u) - f t = l
  have hj : (pairs A f l).card ≤ ((signedDivisors l).sigma G).card := by
    refine Finset.card_le_card_of_injOn
      (fun z => (⟨z.1-z.2,z.2⟩ : Σ _ : ℤ, ℤ)) ?_ ?_
    · intro z hz
      obtain ⟨hzA,hz⟩ := Finset.mem_filter.mp hz
      obtain ⟨_,hy⟩ := Finset.mem_product.mp hzA
      have hx : z.2 + (z.1-z.2) = z.1 := by omega
      have hd := difference_dvd a b c d e (z.1-z.2) z.2
      have hG : f (z.2+(z.1-z.2)) - f z.2 = l := by rw [hx]; exact hz
      change z.1-z.2 ∣ f (z.2+(z.1-z.2)) - f z.2 at hd
      rw [hG] at hd
      exact Finset.mem_sigma.mpr
        ⟨mem_signedDivisors hl hd,Finset.mem_filter.mpr ⟨hy,hG⟩⟩
    · intro x _ y _ h
      have h₁ := congrArg (fun z : Σ _ : ℤ, ℤ => z.1) h
      have h₂ := congrArg (fun z : Σ _ : ℤ, ℤ => z.2) h
      change x.1-x.2=y.1-y.2 at h₁
      change x.2=y.2 at h₂
      exact Prod.ext (by omega) h₂
  refine hj.trans ?_
  rw [Finset.card_sigma]
  calc
    _ ≤ ∑ _ ∈ signedDivisors l, 3 := Finset.sum_le_sum fun u _ => by
      by_cases hu : u = 0
      · subst u
        simp [G,Ne.symm hl]
      · exact first_difference_count A ha hu l
    _ = 3*(signedDivisors l).card := by simp [Nat.mul_comm]
    _ ≤ _ := by
      have h := Nat.mul_le_mul_left 3 (signedDivisors_card l)
      simpa only [← Nat.mul_assoc] using h

def balancedPairs (A : Finset ℤ) (f : ℤ → ℤ) (l : ℤ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  ((A.product A).product (A.product A)).filter fun z =>
    z.1.1 + z.1.2 = z.2.1 + z.2.2 ∧ f z.1.1 + f z.1.2 - f z.2.1 - f z.2.2 = l

theorem balancedPairs_card (A : Finset ℤ) {a b c d e : ℤ} (ha : a ≠ 0) (l : ℤ) :
    (balancedPairs A (value a b c d e) l).card ≤ 4*A.card^2 := by
  let f := value a b c d e
  let G := fun x : ℤ × ℤ => A.filter fun y => f y + f (x.1+x.2-y) = f x.1+f x.2-l
  have hj : (balancedPairs A f l).card ≤ ((A.product A).sigma G).card := by
    refine Finset.card_le_card_of_injOn (fun z => (⟨z.1,z.2.1⟩ : Σ _ : ℤ × ℤ, ℤ)) ?_ ?_
    · intro z hz
      obtain ⟨hzA,hs,hl⟩ := Finset.mem_filter.mp hz
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hzA
      refine Finset.mem_sigma.mpr ⟨hx,Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hy).1,?_⟩⟩
      dsimp only [G]
      have h2 : z.1.1+z.1.2-z.2.1=z.2.2 := by omega
      rw [h2]
      change f z.1.1 + f z.1.2 - f z.2.1 - f z.2.2 = l at hl
      omega
    · intro x hx y hy h
      have h₁ := congrArg (fun z : Σ _ : ℤ × ℤ, ℤ => z.1) h
      have h₂ := congrArg (fun z : Σ _ : ℤ × ℤ, ℤ => z.2) h
      change x.1 = y.1 at h₁
      change x.2.1 = y.2.1 at h₂
      have hx' := (Finset.mem_filter.mp hx).2.1
      have hy' := (Finset.mem_filter.mp hy).2.1
      change x.1.1+x.1.2=x.2.1+x.2.2 at hx'
      change y.1.1+y.1.2=y.2.1+y.2.2 at hy'
      rw [h₁, h₂] at hx'
      exact Prod.ext h₁ (Prod.ext h₂ (by omega))
  refine hj.trans ?_
  rw [Finset.card_sigma]
  calc
    _ ≤ ∑ _ ∈ A.product A, 4 := Finset.sum_le_sum fun x _ =>
      reflected_value_count A ha (x.1+x.2) (f x.1+f x.2-l)
    _ = _ := by simp [Finset.card_product,pow_two,Nat.mul_comm]

theorem balancedPairs_nonzero_card (A : Finset ℤ) {a b c d e : ℤ} (ha : a ≠ 0)
    {l : ℤ} (hl : l ≠ 0) :
    (balancedPairs A (value a b c d e) l).card ≤ 8*l.natAbs.divisors.card^2 := by
  let f := value a b c d e
  let G := fun v : ℤ × ℤ => A.filter fun y => mixed a b c d e v.1 v.2 y = l
  let T := (signedDivisors l).product (signedDivisors l)
  have hj : (balancedPairs A f l).card ≤ (T.sigma G).card := by
    refine Finset.card_le_card_of_injOn
      (fun z => (⟨(z.1.1-z.2.1,z.1.2-z.2.1),z.2.1⟩ : Σ _ : ℤ × ℤ, ℤ)) ?_ ?_
    · intro z hz
      obtain ⟨hzA,hs,hl'⟩ := Finset.mem_filter.mp hz
      have hy := (Finset.mem_product.mp (Finset.mem_product.mp hzA).2).1
      let u := z.1.1-z.2.1
      let v := z.1.2-z.2.1
      have hu : z.2.1+u=z.1.1 := by dsimp [u]; omega
      have hv : z.2.1+v=z.1.2 := by dsimp [v]; omega
      change z.1.1 + z.1.2 = z.2.1 + z.2.2 at hs
      have huv : z.2.1+u+v=z.2.2 := by dsimp [u,v]; omega
      have hm : mixed a b c d e u v z.2.1 = l := by
        unfold mixed
        rw [huv,hu,hv]
        exact hl'
      have hd := mix_dvd a b c d e u v z.2.1
      rw [hm] at hd
      have hu' : u ∣ l := dvd_trans (dvd_mul_right _ _) hd
      have hv' : v ∣ l := dvd_trans (dvd_mul_left _ _) hd
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_product.mpr ⟨mem_signedDivisors hl hu',mem_signedDivisors hl hv'⟩,
          Finset.mem_filter.mpr ⟨hy,hm⟩⟩
    · intro x hx y hy h
      have h₁ := congrArg (fun z : Σ _ : ℤ × ℤ, ℤ => z.1.1) h
      have h₂ := congrArg (fun z : Σ _ : ℤ × ℤ, ℤ => z.1.2) h
      have h₃ := congrArg (fun z : Σ _ : ℤ × ℤ, ℤ => z.2) h
      change x.1.1-x.2.1 = y.1.1-y.2.1 at h₁
      change x.1.2-x.2.1 = y.1.2-y.2.1 at h₂
      change x.2.1 = y.2.1 at h₃
      have hx' := (Finset.mem_filter.mp hx).2.1
      have hy' := (Finset.mem_filter.mp hy).2.1
      change x.1.1+x.1.2=x.2.1+x.2.2 at hx'
      change y.1.1+y.1.2=y.2.1+y.2.2 at hy'
      exact Prod.ext (Prod.ext (by omega) (by omega)) (Prod.ext h₃ (by omega))
  refine hj.trans ?_
  rw [Finset.card_sigma]
  calc
    _ ≤ ∑ _ ∈ T, 2 := Finset.sum_le_sum fun v _ => by
      by_cases hu : v.1 = 0
      · simp [G,mixed,hu,Ne.symm hl]
      by_cases hv : v.2 = 0
      · simp [G,mixed,hv,Ne.symm hl]
      exact mixed_value_count A ha hu hv l
    _ = 2*(signedDivisors l).card^2 := by simp [T,pow_two,Nat.mul_comm]
    _ ≤ _ := by
      have h := pow_le_pow_left' (signedDivisors_card l) 2
      nlinarith

end QuarticSparseFibres

/-! Finite slicing in the Hughes--Wooley eighth-moment argument.
The size of each shifted slice is bounded by the unshifted slice by
averaging the squares of the two fibre cardinalities. -/

open Finset

namespace QuarticSparseCount

variable {α : Type*}

def slice (U : Finset α) (s w : α → ℤ) (h : ℤ) : Finset (α × α) :=
  (U.product U).filter fun z => s z.1-s z.2=h ∧ w z.1=w z.2

def count (U : Finset α) (s w : α → ℤ) (k : ℤ × ℤ) : ℕ :=
  (U.filter fun x => (s x,w x)=k).card

private def shift (h : ℤ) (k : ℤ × ℤ) : ℤ × ℤ := (k.1-h,k.2)

private theorem shift_injective (h : ℤ) : Function.Injective (shift h) := by
  intro x y hxy
  have h₁ := congrArg Prod.fst hxy
  have h₂ := congrArg Prod.snd hxy
  change x.1-h=y.1-h at h₁
  exact Prod.ext (by omega) h₂

theorem slice_eq_sum (U : Finset α) (s w : α → ℤ) (h : ℤ) :
    (slice U s w h).card =
      ∑ k ∈ U.image (fun x => (s x,w x)), count U s w k * count U s w (shift h k) := by
  classical
  let key : α → ℤ × ℤ := fun x => (s x,w x)
  let T := U.image key
  have hm : ∀ x ∈ slice U s w h, key x.1 ∈ T := by
    intro x hx
    exact Finset.mem_image_of_mem key (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
  rw [Finset.card_eq_sum_card_fiberwise (f := fun z : α × α => key z.1)
    (s := slice U s w h) (t := T) hm]
  refine Finset.sum_congr rfl fun k _ => ?_
  let L := U.filter fun x => key x=k
  let R := U.filter fun x => key x=shift h k
  change ((slice U s w h).filter fun z => key z.1=k).card = L.card * R.card
  rw [← Finset.card_product]
  congr 1
  ext z
  constructor
  · intro hz
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hz
    obtain ⟨hp,hs,hw⟩ := Finset.mem_filter.mp h₁
    have hk₁ := congrArg Prod.fst h₂
    have hk₂ := congrArg Prod.snd h₂
    change s z.1=k.1 at hk₁
    change w z.1=k.2 at hk₂
    have hk' : key z.2=shift h k := Prod.ext (by change s z.2=k.1-h; omega)
      (by change w z.2=k.2; exact hw.symm.trans hk₂)
    obtain ⟨hm₁,hm₂⟩ := Finset.mem_product.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hm₁,h₂⟩,Finset.mem_filter.mpr ⟨hm₂,hk'⟩⟩
  · intro hz
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hz
    obtain ⟨hm₁,hk₁⟩ := Finset.mem_filter.mp h₁
    obtain ⟨hm₂,hk₂⟩ := Finset.mem_filter.mp h₂
    have h₁s := congrArg Prod.fst hk₁
    have h₂s := congrArg Prod.fst hk₂
    change s z.1=k.1 at h₁s
    change s z.2=k.1-h at h₂s
    have h₁w := congrArg Prod.snd hk₁
    have h₂w := congrArg Prod.snd hk₂
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm₁,hm₂⟩, by omega, h₁w.trans h₂w.symm⟩,hk₁⟩

theorem shifted_square_le (U : Finset α) (s w : α → ℤ) (h : ℤ) :
    (∑ k ∈ U.image (fun x => (s x,w x)), count U s w (shift h k)^2) ≤
      ∑ k ∈ U.image (fun x => (s x,w x)), count U s w k^2 := by
  classical
  let T := U.image (fun x => (s x,w x))
  have hzero : ∀ k ∉ T, count U s w k=0 := by
    intro k hk
    unfold count
    have hempty : U.filter (fun x => (s x,w x)=k) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x hx he => hk (Finset.mem_image.mpr ⟨x,hx,he⟩)
    rw [hempty,Finset.card_empty]
  calc
    _ = ∑ k ∈ T.image (shift h), count U s w k^2 := by
      symm
      apply Finset.sum_image
      exact (shift_injective h).injOn
    _ ≤ ∑ k ∈ T.image (shift h) ∪ T, count U s w k^2 :=
      Finset.sum_le_sum_of_subset (Finset.subset_union_left)
    _ = _ := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro k _ hk
      simp [hzero k hk]

theorem slice_le_zero (U : Finset α) (s w : α → ℤ) (h : ℤ) :
    (slice U s w h).card ≤ (slice U s w 0).card := by
  let A := U.image (fun x => (s x,w x))
  let f := count U s w
  rw [slice_eq_sum, slice_eq_sum]
  have hh := shifted_square_le U s w h
  have hsum : (∑ k ∈ A, 2*(f k * f (shift h k))) ≤
      ∑ k ∈ A, ((f k)^2 + (f (shift h k))^2) := by
    apply Finset.sum_le_sum
    intro k _
    let x := f k
    let y := f (shift h k)
    have hI : 2*((x:ℤ)*(y:ℤ)) ≤ (x:ℤ)^2+(y:ℤ)^2 := by
      nlinarith [sq_nonneg ((x:ℤ)-(y:ℤ))]
    exact_mod_cast hI
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hsum
  change (∑ k ∈ A, f (shift h k)^2) ≤ ∑ k ∈ A, f k^2 at hh
  simp only [shift,sub_zero,Prod.mk.eta,← pow_two]
  change (∑ k ∈ A, f k*f (shift h k)) ≤ ∑ k ∈ A, f k^2
  omega

/-- Foliate the ordinary weighted-sum coincidences by the index difference. -/
theorem coincidences_le (U : Finset α) (s w : α → ℤ) (H : Finset ℤ)
    (hH : ∀ x ∈ U, ∀ y ∈ U, s x-s y∈H) :
    ((U.product U).filter fun z => w z.1=w z.2).card ≤ H.card * (slice U s w 0).card := by
  classical
  let P := (U.product U).filter fun z => w z.1=w z.2
  let d : α×α → ℤ := fun z => s z.1-s z.2
  have hm : ∀ z ∈ P, d z ∈ H := by
    intro z hz
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
    exact hH z.1 hx z.2 hy
  change P.card ≤ _
  rw [Finset.card_eq_sum_card_fiberwise hm]
  calc
    _ = ∑ h ∈ H, (slice U s w h).card := by
      refine Finset.sum_congr rfl fun h _ => ?_
      congr 1
      ext z
      simp only [P,d,slice,Finset.mem_filter]
      tauto
    _ ≤ ∑ _ ∈ H, (slice U s w 0).card :=
      Finset.sum_le_sum fun h _ => slice_le_zero U s w h
    _ = _ := by simp

theorem card_eq_sum_matching {β γ : Type*} [DecidableEq γ]
    (U : Finset α) (V : Finset β) (f : α → γ) (g : β → γ) (T : Finset γ)
    (hT : ∀ x ∈ U, f x ∈ T) :
    ((U ×ˢ V).filter fun z => f z.1=g z.2).card =
      ∑ t ∈ T, (U.filter fun x => f x=t).card*(V.filter fun y => g y=t).card := by
  classical
  let R := (U ×ˢ V).filter fun z => f z.1=g z.2
  have hm : ∀ z ∈ R, f z.1 ∈ T := by
    intro z hz
    exact hT _ (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  change R.card = _
  rw [Finset.card_eq_sum_card_fiberwise hm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.card_product]
  congr 1
  ext z
  simp only [R,Finset.mem_filter,Finset.mem_product]
  constructor
  · intro ⟨⟨⟨hU,hV⟩,h⟩,hf⟩
    exact ⟨⟨hU,hf⟩,hV,h.symm.trans hf⟩
  · intro ⟨⟨hU,hf⟩,hV,hg⟩
    exact ⟨⟨⟨hU,hV⟩,hf.trans hg.symm⟩,hf⟩

theorem sum_filter_card_eq {γ : Type*} [DecidableEq γ]
    (U : Finset α) (f : α → γ) (T : Finset γ)
    (hT : ∀ x ∈ U, f x∈T) :
    ∑ t ∈ T, (U.filter fun x => f x=t).card = U.card :=
  (Finset.card_eq_sum_card_fiberwise hT).symm

end QuarticSparseCount

/-! Combine the finite slicing and arithmetic fibres for Hughes--Wooley's
sparse eighth moment for quartics. -/

open Finset
open QuarticSparseFibres QuarticSparseCount

namespace QuarticSparseAssembly

abbrev Quad := (ℤ × ℤ) × (ℤ × ℤ)

def quad (A : Finset ℤ) : Finset Quad := (A ×ˢ A) ×ˢ (A ×ˢ A)

def pairSum (f : ℤ → ℤ) (p : ℤ × ℤ) : ℤ := f p.1+f p.2

def difference (f : ℤ → ℤ) (p : ℤ × ℤ) : ℤ := f p.1-f p.2

def differenceSum (f : ℤ → ℤ) (q : Quad) : ℤ := pairSum f q.1-pairSum f q.2

def indexPart (q : Quad) : ℤ := q.1.1+q.1.2

def total (f : ℤ → ℤ) (q : Quad) : ℤ := pairSum f q.1+pairSum f q.2

def collisions (A : Finset ℤ) (f : ℤ → ℤ) : Finset (Quad × Quad) :=
  (quad A ×ˢ quad A).filter fun p => total f p.1=total f p.2

private theorem four_count (A : Finset ℤ) (f : ℤ → ℤ) (L : Finset ℤ)
    (hL : ∀ x ∈ A ×ˢ A, difference f x ∈ L) :
    ((quad A).filter fun q => differenceSum f q=0).card ≤
      ∑ t ∈ L, (pairs A f t).card^2 := by
  let ψ : Quad → Quad := fun q => ((q.1.1,q.2.1),(q.2.2,q.1.2))
  have hi : Function.Injective ψ := by
    intro x y h
    have h11 := congrArg (fun z : Quad => z.1.1) h
    have h12 := congrArg (fun z : Quad => z.2.2) h
    have h21 := congrArg (fun z : Quad => z.1.2) h
    have h22 := congrArg (fun z : Quad => z.2.1) h
    exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)
  let V := (quad A).filter fun q => difference f q.1=difference f q.2
  have hcard : ((quad A).filter fun q => differenceSum f q=0).card ≤ V.card := by
    refine Finset.card_le_card_of_injOn ψ ?_ hi.injOn
    intro q hq
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hq
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hm
    obtain ⟨h3,h4⟩ := Finset.mem_product.mp h1
    obtain ⟨h5,h6⟩ := Finset.mem_product.mp h2
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h3,h5⟩,Finset.mem_product.mpr ⟨h6,h4⟩⟩,?_⟩
    dsimp [ψ,difference]
    unfold differenceSum pairSum at he
    omega
  refine hcard.trans_eq ?_
  unfold V quad
  rw [card_eq_sum_matching _ _ _ _ L hL]
  apply Finset.sum_congr rfl
  intro t _
  simp [pairs, difference, pow_two]
  rfl

private theorem zero_slice_count (A : Finset ℤ) (f : ℤ → ℤ) (L : Finset ℤ)
    (hL : ∀ q ∈ quad A, differenceSum f q ∈ L) :
    (slice (quad A) indexPart (total f) 0).card ≤
      ∑ t ∈ L, (balancedPairs A f t).card * ((quad A).filter fun q => differenceSum f q=t).card := by
  let U := (quad A).filter fun q => q.1.1+q.1.2=q.2.1+q.2.2
  let V := (U ×ˢ quad A).filter (fun z => differenceSum f z.1=differenceSum f z.2)
  let ψ : Quad × Quad → Quad × Quad := fun z => ((z.1.1,z.2.1),(z.2.2,z.1.2))
  have hi : Function.Injective ψ := by
    intro x y h
    have h11 := congrArg (fun z : Quad × Quad => z.1.1) h
    have h12 := congrArg (fun z : Quad × Quad => z.2.2) h
    have h21 := congrArg (fun z : Quad × Quad => z.1.2) h
    have h22 := congrArg (fun z : Quad × Quad => z.2.1) h
    exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)
  have hcard : (slice (quad A) indexPart (total f) 0).card ≤ V.card := by
    refine Finset.card_le_card_of_injOn ψ ?_ hi.injOn
    intro q hq
    obtain ⟨hm,hs,he⟩ := Finset.mem_filter.mp hq
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hm
    obtain ⟨h3,h4⟩ := Finset.mem_product.mp h1
    obtain ⟨h5,h6⟩ := Finset.mem_product.mp h2
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨h3,h5⟩,sub_eq_zero.mp hs⟩
    · exact Finset.mem_product.mpr ⟨h6,h4⟩
    · dsimp [ψ,differenceSum,pairSum]
      unfold total pairSum at he
      omega
  refine hcard.trans_eq ?_
  unfold V
  rw [card_eq_sum_matching U (quad A) _ _ L (fun q hq => hL q (Finset.mem_filter.mp hq).1)]
  apply Finset.sum_congr rfl
  intro t _
  congr 2
  ext q
  constructor
  · intro hq
    obtain ⟨hu,ht⟩ := Finset.mem_filter.mp hq
    obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨hm,hs,?_⟩
    unfold differenceSum pairSum at ht
    omega
  · intro hq
    obtain ⟨hm,hs,ht⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm,hs⟩,?_⟩
    unfold differenceSum pairSum
    omega

theorem collisions_bound (A : Finset ℤ) (N M T : ℕ) (hN : A ⊆ Icc 1 (N:ℤ)) (hT : 1 ≤ T)
    {a b c d e : ℤ} (ha : a ≠ 0)
    (hM : ∀ x ∈ A, (value a b c d e x).natAbs ≤ M)
    (hτ : ∀ m : ℕ, m ≤ 4*M → m.divisors.card ≤ T) :
    (collisions A (value a b c d e)).card ≤ (4*N+1)*96*T^2*A.card^4 := by
  classical
  let f := value a b c d e
  let H := Icc (-2*(N:ℤ)) (2*(N:ℤ))
  let L := Icc (-4*(M:ℤ)) (4*(M:ℤ))
  have habs (x : ℤ) (hx : x ∈ A) : -(M:ℤ) ≤ f x ∧ f x ≤ M := by
    have hc := hM x hx
    change (f x).natAbs ≤ M at hc
    omega
  have hL₁ : ∀ x ∈ A ×ˢ A, difference f x ∈ L := by
    intro x hx
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hx
    have h1 := habs _ h1
    have h2 := habs _ h2
    exact Finset.mem_Icc.mpr (by dsimp [difference]; constructor <;> omega)
  have hL₂ : ∀ q ∈ quad A, differenceSum f q ∈ L := by
    intro q hq
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hq
    obtain ⟨h3,h4⟩ := Finset.mem_product.mp h1
    obtain ⟨h5,h6⟩ := Finset.mem_product.mp h2
    have h3 := habs _ h3
    have h4 := habs _ h4
    have h5 := habs _ h5
    have h6 := habs _ h6
    exact Finset.mem_Icc.mpr (by dsimp [differenceSum,pairSum]; constructor <;> omega)
  have hτL (t : ℤ) (ht : t ∈ L) : t.natAbs.divisors.card ≤ T := by
    apply hτ
    have hh := Finset.mem_Icc.mp ht
    omega
  have htotal₁ : ∑ t ∈ L, (pairs A f t).card = A.card^2 := by
    rw [show (fun t : ℤ => (pairs A f t).card) =
        (fun t : ℤ => ((A ×ˢ A).filter fun x => difference f x=t).card) by rfl]
    rw [sum_filter_card_eq _ _ _ hL₁,Finset.card_product,pow_two]
  have htotal₂ : ∑ t ∈ L, ((quad A).filter fun q => differenceSum f q=t).card = A.card^4 := by
    rw [sum_filter_card_eq _ _ _ hL₂]
    simp only [quad,Finset.card_product]
    ring
  have h4 : ((quad A).filter fun q => differenceSum f q=0).card ≤ (16+6*T)*A.card^2 := by
    refine (four_count A f L hL₁).trans ?_
    have hz : 0 ∈ L := Finset.mem_Icc.mpr (by constructor <;> omega)
    rw [← Finset.sum_erase_add _ _ hz]
    have hsum : (∑ t ∈ L.erase 0, (pairs A f t).card^2) ≤
        6*T*∑ t ∈ L.erase 0, (pairs A f t).card := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨hn,hm⟩ := Finset.mem_erase.mp ht
      have hb : (pairs A f t).card ≤ 6*T :=
        (pairs_nonzero_card A (b := b) (c := c) (d := d) (e := e) ha hn).trans
          (Nat.mul_le_mul_left 6 (hτL t hm))
      simpa only [pow_two] using Nat.mul_le_mul_right (pairs A f t).card hb
    have hsub := Finset.sum_le_sum_of_subset (Finset.erase_subset 0 L) (f := fun t => (pairs A f t).card)
    have h0 := pow_le_pow_left' (pairs_zero_card A (b := b) (c := c) (d := d) (e := e) ha) 2
    rw [htotal₁] at hsub
    calc
      _ ≤ 6*T*A.card^2+(4*A.card)^2 := Nat.add_le_add
        (hsum.trans (Nat.mul_le_mul_left (6*T) hsub)) h0
      _ = _ := by ring
  have h0 : (slice (quad A) indexPart (total f) 0).card ≤ 96*T^2*A.card^4 := by
    refine (zero_slice_count A f L hL₂).trans ?_
    have hz : 0 ∈ L := Finset.mem_Icc.mpr (by constructor <;> omega)
    rw [← Finset.sum_erase_add _ _ hz]
    have hsum : (∑ t ∈ L.erase 0, (balancedPairs A f t).card *
        ((quad A).filter fun q => differenceSum f q=t).card) ≤
        8*T^2*∑ t ∈ L.erase 0, ((quad A).filter fun q => differenceSum f q=t).card := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨hn,hm⟩ := Finset.mem_erase.mp ht
      exact Nat.mul_le_mul_right _
        ((balancedPairs_nonzero_card A (b := b) (c := c) (d := d) (e := e) ha hn).trans
          (Nat.mul_le_mul_left 8 (pow_le_pow_left' (hτL t hm) 2)))
    have hsub := Finset.sum_le_sum_of_subset (Finset.erase_subset 0 L)
      (f := fun t => ((quad A).filter fun q => differenceSum f q=t).card)
    rw [htotal₂] at hsub
    have hb := Nat.mul_le_mul (balancedPairs_card A (b := b) (c := c) (d := d) (e := e) ha 0) h4
    have hn : 4*(16+6*T) ≤ 88*T^2 := by nlinarith [Nat.mul_le_mul_left T hT, sq_nonneg (T:ℤ)]
    calc
      _ ≤ 8*T^2*A.card^4+(4*A.card^2)*((16+6*T)*A.card^2) :=
        Nat.add_le_add (hsum.trans (Nat.mul_le_mul_left (8*T^2) hsub)) hb
      _ = (8*T^2+4*(16+6*T))*A.card^4 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hH : ∀ x ∈ quad A, ∀ y ∈ quad A, indexPart x-indexPart y ∈ H := by
    intro x hx y hy
    obtain ⟨x1,x2⟩ := Finset.mem_product.mp (Finset.mem_product.mp hx).1
    obtain ⟨y1,y2⟩ := Finset.mem_product.mp (Finset.mem_product.mp hy).1
    have hx1 := Finset.mem_Icc.mp (hN x1)
    have hx2 := Finset.mem_Icc.mp (hN x2)
    have hy1 := Finset.mem_Icc.mp (hN y1)
    have hy2 := Finset.mem_Icc.mp (hN y2)
    exact Finset.mem_Icc.mpr (by unfold indexPart; constructor <;> omega)
  have hHcard : H.card = 4*N+1 := by
    dsimp [H]
    rw [Int.card_Icc]
    omega
  have hf := coincidences_le (quad A) indexPart (total f) H hH
  rw [hHcard] at hf
  calc
    _ ≤ (4*N+1)*(slice (quad A) indexPart (total f) 0).card := hf
    _ ≤ (4*N+1)*(96*T^2*A.card^4) := Nat.mul_le_mul_left _ h0
    _ = _ := by ring

end QuarticSparseAssembly

/-! Divisor envelope extracted from the accepted Goldbach B13 module.
The donor credits goldbach-proofs PR #2468, revision
3d9be84b446f4e30f46b52e1c83dc7e49e4535d9 (Apache-2.0). -/

open Finset Filter

namespace QuarticSparseDivisors

noncomputable section

theorem divisorPower (K : ℕ) (hK : 0<K) :
    ∃ C : ℝ,1≤C ∧ ∀ n : ℕ, 0<n → (n.divisors.card:ℝ)^K ≤ C*n := by
  have hl := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) K (by norm_num : (1:ℝ)<2)).bound (by norm_num : (0:ℝ)<1)
  obtain ⟨E,hE⟩ := eventually_atTop.mp hl
  let c : ℝ := (2:ℝ)^K*((E:ℝ)+1)^K
  have hc : 1≤c := by
    dsimp [c]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) E]))
  have small (e : ℕ) : ((e:ℝ)+1)^K ≤ c*(2:ℝ)^e := by
    by_cases he : e<E
    · have hle : ((e:ℝ)+1)^K ≤ ((E:ℝ)+1)^K := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show e+1≤E+1 by omega)) _
      have h2 : (1:ℝ)≤2^K := one_le_pow₀ (by norm_num)
      have h3 : (1:ℝ)≤2^e := one_le_pow₀ (by norm_num)
      exact hle.trans ((le_mul_of_one_le_left (by positivity) h2).trans (le_mul_of_one_le_right (by positivity) h3))
    · have hs := hE (e+1) (by omega)
      simp only [Real.norm_eq_abs, Nat.cast_add, Nat.cast_one,
        abs_of_nonneg (pow_nonneg (by positivity : 0 ≤ (e : ℝ) + 1) K), one_mul, pow_succ] at hs
      rw [abs_of_nonneg (by positivity)] at hs
      have hK1 : (2:ℝ)≤2^K := by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hK)
      have hE1 : (1:ℝ)≤((E:ℝ)+1)^K := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) E])
      have hc2 : (2:ℝ)≤c := hK1.trans (le_mul_of_one_le_right (by positivity) hE1)
      exact hs.trans (by nlinarith [mul_le_mul_of_nonneg_right hc2 (by positivity : 0≤(2:ℝ)^e)])
  let P : ℕ := 2^K
  refine ⟨c^P,one_le_pow₀ hc,?_⟩
  intro n hn
  have hprod : (∏ p ∈ n.primeFactors,(p:ℝ)^(n.factorization p))=n := by
    exact_mod_cast (by simpa [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne' :
      (∏ p ∈ n.primeFactors,p^(n.factorization p))=n)
  have hlocal (p : ℕ) (hp : p∈n.primeFactors) :
      ((n.factorization p:ℝ)+1)^K ≤ (if p<P then c else 1)*(p:ℝ)^(n.factorization p) := by
    have h2 : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs with h
    · exact (small _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h2 _) (by linarith))
    · rw [one_mul]
      have he : ∀ e : ℕ,(e:ℝ)+1 ≤ (2:ℝ)^e := by
        intro e; induction e with
        | zero => norm_num
        | succ e ih => push_cast; rw [pow_succ]; linarith [show (0:ℝ)≤e by positivity]
      calc
        _ ≤ ((2:ℝ)^n.factorization p)^K := pow_le_pow_left₀ (by positivity) (he _) _
        _ = ((2:ℝ)^K)^n.factorization p := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 2^K≤p by omega)) _
  have hcount : ((n.primeFactors.filter (·<P)).card)≤P := by
    have : n.primeFactors.filter (·<P)⊆range P := fun _ h => mem_range.mpr (mem_filter.mp h).2
    simpa using card_le_card this
  have hfactor : (∏ p ∈ n.primeFactors, if p<P then c else 1)≤c^P := by
    rw [←prod_filter,prod_const]; exact pow_le_pow_right₀ hc hcount
  rw [Nat.card_divisors hn.ne',Nat.cast_prod,←prod_pow]
  simp only [Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p<P then c else 1)*(p:ℝ)^(n.factorization p) :=
      prod_le_prod₀ (fun _ _ => by positivity) hlocal
    _ ≤ _ := by rw [prod_mul_distrib,hprod]; exact mul_le_mul_of_nonneg_right hfactor (by positivity)

theorem divisor_envelope_at_power (k : ℕ) (hk : 0 < k) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n m : ℕ, m ≤ n →
    (m.divisors.card : ℝ) ≤ C * (n : ℝ) ^ (1 / (k : ℝ) : ℝ) := by
  obtain ⟨C, CLower, estimate⟩ := divisorPower k hk
  let p : ℝ := 1 / (k : ℝ)
  have CNonnegative : 0 ≤ C := zero_le_one.trans CLower
  refine ⟨C ^ p, Real.one_le_rpow CLower (by unfold p; positivity), fun n m upper => ?_⟩
  by_cases mPositive : 0 < m
  · have mReal : (m : ℝ) ≤ n := by exact_mod_cast upper
    have standard := (estimate m mPositive).trans (mul_le_mul_of_nonneg_left mReal CNonnegative)
    have powered := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg m.divisors.card) k) standard
      (show 0 ≤ p by dsimp [p]; positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m.divisors.card),
      Real.mul_rpow CNonnegative (Nat.cast_nonneg n)] at powered
    have kReal : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have kp : (k : ℝ) * p = 1 := by unfold p; field_simp
    rw [kp, Real.rpow_one] at powered
    exact powered
  · have mZero : m = 0 := by omega
    subst m
    simp only [Nat.divisors_zero, Finset.card_empty, Nat.cast_zero]
    positivity

end

end QuarticSparseDivisors

/-! Scale the finite quartic collision count using the subpower divisor bound. -/

open Finset Polynomial QuarticSparseFibres QuarticSparseAssembly

namespace QuarticSparseScale

private def coefficientSize (a b c d e : ℤ) : ℕ :=
  a.natAbs+b.natAbs+c.natAbs+d.natAbs+e.natAbs+1

private theorem value_le (a b c d e x : ℤ) (N : ℕ) (hN : 1 ≤ N)
    (hx : x ∈ Icc (1:ℤ) (N:ℤ)) :
    (value a b c d e x).natAbs ≤ coefficientSize a b c d e*N^4 := by
  have habs : x.natAbs ≤ N := by
    have hh := Finset.mem_Icc.mp hx
    omega
  have hp (j : ℕ) (hj : j ≤ 4) : x.natAbs^j ≤ N^4 :=
    (pow_le_pow_left' habs j).trans (pow_le_pow_right₀ hN hj)
  have h := Int.natAbs_add_le
    (a*x^4+b*x^3+c*x^2+d*x) e
  have h₁ := Int.natAbs_add_le (a*x^4+b*x^3+c*x^2) (d*x)
  have h₂ := Int.natAbs_add_le (a*x^4+b*x^3) (c*x^2)
  have h₃ := Int.natAbs_add_le (a*x^4) (b*x^3)
  simp only [Int.natAbs_mul, Int.natAbs_pow] at h h₁ h₂ h₃
  have ha := Nat.mul_le_mul_left a.natAbs (hp 4 le_rfl)
  have hb := Nat.mul_le_mul_left b.natAbs (hp 3 (by decide))
  have hc := Nat.mul_le_mul_left c.natAbs (hp 2 (by decide))
  have hd := Nat.mul_le_mul_left d.natAbs (show x.natAbs ≤ N^4 by simpa using hp 1 (by decide))
  have he := Nat.mul_le_mul_left e.natAbs (show 1 ≤ N^4 by simpa using hp 0 (by decide))
  change ((a*x^4+b*x^3+c*x^2+d*x)+e).natAbs ≤ _
  unfold coefficientSize
  simp only [Nat.add_mul, one_mul] at *
  omega

theorem eval_collisions_rpow
    (hDiv : ∀ k : ℕ, 0 < k → ∃ C : ℝ, 1 ≤ C ∧ ∀ n m : ℕ, m ≤ n →
      (m.divisors.card : ℝ) ≤ C * (n : ℝ) ^ (1 / (k : ℝ) : ℝ))
    (P : Polynomial ℤ) (hP : P.natDegree = 4) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℤ, A ⊆ Icc 1 (N:ℤ) →
      ((collisions A (fun t => P.eval t)).card : ℝ) ≤ C*(N:ℝ)^(1+ε)*(A.card:ℝ)^4 := by
  let k := ⌈8/ε⌉₊ + 1
  have hk : 0 < k := by dsimp [k]; omega
  obtain ⟨D,hD,hDiv⟩ := hDiv k hk
  let s : ℝ := 1/(k:ℝ)
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hsε : 8*s ≤ ε := by
    have hkr : (0:ℝ) < k := by exact_mod_cast hk
    have hcap : 8/ε ≤ (k:ℝ) := by
      dsimp [k]
      have hh := Nat.le_ceil (8/ε)
      push_cast
      linarith
    have hcap' := (div_le_iff₀ hε).mp hcap
    dsimp [s]
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hkr]
    nlinarith
  let B := coefficientSize (P.coeff 4) (P.coeff 3) (P.coeff 2) (P.coeff 1) (P.coeff 0)
  have hB : 1 ≤ B := by dsimp [B,coefficientSize]; omega
  let C : ℝ := 1920*D^2*(4*(B:ℝ))^(2*s)
  have hC : 0 < C := by
    have hBr : (0:ℝ) < B := by exact_mod_cast hB
    dsimp [C]
    positivity
  refine ⟨C,hC,?_⟩
  intro N hN A hA
  let M := B*N^4
  have hM : 1 ≤ M := by
    have hp : 1 ≤ N^4 := one_le_pow₀ hN
    exact le_trans hB (by simpa [M] using Nat.mul_le_mul_left B hp)
  let V := D*(4*(M:ℝ))^s
  have hV : 1 ≤ V := by
    have hMr : (1:ℝ) ≤ M := by exact_mod_cast hM
    have hh : 1 ≤ (4*(M:ℝ))^s := Real.one_le_rpow (by linarith) hs
    unfold V
    nlinarith
  let T := ⌈V⌉₊
  have hVT : V ≤ (T:ℝ) := Nat.le_ceil V
  have hT : 1 ≤ T := by exact_mod_cast hV.trans hVT
  have hTU : (T:ℝ) ≤ 2*V := (Nat.ceil_lt_add_one (by linarith : 0 ≤ V)).le.trans (by linarith)
  have hτ (m : ℕ) (hm : m ≤ 4*M) : m.divisors.card ≤ T := by
    have hh := hDiv (4*M) m hm
    push_cast at hh
    exact_mod_cast hh.trans hVT
  have ha : P.coeff 4 ≠ 0 := by
    have hne : P ≠ 0 := by intro h; simp [h] at hP
    rw [← hP]
    exact Polynomial.leadingCoeff_ne_zero.mpr hne
  have hpol := collisions_bound A N M T hA hT ha
    (fun x hx => value_le _ _ _ _ _ _ N hN (hA hx)) hτ
  have hcast : ((collisions A (fun t => P.eval t)).card : ℝ) ≤
      (4*(N:ℝ)+1)*96*(T:ℝ)^2*(A.card:ℝ)^4 := by
    simp_rw [eval_value P hP]
    exact_mod_cast hpol
  have hNr : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hV₂ : (T:ℝ)^2 ≤ 4*D^2*(4*(B:ℝ))^(2*s)*(N:ℝ)^(8*s) := by
    calc
      _ ≤ (2*V)^2 := pow_le_pow_left₀ (by positivity) hTU 2
      _ = 4*D^2*(4*(M:ℝ))^(2*s) := by
        have hbase : 0 < 4*(M:ℝ) := by exact_mod_cast show 0 < 4*M by omega
        dsimp [V]
        rw [show 2*s=s+s by ring, Real.rpow_add hbase]
        ring
      _ = _ := by
        have hNpow : (N:ℝ)^(8*s) = ((N:ℝ)^4)^(2*s) := by
          rw [show 8*s=(4:ℝ)*(2*s) by ring]
          exact Real.rpow_natCast_mul (by positivity) 4 (2*s)
        have heq : 4*(M:ℝ) = (4*(B:ℝ))*(N:ℝ)^4 := by
          dsimp [M]
          push_cast
          ring
        rw [heq, Real.mul_rpow (by positivity) (by positivity), hNpow]
        ring
  refine hcast.trans ?_
  calc
    _ ≤ (5*(N:ℝ))*96*(4*D^2*(4*(B:ℝ))^(2*s)*(N:ℝ)^(8*s))*(A.card:ℝ)^4 := by
      gcongr
      linarith
    _ ≤ (5*(N:ℝ))*96*(4*D^2*(4*(B:ℝ))^(2*s)*(N:ℝ)^ε)*(A.card:ℝ)^4 := by
      gcongr
    _ = C*(N:ℝ)^(1+ε)*(A.card:ℝ)^4 := by
      rw [Real.rpow_add (by linarith : 0 < (N:ℝ)), Real.rpow_one]
      dsimp [C]
      ring

theorem eval_collisions_rpow_unconditional (P : Polynomial ℤ) (hP : P.natDegree = 4)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℤ, A ⊆ Icc 1 (N:ℤ) →
      ((collisions A (fun t => P.eval t)).card : ℝ) ≤ C*(N:ℝ)^(1+ε)*(A.card:ℝ)^4 :=
  eval_collisions_rpow QuarticSparseDivisors.divisor_envelope_at_power P hP ε hε

end QuarticSparseScale

open Finset Filter MeasureTheory AddCircle
open scoped BigOperators Topology

namespace QuarticGoldbachAssemble

private theorem rpow_then_pow {x r : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    (x ^ r)^j = x ^ (r * (j:ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]

private theorem norm_rpow_memLp_for {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {r : ℝ} (hr : 0 < r) {f : α → ℝ} (hmeas : AEStronglyMeasurable f μ)
    (hnonneg : ∀ x, 0 ≤ f x) (hint : Integrable (fun x => f x ^ r) μ) :
    MemLp f (ENNReal.ofReal r) μ := by
  apply (integrable_norm_rpow_iff hmeas (by simp [hr]) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal hr.le]
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hnonneg _)] using hint

theorem eighth_holder {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g : α → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ)
    (hfi : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hg8 : Integrable (fun x => g x ^ 8) μ) :
    (∫ x, f x * g x ∂μ)^8 ≤ (∫ x, f x^2 ∂μ) * (∫ x, f x ∂μ)^6 * (∫ x, g x^8 ∂μ) := by
  let u : α → ℝ := fun x => f x ^ (3/4:ℝ)
  let v : α → ℝ := fun x => f x ^ (1/4:ℝ) * g x
  have hu0 (x : α) : 0 ≤ u x := Real.rpow_nonneg (hf x) _
  have hv0 (x : α) : 0 ≤ v x := mul_nonneg (Real.rpow_nonneg (hf x) _) (hg x)
  have hv4 (x : α) : v x ^ (4:ℝ) = f x * g x ^ 4 := by
    dsimp [v]
    rw [Real.mul_rpow (Real.rpow_nonneg (hf x) _) (hg x), ← Real.rpow_mul (hf x)]
    norm_num [Real.rpow_natCast]
  have hu43 (x : α) : u x ^ (4/3:ℝ) = f x := by
    dsimp [u]
    rw [← Real.rpow_mul (hf x)]
    norm_num
  have huv (x : α) : u x * v x = f x * g x := by
    dsimp [u, v]
    rw [← mul_assoc, ← Real.rpow_add' (hf x) (by norm_num : (3/4:ℝ)+1/4 ≠ 0)]
    norm_num
  have hℓ2 : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hℓ4 : (4/3:ℝ).HolderConjugate 4 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hfLp : MemLp f (ENNReal.ofReal 2) μ :=
    norm_rpow_memLp_for (by norm_num) hfm hf (by simpa only [Real.rpow_two] using hf2)
  have hgLp : MemLp (fun x => g x ^ 4) (ENNReal.ofReal 2) μ := by
    refine norm_rpow_memLp_for (by norm_num) ?_ (fun x => pow_nonneg (hg x) _) ?_
    · exact (hgm.aemeasurable.pow_const _).aestronglyMeasurable
    · simpa only [Real.rpow_two, ← pow_mul, show (4:ℕ) * 2 = 8 by decide] using hg8
  have hj : Integrable (fun x => f x * (g x)^4) μ := by
    have hb : MemLp f 2 μ := by simpa using hfLp
    have hc : MemLp (fun x => g x ^ 4) 2 μ := by simpa using hgLp
    exact hb.integrable_mul hc
  have huLp : MemLp u (ENNReal.ofReal (4/3)) μ := by
    refine norm_rpow_memLp_for (by norm_num) ?_ hu0 ?_
    · exact (Real.continuous_rpow_const (by norm_num : 0 ≤ (3/4:ℝ))).measurable.comp_aemeasurable
        hfm.aemeasurable |>.aestronglyMeasurable
    · simpa only [hu43] using hfi
  have hvLp : MemLp v (ENNReal.ofReal 4) μ := by
    refine norm_rpow_memLp_for (by norm_num) ?_ hv0 ?_
    · exact ((Real.continuous_rpow_const (by norm_num : 0 ≤ (1/4:ℝ))).measurable.comp_aemeasurable
        hfm.aemeasurable |>.aestronglyMeasurable).mul hgm
    · simpa only [hv4] using hj
  have hC := integral_mul_le_Lp_mul_Lq_of_nonneg hℓ2
    (ae_of_all μ hf) (ae_of_all μ fun x => pow_nonneg (hg x) 4) hfLp hgLp
  have hCS : (∫ x, f x * g x ^ 4 ∂μ) ≤
      (∫ x, f x ^ 2 ∂μ) ^ (1/2:ℝ) * (∫ x, g x ^ 8 ∂μ) ^ (1/2:ℝ) := by
    simpa only [Real.rpow_two, ← pow_mul] using hC
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hℓ4
    (ae_of_all μ hu0) (ae_of_all μ hv0) huLp hvLp
  have hFG : (∫ x, f x * g x ∂μ) ≤
      (∫ x, f x ∂μ) ^ (3/4:ℝ) * (∫ x, f x * g x ^ 4 ∂μ) ^ (1/4:ℝ) := by
    rw [show (1 / (4 / 3) : ℝ) = 3/4 by norm_num] at hH
    simpa only [huv, hu43, hv4] using hH
  let A := ∫ x, f x ∂μ
  let B := ∫ x, f x ^ 2 ∂μ
  let D := ∫ x, g x ^ 8 ∂μ
  let J := ∫ x, f x * g x ^ 4 ∂μ
  have hA : 0 ≤ A := integral_nonneg hf
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hD : 0 ≤ D := integral_nonneg fun x => pow_nonneg (hg x) _
  have hJ : 0 ≤ J := integral_nonneg fun x => mul_nonneg (hf x) (pow_nonneg (hg x) _)
  have hmono := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hJ hCS (by norm_num : 0 ≤ (1/4:ℝ)))
    (Real.rpow_nonneg hA (3/4))
  change _ ≤ A ^ (3/4:ℝ) * J ^ (1/4:ℝ) at hFG
  have hpow := pow_le_pow_left₀ (integral_nonneg fun x => mul_nonneg (hf x) (hg x))
    (hFG.trans hmono) 8
  convert hpow using 1
  change B * A ^ 6 * D =
    (A ^ (3/4:ℝ) * ((B ^ (1/2:ℝ) * D ^ (1/2:ℝ)) ^ (1/4:ℝ))) ^ 8
  rw [mul_pow, rpow_then_pow hA, rpow_then_pow
    (mul_nonneg (Real.rpow_nonneg hB _) (Real.rpow_nonneg hD _))]
  rw [show (3/4:ℝ) * (8:ℕ) = (6:ℕ) by norm_num,
    show (1/4:ℝ) * (8:ℕ) = 2 by norm_num, Real.rpow_natCast, Real.rpow_two, mul_pow,
    rpow_then_pow hB, rpow_then_pow hD]
  norm_num
  ring

noncomputable def polyWave (A : Finset ℕ) (m : ℕ → ℤ) (t : AddCircle (1:ℝ)) : ℂ :=
  ∑ n ∈ A, fourier (-m n) t

theorem polyWave_continuous (A : Finset ℕ) (m : ℕ → ℤ) : Continuous (polyWave A m) := by
  exact continuous_finsetSum _ fun n _ => map_continuous (fourier (-m n))

theorem signed_coefficient_sum (A : Finset ℕ) (m : ℕ → ℤ) (W : AddCircle (1:ℝ) → ℂ)
    (hW : Integrable W haarAddCircle) (c : ℝ)
    (hcoef : ∀ n ∈ A, c ≤ (fourierCoeff W (m n)).re) :
    c * (A.card:ℝ) ≤ ∫ t : AddCircle (1:ℝ), ‖W t‖ * ‖polyWave A m t‖ ∂haarAddCircle := by
  calc
    _ = ∑ n ∈ A, c := by simp [mul_comm]
    _ ≤ ∑ n ∈ A, (fourierCoeff W (m n)).re := sum_le_sum hcoef
    _ = (∫ t : AddCircle (1:ℝ), polyWave A m t * W t ∂haarAddCircle).re := by
      rw [← Complex.re_sum]
      simp only [fourierCoeff, smul_eq_mul]
      congr 1
      have hi (n : ℕ) (_ : n ∈ A) : Integrable
          (fun t : AddCircle (1:ℝ) => fourier (-m n) t * W t) haarAddCircle := by
        simpa only [smul_eq_mul] using hW.fourier_smul (-m n)
      rw [← integral_finsetSum A hi]
      congr 1
      funext t
      simp only [polyWave, sum_mul]
    _ ≤ ‖∫ t : AddCircle (1:ℝ), polyWave A m t * W t ∂haarAddCircle‖ :=
      Complex.re_le_norm _
    _ ≤ (∫ t : AddCircle (1:ℝ), ‖polyWave A m t * W t‖ ∂haarAddCircle) :=
      norm_integral_le_integral_norm _
    _ = _ := by simp only [norm_mul, mul_comm]

end QuarticGoldbachAssemble

namespace QuarticGoldbachAssemble

theorem cardinal_from_explicit_moments {ε η c A B D K : ℝ}
    (_hε : 0 < ε) (hη : 0 < η) (hηε : 36*η ≤ 3*ε)
    (hc : 0 < c) (hA : 0 < A) (hB : 0 < B) (hD : 0 < D) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X N z : ℝ), 0 < X → 1 ≤ N → 0 ≤ z → X ≤ K*N^4 →
      (c*X*z)^8 ≤ (B*X^(5/2+3*η)) * (A*X^(1+η))^6 * (D*N^(1+ε)*z^4) →
      z ≤ C*N^(3/4+ε) := by
  let κ : ℝ := 1/2+9*η
  let U : ℝ := B*A^6*D
  let C : ℝ := ((U*K^κ)/c^8) ^ (1/4:ℝ)
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have hU : 0 < U := by dsimp [U]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro X N z hX hN hz hXK hBound
  have hNp : 0 < N := zero_lt_one.trans_le hN
  by_cases hz0 : z = 0
  · rw [hz0]
    positivity
  have hZ : 0 < z := lt_of_le_of_ne hz (Ne.symm hz0)
  have hxp : X ^ (5/2+3*η) * (X^(1+η))^6 = X^8 * X^κ := by
    rw [rpow_then_pow hX.le, ← Real.rpow_add hX]
    have hExp : (5/2+3*η) + (1+η)*(6:ℕ) = 8+κ := by dsimp [κ]; ring
    rw [hExp, Real.rpow_add hX, show (8:ℝ) = ((8:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hp : (X^8*z^4)*(c^8*z^4) ≤ (X^8*z^4)*(U*X^κ*N^(1+ε)) := by
    calc
      _ = (c*X*z)^8 := by ring
      _ ≤ _ := hBound
      _ = (X^8*z^4)*(U*X^κ*N^(1+ε)) := by
        rw [mul_pow A]
        calc
          _ = (B*A^6*D) * (X^(5/2+3*η) * (X^(1+η))^6) * N^(1+ε) * z^4 := by ring
          _ = _ := by rw [hxp]; dsimp [U]; ring
  have hsmall := le_of_mul_le_mul_left hp (by positivity : 0 < X^8*z^4)
  have hscale : X^κ ≤ K^κ * N^(4*κ) := by
    calc
      _ ≤ (K*N^4)^κ := Real.rpow_le_rpow hX.le hXK hκ
      _ = _ := by
        rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hNp.le]
        norm_num
  have hpowN : N^(4*κ)*N^(1+ε) ≤ N^(4*(3/4+ε)) := by
    rw [← Real.rpow_add hNp]
    apply Real.rpow_le_rpow_of_exponent_le hN
    dsimp [κ]
    linarith
  have hC4 : C^4 = (U*K^κ)/c^8 := by
    dsimp [C]
    rw [rpow_then_pow (by positivity)]
    norm_num
  have hZpow : z^4 ≤ (C*N^(3/4+ε))^4 := by
    have hbound' : c^8*z^4 ≤ U*K^κ*N^(4*(3/4+ε)) := by
      calc
        _ ≤ _ := hsmall
        _ ≤ U*(K^κ*N^(4*κ))*N^(1+ε) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale hU.le) (by positivity)
        _ = U*K^κ*(N^(4*κ)*N^(1+ε)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpowN (by positivity)
    rw [mul_pow, hC4, rpow_then_pow hNp.le]
    rw [show (3/4+ε)*(4:ℕ) = 4*(3/4+ε) by push_cast; ring]
    calc
      _ ≤ U*K^κ*N^(4*(3/4+ε))/c^8 :=
        (le_div_iff₀ (pow_pos hc 8)).mpr (by simpa only [mul_comm (z^4)] using hbound')
      _ = _ := by ring
  exact (pow_le_pow_iff_left₀ hz (by positivity) (by decide : (4:ℕ) ≠ 0)).mp hZpow

def missing (P : Polynomial ℤ) (n : ℕ) : Prop :=
  ¬∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p:ℤ) + (q:ℤ) = 2 * P.eval (n:ℤ)

theorem bad_count_mod_one (P : Polynomial ℤ) (N d a b : ℕ) (hd : d = 1)
    (ha : a < d) (hb : b < d) (u : ℝ)
    (h : by classical exact (((Icc 1 N).filter (missing P)).card : ℝ) ≤ u) :
    let bad : ℕ → Prop := fun n => (d:ℤ) ∣ (2:ℤ)*P.eval (n:ℤ)-(a:ℤ)-(b:ℤ) ∧
      ¬∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p:ℤ)+(q:ℤ)=2*P.eval (n:ℤ) ∧
        Nat.mod p d = a ∧ Nat.mod q d = b
    ∀ [i : DecidablePred bad], (((Icc 1 N).filter bad).card : ℝ) ≤ u := by
  subst d
  have ha0 : a = 0 := by omega
  have hb0 : b = 0 := by omega
  subst a
  subst b
  classical
  intro bad i
  have hmod (k : ℕ) : Nat.mod k 1 = 0 := Nat.mod_one k
  have hh : (Icc (1:ℕ) N).filter bad = (Icc (1:ℕ) N).filter (missing P) := by
    ext n
    simp [bad, missing, hmod]
  rwa [hh]

end QuarticGoldbachAssemble

open Finset Filter MeasureTheory AddCircle
open scoped BigOperators

namespace QuarticMomentBridge

open QuarticGoldbachAssemble
open QuarticSparseAssembly

noncomputable def frequency (P : Polynomial ℤ) (n : ℕ) : ℤ := 2 * P.eval (n:ℤ)

private def tuple (A : Finset ℕ) (u : Fin 4 → (↥A)) : Quad :=
  ((((u 0 : ℕ):ℤ), ((u 1 : ℕ):ℤ)), (((u 2 : ℕ):ℤ), ((u 3 : ℕ):ℤ)))

private theorem tuple_injective (A : Finset ℕ) : Function.Injective (tuple A) := by
  intro u v h
  funext i
  apply Subtype.ext
  fin_cases i
  · exact Int.ofNat.inj (congrArg (fun q : Quad => q.1.1) h)
  · exact Int.ofNat.inj (congrArg (fun q : Quad => q.1.2) h)
  · exact Int.ofNat.inj (congrArg (fun q : Quad => q.2.1) h)
  · exact Int.ofNat.inj (congrArg (fun q : Quad => q.2.2) h)

private theorem tuple_mem (A : Finset ℕ) (u : Fin 4 → (↥A)) :
    tuple A u ∈ quad (A.image (fun n : ℕ => (n:ℤ))) := by
  have hi (i : Fin 4) : ((u i : ℕ):ℤ) ∈ A.image (fun n : ℕ => (n:ℤ)) :=
    mem_image_of_mem _ (u i).property
  simpa only [tuple, quad, mem_product] using And.intro (And.intro (hi 0) (hi 1))
    (And.intro (hi 2) (hi 3))

theorem sparse_eighth (P : Polynomial ℤ) (hP : P.natDegree = 4) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ A ⊆ Icc 1 N,
      (∫ t : AddCircle (1:ℝ), ‖polyWave A (frequency P) t‖^8 ∂haarAddCircle) ≤
        C*(N:ℝ)^(1+ε)*(A.card:ℝ)^4 := by
  classical
  obtain ⟨C,hC,hBound⟩ := QuarticSparseScale.eval_collisions_rpow_unconditional P hP ε hε
  refine ⟨C,hC,?_⟩
  intro N hN A hA
  let B := A.image (fun n : ℕ => (n:ℤ))
  let m := frequency P
  let f : ℕ → ℤ := fun n => -m n
  let v : (Fin 4 → (↥A)) → ℤ := fun u => ∑ i : Fin 4, f (u i)
  let T : Finset ((Fin 4 → (↥A)) × (Fin 4 → (↥A))) := univ.filter (fun u => v u.1 = v u.2)
  let S : ℝ → ℂ := fun t => ∑ j : (↥A), Complex.exp (2*(Real.pi:ℂ)*Complex.I*(f j:ℂ)*(t:ℂ))
  have hB : B ⊆ Icc (1:ℤ) (N:ℤ) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp (hA hi)
    exact mem_Icc.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  have hcardB : B.card = A.card := card_image_of_injective _ (fun i j hij => by exact_mod_cast hij)
  have hmode (t : ℝ) : polyWave A m (t : AddCircle (1:ℝ)) = S t := by
    unfold polyWave S
    simp only [fourier_coe_apply, Complex.ofReal_one, div_one, f]
    exact (Finset.sum_coe_sort _ _).symm
  have horth := Conjectures.Cuts.Task15427979739773da697a0459 f A 4
  change (∫ t in (0:ℝ)..1, ‖S t‖^8) = (T.card:ℝ) at horth
  have hLift : (∫ t : AddCircle (1:ℝ), ‖polyWave A m t‖^8 ∂haarAddCircle) = (T.card:ℝ) := by
    rw [AddCircle.integral_haarAddCircle, inv_one, one_smul]
    rw [← AddCircle.intervalIntegral_preimage (1:ℝ) (0:ℝ) (fun t => ‖polyWave A m t‖^8), zero_add]
    simpa only [hmode] using horth
  have ht (u : Fin 4 → (↥A)) : v u = (-2:ℤ) * total (fun z => P.eval z) (tuple A u) := by
    simp only [v, f, m, frequency, Fin.sum_univ_four, tuple, total, pairSum]
    ring
  have hT : T.card ≤ (collisions B (fun z => P.eval z)).card := by
    let mapTuple := Prod.map (tuple A) (tuple A)
    refine card_le_card_of_injOn mapTuple ?_ ((tuple_injective A).prodMap (tuple_injective A)).injOn
    intro z hz
    obtain ⟨_,he⟩ := mem_filter.mp hz
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨tuple_mem A z.1, tuple_mem A z.2⟩, ?_⟩
    rw [ht,ht] at he
    change total (fun z => P.eval z) (tuple A z.1) = total (fun z => P.eval z) (tuple A z.2)
    omega
  rw [hLift]
  exact (Nat.cast_le.mpr hT).trans (hcardB ▸ hBound N hN B hB)

end QuarticMomentBridge

open Finset Filter
open scoped Topology

namespace QuarticGoldbachDyadic

/-- Summing an eventual estimate on upper-half shells preserves the exponent. -/
theorem full_count_of_half_shell (bad : ℕ → Prop) [DecidablePred bad]
    {s C : ℝ} (hs : 0 < s) (hC : 0 < C) {T : ℕ}
    (hShell : ∀ N ≥ T, (((Ioc (N / 2) N).filter bad).card : ℝ) ≤ C * (N : ℝ) ^ s) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 2 ≤ N →
      (((Icc 1 N).filter bad).card : ℝ) ≤ D * (N : ℝ) ^ s := by
  let Q : ℝ := (2 : ℝ) ^ s
  have hQ : 1 < Q := Real.one_lt_rpow (by norm_num) hs
  let D : ℝ := C / (1 - Q⁻¹) + (T : ℝ) + 2
  have hq : 0 < 1 - Q⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hQ)
  have hD : 0 < D := by dsimp [D]; positivity
  have hFrac : 0 ≤ C / (1 - Q⁻¹) := div_nonneg hC.le hq.le
  have hTD : (T : ℝ) ≤ D := by dsimp [D]; linarith only [hFrac]
  have hTwoD : (2 : ℝ) ≤ D := by dsimp [D]; linarith only [hFrac, Nat.cast_nonneg (α := ℝ) T]
  have hDC : C ≤ D * (1 - Q⁻¹) := by
    refine (le_of_eq (div_mul_cancel₀ C hq.ne').symm).trans ?_
    apply mul_le_mul_of_nonneg_right _ hq.le
    dsimp [D]
    linarith only [Nat.cast_nonneg (α := ℝ) T]
  refine ⟨D, hD, ?_⟩
  suffices hf : ∀ N : ℕ, (((Icc 1 N).filter bad).card : ℝ) ≤ D * (N : ℝ) ^ s from
    fun N _ => hf N
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hN0 : N = 0
    · subst N
      simp [Real.zero_rpow hs.ne']
    have hN1 : 1 ≤ N := by omega
    have hNpow : 1 ≤ (N : ℝ) ^ s := Real.one_le_rpow (Nat.one_le_cast.mpr hN1) hs.le
    by_cases hN : max T 2 ≤ N
    · have hcard : ((Icc 1 N).filter bad).card ≤
          ((Icc 1 (N / 2)).filter bad).card + ((Ioc (N / 2) N).filter bad).card := by
        refine (card_le_card ?_).trans (card_union_le _ _)
        intro n hn
        rcases mem_filter.mp hn with ⟨hn, hb⟩
        rcases mem_Icc.mp hn with ⟨h1, hN⟩
        exact mem_union.mpr (if hp : n ≤ N / 2
          then .inl (mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, hp⟩, hb⟩)
          else .inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_not_ge hp, hN⟩, hb⟩))
      have hnDiv : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        exact_mod_cast Nat.div_mul_le_self N 2
      have hpow : ((N / 2 : ℕ) : ℝ) ^ s ≤ (N : ℝ) ^ s / Q := by
        rw [← Real.div_rpow (Nat.cast_nonneg N) (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) hnDiv hs.le
      have hSplit : (((Icc 1 N).filter bad).card : ℝ) ≤
          (((Icc 1 (N / 2)).filter bad).card : ℝ) + (((Ioc (N / 2) N).filter bad).card : ℝ) := by
        exact_mod_cast hcard
      calc
        _ ≤ _ := hSplit
        _ ≤ D * ((N / 2 : ℕ) : ℝ) ^ s + C * (N : ℝ) ^ s := by
          exact add_le_add (ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hN0) (by decide)))
            (hShell _ (le_of_max_le_left hN))
        _ ≤ D * ((N : ℝ) ^ s / Q) + C * (N : ℝ) ^ s := by
          exact add_le_add (mul_le_mul_of_nonneg_left hpow hD.le) le_rfl
        _ = (D * Q⁻¹ + C) * (N : ℝ) ^ s := by rw [div_eq_mul_inv]; ring
        _ ≤ D * (N : ℝ) ^ s := mul_le_mul_of_nonneg_right (by linarith only [hDC]) (by positivity)
    · have hcard : ((Icc 1 N).filter bad).card ≤ N :=
        (card_filter_le ..).trans_eq (by simp)
      have hsmall : N ≤ T ∨ N ≤ 2 := by omega
      have hND : (N : ℝ) ≤ D := hsmall.elim
        (fun h => (Nat.cast_le.mpr h).trans hTD) (fun h => (Nat.cast_le.mpr h).trans hTwoD)
      exact (Nat.cast_le.mpr hcard).trans (hND.trans (le_mul_of_one_le_right hD.le hNpow))

/-- Positive quartics have values of order `N^4` throughout the upper half-shell. -/
theorem quartic_shell_value (P : Polynomial ℤ) (hP : P.natDegree = 4)
    (hLead : 0 < P.leadingCoeff) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ T : ℕ, ∀ N ≥ T, ∀ n ∈ Ioc (N / 2) N,
      c₁ * (N : ℝ) ^ 4 ≤ 2 * ((P.eval (n : ℤ) : ℤ) : ℝ) ∧
      2 * ((P.eval (n : ℤ) : ℤ) : ℝ) ≤ c₂ * (N : ℝ) ^ 4 := by
  let Q := P.map (Int.castRingHom ℝ)
  let a : ℝ := (P.leadingCoeff : ℝ)
  have ha : 0 < a := Int.cast_pos.mpr hLead
  have hcast : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  have hP0 : P ≠ 0 := by
    intro hzero
    rw [hzero] at hP
    simp at hP
  have hDegree : Q.degree = ((Polynomial.X : Polynomial ℝ) ^ 4).degree := by
    dsimp only [Q]
    rw [Polynomial.degree_map_eq_of_injective hcast, Polynomial.degree_eq_natDegree hP0, hP]
    simp
  have hQLead : Q.leadingCoeff = a := Polynomial.leadingCoeff_map_of_injective hcast _
  have hLimit : Tendsto (fun x : ℝ => Q.eval x / x ^ 4) atTop (𝓝 a) := by
    simpa [hQLead] using Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq hDegree
  have hEval (n : ℕ) : Q.eval (n : ℝ) = ((P.eval (n : ℤ) : ℤ) : ℝ) := by
    simpa only [Q, Int.coe_castRingHom, Int.cast_natCast] using
      (Polynomial.eval_map_apply (Int.castRingHom ℝ) (n : ℤ) (p := P))
  have hRatio : Tendsto (fun n : ℕ => ((P.eval (n : ℤ) : ℤ) : ℝ) / (n : ℝ) ^ 4) atTop (𝓝 a) := by
    have h := hLimit.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    change Tendsto (fun n : ℕ => Q.eval (n : ℝ) / (n : ℝ) ^ 4) atTop (𝓝 a) at h
    simpa only [hEval] using h
  have hLo : ∀ᶠ n : ℕ in atTop, a / 2 < ((P.eval (n : ℤ) : ℤ) : ℝ) / (n : ℝ) ^ 4 :=
    hRatio.eventually_const_lt (by linarith only [ha])
  have hHi : ∀ᶠ n : ℕ in atTop, ((P.eval (n : ℤ) : ℤ) : ℝ) / (n : ℝ) ^ 4 < 2 * a :=
    hRatio.eventually_lt_const (by linarith only [ha])
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hLo.and hHi)
  refine ⟨a / 16, 4 * a, by positivity, by positivity, 2 * T + 2, ?_⟩
  intro N hN n hn
  obtain ⟨hnLow, hnHigh⟩ := mem_Ioc.mp hn
  have hnT : T ≤ n := by omega
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hlo, hhi⟩ := hT n hnT
  have hLow := (lt_div_iff₀ (pow_pos hn0 4)).mp hlo
  have hHigh := (div_lt_iff₀ (pow_pos hn0 4)).mp hhi
  have hNN : (N : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (show N ≤ 2*n by omega)
  have hLowerPow : (N : ℝ) ^ 4 ≤ (2 * (n : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg N) hNN _
  have hUpperPow : (n : ℝ) ^ 4 ≤ (N : ℝ) ^ 4 :=
    pow_le_pow_left₀ hn0.le (Nat.cast_le.mpr hnHigh) _
  constructor
  · calc
      a / 16 * (N : ℝ) ^ 4 ≤ a / 16 * (2 * (n : ℝ)) ^ 4 :=
        mul_le_mul_of_nonneg_left hLowerPow (by positivity)
      _ = a * (n : ℝ) ^ 4 := by ring
      _ ≤ 2 * ((P.eval (n : ℤ) : ℤ) : ℝ) := by linarith only [hLow]
  · have hUpper := mul_le_mul_of_nonneg_left hUpperPow (show 0 ≤ 2 * a by positivity)
    linarith only [hHigh, hUpper]

private theorem exists_geometric_cell {b m J : ℕ} (hLow : b < m) (hHi : m ≤ 2 ^ J * b) :
    ∃ j < J, 2 ^ j * b < m ∧ m ≤ 2 ^ (j + 1) * b := by
  induction J with
  | zero => simp at hHi; omega
  | succ J ih =>
      by_cases h : m ≤ 2 ^ J * b
      · obtain ⟨j, hj, hlo, hhi⟩ := ih h
        exact ⟨j, by omega, hlo, hhi⟩
      · exact ⟨J, by omega, lt_of_not_ge h, hHi⟩

/-- A fixed number of value shells covers the quartic values on every large index shell. -/
theorem bounded_value_shell_cover {f : ℕ → ℤ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) {T₀ : ℕ}
    (hValue : ∀ N ≥ T₀, ∀ n ∈ Ioc (N / 2) N,
      c₁ * (N : ℝ) ^ 4 ≤ (f n : ℝ) ∧ (f n : ℝ) ≤ c₂ * (N : ℝ) ^ 4) :
    ∃ (J : ℕ) (a b : ℝ), 0 < a ∧ 0 < b ∧ ∃ T : ℕ, ∀ N ≥ T,
      ∃ X : ℕ → ℕ, (∀ j < J, a * (N : ℝ) ^ 4 ≤ X j ∧ (X j : ℝ) ≤ b * (N : ℝ) ^ 4) ∧
        ∀ n ∈ Ioc (N / 2) N, ∃ j < J, ((X j / 2 : ℕ) : ℤ) < f n ∧ f n ≤ (X j : ℤ) := by
  obtain ⟨J, hJ⟩ := exists_nat_gt (4 * c₂ / c₁)
  obtain ⟨T₁, hT₁⟩ := exists_nat_gt (4 / c₁)
  refine ⟨J, c₁ / 4, 2 ^ J * (c₁ / 2), by positivity, by positivity, max 2 (max T₀ T₁), ?_⟩
  intro N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpow : (N : ℝ) ≤ (N : ℝ) ^ 4 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hN1 (by decide : (1 : ℕ) ≤ 4))
  have hNlarge : 4 / c₁ ≤ (N : ℝ) ^ 4 :=
    (hT₁.le.trans (Nat.cast_le.mpr (show T₁ ≤ N by omega))).trans hNpow
  have hEnough : 4 ≤ c₁ * (N : ℝ) ^ 4 := by
    have h := (div_le_iff₀ hc₁).mp hNlarge
    rwa [mul_comm] at h
  let base := ⌊c₁ * (N : ℝ) ^ 4 / 2⌋₊
  have hBaseLo : c₁ * (N : ℝ) ^ 4 / 4 ≤ (base : ℝ) := by
    have h := Nat.lt_floor_add_one (c₁ * (N : ℝ) ^ 4 / 2)
    change c₁ * (N : ℝ) ^ 4 / 2 < (base : ℝ) + 1 at h
    linarith only [hEnough, h]
  have hBaseHi : (base : ℝ) ≤ c₁ * (N : ℝ) ^ 4 / 2 := Nat.floor_le (by positivity)
  let X (j : ℕ) := 2 ^ (j + 1) * base
  refine ⟨X, ?_, ?_⟩
  · intro j hj
    have hB : base ≤ X j := by
      simpa only [X, one_mul] using Nat.mul_le_mul_right base (Nat.one_le_pow _ _ (by decide : 0 < 2))
    have hP : (2 : ℝ) ^ (j + 1) ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) (by omega)
    constructor
    · calc
        c₁ / 4 * (N : ℝ) ^ 4 = c₁ * (N : ℝ) ^ 4 / 4 := by ring
        _ ≤ (base : ℝ) := hBaseLo
        _ ≤ (X j : ℝ) := Nat.cast_le.mpr hB
    · push_cast [X]
      calc
        _ ≤ 2 ^ J * (c₁ * (N : ℝ) ^ 4 / 2) :=
          mul_le_mul hP hBaseHi (Nat.cast_nonneg _) (by positivity)
        _ = _ := by ring
  · intro n hn
    obtain ⟨hnLo, hnHi⟩ := hValue N (by omega) n hn
    have hPositive : 0 < f n := Int.cast_pos.mp ((by positivity : (0 : ℝ) < c₁ * (N : ℝ) ^ 4).trans_le hnLo)
    let m := (f n).toNat
    have hm : (m : ℤ) = f n := Int.toNat_of_nonneg hPositive.le
    have hmR : (m : ℝ) = (f n : ℝ) := by exact_mod_cast hm
    have hLow : base < m := by
      exact_mod_cast (show (base : ℝ) < (m : ℝ) by
        rw [hmR]
        exact hBaseHi.trans_lt (by linarith only [hEnough, hnLo]))
    have hFactor : c₂ ≤ (2 : ℝ) ^ J * c₁ / 4 := by
      have hPow : (J : ℝ) ≤ (2 : ℝ) ^ J := by
        exact_mod_cast (show J ≤ 2 ^ J from Nat.lt_two_pow_self.le)
      have h := (div_le_iff₀ hc₁).mp (hJ.le.trans hPow)
      linarith only [h]
    have hHigh : m ≤ 2 ^ J * base := by
      exact_mod_cast (show (m : ℝ) ≤ (2 : ℝ) ^ J * (base : ℝ) by
        rw [hmR]
        calc
          _ ≤ c₂ * (N : ℝ) ^ 4 := hnHi
          _ ≤ ((2 : ℝ) ^ J * c₁ / 4) * (N : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hFactor (by positivity)
          _ = (2 : ℝ) ^ J * (c₁ * (N : ℝ) ^ 4 / 4) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hBaseLo (by positivity))
    obtain ⟨j, hj, hjlo, hjhi⟩ := exists_geometric_cell hLow hHigh
    have hHalf : X j / 2 = 2 ^ j * base := by
      dsimp only [X]
      rw [pow_succ', mul_assoc]
      exact Nat.mul_div_cancel_left _ (by decide)
    refine ⟨j, hj, ?_, ?_⟩
    · rw [hHalf, ← hm]
      exact_mod_cast hjlo
    · rw [← hm]
      exact_mod_cast hjhi

/-- Restrict the bad indices to one index shell and one shell of quartic values. -/
def valueSlice (bad : ℕ → Prop) [DecidablePred bad] (P : Polynomial ℤ) (N X : ℕ) : Finset ℕ :=
  (Ioc (N / 2) N).filter fun n => bad n ∧
    ((X / 2 : ℕ) : ℤ) < 2 * P.eval (n : ℤ) ∧ 2 * P.eval (n : ℤ) ≤ (X : ℤ)

/-- Uniform sparse estimates in comparable value shells imply the full quartic bound. -/
theorem full_count_of_quartic_value_slices (bad : ℕ → Prop) [DecidablePred bad]
    (P : Polynomial ℤ) (hP : P.natDegree = 4) (hLead : 0 < P.leadingCoeff)
    {s : ℝ} (hs : 0 < s)
    (hSlice : ∀ a b : ℝ, 0 < a → 0 < b → ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ,
      ∀ N ≥ T, ∀ X : ℕ, a * (N : ℝ) ^ 4 ≤ (X : ℝ) → (X : ℝ) ≤ b * (N : ℝ) ^ 4 →
        ((valueSlice bad P N X).card : ℝ) ≤ C * (N : ℝ) ^ s) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 2 ≤ N →
      (((Icc 1 N).filter bad).card : ℝ) ≤ D * (N : ℝ) ^ s := by
  obtain ⟨c₁, c₂, hc₁, _, T₀, hValue⟩ := quartic_shell_value P hP hLead
  let f (n : ℕ) : ℤ := 2 * P.eval (n : ℤ)
  have hf (n : ℕ) : (f n : ℝ) = 2 * ((P.eval (n : ℤ) : ℤ) : ℝ) := by simp [f]
  obtain ⟨J, a, b, ha, hb, T₁, hCover⟩ := bounded_value_shell_cover (f := f) hc₁
    (fun N hN n hn => by rw [hf]; exact hValue N hN n hn)
  obtain ⟨C, hC, T₂, hCount⟩ := hSlice a b ha hb
  apply full_count_of_half_shell bad hs (C := ((J : ℝ) + 1) * C) (by positivity) (T := max T₁ T₂)
  intro N hN
  obtain ⟨X, hScale, hUnion⟩ := hCover N (le_of_max_le_left hN)
  have hSub : (Ioc (N / 2) N).filter bad ⊆ (range J).biUnion (fun j => valueSlice bad P N (X j)) := by
    intro n hn
    obtain ⟨hn, hb⟩ := mem_filter.mp hn
    obtain ⟨j, hj, hlo, hhi⟩ := hUnion n hn
    refine mem_biUnion.mpr ⟨j, mem_range.mpr hj, ?_⟩
    exact mem_filter.mpr ⟨hn, hb, hlo, hhi⟩
  have hCard := (card_le_card hSub).trans card_biUnion_le
  have hCardReal : (((Ioc (N / 2) N).filter bad).card : ℝ) ≤
      ∑ j ∈ range J, ((valueSlice bad P N (X j)).card : ℝ) := by exact_mod_cast hCard
  calc
    _ ≤ _ := hCardReal
    _ ≤ ∑ _j ∈ range J, C * (N : ℝ) ^ s := sum_le_sum fun j hj =>
      hCount N (le_of_max_le_right hN) (X j) (hScale j (mem_range.mp hj)).1 (hScale j (mem_range.mp hj)).2
    _ = (J : ℝ) * (C * (N : ℝ) ^ s) := by simp
    _ ≤ ((J : ℝ) + 1) * C * (N : ℝ) ^ s := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end QuarticGoldbachDyadic

/-!
Uses the exponentially damped Mangoldt series and rational major-arc
model of `Conjectures.Goldbach.GrhGoldbachExceptionDensity`.
-/

open Finset Filter AddCircle MeasureTheory
open GoldbachDensity GoldbachDensityCircle GoldbachDensityTransfer
open scoped Topology

namespace QuarticPrimeWitness

noncomputable section

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Signed form of the verified major-arc floor. The model is close in
complex norm to a positive real main term. -/
theorem majorArcCoefficient_re_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ, ∀ (P n : ℕ) (X : ℝ), P₀ ≤ P → 0 < X →
      X/2 ≤ n → (n:ℝ) ≤ X → n ≤ P^4 → Even n → c*X ≤ (majorArcCoefficient X P n).re := by
  obtain ⟨A,hA,hErr⟩ := majorArcCoefficient_error (by norm_num : 0 < (1/16:ℝ))
  obtain ⟨P₁,hPos⟩ := truncated_singular_positive
  let c := Real.exp (-1)/8
  have hc : 0 < c := by unfold c; positivity
  have ht := (tendsto_rpow_atTop (show 0<(1/4:ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨P₂,hP₂⟩ := Filter.eventually_atTop.mp (ht.eventually_ge_atTop (2*A/c))
  refine ⟨c,hc,max 2 (max P₁ P₂),?_⟩
  intro P n X hP hX hhalf hnx hsize heven
  have hn : 0<n := by exact_mod_cast (show 0<(n:ℝ) by linarith)
  have hPr : 0<(P:ℝ) := by exact_mod_cast (by omega : 0<P)
  have hs := Real.sqrt_pos.mpr hPr
  have h₁ := hPos P (by omega) n hn hsize heven
  have h₂ := hP₂ P (by omega)
  change 2*A/c ≤ (P:ℝ)^(1/4:ℝ) at h₂
  have hsmall : (n:ℝ)^(1/16:ℝ) ≤ (P:ℝ)^(1/4:ℝ) := by
    apply (Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hsize : (n:ℝ)≤(P:ℝ)^4)
      (by norm_num : 0 ≤ (1/16:ℝ))).trans_eq
    rw [← Real.rpow_natCast (P:ℝ) 4,← Real.rpow_mul hPr.le]
    norm_num
  have hsq : (P:ℝ)^(1/4:ℝ)*(P:ℝ)^(1/4:ℝ) = Real.sqrt P := by
    rw [← Real.rpow_add hPr,Real.sqrt_eq_rpow]
    norm_num
  have hnum : 2*A*(n:ℝ)^(1/16:ℝ) ≤ c*Real.sqrt P := calc
    _ ≤ (c*(P:ℝ)^(1/4:ℝ))*(P:ℝ)^(1/4:ℝ) :=
      mul_le_mul (by linarith only [(div_le_iff₀ hc).mp h₂]) hsmall (by positivity) (by positivity)
    _ = _ := by rw [mul_assoc,hsq]
  have hmajor := hErr hX (by omega : 0<P) hn
  have herr : 2*X/Real.sqrt P*(A*(n:ℝ)^(1/16:ℝ)) ≤ c*X := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hs]
    linarith only [mul_le_mul_of_nonneg_left hnum hX.le]
  have he : Real.exp (-1) ≤ Real.exp (-(n:ℝ)/X) :=
    Real.exp_le_exp.mpr ((le_div_iff₀ hX).mpr (by linarith))
  have htarget : 2*c*X ≤ truncatedSingular n P*(n*Real.exp (-(n:ℝ)/X)) := by
    apply le_trans _ (mul_le_mul h₁ (mul_le_mul hhalf he (Real.exp_pos _).le (Nat.cast_nonneg _))
      (by positivity) (by linarith : 0≤truncatedSingular n P))
    unfold c
    ring_nf
    exact le_rfl
  have hdiff := Complex.re_le_norm
    ((((truncatedSingular n P*(n*Real.exp (-(n:ℝ)/X)) : ℝ):ℂ)) - majorArcCoefficient X P n)
  rw [Complex.sub_re,Complex.ofReal_re,norm_sub_rev] at hdiff
  linarith only [htarget,hdiff,hmajor.trans herr]

private theorem square_integrable (W : AddCircle (1:ℝ) → ℂ)
    (hW : MemLp W 2 haarAddCircle) :
    Integrable (fun t => W t ^ 2) haarAddCircle := by
  simpa only [pow_two,Pi.mul_apply] using (memLp_one_iff_integrable.mp
    (hW.fun_mul hW : MemLp (fun t => W t * W t) 1 haarAddCircle))

theorem exceptional_of_missing_pair {n : ℕ} (h4 : 4 ≤ n) (he : Even n)
    (hmissing : ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n) :
    exceptional n := by
  refine ⟨h4,Nat.even_iff.mp he,card_eq_zero.mpr ?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro p h
  obtain ⟨hp,hpprime,hqprime⟩ := mem_filter.mp h
  have hpn : p ≤ n := Nat.le_of_lt_succ (mem_range.mp hp)
  exact hmissing ⟨p,n-p,hpprime,hqprime,Nat.add_sub_of_le hpn⟩

/-- A signed Fourier witness for missing prime pairs, with the two moment
bounds needed for the sparse polynomial application. -/
theorem exists_prime_witness
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2)
    {η : ℝ} (hη : 0 < η) :
    ∃ c A B : ℝ, 0 < c ∧ 0 < A ∧ 0 < B ∧ ∃ N : ℕ, ∀ X ≥ N,
      ∃ W : AddCircle (1 : ℝ) → ℂ,
        MemLp W 2 haarAddCircle ∧
        (∫ t, ‖W t‖ ∂haarAddCircle) ≤ A*(X:ℝ)^(1+η) ∧
        (∫ t, ‖W t‖^2 ∂haarAddCircle) ≤ B*(X:ℝ)^(5/2+3*η) ∧
        ∀ n : ℕ, X/2 < n → n ≤ X → exceptional n →
          c*X ≤ (fourierCoeff W (n:ℤ)).re := by
  classical
  obtain ⟨L,hL,Hloc⟩ := rational_arc_error hGRH hη
  obtain ⟨T,hT,Hminor⟩ := minor_profile_bound hη
  obtain ⟨D,hD,Henergy⟩ := combined_arc_energy hη
  obtain ⟨E,hE,Hmodel⟩ := major_model_energy hη
  obtain ⟨c,hc,P₀,Hlower⟩ := majorArcCoefficient_re_lower
  obtain ⟨X₀,_,Hcut⟩ := exists_arc_cutoffs P₀
  obtain ⟨N₁,hN₁⟩ := exceptional_mangoldt_eventually (c/2) (by positivity)
  refine ⟨c/2,2*D+E,(L+T)^2*D,by positivity,by positivity,by positivity,
    max ⌈max 256 X₀⌉₊ (2*N₁),?_⟩
  intro X hN
  have hx : max 256 X₀ ≤ (X:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans hN))
  have h256 : (256:ℝ)≤X := (le_max_left ..).trans hx
  have h1 : (1:ℝ)≤X := by linarith
  have hp : 0<(X:ℝ) := by linarith
  obtain ⟨M,Q,hPQ,hQ,hQM,hMs,hs,hdir,hwidth,hpow,hsize⟩ :=
    Hcut X ((le_max_right ..).trans hx)
  have hQx : (Q:ℝ)≤X := ((Nat.cast_le.mpr hQM).trans hMs).trans
    (Real.sqrt_le_self_iff.mpr (Or.inr h1))
  let F := positiveFrequencySeries (mangoldtWeight X)
  let V := arcModel X Q Q (majorProfile X)
  let W := fun t => V t ^ 2 - F t ^ 2
  let S := (X:ℝ)^(3/4+η)
  have hsup := global_error_of_rational_approximations F (majorProfile X)
    hp (Nat.cast_nonneg Q) hs (hQ.trans_le hQM) hQM hdir hwidth
    (show 0 ≤ T*S from mul_nonneg hT.le (Real.rpow_nonneg hp.le _)) (A:=L*S)
    (fun i hi b hb => by
      obtain ⟨hq,hqM,_,ha⟩ := mem_majorArcIndices.mp hi
      exact Hloc X i b h256 hq ha ((Nat.cast_le.mpr hqM).trans hMs) hb)
    (fun i hi b _ hminor => by
      obtain ⟨hq,hqM,_,_⟩ := mem_majorArcIndices.mp hi
      exact Hminor hp hq hQ
        (((Nat.cast_le.mpr hqM).trans hMs).trans (Real.sqrt_le_self_iff.mpr (Or.inr h1))) hsize hminor)
  have hF : MemLp F 2 haarAddCircle := (series_continuous
    (mangoldtWeight_summable h1)).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hV : MemLp V 2 haarAddCircle := arcModel_memLp X (Q:ℝ) Q _ (majorProfile_continuous hp) 2
  have hsum : MemLp (fun t => F t + V t) 2 haarAddCircle := hF.add hV
  have hnorm (t : AddCircle (1:ℝ)) : ‖W t‖ ≤ ((L+T)*S)*‖F t+V t‖ := by
    change ‖V t ^ 2 - F t ^ 2‖ ≤ _
    rw [sq_sub_sq,norm_mul,norm_sub_rev,add_comm (V t) (F t)]
    have ht : ‖F t-V t‖ ≤ (L+T)*S := by simpa only [add_mul] using hsup t
    simpa only [mul_comm ‖F t+V t‖ ‖F t-V t‖] using
      mul_le_mul_of_nonneg_right ht (norm_nonneg (F t+V t))
  have hW : MemLp W 2 haarAddCircle := hsum.of_le_mul
    ((hV.aestronglyMeasurable.pow 2).sub (hF.aestronglyMeasurable.pow 2)) (Eventually.of_forall hnorm)
  refine ⟨W,hW,?_,?_,?_⟩
  · have hI : (∫ t, ‖W t‖ ∂haarAddCircle) ≤ ∫ t, 2*‖F t+V t‖^2+‖V t‖^2 ∂haarAddCircle := by
      apply integral_mono (hW.integrable (by norm_num)).norm
        ((hsum.norm.integrable_sq.const_mul 2).add hV.norm.integrable_sq)
      intro t
      have htri : ‖V t-F t‖ ≤ ‖F t+V t‖+2*‖V t‖ := by
        have hv := norm_sub_le (2*V t) (F t+V t)
        rw [show 2*V t - (F t+V t) = V t-F t by ring,norm_mul] at hv
        have htwo : ‖(2:ℂ)‖ = 2 := by norm_num
        rw [htwo] at hv
        exact hv.trans_eq (add_comm _ _)
      change ‖V t^2-F t^2‖ ≤ 2*‖F t+V t‖^2+‖V t‖^2
      calc
        _ = ‖V t-F t‖ * ‖F t+V t‖ := by
          rw [sq_sub_sq,norm_mul,add_comm (V t) (F t),mul_comm]
        _ ≤ (‖F t+V t‖+2*‖V t‖)*‖F t+V t‖ :=
          mul_le_mul_of_nonneg_right htri (norm_nonneg (F t+V t))
        _ ≤ _ := by nlinarith only [sq_nonneg (‖F t+V t‖-‖V t‖)]
    rw [integral_add (hsum.norm.integrable_sq.const_mul 2) hV.norm.integrable_sq,
      integral_const_mul] at hI
    apply hI.trans
    calc
      _ ≤ 2*(D*(X:ℝ)^(1+η)) + E*(X:ℝ)^(1+η) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (Henergy X Q h1 hQ hQx hs) (by norm_num))
          (Hmodel h1 (Nat.cast_nonneg Q) hQx hs)
      _ = _ := by ring
  · have hI : (∫ t, ‖W t‖^2 ∂haarAddCircle) ≤
        (((L+T)*S)^2) * ∫ t, ‖F t+V t‖^2 ∂haarAddCircle := by
      rw [← integral_const_mul]
      apply integral_mono hW.norm.integrable_sq (hsum.norm.integrable_sq.const_mul _)
      intro t
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hnorm t) 2
    apply hI.trans
    calc
      _ ≤ ((L+T)*S)^2 * (D*(X:ℝ)^(1+η)) :=
        mul_le_mul_of_nonneg_left (Henergy X Q h1 hQ hQx hs) (sq_nonneg _)
      _ = (L+T)^2*D*(S*(S*(X:ℝ)^(1+η))) := by ring
      _ = _ := by
        dsimp only [S]
        rw [← Real.rpow_add hp,← Real.rpow_add hp]
        congr 2
        ring
  · intro n hhalf hn hexc
    have hhalfR : (X:ℝ) ≤ 2*n := by exact_mod_cast (by omega : X≤2*n)
    have hNn : N₁ ≤ n := by have := (le_max_right _ _).trans hN; omega
    have hmain : c*X ≤ (fourierCoeff (fun t => V t^2) (n:ℤ)).re := by
      change _ ≤ (fourierCoeff (fun t => (arcModel X (Q:ℝ) Q (majorProfile X) t)^2) (n:ℤ)).re
      rw [arcModel_coeff_eq_majorArcCoefficient Q n hp hs (majorProfile_continuous hp)]
      exact Hlower Q n X hPQ hp (by linarith) (Nat.cast_le.mpr hn)
        (hn.trans (by exact_mod_cast hpow)) (Nat.even_iff.mpr hexc.2.1)
    have hsmall := hN₁ n hNn hexc
    have hpos : 0 ≤ mangoldtConvolution n := sum_nonneg fun _ _ =>
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
    have hwt : Real.exp (-(n:ℝ)/X) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr n.cast_nonneg) X.cast_nonneg)
    have hfs : (fourierCoeff (fun t => F t ^ 2) (n:ℤ)).re ≤ c/2*X := by
      rw [show fourierCoeff (fun t => F t^2) (n:ℤ) =
        ((Real.exp (-(n:ℝ)/X)*mangoldtConvolution n:ℝ):ℂ) from mangoldt_series_coefficient h1 n,
        Complex.ofReal_re]
      exact (mul_le_of_le_one_left hpos hwt).trans (hsmall.trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)))
    have hd : fourierCoeff W (n:ℤ) =
        fourierCoeff (fun t => V t^2) (n:ℤ) - fourierCoeff (fun t => F t^2) (n:ℤ) := by
      simp only [fourierCoeff,W,smul_sub]
      exact integral_sub ((square_integrable _ hV).fourier_smul _) ((square_integrable _ hF).fourier_smul _)
    rw [hd,Complex.sub_re]
    linarith only [hmain,hfs]

end
end QuarticPrimeWitness

open Finset Filter MeasureTheory AddCircle
open scoped BigOperators

namespace QuarticGoldbachFinalBody

open QuarticGoldbachAssemble QuarticMomentBridge QuarticGoldbachDyadic

theorem plain_bad_bound
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2)
    (P : Polynomial ℤ) (hP : P.natDegree = 4) (hLead : 0 < P.leadingCoeff)
    {ε : ℝ} (hε : 0 < ε) : (by
      classical
      exact ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
        (((Icc 1 N).filter (missing P)).card : ℝ) ≤ C*(N:ℝ)^(3/4+ε)) := by
  classical
  let η : ℝ := ε/20
  have hη : 0 < η := by dsimp [η]; positivity
  have hηε : 36*η ≤ 3*ε := by dsimp [η]; linarith
  obtain ⟨c,S₁,S₂,hc,hS₁,hS₂,N₀,hW⟩ := QuarticPrimeWitness.exists_prime_witness hGRH hη
  obtain ⟨D,hD,hMoment⟩ := sparse_eighth P hP ε hε
  refine full_count_of_quartic_value_slices (missing P) P hP hLead (by positivity) ?_
  intro a b ha hb
  obtain ⟨C,hC,hCount⟩ := cardinal_from_explicit_moments hε hη hηε hc hS₁ hS₂ hD hb
  let T : ℕ := max N₀ 8
  let U : ℕ := max 2 ⌈(T:ℝ)/a⌉₊
  refine ⟨C,hC,U,?_⟩
  intro N hN X hXlo hXhi
  have hN2 : 2 ≤ N := le_max_left _ _ |>.trans hN
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN4 : (N:ℝ) ≤ (N:ℝ)^4 := by
    simpa using (pow_le_pow_right₀ hN1 (by decide : (1:ℕ) ≤ 4))
  have hU : (T:ℝ)/a ≤ (N:ℝ) := by
    apply (Nat.le_ceil ((T:ℝ)/a)).trans
    exact_mod_cast (le_max_right 2 ⌈(T:ℝ)/a⌉₊).trans hN
  have hTX : T ≤ X := by
    exact_mod_cast (((div_le_iff₀ ha).mp hU).trans
      ((by nlinarith [mul_le_mul_of_nonneg_left hN4 ha.le]) : (N:ℝ)*a ≤ a*(N:ℝ)^4)).trans hXlo
  have hX8 : 8 ≤ X := (le_max_right N₀ 8).trans hTX
  have hXpos : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  obtain ⟨W,hWM,hW₁,hW₂,hCoeff⟩ := hW X ((le_max_left N₀ 8).trans hTX)
  let A := valueSlice (missing P) P N X
  let K := polyWave A (frequency P)
  have hA : A ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp (mem_filter.mp hn).1
    exact mem_Icc.mpr ⟨by omega,hhi⟩
  have hCoefA (n : ℕ) (hn : n ∈ A) : c*(X:ℝ) ≤ (fourierCoeff W (frequency P n)).re := by
    obtain ⟨_,hmissing,hlo,hhi⟩ := mem_filter.mp hn
    have hFreq_nonneg : 0 ≤ frequency P n := by
      have hbase : (0:ℤ) ≤ ((X/2:ℕ):ℤ) := by positivity
      exact hbase.trans (le_of_lt hlo)
    let k := (frequency P n).toNat
    have hk : (k:ℤ) = frequency P n := Int.toNat_of_nonneg hFreq_nonneg
    change ((X/2:ℕ):ℤ) < frequency P n at hlo
    change frequency P n ≤ (X:ℤ) at hhi
    rw [← hk] at hlo hhi
    have hklo : X/2 < k := by exact_mod_cast hlo
    have hkhi : k ≤ X := by exact_mod_cast hhi
    have hP0 : 0 ≤ P.eval (n:ℤ) := by dsimp [frequency] at hFreq_nonneg; omega
    have hEven : Even k := by
      refine ⟨(P.eval (n:ℤ)).toNat, ?_⟩
      apply Int.ofNat.inj
      change (k:ℤ) = (((P.eval (n:ℤ)).toNat + (P.eval (n:ℤ)).toNat : ℕ):ℤ)
      rw [Int.natCast_add, Int.toNat_of_nonneg hP0,hk,frequency]
      ring
    have hNone : ¬∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=k := by
      rintro ⟨p,q,hp,hq,h⟩
      apply hmissing
      refine ⟨p,q,hp,hq,?_⟩
      rw [← show (k:ℤ) = 2*P.eval (n:ℤ) from hk]
      exact_mod_cast h
    have hf4 : 4 ≤ k := by omega
    rw [← hk]
    exact hCoeff k hklo hkhi (QuarticPrimeWitness.exceptional_of_missing_pair hf4 hEven hNone)
  have hWint : Integrable W haarAddCircle := hWM.integrable (by norm_num)
  have hWsq : Integrable (fun t => ‖W t‖^2) haarAddCircle := hWM.integrable_norm_pow'
  have hKcont : Continuous K := polyWave_continuous A (frequency P)
  have hKpow : Integrable (fun t => ‖K t‖^8) haarAddCircle :=
    (hKcont.norm.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hSign := signed_coefficient_sum A (frequency P) W hWint (c*(X:ℝ)) hCoefA
  have hHol := eighth_holder haarAddCircle (fun t => ‖W t‖) (fun t => ‖K t‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hWint.aestronglyMeasurable.norm
    hKcont.norm.aestronglyMeasurable hWint.norm hWsq hKpow
  have hEighth : (∫ t, ‖K t‖^8 ∂haarAddCircle) ≤ D*(N:ℝ)^(1+ε)*(A.card:ℝ)^4 :=
    hMoment N (by omega) A hA
  have hInt₁ : 0 ≤ ∫ t, ‖W t‖ ∂haarAddCircle := integral_nonneg fun _ => norm_nonneg _
  have hInt₈ : 0 ≤ ∫ t, ‖K t‖^8 ∂haarAddCircle :=
    integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _
  have hProduct := mul_le_mul (mul_le_mul hW₂ (pow_le_pow_left₀ hInt₁ hW₁ 6)
    (pow_nonneg hInt₁ _) (by positivity)) hEighth hInt₈ (by positivity)
  have hbnd := (pow_le_pow_left₀ (by positivity : 0 ≤ c*(X:ℝ)*(A.card:ℝ)) hSign 8).trans
    (hHol.trans hProduct)
  exact hCount (X:ℝ) (N:ℝ) (A.card:ℝ) hXpos hN1 (by positivity) hXhi hbnd

end QuarticGoldbachFinalBody

theorem Conjectures.Cuts.Task313813812b0a57f81e4241a4 : (∀ (x1 : Polynomial ℤ),   x1.natDegree = (4 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   ∀ (x9 x10 x11 : ℕ),                     x9 = (1 : ℕ) →                       x10 < x9 →                         x11 < x9 →                           x10.Coprime x9 →                             x11.Coprime x9 →                               have x17 : ℕ → Prop := fun (x17 : ℕ) =>                                 have x18 : ℤ := (2 : ℤ) * Polynomial.eval (↑x17) x1;                                 ↑x9 ∣ x18 - ↑x10 - ↑x11 ∧ ¬∃ (x19 : ℕ) (x20 : ℕ), Nat.Prime x19 ∧ Nat.Prime x20 ∧ ↑x19 + ↑x20 = x18 ∧ x19 % x9 = x10 ∧ x20 % x9 = x11;                               ∀ [x18 : DecidablePred x17], ↑(Finset.filter x17 (Finset.Icc (1 : ℕ) x7)).card ≤ x6 * ↑x7 ^ ((3 / 4 : ℝ) + x4)) := by
  have hGRH : DirichletLZerosOnLine := LFunction_eq_zero_re
  classical
  intro P hP hLead ε hε
  obtain ⟨C,hC,hBound⟩ := QuarticGoldbachFinalBody.plain_bad_bound hGRH P hP hLead hε
  refine ⟨C,hC,?_⟩
  intro N hN d a b hd ha hb _ _
  exact QuarticGoldbachAssemble.bad_count_mod_one P N d a b hd ha hb _ (hBound N hN)
