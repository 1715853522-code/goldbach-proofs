import Mathlib
import Conjectures.Goldbach.VinogradovPolylogMinorSaving

open Finset Filter GoldbachMajorArc
open scoped Topology

namespace PeripheralDesert

private theorem logBound (a s c : ℝ) (hs : 0 < s) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Real.log n ^ a ≤ c * (n : ℝ) ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop a hs).bound hc
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h,
    eventually_ge_atTop 1] with n hn hn1
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg
    (Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn1)) _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using hn

private theorem massBound {Q b : ℕ} (hQ : 0 < Q) (hb : b < Q) (hcop : b.Coprime Q)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, |classMass (n+1) Q b - (n:ℝ)/Q.totient| ≤ e*n := by
  obtain ⟨M,hM,x,hx,h⟩ := prime_progression_error 1 1 zero_lt_one zero_lt_one
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hL := Real.tendsto_log_atTop.comp ht
  have hqlog := Real.log_nonneg (show (1:ℝ) ≤ Q by exact_mod_cast hQ)
  filter_upwards [ht.eventually_ge_atTop x, hL.eventually_ge_atTop (Q:ℝ),
    hL.eventually_ge_atTop (3*M/e),
    logBound 1 (1/2) (e/6) (by norm_num) (by positivity),
    logBound 1 1 (e/(6*(Real.log Q+1))) zero_lt_one (by positivity)] with n hn hq hm hs hl
  change x ≤ (n:ℝ) at hn
  change (Q:ℝ) ≤ Real.log n at hq
  change 3*M/e ≤ Real.log n at hm
  have hnL := Real.log_pos (hx.trans_le hn)
  have hraw := h n Q b hn hQ (by simpa using hq) hb hcop
  rw [Real.rpow_neg hnL.le, Real.rpow_one, ← div_eq_mul_inv] at hraw
  rw [Real.rpow_one, ← Real.sqrt_eq_rpow] at hs
  rw [Real.rpow_one, Real.rpow_one] at hl
  have hnat := Real.natLog_le_logb n 2
  simp only [Nat.cast_ofNat, Real.logb] at hnat
  have h₂ := Real.log_two_gt_d9
  have hnlog : (Nat.log 2 n:ℝ) ≤ 2*Real.log n := by
    apply hnat.trans
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).2
    nlinarith [mul_nonneg hnL.le (show 0 ≤ 2*Real.log 2-1 by linarith)]
  apply hraw.trans
  have h1 : M*n/Real.log n ≤ e*n/3 := by
    apply (div_le_iff₀ hnL).2
    have := (div_le_iff₀ he).1 hm
    nlinarith only [mul_le_mul_of_nonneg_right this (Nat.cast_nonneg n)]
  have h2 := mul_le_mul_of_nonneg_right hnlog hqlog
  rw [div_mul_eq_mul_div] at hl
  have hl' := (le_div_iff₀ (show 0 < 6*(Real.log Q+1) by positivity)).1 hl
  have h3 := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (n:ℝ))
  have h4 : Real.sqrt n * (e/6 * Real.sqrt n) = e*n/6 := by
    rw [show Real.sqrt n * (e/6 * Real.sqrt n) = e/6 * (Real.sqrt n)^2 by ring,
      Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  rw [h4] at h3
  nlinarith only [h1,h2,h3,hl',hnL.le]

private def primes (Q b l u : ℕ) := (Ioc l u).filter (fun p => p.Prime ∧ Nat.mod p Q = b)

private theorem intervalMass {Q b l u : ℕ} (h : l ≤ u) :
    classMass (u+1) Q b - classMass (l+1) Q b =
      ∑ p ∈ primes Q b l u, Real.log p := by
  classical
  let w := fun p : ℕ => if Nat.mod p Q = b then primeWeight p else 0
  have he (n : ℕ) : classMass (n+1) Q b = ∑ p ∈ Icc 0 n, w p := by
    simp [classMass, Nat.range_succ_eq_Icc_zero, sum_filter, w]
    rfl
  have hu : Icc 0 u = Icc 0 l ∪ Ioc l u := by ext k; simp; omega
  have hd : Disjoint (Icc 0 l) (Ioc l u) := by
    simp only [disjoint_left, mem_Icc, mem_Ioc]; omega
  rw [he, he, hu, sum_union hd, add_sub_cancel_left, primes, sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases h₁ : p.Prime <;> by_cases h₂ : Nat.mod p Q = b <;> simp [w, primeWeight,h₁,h₂]

private theorem intervalCount {Q b l u X : ℕ} {t : ℝ} (ht : 0 < t)
    (hφ : t = (Q.totient:ℝ)) (hlu : l ≤ u) (hu : u ≤ X)
    (hw : (X:ℝ) ≤ 24*((u:ℝ)-l))
    (hlE : |classMass (l+1) Q b - (l:ℝ)/Q.totient| ≤ (1/(100*t))*l)
    (huE : |classMass (u+1) Q b - (u:ℝ)/Q.totient| ≤ (1/(100*t))*u) :
    (X:ℝ) ≤ (50*t) * (primes Q b l u).card * Real.log X := by
  have hsum : (∑ p ∈ primes Q b l u, Real.log p) ≤
      (primes Q b l u).card * Real.log X := by
    apply le_trans (sum_le_sum (g := fun _ => Real.log X) ?_)
    · simp
    · intro p hp
      obtain ⟨hpI,hpP,_⟩ := mem_filter.mp hp
      exact Real.log_le_log (by exact_mod_cast hpP.pos)
        (by exact_mod_cast (mem_Ioc.mp hpI).2.trans hu)
  rw [← intervalMass hlu] at hsum
  rw [← hφ] at huE hlE
  have h1 := (abs_le.mp huE).1
  have h2 := (abs_le.mp hlE).2
  field_simp [ht.ne'] at h1 h2
  have hu' : (u:ℝ) ≤ X := by exact_mod_cast hu
  have hl' : (l:ℝ) ≤ X := by exact_mod_cast hlu.trans hu
  nlinarith only [h1,h2,hw,hu',hl',mul_le_mul_of_nonneg_right hsum ht.le]

private theorem desert {B H n : ℕ} (hd : (B+H+2).factorial ∣ n+2)
    (hn : 2*(B+H+2) < n) :
    Even n ∧ ∀ d ≤ H, ∀ p : ℕ, p.Prime → p ≤ B →
      ¬ (n-d-p).Prime ∧ ¬ (n+2-d-p).Prime := by
  have dv (r : ℕ) (hr : 0 < r) (hr' : r ≤ B+H+2) : r ∣ n+2 :=
    (Nat.dvd_factorial hr hr').trans hd
  constructor
  · exact even_iff_two_dvd.mpr (by have := dv 2 (by decide) (by omega); omega)
  intro d hd' p hp hp'
  have hp2 := hp.two_le
  have f (k a : ℕ) (hk : 2 ≤ k) (hb : k ≤ B+H+2) (ha : a+k=n+2)
      (hlt : k < a) : ¬ a.Prime := by
    intro h
    have hk' : k ∣ a+k := ha ▸ dv k (by omega) hb
    have := (Nat.dvd_prime h).mp ((Nat.dvd_add_left (dvd_refl k)).mp hk')
    omega
  exact ⟨f (d+p+2) _ (by omega) (by omega) (by omega) (by omega),
    f (d+p) _ (by omega) (by omega) (by omega) (by omega)⟩

private theorem quantitative : (∀ B H : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X ≥ N, ∃ J : Finset ℕ, (X:ℝ) ≤ C*(J.card:ℝ)*(Real.log (X:ℝ))^2 ∧ ∀ n ∈ J, X ≤ n ∧ n ≤ 2*X ∧ Even n ∧ (X:ℝ) ≤ C*(((Finset.range (n+1)).filter (fun p => p < n-p ∧ n ≤ 3*p ∧ 3*p ≤ 2*n ∧ p.Prime ∧ (n-p).Prime)).card:ℝ)*(Real.log (X:ℝ))^2 ∧ ∀ d ≤ H, ∀ p : ℕ, p.Prime → p ≤ B → ¬ (n-d-p).Prime ∧ ¬ (n+2-d-p).Prime) := by
  classical
  intro B H
  let Q := (B+H+2).factorial
  have hQ : 0 < Q := Nat.factorial_pos _
  have hcop : (Q-1).Coprime Q := by
    have hh : Q-1+1=Q := by omega
    nth_rw 2 [← hh]
    exact Nat.coprime_self_add_right.mpr (by simp)
  let t : ℝ := Q.totient
  have ht : 0 < t := by dsimp [t]; exact_mod_cast Nat.totient_pos.mpr hQ
  obtain ⟨m,hm⟩ := eventually_atTop.mp (massBound hQ (show Q-1 < Q by omega) hcop
    (e := 1/(100*t)) (by positivity))
  let A := 50*t
  let C := 4*A^2
  have hA : 0 < A := by dsimp [A]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,24*(m+B+H+5),?_⟩
  intro X hX
  let k := X/12
  have hk : 12*k ≤ X ∧ X < 12*k+12 := by dsimp [k]; omega
  have hX' : 0 < (X:ℝ) := by exact_mod_cast (show 0<X by omega)
  let L := Real.log (X:ℝ)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  let P := primes Q (Q-1) (5*k) (6*k)
  let R := primes Q (Q-1) (8*k) (9*k)
  have count (l u : ℕ) (hl : m ≤ l) (h : l ≤ u) (hu : u ≤ X)
      (hw : X+24*l ≤ 24*u) : (X:ℝ) ≤ A*(primes Q (Q-1) l u).card*L := by
    apply intervalCount ht rfl h hu _ (hm _ hl) (hm _ (hl.trans h))
    have hh : (X:ℝ)+24*l ≤ 24*u := by exact_mod_cast hw
    linarith
  have hP : (X:ℝ) ≤ A*P.card*L := count _ _ (by omega) (by omega) (by omega) (by omega)
  have hR : (X:ℝ) ≤ A*R.card*L := count _ _ (by omega) (by omega) (by omega) (by omega)
  let T := Icc X (2*X)
  let f := fun n : ℕ => (P ×ˢ R).filter (fun z => z.1+z.2=n)
  have bounds {p q : ℕ} (hp : p ∈ P) (hq : q ∈ R) :
      p+q ∈ T ∧ p < q ∧ p+q ≤ 3*p ∧ 3*p ≤ 2*(p+q) := by
    have h1 := mem_Ioc.mp (mem_filter.mp hp).1
    have h2 := mem_Ioc.mp (mem_filter.mp hq).1
    change (p+q ∈ Icc X (2*X)) ∧ _
    rw [mem_Icc]
    omega
  have htotal : ∑ n ∈ T, (f n).card = P.card*R.card := by
    rw [show (∑ n ∈ T, (f n).card) = _ from
      sum_card_fiberwise_eq_card_filter (P ×ˢ R) T (fun z => z.1+z.2)]
    rw [filter_eq_self.mpr,card_product]
    intro z hz
    exact (bounds (mem_product.mp hz).1 (mem_product.mp hz).2).1
  have inj (n : ℕ) : (↑(f n) : Set (ℕ × ℕ)).InjOn Prod.fst := by
    rintro ⟨p,q⟩ hz ⟨p',q'⟩ hz' hh
    have h := (mem_filter.mp hz).2
    have h' := (mem_filter.mp hz').2
    change p=p' at hh
    change p+q=n at h
    change p'+q'=n at h'
    congr
    omega
  have upper (n : ℕ) : (f n).card ≤ 2*X := by
    apply le_trans (card_le_card_of_injOn Prod.fst (t := range (X+1)) ?_ (inj n))
    · simp; omega
    · intro z hz
      have hp := (mem_product.mp (mem_filter.mp hz).1).1
      have hu := (mem_Ioc.mp (mem_filter.mp hp).1).2
      exact mem_range.mpr (by omega)
  let J := T.filter (fun n => (X:ℝ) ≤ C*(f n).card*L^2)
  refine ⟨J,?_,?_⟩
  · have term (n : ℕ) (hn : n ∈ T) :
        C*(f n).card*L^2 ≤ X + (if n ∈ J then C*(2*X)*L^2 else 0) := by
      split_ifs with hj
      · have hh : ((f n).card:ℝ) ≤ 2*X := by exact_mod_cast upper n
        linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC.le)
          (sq_nonneg L),hX']
      · have hh : ¬ (X:ℝ) ≤ C*(f n).card*L^2 := fun h => hj (mem_filter.mpr ⟨hn,h⟩)
        linarith
    have hS := sum_le_sum term
    have hsub : J ⊆ T := filter_subset _ _
    have hfilter : T.filter (fun n => n ∈ J) = J := by ext n; simp; exact fun h => hsub h
    simp only [← sum_mul, ← mul_sum, ← Nat.cast_sum, htotal, Nat.cast_mul,
      sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, hfilter] at hS
    have hT : (T.card:ℝ) ≤ 2*X := by
      exact_mod_cast (show T.card ≤ 2*X by dsimp [T]; rw [Nat.card_Icc]; omega)
    have hprod := mul_le_mul hP hR hX'.le (by positivity)
    apply le_of_not_gt
    intro hn
    have hbad := mul_lt_mul_of_pos_right hn hX'
    dsimp [C] at hS hn hbad ⊢
    nlinarith only [hS,hprod,hbad,mul_le_mul_of_nonneg_right hT hX'.le]
  · intro n hn
    obtain ⟨hnT,hnF⟩ := mem_filter.mp hn
    have hne : (f n).Nonempty := by
      apply card_pos.mp
      by_contra! hh
      have hz : (f n).card = 0 := by omega
      simp [hz] at hnF
      omega
    obtain ⟨⟨p,q⟩,hpq⟩ := hne
    obtain ⟨hpq',hs⟩ := mem_filter.mp hpq
    obtain ⟨hp,hq⟩ := mem_product.mp hpq'
    change p+q=n at hs
    have addD (v : ℕ) (hv : Nat.mod v Q = Q-1) : Q ∣ v+1 := by
      refine ⟨v/Q+1,?_⟩
      have hh := Nat.mod_add_div v Q
      change Nat.mod v Q + Q*(v/Q) = v at hh
      rw [hv] at hh
      rw [Nat.mul_add,Nat.mul_one]
      omega
    have hd1 := addD p (mem_filter.mp hp).2.2
    have hd2 := addD q (mem_filter.mp hq).2.2
    have hd : Q ∣ n+2 := by
      convert dvd_add hd1 hd2 using 1
      omega
    obtain ⟨hl,hu⟩ := mem_Icc.mp hnT
    obtain ⟨he,hd'⟩ := desert hd (by omega)
    refine ⟨hl,hu,he,hnF.trans ?_,hd'⟩
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg L)
    apply mul_le_mul_of_nonneg_left _ hC.le
    exact_mod_cast card_le_card_of_injOn Prod.fst (fun z hz => by
      obtain ⟨hpair,heq⟩ := mem_filter.mp hz
      obtain ⟨ha,hb⟩ := mem_product.mp hpair
      obtain ⟨_,h₁,h₂,h₃⟩ := bounds ha hb
      change z.1+z.2=n at heq
      have hh : n-z.1=z.2 := by omega
      apply mem_filter.mpr
      rw [hh,← heq]
      exact ⟨mem_range.mpr (by omega),h₁,h₂,h₃,(mem_filter.mp ha).2.1,(mem_filter.mp hb).2.1⟩)
      (inj n)

end PeripheralDesert

theorem Conjectures.Goldbach.BinaryShiftPeripheralDesert :
    (∀ B H K X : ℕ, ∃ n : ℕ, X ≤ n ∧ Even n ∧ K ≤ ((Finset.range (n+1)).filter (fun p => p < n-p ∧ p.Prime ∧ (n-p).Prime)).card ∧ ∀ d ≤ H, ∀ p : ℕ, p.Prime → p ≤ B → ¬ (n-d-p).Prime ∧ ¬ (n+2-d-p).Prime) ∧ (∀ B H : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X ≥ N, ∃ J : Finset ℕ, (X:ℝ) ≤ C*(J.card:ℝ)*(Real.log (X:ℝ))^2 ∧ ∀ n ∈ J, X ≤ n ∧ n ≤ 2*X ∧ Even n ∧ (X:ℝ) ≤ C*(((Finset.range (n+1)).filter (fun p => p < n-p ∧ n ≤ 3*p ∧ 3*p ≤ 2*n ∧ p.Prime ∧ (n-p).Prime)).card:ℝ)*(Real.log (X:ℝ))^2 ∧ ∀ d ≤ H, ∀ p : ℕ, p.Prime → p ≤ B → ¬ (n-d-p).Prime ∧ ¬ (n+2-d-p).Prime) := by
  classical
  refine ⟨?_,PeripheralDesert.quantitative⟩
  intro B H K X
  obtain ⟨C,hC,N,h⟩ := PeripheralDesert.quantitative B H
  have ht := PeripheralDesert.logBound 2 1 (1/(C*(K+1))) zero_lt_one (by positivity)
  obtain ⟨Y,hY,hYX,hYN,hY2⟩ := (ht.and ((eventually_ge_atTop X).and
    ((eventually_ge_atTop N).and (eventually_ge_atTop 2)))).exists
  rw [Real.rpow_one,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hY
  have hlog := Real.log_pos (show (1:ℝ)<Y by exact_mod_cast hY2)
  obtain ⟨J,hJ,hmem⟩ := h Y hYN
  have hj : J.Nonempty := by
    by_contra! he
    simp [he] at hJ
    omega
  obtain ⟨n,hn⟩ := hj
  obtain ⟨hYn,_,he,hcard,hd⟩ := hmem n hn
  refine ⟨n,hYX.trans hYn,he,?_,hd⟩
  apply le_trans (b := ((range (n+1)).filter (fun p => p < n-p ∧ n ≤ 3*p ∧ 3*p ≤ 2*n ∧ p.Prime ∧ (n-p).Prime)).card)
  · rw [one_div_mul_eq_div] at hY
    have hh := (le_div_iff₀ (show 0 < C*((K:ℝ)+1) by positivity)).mp hY
    by_contra! hbad
    have hh' := (Nat.cast_lt (α := ℝ)).mpr hbad
    nlinarith only [hh,hcard,mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hh' hC)
      (sq_pos_of_pos hlog), mul_pos hC (sq_pos_of_pos hlog)]
  · apply card_le_card
    intro p hp
    obtain ⟨hr,ha,_,_,hb,hc⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hr,ha,hb,hc⟩
