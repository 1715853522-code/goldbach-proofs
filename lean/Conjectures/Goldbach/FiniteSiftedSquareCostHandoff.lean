import Mathlib

section
namespace SiftedSquare

private theorem wheel_small (r : ℕ) (hr : r.Prime) (hd : r ∣ 30030) : r ≤ 13 := by
  change r ∣ 2 * (3 * (5 * (7 * (11 * 13)))) at hd
  rcases hr.dvd_mul.mp hd with h | hd
  · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
  rcases hr.dvd_mul.mp hd with h | hd
  · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
  rcases hr.dvd_mul.mp hd with h | hd
  · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
  rcases hr.dvd_mul.mp hd with h | hd
  · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
  rcases hr.dvd_mul.mp hd with h | h
  · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
  · exact Nat.le_of_dvd (by decide) h

private theorem wheel_phi : Nat.totient 30030 = 5760 := by
  change Nat.totient (2 * (3 * (5 * (7 * (11 * 13))))) = _
  rw [Nat.totient_mul (by decide), Nat.totient_mul (by decide),
    Nat.totient_mul (by decide), Nat.totient_mul (by decide), Nat.totient_mul (by decide)]
  norm_num [Nat.totient_prime]

theorem fiber_le (n z q : ℕ) (B : Finset ℕ) (hz : 13 < z) (hq : 0 < q)
    (hB : ∀ p ∈ B, p ≤ n ∧ 2 ≤ n-p ∧
      ((Finset.Ico 2 z).filter (fun r => r.Prime ∧ r ∣ n-p)) = ∅) :
    ((B.filter (fun p => q^2 ∣ n-p)).card : ℝ) ≤
      (5760/30030:ℝ) * n / (q:ℝ)^2 + 5760 := by
  let N := n / q^2
  let C := (Finset.Ico 1 (1+N)).filter (Nat.Coprime 30030)
  have hc : (B.filter (fun p => q^2 ∣ n-p)).card ≤ C.card := by
    apply Finset.card_le_card_of_injOn (fun p => (n-p)/q^2)
    · intro p hp
      obtain ⟨hmem, hd⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, hpos, hsift⟩ := hB p hmem
      have hm : 0 < (n-p)/q^2 := Nat.div_pos (Nat.le_of_dvd (by omega) hd) (pow_pos hq _)
      have hle : (n-p)/q^2 ≤ N := Nat.div_le_div_right (Nat.sub_le _ _)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm, by
        simpa only [Nat.add_comm 1 N] using Nat.lt_succ_of_le hle⟩, ?_⟩
      by_contra h
      obtain ⟨r, hr, hw, hd'⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have hres : r ∣ n-p := hd'.trans (Nat.div_dvd_of_dvd hd)
      have hbad : r ∈ (Finset.Ico 2 z).filter (fun r => r.Prime ∧ r ∣ n-p) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hr.two_le, (wheel_small r hr hw).trans_lt hz⟩,
          hr, hres⟩
      rw [hsift] at hbad
      exact Finset.notMem_empty r hbad
    · intro p hp t ht he
      obtain ⟨hb, hd⟩ := Finset.mem_filter.mp hp
      obtain ⟨hb', hd'⟩ := Finset.mem_filter.mp ht
      have heq : n-p = n-t := by
        rw [← Nat.div_mul_cancel hd, ← Nat.div_mul_cancel hd']
        exact congrArg (fun k : ℕ => k * q^2) he
      have hp' := (hB p hb).1
      have ht' := (hB t hb').1
      omega
  have hperiod : C.card ≤ 5760 * (N / 30030 + 1) := by
    simpa only [wheel_phi] using Nat.Ico_filter_coprime_le (a := 30030) 1 N (by decide)
  have hc' : ((B.filter (fun p => q^2 ∣ n-p)).card : ℝ) ≤
      5760 * ((N / 30030 : ℕ) + 1 : ℝ) := by exact_mod_cast hc.trans hperiod
  have hdiv : ((N / 30030 : ℕ) : ℝ) * 30030 ≤ (N : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self N 30030
  have hn : (N : ℝ) * (q : ℝ)^2 ≤ n := by exact_mod_cast Nat.div_mul_le_self n (q^2)
  have hq' : 0 < (q : ℝ)^2 := by positivity
  have h1 := (le_div_iff₀ hq').mpr hn
  rw [mul_div_assoc]
  linarith only [hc', hdiv, h1]

end SiftedSquare
end

section
namespace SiftedSquareEdge

open Finset

private lemma root_gap {t : ℝ} (ht : 3 ≤ t) : (t + 1) ^ 3 ≤ t ^ 5 := by
  have ht₀ : 0 ≤ t := (by norm_num : (0 : ℝ) ≤ 3).trans ht
  have hs : 8 ≤ t ^ 2 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) ht 2
    linarith only [hh]
  calc
    (t + 1) ^ 3 ≤ (2 * t) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [ht]) _
    _ = 8 * t ^ 3 := by ring
    _ ≤ t ^ 2 * t ^ 3 := mul_le_mul_of_nonneg_right hs (pow_nonneg ht₀ _)
    _ = t ^ 5 := by ring

theorem parameters (n : ℕ) (hn : 4000000000000000000 < n) :
    let z := ⌈(n : ℝ) ^ ((1 : ℝ) / 5)⌉₊
    let y := max ⌈(n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ ⌈Real.sqrt ((n : ℝ) / (z : ℝ))⌉₊
    2 < z ∧ z < y ∧ n ≤ y ^ 3 ∧ n ≤ z * y ^ 2 := by
  let t := (n : ℝ) ^ ((1 : ℝ) / 5)
  let u := (n : ℝ) ^ ((1 : ℝ) / 3)
  let z := ⌈t⌉₊
  let y := max ⌈u⌉₊ ⌈Real.sqrt ((n : ℝ) / (z : ℝ))⌉₊
  change 2 < z ∧ z < y ∧ n ≤ y ^ 3 ∧ n ≤ z * y ^ 2
  have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have ht₀ : 0 ≤ t := Real.rpow_nonneg hn₀ _
  have hu₀ : 0 ≤ u := Real.rpow_nonneg hn₀ _
  have ht5 : t ^ 5 = n := by
    simpa only [t, one_div, Nat.cast_ofNat] using
      (Real.rpow_inv_natCast_pow hn₀ (by decide : (5 : ℕ) ≠ 0))
  have hu3 : u ^ 3 = n := by
    simpa only [u, one_div, Nat.cast_ofNat] using
      (Real.rpow_inv_natCast_pow hn₀ (by decide : (3 : ℕ) ≠ 0))
  have ht : 3 < t := by
    apply lt_of_pow_lt_pow_left₀ 5 ht₀
    rw [ht5]
    exact_mod_cast (lt_trans (by decide : 3 ^ 5 < 4000000000000000000) hn)
  have hz : 2 < z := Nat.lt_ceil.mpr (show (2 : ℝ) < t from (by norm_num : (2 : ℝ) < 3).trans ht)
  have hzy : (z : ℝ) < u := by
    apply (Nat.ceil_lt_add_one ht₀).trans_le
    apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) hu₀
    exact (root_gap ht.le).trans_eq (ht5.trans hu3.symm)
  have hyu : u ≤ (y : ℝ) := (Nat.le_ceil u).trans (Nat.cast_le.mpr (le_max_left _ _))
  have hy1 : (n : ℝ) ≤ (y : ℝ) ^ 3 :=
    hu3.symm.trans_le (pow_le_pow_left₀ hu₀ hyu _)
  have hz₀ : (0 : ℝ) < z := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hz)
  have hratio := div_nonneg hn₀ hz₀.le
  have hys : Real.sqrt ((n : ℝ) / (z : ℝ)) ≤ (y : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hy2 : (n : ℝ) ≤ (z : ℝ) * (y : ℝ) ^ 2 := by
    rw [mul_comm, ← div_le_iff₀ hz₀]
    exact (Real.sq_sqrt hratio).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hys _)
  exact ⟨hz, Nat.cast_lt.mp (hzy.trans_le hyu), by exact_mod_cast hy1, by exact_mod_cast hy2⟩

private lemma swap_counts (B P : Finset ℕ) (D : ℕ → ℕ → Prop) [DecidableRel D] :
    (∑ p ∈ B, ((P.filter (fun q ↦ D p q)).card : ℤ)) =
      ∑ q ∈ P, ((B.filter (fun p ↦ D p q)).card : ℤ) := by
  simp only [← Finset.sum_boole]
  exact Finset.sum_comm

theorem positive_weight (n : ℕ) (B P : Finset ℕ) (t : ℝ)
    (hsq : (∑ q ∈ P, ((B.filter (fun p ↦ q ^ 2 ∣ n-p)).card : ℝ)) < t)
    (hfirst : t ≤ 2 * (B.card : ℝ) - (∑ q ∈ P, ((B.filter (fun p ↦ q ∣ n-p)).card : ℝ))) :
    0 < ∑ p ∈ B, ((2 : ℤ) - ((P.filter (fun q ↦ q ∣ n-p)).card : ℤ) -
      ((P.filter (fun q ↦ q ^ 2 ∣ n-p)).card : ℤ)) := by
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm (B.card : ℤ) 2,
    swap_counts B P (fun p q ↦ q ∣ n-p), swap_counts B P (fun p q ↦ q ^ 2 ∣ n-p)]
  have hr := hsq.trans_le hfirst
  have hz : (∑ q ∈ P, ((B.filter (fun p ↦ q ^ 2 ∣ n-p)).card : ℤ)) <
      2 * (B.card : ℤ) - (∑ q ∈ P, ((B.filter (fun p ↦ q ∣ n-p)).card : ℤ)) := by
    exact_mod_cast hr
  exact sub_pos.mpr hz

end SiftedSquareEdge
end

section
namespace SiftedSquareTail

open Finset

private def units30 : Finset ℕ := (range 30).filter (fun r ↦ r.Coprime 30)

private lemma units_card : units30.card = 8 := by decide +kernel

private lemma prime_mod {q : ℕ} (hq : q.Prime) (ql : 30 < q) : q % 30 ∈ units30 := by
  have hc : q.Coprime 30 := hq.coprime_iff_not_dvd.mpr (fun hd ↦
    (not_le_of_gt ql) (Nat.le_of_dvd (by decide) hd))
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
  change Nat.gcd (q % 30) 30 = 1
  rw [← Nat.gcd_rec 30 q]
  exact hc.symm.gcd_eq_one

private noncomputable def F (j : ℕ) : ℝ := -(1 / ((j : ℝ) - 1))

private lemma telescoping_term (j : ℕ) (hj : 2000 ≤ j) :
    1 / (30 * (j : ℝ)) ^ 2 ≤ (1 / 900 : ℝ) * (F (j+1) - F j) := by
  have hpos : (0 : ℝ) < j := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj)
  have hbig : (1 : ℝ) < j := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2000) hj)
  have hdiff : (0 : ℝ) < j - 1 := sub_pos.mpr hbig
  rw [F, F, Nat.cast_add_one, add_sub_cancel_right]
  field_simp
  nlinarith only [hpos]

private lemma tail_of_support (S : Finset ℕ) (y : ℕ)
    (location : ∀ q ∈ S, 60000 ≤ q ∧ q < y ∧ q.Prime) :
    (∑ q ∈ S, (1 : ℝ) / (q : ℝ) ^ 2) ≤
      8 / (30 * 59970 : ℝ) := by
  let J := Ico 2000 (2000+y)
  have hJ : J = Ico 2000 (2000+y) := rfl
  clear_value J
  let f := fun t : ℕ × ℕ ↦ (1 : ℝ) / (30 * (t.1 : ℝ)) ^ 2
  let e := fun q : ℕ ↦ (q / 30, q % 30)
  have inject : Function.Injective e := by
    intro q r h
    obtain ⟨hdiv, hmod⟩ := Prod.mk.inj h
    exact (Nat.div_add_mod q 30).symm.trans (by rw [hdiv, hmod, Nat.div_add_mod])
  have hmaps : S.image e ⊆ J ×ˢ units30 := by
    apply image_subset_iff.mpr
    intro q hq
    obtain ⟨hlo, hhi, hp⟩ := location q hq
    refine mem_product.mpr ⟨hJ ▸ mem_Ico.mpr ⟨?_, ?_⟩, prime_mod hp (by omega)⟩
    · change 2000 ≤ q / 30
      omega
    · change q / 30 < 2000 + y
      omega
  have hpoint (q : ℕ) (hq : q ∈ S) : (1 : ℝ) / (q : ℝ)^2 ≤ f (e q) := by
    have hq60 := (location q hq).1
    have hj : 0 < q / 30 := by omega
    have hle : (30 : ℝ) * ((q / 30 : ℕ) : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (show 30 * (q / 30) ≤ q by omega)
    have hjr : 0 < ((q / 30 : ℕ) : ℝ) := Nat.cast_pos.mpr hj
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hle 2)
  have hsum := sum_le_sum_of_injOn e inject.injOn hmaps hpoint
    (fun t _ _ ↦ (show 0 ≤ f t by dsimp only [f]; positivity))
  have hbound := sum_le_sum (s := J) (fun j hj ↦ telescoping_term j (mem_Ico.mp (hJ ▸ hj)).1)
  rw [← mul_sum, hJ, sum_Ico_sub F (Nat.le_add_right 2000 y), ← hJ] at hbound
  have hlast : F (2000+y) ≤ 0 := by
    unfold F
    rw [Nat.cast_add]
    have : (0 : ℝ) ≤ y := Nat.cast_nonneg _
    have hd : (0 : ℝ) ≤ (2000 : ℕ) + (y : ℝ) - 1 := by
      norm_num only [Nat.cast_ofNat]
      linarith only [this]
    exact neg_nonpos.mpr (div_nonneg zero_le_one hd)
  change (∑ q ∈ S, (1 : ℝ) / (q : ℝ)^2) ≤ _
  calc
    _ ≤ ∑ t ∈ J ×ˢ units30, f t := hsum
    _ = 8 * (∑ j ∈ J, (1 : ℝ) / (30 * (j : ℝ))^2) := by
      rw [sum_product, mul_sum]
      apply sum_congr rfl
      intro j _
      simp only [f, sum_const, units_card, nsmul_eq_mul, Nat.cast_ofNat]
    _ ≤ 8 * ((1 / 900 : ℝ) * (F (2000+y) - F 2000)) :=
      mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ ≤ 8 / (30 * 59970 : ℝ) := by
      have hz : F 2000 = -(1 / 1999 : ℝ) := by norm_num [F]
      rw [hz]
      linarith only [hlast]

theorem prime_tail (y : ℕ) :
    (∑ q ∈ (Ico 60000 y).filter Nat.Prime, (1 : ℝ) / (q : ℝ) ^ 2) ≤
      8 / (30 * 59970 : ℝ) := by
  apply tail_of_support _ y
  intro q hq
  have hi := mem_Ico.mp (mem_filter.mp hq).1
  exact ⟨hi.1, hi.2, (mem_filter.mp hq).2⟩

end SiftedSquareTail
end

section
namespace SiftedSquareLow
open Finset

private def wheel : ℕ := 14066861585910957825823554248473273151048885515818703610657157599925059305234089260260425074439479099509579055626847051426975689567391221809612995211904405203575892092769392040929881941264620552259816313262701033449644950077839593819278128782325391432464195965545240828715820115153697334450128028820921002528608026140910553627525564314207634671286354529874385772549637093767058133950661601672128467312782847663458526167040000000000000000000000000000000000000000000000000000000000
private lemma wheel_eq : wheel = Nat.factorial 244 := by decide +kernel

private noncomputable def term (q : ℕ) : ℝ := if q.Prime then 1/(q : ℝ)^2 else 0
private noncomputable def part (l u : ℕ) : ℝ := ∑ q ∈ Ico l u, term q
private def sieveCount (l u : ℕ) : ℕ := ((Ico l u).filter (fun q => q.Coprime wheel)).card

private theorem block {l u C K : ℕ} (hlarge : 244 < l)
    (hc : sieveCount l u = C) (hround : C * 10^12 ≤ K * l^2) :
    part l u ≤ (K : ℝ) / 10^12 := by
  let S := (Ico l u).filter Nat.Prime
  have hsub : S ⊆ (Ico l u).filter (fun q => q.Coprime wheel) := by
    intro q hq
    obtain ⟨hqu,hp⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨hqu,hp.coprime_iff_not_dvd.mpr ?_⟩
    rw [wheel_eq,hp.dvd_factorial]
    exact Nat.not_le.mpr (hlarge.trans_le (mem_Ico.mp hqu).1)
  have hcard : (S.card : ℝ) ≤ C := by
    exact_mod_cast ((card_le_card hsub).trans_eq hc)
  have hl : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hpos : 0 < (l : ℝ)^2 := sq_pos_of_pos hl
  have hr : (C : ℝ) * 10^12 ≤ (K : ℝ)*(l : ℝ)^2 := by exact_mod_cast hround
  calc
    part l u = ∑ q ∈ S, 1/(q : ℝ)^2 := by unfold part term S; rw [sum_filter]
    _ ≤ ∑ _q ∈ S, 1/(l : ℝ)^2 := sum_le_sum fun q hq => by
      apply one_div_le_one_div_of_le hpos
      apply pow_le_pow_left₀ hl.le
      exact_mod_cast (mem_Ico.mp (mem_filter.mp hq).1).1
    _ = (S.card : ℝ) / (l : ℝ)^2 := by rw [sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ (C : ℝ)/(l : ℝ)^2 := div_le_div_of_nonneg_right hcard hpos.le
    _ ≤ (K : ℝ)/10^12 := (div_le_div_iff₀ hpos (by norm_num)).mpr hr

private theorem join {l m u A B : ℕ} (hlm : l ≤ m) (hmu : m ≤ u)
    (ha : part l m ≤ (A : ℝ)/10^12) (hb : part m u ≤ (B : ℝ)/10^12) :
    part l u ≤ ((A+B : ℕ) : ℝ)/10^12 := by
  unfold part at ha hb ⊢
  rw [← sum_Ico_consecutive term hlm hmu, Nat.cast_add, add_div]
  exact add_le_add ha hb

set_option maxRecDepth 8192 in
private theorem low_5200_5456 : part 5200 5456 ≤ (1072486 : ℝ)/10^12 :=
  block (C := 29) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_5456_5712 : part 5456 5712 ≤ (1041389 : ℝ)/10^12 :=
  block (C := 31) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_5712_5968 : part 5712 5968 ≤ (888836 : ℝ)/10^12 :=
  block (C := 29) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_5968_6224 : part 5968 6224 ≤ (814218 : ℝ)/10^12 :=
  block (C := 29) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_6224_6480 : part 6224 6480 ≤ (774430 : ℝ)/10^12 :=
  block (C := 30) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_6480_6736 : part 6480 6736 ≤ (666820 : ℝ)/10^12 :=
  block (C := 28) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_6736_6992 : part 6736 6992 ≤ (683216 : ℝ)/10^12 :=
  block (C := 31) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_6992_7248 : part 6992 7248 ≤ (572737 : ℝ)/10^12 :=
  block (C := 28) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_7248_7504 : part 7248 7504 ≤ (437816 : ℝ)/10^12 :=
  block (C := 23) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_7504_7760 : part 7504 7760 ≤ (621560 : ℝ)/10^12 :=
  block (C := 35) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_7760_8016 : part 7760 8016 ≤ (398555 : ℝ)/10^12 :=
  block (C := 24) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_8016_8272 : part 8016 8272 ≤ (435756 : ℝ)/10^12 :=
  block (C := 28) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_8272_8528 : part 8272 8528 ≤ (379973 : ℝ)/10^12 :=
  block (C := 26) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_8528_8784 : part 8528 8784 ≤ (440003 : ℝ)/10^12 :=
  block (C := 32) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_8784_9040 : part 8784 9040 ≤ (349929 : ℝ)/10^12 :=
  block (C := 27) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_9040_9296 : part 9040 9296 ≤ (354864 : ℝ)/10^12 :=
  block (C := 29) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_9296_9552 : part 9296 9552 ≤ (370304 : ℝ)/10^12 :=
  block (C := 32) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_9552_9808 : part 9552 9808 ≤ (284961 : ℝ)/10^12 :=
  block (C := 26) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_9808_10064 : part 9808 10064 ≤ (259884 : ℝ)/10^12 :=
  block (C := 25) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_10064_10320 : part 10064 10320 ≤ (306070 : ℝ)/10^12 :=
  block (C := 31) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_10320_10576 : part 10320 10576 ≤ (234737 : ℝ)/10^12 :=
  block (C := 25) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_10576_10832 : part 10576 10832 ≤ (232451 : ℝ)/10^12 :=
  block (C := 26) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_10832_11088 : part 10832 11088 ≤ (238639 : ℝ)/10^12 :=
  block (C := 28) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_11088_11344 : part 11088 11344 ≤ (211479 : ℝ)/10^12 :=
  block (C := 26) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_11344_11600 : part 11344 11600 ≤ (202042 : ℝ)/10^12 :=
  block (C := 26) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_11600_11856 : part 11600 11856 ≤ (185791 : ℝ)/10^12 :=
  block (C := 25) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_11856_12112 : part 11856 12112 ≤ (206311 : ℝ)/10^12 :=
  block (C := 29) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_12112_12368 : part 12112 12368 ≤ (170416 : ℝ)/10^12 :=
  block (C := 25) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_12368_12624 : part 12368 12624 ≤ (215733 : ℝ)/10^12 :=
  block (C := 33) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_12624_12880 : part 12624 12880 ≤ (150598 : ℝ)/10^12 :=
  block (C := 24) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_12880_13136 : part 12880 13136 ≤ (180838 : ℝ)/10^12 :=
  block (C := 30) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_13136_13392 : part 13136 13392 ≤ (144882 : ℝ)/10^12 :=
  block (C := 25) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_13392_13648 : part 13392 13648 ≤ (139396 : ℝ)/10^12 :=
  block (C := 25) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_13648_13904 : part 13648 13904 ≤ (166427 : ℝ)/10^12 :=
  block (C := 31) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_13904_14160 : part 13904 14160 ≤ (124146 : ℝ)/10^12 :=
  block (C := 24) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_14160_14416 : part 14160 14416 ≤ (109723 : ℝ)/10^12 :=
  block (C := 22) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_14416_14672 : part 14416 14672 ≤ (139544 : ℝ)/10^12 :=
  block (C := 29) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_14672_14928 : part 14672 14928 ≤ (134717 : ℝ)/10^12 :=
  block (C := 29) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_14928_15184 : part 14928 15184 ≤ (112186 : ℝ)/10^12 :=
  block (C := 25) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_15184_15440 : part 15184 15440 ≤ (134459 : ℝ)/10^12 :=
  block (C := 31) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_15440_15696 : part 15440 15696 ≤ (117453 : ℝ)/10^12 :=
  block (C := 28) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_15696_15952 : part 15696 15952 ≤ (109594 : ℝ)/10^12 :=
  block (C := 27) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_15952_16208 : part 15952 16208 ≤ (98245 : ℝ)/10^12 :=
  block (C := 25) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_16208_16464 : part 16208 16464 ≤ (95166 : ℝ)/10^12 :=
  block (C := 25) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_16464_16720 : part 16464 16720 ≤ (92230 : ℝ)/10^12 :=
  block (C := 25) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_16720_16976 : part 16720 16976 ≤ (82273 : ℝ)/10^12 :=
  block (C := 23) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_16976_17232 : part 16976 17232 ≤ (97160 : ℝ)/10^12 :=
  block (C := 28) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_17232_17488 : part 17232 17488 ≤ (90927 : ℝ)/10^12 :=
  block (C := 27) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_17488_17744 : part 17488 17744 ≤ (81745 : ℝ)/10^12 :=
  block (C := 25) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_17744_18000 : part 17744 18000 ≤ (88932 : ℝ)/10^12 :=
  block (C := 28) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_18000_18256 : part 18000 18256 ≤ (86420 : ℝ)/10^12 :=
  block (C := 28) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_18256_18512 : part 18256 18512 ≤ (81013 : ℝ)/10^12 :=
  block (C := 27) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_18512_18768 : part 18512 18768 ≤ (64198 : ℝ)/10^12 :=
  block (C := 22) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_18768_19024 : part 18768 19024 ≤ (56780 : ℝ)/10^12 :=
  block (C := 20) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_19024_19280 : part 19024 19280 ≤ (69078 : ℝ)/10^12 :=
  block (C := 25) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_19280_19536 : part 19280 19536 ≤ (78017 : ℝ)/10^12 :=
  block (C := 29) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_19536_19792 : part 19536 19792 ≤ (62884 : ℝ)/10^12 :=
  block (C := 24) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_19792_20048 : part 19792 20048 ≤ (71480 : ℝ)/10^12 :=
  block (C := 28) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_20048_20304 : part 20048 20304 ≤ (64690 : ℝ)/10^12 :=
  block (C := 26) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_20304_20560 : part 20304 20560 ≤ (65494 : ℝ)/10^12 :=
  block (C := 27) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_20560_20816 : part 20560 20816 ≤ (56777 : ℝ)/10^12 :=
  block (C := 24) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_20816_21072 : part 20816 21072 ≤ (60004 : ℝ)/10^12 :=
  block (C := 26) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_21072_21328 : part 21072 21328 ≤ (56303 : ℝ)/10^12 :=
  block (C := 25) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_21328_21584 : part 21328 21584 ≤ (59356 : ℝ)/10^12 :=
  block (C := 27) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_21584_21840 : part 21584 21840 ≤ (57957 : ℝ)/10^12 :=
  block (C := 27) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_21840_22096 : part 21840 22096 ≤ (58702 : ℝ)/10^12 :=
  block (C := 28) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_22096_22352 : part 22096 22352 ≤ (51206 : ℝ)/10^12 :=
  block (C := 25) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_22352_22608 : part 22352 22608 ≤ (44035 : ℝ)/10^12 :=
  block (C := 22) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_22608_22864 : part 22608 22864 ≤ (56738 : ℝ)/10^12 :=
  block (C := 29) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_22864_23120 : part 22864 23120 ≤ (53562 : ℝ)/10^12 :=
  block (C := 28) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_23120_23376 : part 23120 23376 ≤ (46770 : ℝ)/10^12 :=
  block (C := 25) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_23376_23632 : part 23376 23632 ≤ (43921 : ℝ)/10^12 :=
  block (C := 24) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_23632_23888 : part 23632 23888 ≤ (48347 : ℝ)/10^12 :=
  block (C := 27) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_23888_24144 : part 23888 24144 ≤ (54326 : ℝ)/10^12 :=
  block (C := 31) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_24144_24400 : part 24144 24400 ≤ (34310 : ℝ)/10^12 :=
  block (C := 20) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_24400_24656 : part 24400 24656 ≤ (35273 : ℝ)/10^12 :=
  block (C := 21) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_24656_24912 : part 24656 24912 ≤ (37835 : ℝ)/10^12 :=
  block (C := 23) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_24912_25168 : part 24912 25168 ≤ (40284 : ℝ)/10^12 :=
  block (C := 25) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_25168_25424 : part 25168 25424 ≤ (41047 : ℝ)/10^12 :=
  block (C := 26) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_25424_25680 : part 25424 25680 ≤ (40225 : ℝ)/10^12 :=
  block (C := 26) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_25680_25936 : part 25680 25936 ≤ (36394 : ℝ)/10^12 :=
  block (C := 24) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_25936_26192 : part 25936 26192 ≤ (38652 : ℝ)/10^12 :=
  block (C := 26) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_26192_26448 : part 26192 26448 ≤ (37900 : ℝ)/10^12 :=
  block (C := 26) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_26448_26704 : part 26448 26704 ≤ (34311 : ℝ)/10^12 :=
  block (C := 24) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_26704_26960 : part 26704 26960 ≤ (40668 : ℝ)/10^12 :=
  block (C := 29) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_26960_27216 : part 26960 27216 ≤ (30268 : ℝ)/10^12 :=
  block (C := 22) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_27216_27472 : part 27216 27472 ≤ (28352 : ℝ)/10^12 :=
  block (C := 21) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_27472_27728 : part 27472 27728 ≤ (27826 : ℝ)/10^12 :=
  block (C := 21) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_27728_27984 : part 27728 27984 ≤ (41622 : ℝ)/10^12 :=
  block (C := 32) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_27984_28240 : part 27984 28240 ≤ (29371 : ℝ)/10^12 :=
  block (C := 23) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_28240_28496 : part 28240 28496 ≤ (27587 : ℝ)/10^12 :=
  block (C := 22) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_28496_28752 : part 28496 28752 ≤ (39408 : ℝ)/10^12 :=
  block (C := 32) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_28752_29008 : part 28752 29008 ≤ (26613 : ℝ)/10^12 :=
  block (C := 22) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_29008_29264 : part 29008 29264 ≤ (32087 : ℝ)/10^12 :=
  block (C := 27) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_29264_29520 : part 29264 29520 ≤ (28025 : ℝ)/10^12 :=
  block (C := 24) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_29520_29776 : part 29520 29776 ≤ (26394 : ℝ)/10^12 :=
  block (C := 23) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_29776_30032 : part 29776 30032 ≤ (23686 : ℝ)/10^12 :=
  block (C := 21) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_30032_30288 : part 30032 30288 ≤ (28828 : ℝ)/10^12 :=
  block (C := 26) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_30288_30544 : part 30288 30544 ≤ (25072 : ℝ)/10^12 :=
  block (C := 23) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_30544_30800 : part 30544 30800 ≤ (23582 : ℝ)/10^12 :=
  block (C := 22) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_30800_31056 : part 30800 31056 ≤ (27408 : ℝ)/10^12 :=
  block (C := 26) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_31056_31312 : part 31056 31312 ≤ (30069 : ℝ)/10^12 :=
  block (C := 29) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_31312_31568 : part 31312 31568 ≤ (23459 : ℝ)/10^12 :=
  block (C := 23) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_31568_31824 : part 31568 31824 ≤ (23080 : ℝ)/10^12 :=
  block (C := 23) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_31824_32080 : part 31824 32080 ≤ (21723 : ℝ)/10^12 :=
  block (C := 22) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_32080_32336 : part 32080 32336 ≤ (25265 : ℝ)/10^12 :=
  block (C := 26) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_32336_32592 : part 32336 32592 ≤ (28692 : ℝ)/10^12 :=
  block (C := 30) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_32592_32848 : part 32592 32848 ≤ (23536 : ℝ)/10^12 :=
  block (C := 25) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_32848_33104 : part 32848 33104 ≤ (23170 : ℝ)/10^12 :=
  block (C := 25) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_33104_33360 : part 33104 33360 ≤ (23726 : ℝ)/10^12 :=
  block (C := 26) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_33360_33616 : part 33360 33616 ≤ (23363 : ℝ)/10^12 :=
  block (C := 26) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_33616_33872 : part 33616 33872 ≤ (24778 : ℝ)/10^12 :=
  block (C := 28) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_33872_34128 : part 33872 34128 ≤ (15689 : ℝ)/10^12 :=
  block (C := 18) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_34128_34384 : part 34128 34384 ≤ (24899 : ℝ)/10^12 :=
  block (C := 29) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_34384_34640 : part 34384 34640 ≤ (20301 : ℝ)/10^12 :=
  block (C := 24) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_34640_34896 : part 34640 34896 ≤ (20835 : ℝ)/10^12 :=
  block (C := 25) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_34896_35152 : part 34896 35152 ≤ (19709 : ℝ)/10^12 :=
  block (C := 24) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_35152_35408 : part 35152 35408 ≤ (18614 : ℝ)/10^12 :=
  block (C := 23) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_35408_35664 : part 35408 35664 ≤ (17548 : ℝ)/10^12 :=
  block (C := 22) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_35664_35920 : part 35664 35920 ≤ (17297 : ℝ)/10^12 :=
  block (C := 22) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_35920_36176 : part 35920 36176 ≤ (19377 : ℝ)/10^12 :=
  block (C := 25) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_36176_36432 : part 36176 36432 ≤ (16047 : ℝ)/10^12 :=
  block (C := 21) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_36432_36688 : part 36432 36688 ≤ (21096 : ℝ)/10^12 :=
  block (C := 28) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_36688_36944 : part 36688 36944 ≤ (22289 : ℝ)/10^12 :=
  block (C := 30) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_36944_37200 : part 36944 37200 ≤ (16119 : ℝ)/10^12 :=
  block (C := 22) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_37200_37456 : part 37200 37456 ≤ (16621 : ℝ)/10^12 :=
  block (C := 23) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_37456_37712 : part 37456 37712 ≤ (20671 : ℝ)/10^12 :=
  block (C := 29) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_37712_37968 : part 37712 37968 ≤ (14063 : ℝ)/10^12 :=
  block (C := 20) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_37968_38224 : part 37968 38224 ≤ (14568 : ℝ)/10^12 :=
  block (C := 21) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_38224_38480 : part 38224 38480 ≤ (16427 : ℝ)/10^12 :=
  block (C := 24) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_38480_38736 : part 38480 38736 ≤ (16209 : ℝ)/10^12 :=
  block (C := 24) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_38736_38992 : part 38736 38992 ≤ (15995 : ℝ)/10^12 :=
  block (C := 24) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_38992_39248 : part 38992 39248 ≤ (18417 : ℝ)/10^12 :=
  block (C := 28) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_39248_39504 : part 39248 39504 ≤ (14282 : ℝ)/10^12 :=
  block (C := 22) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_39504_39760 : part 39504 39760 ≤ (14098 : ℝ)/10^12 :=
  block (C := 22) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_39760_40016 : part 39760 40016 ≤ (17080 : ℝ)/10^12 :=
  block (C := 27) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_40016_40272 : part 40016 40272 ≤ (14364 : ℝ)/10^12 :=
  block (C := 23) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_40272_40528 : part 40272 40528 ≤ (12332 : ℝ)/10^12 :=
  block (C := 20) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_40528_40784 : part 40528 40784 ≤ (12786 : ℝ)/10^12 :=
  block (C := 21) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_40784_41040 : part 40784 41040 ≤ (15632 : ℝ)/10^12 :=
  block (C := 26) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_41040_41296 : part 41040 41296 ≤ (16625 : ℝ)/10^12 :=
  block (C := 28) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_41296_41552 : part 41296 41552 ≤ (13487 : ℝ)/10^12 :=
  block (C := 23) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_41552_41808 : part 41552 41808 ≤ (13901 : ℝ)/10^12 :=
  block (C := 24) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_41808_42064 : part 41808 42064 ≤ (16020 : ℝ)/10^12 :=
  block (C := 28) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_42064_42320 : part 42064 42320 ≤ (14130 : ℝ)/10^12 :=
  block (C := 25) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_42320_42576 : part 42320 42576 ≤ (16193 : ℝ)/10^12 :=
  block (C := 29) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_42576_42832 : part 42576 42832 ≤ (14344 : ℝ)/10^12 :=
  block (C := 26) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_42832_43088 : part 42832 43088 ≤ (13083 : ℝ)/10^12 :=
  block (C := 24) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_43088_43344 : part 43088 43344 ≤ (10773 : ℝ)/10^12 :=
  block (C := 20) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_43344_43600 : part 43344 43600 ≤ (10646 : ℝ)/10^12 :=
  block (C := 20) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_43600_43856 : part 43600 43856 ≤ (12100 : ℝ)/10^12 :=
  block (C := 23) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_43856_44112 : part 43856 44112 ≤ (13519 : ℝ)/10^12 :=
  block (C := 26) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_44112_44368 : part 44112 44368 ≤ (11820 : ℝ)/10^12 :=
  block (C := 23) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_44368_44624 : part 44368 44624 ≤ (12192 : ℝ)/10^12 :=
  block (C := 24) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_44624_44880 : part 44624 44880 ≤ (12555 : ℝ)/10^12 :=
  block (C := 25) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_44880_45136 : part 44880 45136 ≤ (10923 : ℝ)/10^12 :=
  block (C := 22) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_45136_45392 : part 45136 45392 ≤ (11781 : ℝ)/10^12 :=
  block (C := 24) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_45392_45648 : part 45392 45648 ≤ (10193 : ℝ)/10^12 :=
  block (C := 21) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_45648_45904 : part 45648 45904 ≤ (11518 : ℝ)/10^12 :=
  block (C := 24) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_45904_46160 : part 45904 46160 ≤ (9966 : ℝ)/10^12 :=
  block (C := 21) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_46160_46416 : part 46160 46416 ≤ (10326 : ℝ)/10^12 :=
  block (C := 22) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_46416_46672 : part 46416 46672 ≤ (11604 : ℝ)/10^12 :=
  block (C := 25) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_46672_46928 : part 46672 46928 ≤ (11477 : ℝ)/10^12 :=
  block (C := 25) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_46928_47184 : part 46928 47184 ≤ (9082 : ℝ)/10^12 :=
  block (C := 20) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_47184_47440 : part 47184 47440 ≤ (10781 : ℝ)/10^12 :=
  block (C := 24) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_47440_47696 : part 47440 47696 ≤ (10665 : ℝ)/10^12 :=
  block (C := 24) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_47696_47952 : part 47696 47952 ≤ (11869 : ℝ)/10^12 :=
  block (C := 27) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_47952_48208 : part 47952 48208 ≤ (9133 : ℝ)/10^12 :=
  block (C := 21) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_48208_48464 : part 48208 48464 ≤ (9037 : ℝ)/10^12 :=
  block (C := 21) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_48464_48720 : part 48464 48720 ≤ (10219 : ℝ)/10^12 :=
  block (C := 24) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_48720_48976 : part 48720 48976 ≤ (10533 : ℝ)/10^12 :=
  block (C := 25) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_48976_49232 : part 48976 49232 ≤ (11674 : ℝ)/10^12 :=
  block (C := 28) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_49232_49488 : part 49232 49488 ≤ (9902 : ℝ)/10^12 :=
  block (C := 24) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_49488_49744 : part 49488 49744 ≤ (9392 : ℝ)/10^12 :=
  block (C := 23) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_49744_50000 : part 49744 50000 ≤ (10104 : ℝ)/10^12 :=
  block (C := 25) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_50000_50256 : part 50000 50256 ≤ (9600 : ℝ)/10^12 :=
  block (C := 24) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_50256_50512 : part 50256 50512 ≤ (9107 : ℝ)/10^12 :=
  block (C := 23) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_50512_50768 : part 50512 50768 ≤ (8231 : ℝ)/10^12 :=
  block (C := 21) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_50768_51024 : part 50768 51024 ≤ (8536 : ℝ)/10^12 :=
  block (C := 22) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_51024_51280 : part 51024 51280 ≤ (8835 : ℝ)/10^12 :=
  block (C := 23) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_51280_51536 : part 51280 51536 ≤ (10648 : ℝ)/10^12 :=
  block (C := 28) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_51536_51792 : part 51536 51792 ≤ (9037 : ℝ)/10^12 :=
  block (C := 24) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_51792_52048 : part 51792 52048 ≤ (8948 : ℝ)/10^12 :=
  block (C := 24) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_52048_52304 : part 52048 52304 ≤ (9229 : ℝ)/10^12 :=
  block (C := 25) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_52304_52560 : part 52304 52560 ≤ (6946 : ℝ)/10^12 :=
  block (C := 19) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_52560_52816 : part 52560 52816 ≤ (8688 : ℝ)/10^12 :=
  block (C := 24) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_52816_53072 : part 52816 53072 ≤ (8246 : ℝ)/10^12 :=
  block (C := 23) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_53072_53328 : part 53072 53328 ≤ (9586 : ℝ)/10^12 :=
  block (C := 27) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_53328_53584 : part 53328 53584 ≤ (6330 : ℝ)/10^12 :=
  block (C := 18) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_53584_53840 : part 53584 53840 ≤ (9056 : ℝ)/10^12 :=
  block (C := 26) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_53840_54096 : part 53840 54096 ≤ (8280 : ℝ)/10^12 :=
  block (C := 24) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_54096_54352 : part 54096 54352 ≤ (6835 : ℝ)/10^12 :=
  block (C := 20) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_54352_54608 : part 54352 54608 ≤ (9817 : ℝ)/10^12 :=
  block (C := 29) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_54608_54864 : part 54608 54864 ≤ (7043 : ℝ)/10^12 :=
  block (C := 21) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_54864_55120 : part 54864 55120 ≤ (7974 : ℝ)/10^12 :=
  block (C := 24) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_55120_55376 : part 55120 55376 ≤ (7242 : ℝ)/10^12 :=
  block (C := 22) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_55376_55632 : part 55376 55632 ≤ (6523 : ℝ)/10^12 :=
  block (C := 20) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_55632_55888 : part 55632 55888 ≤ (8724 : ℝ)/10^12 :=
  block (C := 27) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_55888_56144 : part 55888 56144 ≤ (8004 : ℝ)/10^12 :=
  block (C := 25) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_56144_56400 : part 56144 56400 ≤ (6663 : ℝ)/10^12 :=
  block (C := 21) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_56400_56656 : part 56400 56656 ≤ (8174 : ℝ)/10^12 :=
  block (C := 26) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_56656_56912 : part 56656 56912 ≤ (8724 : ℝ)/10^12 :=
  block (C := 28) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_56912_57168 : part 56912 57168 ≤ (8028 : ℝ)/10^12 :=
  block (C := 26) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_57168_57424 : part 57168 57424 ≤ (7650 : ℝ)/10^12 :=
  block (C := 25) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_57424_57680 : part 57424 57680 ≤ (6066 : ℝ)/10^12 :=
  block (C := 20) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_57680_57936 : part 57680 57936 ≤ (7815 : ℝ)/10^12 :=
  block (C := 26) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_57936_58192 : part 57936 58192 ≤ (7151 : ℝ)/10^12 :=
  block (C := 24) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_58192_58448 : part 58192 58448 ≤ (7678 : ℝ)/10^12 :=
  block (C := 26) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_58448_58704 : part 58448 58704 ≤ (6148 : ℝ)/10^12 :=
  block (C := 21) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_58704_58960 : part 58704 58960 ≤ (5514 : ℝ)/10^12 :=
  block (C := 19) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_58960_59216 : part 58960 59216 ≤ (8343 : ℝ)/10^12 :=
  block (C := 29) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_59216_59472 : part 59216 59472 ≤ (7700 : ℝ)/10^12 :=
  block (C := 27) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_59472_59728 : part 59472 59728 ≤ (6503 : ℝ)/10^12 :=
  block (C := 23) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_59728_59984 : part 59728 59984 ≤ (5326 : ℝ)/10^12 :=
  block (C := 19) (by decide) (by decide +kernel) (by decide)

set_option maxRecDepth 8192 in
private theorem low_59984_60000 : part 59984 60000 ≤ (278 : ℝ)/10^12 :=
  block (C := 1) (by decide) (by decide +kernel) (by decide)

private theorem low_5200_5712 : part 5200 5712 ≤ (2113875 : ℝ)/10^12 :=
  join (A := 1072486) (B := 1041389) (by decide) (by decide) low_5200_5456 low_5456_5712

private theorem low_5712_6224 : part 5712 6224 ≤ (1703054 : ℝ)/10^12 :=
  join (A := 888836) (B := 814218) (by decide) (by decide) low_5712_5968 low_5968_6224

private theorem low_6224_6736 : part 6224 6736 ≤ (1441250 : ℝ)/10^12 :=
  join (A := 774430) (B := 666820) (by decide) (by decide) low_6224_6480 low_6480_6736

private theorem low_6736_7248 : part 6736 7248 ≤ (1255953 : ℝ)/10^12 :=
  join (A := 683216) (B := 572737) (by decide) (by decide) low_6736_6992 low_6992_7248

private theorem low_7248_7760 : part 7248 7760 ≤ (1059376 : ℝ)/10^12 :=
  join (A := 437816) (B := 621560) (by decide) (by decide) low_7248_7504 low_7504_7760

private theorem low_7760_8272 : part 7760 8272 ≤ (834311 : ℝ)/10^12 :=
  join (A := 398555) (B := 435756) (by decide) (by decide) low_7760_8016 low_8016_8272

private theorem low_8272_8784 : part 8272 8784 ≤ (819976 : ℝ)/10^12 :=
  join (A := 379973) (B := 440003) (by decide) (by decide) low_8272_8528 low_8528_8784

private theorem low_8784_9296 : part 8784 9296 ≤ (704793 : ℝ)/10^12 :=
  join (A := 349929) (B := 354864) (by decide) (by decide) low_8784_9040 low_9040_9296

private theorem low_9296_9808 : part 9296 9808 ≤ (655265 : ℝ)/10^12 :=
  join (A := 370304) (B := 284961) (by decide) (by decide) low_9296_9552 low_9552_9808

private theorem low_9808_10320 : part 9808 10320 ≤ (565954 : ℝ)/10^12 :=
  join (A := 259884) (B := 306070) (by decide) (by decide) low_9808_10064 low_10064_10320

private theorem low_10320_10832 : part 10320 10832 ≤ (467188 : ℝ)/10^12 :=
  join (A := 234737) (B := 232451) (by decide) (by decide) low_10320_10576 low_10576_10832

private theorem low_10832_11344 : part 10832 11344 ≤ (450118 : ℝ)/10^12 :=
  join (A := 238639) (B := 211479) (by decide) (by decide) low_10832_11088 low_11088_11344

private theorem low_11344_11856 : part 11344 11856 ≤ (387833 : ℝ)/10^12 :=
  join (A := 202042) (B := 185791) (by decide) (by decide) low_11344_11600 low_11600_11856

private theorem low_11856_12368 : part 11856 12368 ≤ (376727 : ℝ)/10^12 :=
  join (A := 206311) (B := 170416) (by decide) (by decide) low_11856_12112 low_12112_12368

private theorem low_12368_12880 : part 12368 12880 ≤ (366331 : ℝ)/10^12 :=
  join (A := 215733) (B := 150598) (by decide) (by decide) low_12368_12624 low_12624_12880

private theorem low_12880_13392 : part 12880 13392 ≤ (325720 : ℝ)/10^12 :=
  join (A := 180838) (B := 144882) (by decide) (by decide) low_12880_13136 low_13136_13392

private theorem low_13392_13904 : part 13392 13904 ≤ (305823 : ℝ)/10^12 :=
  join (A := 139396) (B := 166427) (by decide) (by decide) low_13392_13648 low_13648_13904

private theorem low_13904_14416 : part 13904 14416 ≤ (233869 : ℝ)/10^12 :=
  join (A := 124146) (B := 109723) (by decide) (by decide) low_13904_14160 low_14160_14416

private theorem low_14416_14928 : part 14416 14928 ≤ (274261 : ℝ)/10^12 :=
  join (A := 139544) (B := 134717) (by decide) (by decide) low_14416_14672 low_14672_14928

private theorem low_14928_15440 : part 14928 15440 ≤ (246645 : ℝ)/10^12 :=
  join (A := 112186) (B := 134459) (by decide) (by decide) low_14928_15184 low_15184_15440

private theorem low_15440_15952 : part 15440 15952 ≤ (227047 : ℝ)/10^12 :=
  join (A := 117453) (B := 109594) (by decide) (by decide) low_15440_15696 low_15696_15952

private theorem low_15952_16464 : part 15952 16464 ≤ (193411 : ℝ)/10^12 :=
  join (A := 98245) (B := 95166) (by decide) (by decide) low_15952_16208 low_16208_16464

private theorem low_16464_16976 : part 16464 16976 ≤ (174503 : ℝ)/10^12 :=
  join (A := 92230) (B := 82273) (by decide) (by decide) low_16464_16720 low_16720_16976

private theorem low_16976_17488 : part 16976 17488 ≤ (188087 : ℝ)/10^12 :=
  join (A := 97160) (B := 90927) (by decide) (by decide) low_16976_17232 low_17232_17488

private theorem low_17488_18000 : part 17488 18000 ≤ (170677 : ℝ)/10^12 :=
  join (A := 81745) (B := 88932) (by decide) (by decide) low_17488_17744 low_17744_18000

private theorem low_18000_18512 : part 18000 18512 ≤ (167433 : ℝ)/10^12 :=
  join (A := 86420) (B := 81013) (by decide) (by decide) low_18000_18256 low_18256_18512

private theorem low_18512_19024 : part 18512 19024 ≤ (120978 : ℝ)/10^12 :=
  join (A := 64198) (B := 56780) (by decide) (by decide) low_18512_18768 low_18768_19024

private theorem low_19024_19536 : part 19024 19536 ≤ (147095 : ℝ)/10^12 :=
  join (A := 69078) (B := 78017) (by decide) (by decide) low_19024_19280 low_19280_19536

private theorem low_19536_20048 : part 19536 20048 ≤ (134364 : ℝ)/10^12 :=
  join (A := 62884) (B := 71480) (by decide) (by decide) low_19536_19792 low_19792_20048

private theorem low_20048_20560 : part 20048 20560 ≤ (130184 : ℝ)/10^12 :=
  join (A := 64690) (B := 65494) (by decide) (by decide) low_20048_20304 low_20304_20560

private theorem low_20560_21072 : part 20560 21072 ≤ (116781 : ℝ)/10^12 :=
  join (A := 56777) (B := 60004) (by decide) (by decide) low_20560_20816 low_20816_21072

private theorem low_21072_21584 : part 21072 21584 ≤ (115659 : ℝ)/10^12 :=
  join (A := 56303) (B := 59356) (by decide) (by decide) low_21072_21328 low_21328_21584

private theorem low_21584_22096 : part 21584 22096 ≤ (116659 : ℝ)/10^12 :=
  join (A := 57957) (B := 58702) (by decide) (by decide) low_21584_21840 low_21840_22096

private theorem low_22096_22608 : part 22096 22608 ≤ (95241 : ℝ)/10^12 :=
  join (A := 51206) (B := 44035) (by decide) (by decide) low_22096_22352 low_22352_22608

private theorem low_22608_23120 : part 22608 23120 ≤ (110300 : ℝ)/10^12 :=
  join (A := 56738) (B := 53562) (by decide) (by decide) low_22608_22864 low_22864_23120

private theorem low_23120_23632 : part 23120 23632 ≤ (90691 : ℝ)/10^12 :=
  join (A := 46770) (B := 43921) (by decide) (by decide) low_23120_23376 low_23376_23632

private theorem low_23632_24144 : part 23632 24144 ≤ (102673 : ℝ)/10^12 :=
  join (A := 48347) (B := 54326) (by decide) (by decide) low_23632_23888 low_23888_24144

private theorem low_24144_24656 : part 24144 24656 ≤ (69583 : ℝ)/10^12 :=
  join (A := 34310) (B := 35273) (by decide) (by decide) low_24144_24400 low_24400_24656

private theorem low_24656_25168 : part 24656 25168 ≤ (78119 : ℝ)/10^12 :=
  join (A := 37835) (B := 40284) (by decide) (by decide) low_24656_24912 low_24912_25168

private theorem low_25168_25680 : part 25168 25680 ≤ (81272 : ℝ)/10^12 :=
  join (A := 41047) (B := 40225) (by decide) (by decide) low_25168_25424 low_25424_25680

private theorem low_25680_26192 : part 25680 26192 ≤ (75046 : ℝ)/10^12 :=
  join (A := 36394) (B := 38652) (by decide) (by decide) low_25680_25936 low_25936_26192

private theorem low_26192_26704 : part 26192 26704 ≤ (72211 : ℝ)/10^12 :=
  join (A := 37900) (B := 34311) (by decide) (by decide) low_26192_26448 low_26448_26704

private theorem low_26704_27216 : part 26704 27216 ≤ (70936 : ℝ)/10^12 :=
  join (A := 40668) (B := 30268) (by decide) (by decide) low_26704_26960 low_26960_27216

private theorem low_27216_27728 : part 27216 27728 ≤ (56178 : ℝ)/10^12 :=
  join (A := 28352) (B := 27826) (by decide) (by decide) low_27216_27472 low_27472_27728

private theorem low_27728_28240 : part 27728 28240 ≤ (70993 : ℝ)/10^12 :=
  join (A := 41622) (B := 29371) (by decide) (by decide) low_27728_27984 low_27984_28240

private theorem low_28240_28752 : part 28240 28752 ≤ (66995 : ℝ)/10^12 :=
  join (A := 27587) (B := 39408) (by decide) (by decide) low_28240_28496 low_28496_28752

private theorem low_28752_29264 : part 28752 29264 ≤ (58700 : ℝ)/10^12 :=
  join (A := 26613) (B := 32087) (by decide) (by decide) low_28752_29008 low_29008_29264

private theorem low_29264_29776 : part 29264 29776 ≤ (54419 : ℝ)/10^12 :=
  join (A := 28025) (B := 26394) (by decide) (by decide) low_29264_29520 low_29520_29776

private theorem low_29776_30288 : part 29776 30288 ≤ (52514 : ℝ)/10^12 :=
  join (A := 23686) (B := 28828) (by decide) (by decide) low_29776_30032 low_30032_30288

private theorem low_30288_30800 : part 30288 30800 ≤ (48654 : ℝ)/10^12 :=
  join (A := 25072) (B := 23582) (by decide) (by decide) low_30288_30544 low_30544_30800

private theorem low_30800_31312 : part 30800 31312 ≤ (57477 : ℝ)/10^12 :=
  join (A := 27408) (B := 30069) (by decide) (by decide) low_30800_31056 low_31056_31312

private theorem low_31312_31824 : part 31312 31824 ≤ (46539 : ℝ)/10^12 :=
  join (A := 23459) (B := 23080) (by decide) (by decide) low_31312_31568 low_31568_31824

private theorem low_31824_32336 : part 31824 32336 ≤ (46988 : ℝ)/10^12 :=
  join (A := 21723) (B := 25265) (by decide) (by decide) low_31824_32080 low_32080_32336

private theorem low_32336_32848 : part 32336 32848 ≤ (52228 : ℝ)/10^12 :=
  join (A := 28692) (B := 23536) (by decide) (by decide) low_32336_32592 low_32592_32848

private theorem low_32848_33360 : part 32848 33360 ≤ (46896 : ℝ)/10^12 :=
  join (A := 23170) (B := 23726) (by decide) (by decide) low_32848_33104 low_33104_33360

private theorem low_33360_33872 : part 33360 33872 ≤ (48141 : ℝ)/10^12 :=
  join (A := 23363) (B := 24778) (by decide) (by decide) low_33360_33616 low_33616_33872

private theorem low_33872_34384 : part 33872 34384 ≤ (40588 : ℝ)/10^12 :=
  join (A := 15689) (B := 24899) (by decide) (by decide) low_33872_34128 low_34128_34384

private theorem low_34384_34896 : part 34384 34896 ≤ (41136 : ℝ)/10^12 :=
  join (A := 20301) (B := 20835) (by decide) (by decide) low_34384_34640 low_34640_34896

private theorem low_34896_35408 : part 34896 35408 ≤ (38323 : ℝ)/10^12 :=
  join (A := 19709) (B := 18614) (by decide) (by decide) low_34896_35152 low_35152_35408

private theorem low_35408_35920 : part 35408 35920 ≤ (34845 : ℝ)/10^12 :=
  join (A := 17548) (B := 17297) (by decide) (by decide) low_35408_35664 low_35664_35920

private theorem low_35920_36432 : part 35920 36432 ≤ (35424 : ℝ)/10^12 :=
  join (A := 19377) (B := 16047) (by decide) (by decide) low_35920_36176 low_36176_36432

private theorem low_36432_36944 : part 36432 36944 ≤ (43385 : ℝ)/10^12 :=
  join (A := 21096) (B := 22289) (by decide) (by decide) low_36432_36688 low_36688_36944

private theorem low_36944_37456 : part 36944 37456 ≤ (32740 : ℝ)/10^12 :=
  join (A := 16119) (B := 16621) (by decide) (by decide) low_36944_37200 low_37200_37456

private theorem low_37456_37968 : part 37456 37968 ≤ (34734 : ℝ)/10^12 :=
  join (A := 20671) (B := 14063) (by decide) (by decide) low_37456_37712 low_37712_37968

private theorem low_37968_38480 : part 37968 38480 ≤ (30995 : ℝ)/10^12 :=
  join (A := 14568) (B := 16427) (by decide) (by decide) low_37968_38224 low_38224_38480

private theorem low_38480_38992 : part 38480 38992 ≤ (32204 : ℝ)/10^12 :=
  join (A := 16209) (B := 15995) (by decide) (by decide) low_38480_38736 low_38736_38992

private theorem low_38992_39504 : part 38992 39504 ≤ (32699 : ℝ)/10^12 :=
  join (A := 18417) (B := 14282) (by decide) (by decide) low_38992_39248 low_39248_39504

private theorem low_39504_40016 : part 39504 40016 ≤ (31178 : ℝ)/10^12 :=
  join (A := 14098) (B := 17080) (by decide) (by decide) low_39504_39760 low_39760_40016

private theorem low_40016_40528 : part 40016 40528 ≤ (26696 : ℝ)/10^12 :=
  join (A := 14364) (B := 12332) (by decide) (by decide) low_40016_40272 low_40272_40528

private theorem low_40528_41040 : part 40528 41040 ≤ (28418 : ℝ)/10^12 :=
  join (A := 12786) (B := 15632) (by decide) (by decide) low_40528_40784 low_40784_41040

private theorem low_41040_41552 : part 41040 41552 ≤ (30112 : ℝ)/10^12 :=
  join (A := 16625) (B := 13487) (by decide) (by decide) low_41040_41296 low_41296_41552

private theorem low_41552_42064 : part 41552 42064 ≤ (29921 : ℝ)/10^12 :=
  join (A := 13901) (B := 16020) (by decide) (by decide) low_41552_41808 low_41808_42064

private theorem low_42064_42576 : part 42064 42576 ≤ (30323 : ℝ)/10^12 :=
  join (A := 14130) (B := 16193) (by decide) (by decide) low_42064_42320 low_42320_42576

private theorem low_42576_43088 : part 42576 43088 ≤ (27427 : ℝ)/10^12 :=
  join (A := 14344) (B := 13083) (by decide) (by decide) low_42576_42832 low_42832_43088

private theorem low_43088_43600 : part 43088 43600 ≤ (21419 : ℝ)/10^12 :=
  join (A := 10773) (B := 10646) (by decide) (by decide) low_43088_43344 low_43344_43600

private theorem low_43600_44112 : part 43600 44112 ≤ (25619 : ℝ)/10^12 :=
  join (A := 12100) (B := 13519) (by decide) (by decide) low_43600_43856 low_43856_44112

private theorem low_44112_44624 : part 44112 44624 ≤ (24012 : ℝ)/10^12 :=
  join (A := 11820) (B := 12192) (by decide) (by decide) low_44112_44368 low_44368_44624

private theorem low_44624_45136 : part 44624 45136 ≤ (23478 : ℝ)/10^12 :=
  join (A := 12555) (B := 10923) (by decide) (by decide) low_44624_44880 low_44880_45136

private theorem low_45136_45648 : part 45136 45648 ≤ (21974 : ℝ)/10^12 :=
  join (A := 11781) (B := 10193) (by decide) (by decide) low_45136_45392 low_45392_45648

private theorem low_45648_46160 : part 45648 46160 ≤ (21484 : ℝ)/10^12 :=
  join (A := 11518) (B := 9966) (by decide) (by decide) low_45648_45904 low_45904_46160

private theorem low_46160_46672 : part 46160 46672 ≤ (21930 : ℝ)/10^12 :=
  join (A := 10326) (B := 11604) (by decide) (by decide) low_46160_46416 low_46416_46672

private theorem low_46672_47184 : part 46672 47184 ≤ (20559 : ℝ)/10^12 :=
  join (A := 11477) (B := 9082) (by decide) (by decide) low_46672_46928 low_46928_47184

private theorem low_47184_47696 : part 47184 47696 ≤ (21446 : ℝ)/10^12 :=
  join (A := 10781) (B := 10665) (by decide) (by decide) low_47184_47440 low_47440_47696

private theorem low_47696_48208 : part 47696 48208 ≤ (21002 : ℝ)/10^12 :=
  join (A := 11869) (B := 9133) (by decide) (by decide) low_47696_47952 low_47952_48208

private theorem low_48208_48720 : part 48208 48720 ≤ (19256 : ℝ)/10^12 :=
  join (A := 9037) (B := 10219) (by decide) (by decide) low_48208_48464 low_48464_48720

private theorem low_48720_49232 : part 48720 49232 ≤ (22207 : ℝ)/10^12 :=
  join (A := 10533) (B := 11674) (by decide) (by decide) low_48720_48976 low_48976_49232

private theorem low_49232_49744 : part 49232 49744 ≤ (19294 : ℝ)/10^12 :=
  join (A := 9902) (B := 9392) (by decide) (by decide) low_49232_49488 low_49488_49744

private theorem low_49744_50256 : part 49744 50256 ≤ (19704 : ℝ)/10^12 :=
  join (A := 10104) (B := 9600) (by decide) (by decide) low_49744_50000 low_50000_50256

private theorem low_50256_50768 : part 50256 50768 ≤ (17338 : ℝ)/10^12 :=
  join (A := 9107) (B := 8231) (by decide) (by decide) low_50256_50512 low_50512_50768

private theorem low_50768_51280 : part 50768 51280 ≤ (17371 : ℝ)/10^12 :=
  join (A := 8536) (B := 8835) (by decide) (by decide) low_50768_51024 low_51024_51280

private theorem low_51280_51792 : part 51280 51792 ≤ (19685 : ℝ)/10^12 :=
  join (A := 10648) (B := 9037) (by decide) (by decide) low_51280_51536 low_51536_51792

private theorem low_51792_52304 : part 51792 52304 ≤ (18177 : ℝ)/10^12 :=
  join (A := 8948) (B := 9229) (by decide) (by decide) low_51792_52048 low_52048_52304

private theorem low_52304_52816 : part 52304 52816 ≤ (15634 : ℝ)/10^12 :=
  join (A := 6946) (B := 8688) (by decide) (by decide) low_52304_52560 low_52560_52816

private theorem low_52816_53328 : part 52816 53328 ≤ (17832 : ℝ)/10^12 :=
  join (A := 8246) (B := 9586) (by decide) (by decide) low_52816_53072 low_53072_53328

private theorem low_53328_53840 : part 53328 53840 ≤ (15386 : ℝ)/10^12 :=
  join (A := 6330) (B := 9056) (by decide) (by decide) low_53328_53584 low_53584_53840

private theorem low_53840_54352 : part 53840 54352 ≤ (15115 : ℝ)/10^12 :=
  join (A := 8280) (B := 6835) (by decide) (by decide) low_53840_54096 low_54096_54352

private theorem low_54352_54864 : part 54352 54864 ≤ (16860 : ℝ)/10^12 :=
  join (A := 9817) (B := 7043) (by decide) (by decide) low_54352_54608 low_54608_54864

private theorem low_54864_55376 : part 54864 55376 ≤ (15216 : ℝ)/10^12 :=
  join (A := 7974) (B := 7242) (by decide) (by decide) low_54864_55120 low_55120_55376

private theorem low_55376_55888 : part 55376 55888 ≤ (15247 : ℝ)/10^12 :=
  join (A := 6523) (B := 8724) (by decide) (by decide) low_55376_55632 low_55632_55888

private theorem low_55888_56400 : part 55888 56400 ≤ (14667 : ℝ)/10^12 :=
  join (A := 8004) (B := 6663) (by decide) (by decide) low_55888_56144 low_56144_56400

private theorem low_56400_56912 : part 56400 56912 ≤ (16898 : ℝ)/10^12 :=
  join (A := 8174) (B := 8724) (by decide) (by decide) low_56400_56656 low_56656_56912

private theorem low_56912_57424 : part 56912 57424 ≤ (15678 : ℝ)/10^12 :=
  join (A := 8028) (B := 7650) (by decide) (by decide) low_56912_57168 low_57168_57424

private theorem low_57424_57936 : part 57424 57936 ≤ (13881 : ℝ)/10^12 :=
  join (A := 6066) (B := 7815) (by decide) (by decide) low_57424_57680 low_57680_57936

private theorem low_57936_58448 : part 57936 58448 ≤ (14829 : ℝ)/10^12 :=
  join (A := 7151) (B := 7678) (by decide) (by decide) low_57936_58192 low_58192_58448

private theorem low_58448_58960 : part 58448 58960 ≤ (11662 : ℝ)/10^12 :=
  join (A := 6148) (B := 5514) (by decide) (by decide) low_58448_58704 low_58704_58960

private theorem low_58960_59472 : part 58960 59472 ≤ (16043 : ℝ)/10^12 :=
  join (A := 8343) (B := 7700) (by decide) (by decide) low_58960_59216 low_59216_59472

private theorem low_59472_59984 : part 59472 59984 ≤ (11829 : ℝ)/10^12 :=
  join (A := 6503) (B := 5326) (by decide) (by decide) low_59472_59728 low_59728_59984

private theorem low_5200_6224 : part 5200 6224 ≤ (3816929 : ℝ)/10^12 :=
  join (A := 2113875) (B := 1703054) (by decide) (by decide) low_5200_5712 low_5712_6224

private theorem low_6224_7248 : part 6224 7248 ≤ (2697203 : ℝ)/10^12 :=
  join (A := 1441250) (B := 1255953) (by decide) (by decide) low_6224_6736 low_6736_7248

private theorem low_7248_8272 : part 7248 8272 ≤ (1893687 : ℝ)/10^12 :=
  join (A := 1059376) (B := 834311) (by decide) (by decide) low_7248_7760 low_7760_8272

private theorem low_8272_9296 : part 8272 9296 ≤ (1524769 : ℝ)/10^12 :=
  join (A := 819976) (B := 704793) (by decide) (by decide) low_8272_8784 low_8784_9296

private theorem low_9296_10320 : part 9296 10320 ≤ (1221219 : ℝ)/10^12 :=
  join (A := 655265) (B := 565954) (by decide) (by decide) low_9296_9808 low_9808_10320

private theorem low_10320_11344 : part 10320 11344 ≤ (917306 : ℝ)/10^12 :=
  join (A := 467188) (B := 450118) (by decide) (by decide) low_10320_10832 low_10832_11344

private theorem low_11344_12368 : part 11344 12368 ≤ (764560 : ℝ)/10^12 :=
  join (A := 387833) (B := 376727) (by decide) (by decide) low_11344_11856 low_11856_12368

private theorem low_12368_13392 : part 12368 13392 ≤ (692051 : ℝ)/10^12 :=
  join (A := 366331) (B := 325720) (by decide) (by decide) low_12368_12880 low_12880_13392

private theorem low_13392_14416 : part 13392 14416 ≤ (539692 : ℝ)/10^12 :=
  join (A := 305823) (B := 233869) (by decide) (by decide) low_13392_13904 low_13904_14416

private theorem low_14416_15440 : part 14416 15440 ≤ (520906 : ℝ)/10^12 :=
  join (A := 274261) (B := 246645) (by decide) (by decide) low_14416_14928 low_14928_15440

private theorem low_15440_16464 : part 15440 16464 ≤ (420458 : ℝ)/10^12 :=
  join (A := 227047) (B := 193411) (by decide) (by decide) low_15440_15952 low_15952_16464

private theorem low_16464_17488 : part 16464 17488 ≤ (362590 : ℝ)/10^12 :=
  join (A := 174503) (B := 188087) (by decide) (by decide) low_16464_16976 low_16976_17488

private theorem low_17488_18512 : part 17488 18512 ≤ (338110 : ℝ)/10^12 :=
  join (A := 170677) (B := 167433) (by decide) (by decide) low_17488_18000 low_18000_18512

private theorem low_18512_19536 : part 18512 19536 ≤ (268073 : ℝ)/10^12 :=
  join (A := 120978) (B := 147095) (by decide) (by decide) low_18512_19024 low_19024_19536

private theorem low_19536_20560 : part 19536 20560 ≤ (264548 : ℝ)/10^12 :=
  join (A := 134364) (B := 130184) (by decide) (by decide) low_19536_20048 low_20048_20560

private theorem low_20560_21584 : part 20560 21584 ≤ (232440 : ℝ)/10^12 :=
  join (A := 116781) (B := 115659) (by decide) (by decide) low_20560_21072 low_21072_21584

private theorem low_21584_22608 : part 21584 22608 ≤ (211900 : ℝ)/10^12 :=
  join (A := 116659) (B := 95241) (by decide) (by decide) low_21584_22096 low_22096_22608

private theorem low_22608_23632 : part 22608 23632 ≤ (200991 : ℝ)/10^12 :=
  join (A := 110300) (B := 90691) (by decide) (by decide) low_22608_23120 low_23120_23632

private theorem low_23632_24656 : part 23632 24656 ≤ (172256 : ℝ)/10^12 :=
  join (A := 102673) (B := 69583) (by decide) (by decide) low_23632_24144 low_24144_24656

private theorem low_24656_25680 : part 24656 25680 ≤ (159391 : ℝ)/10^12 :=
  join (A := 78119) (B := 81272) (by decide) (by decide) low_24656_25168 low_25168_25680

private theorem low_25680_26704 : part 25680 26704 ≤ (147257 : ℝ)/10^12 :=
  join (A := 75046) (B := 72211) (by decide) (by decide) low_25680_26192 low_26192_26704

private theorem low_26704_27728 : part 26704 27728 ≤ (127114 : ℝ)/10^12 :=
  join (A := 70936) (B := 56178) (by decide) (by decide) low_26704_27216 low_27216_27728

private theorem low_27728_28752 : part 27728 28752 ≤ (137988 : ℝ)/10^12 :=
  join (A := 70993) (B := 66995) (by decide) (by decide) low_27728_28240 low_28240_28752

private theorem low_28752_29776 : part 28752 29776 ≤ (113119 : ℝ)/10^12 :=
  join (A := 58700) (B := 54419) (by decide) (by decide) low_28752_29264 low_29264_29776

private theorem low_29776_30800 : part 29776 30800 ≤ (101168 : ℝ)/10^12 :=
  join (A := 52514) (B := 48654) (by decide) (by decide) low_29776_30288 low_30288_30800

private theorem low_30800_31824 : part 30800 31824 ≤ (104016 : ℝ)/10^12 :=
  join (A := 57477) (B := 46539) (by decide) (by decide) low_30800_31312 low_31312_31824

private theorem low_31824_32848 : part 31824 32848 ≤ (99216 : ℝ)/10^12 :=
  join (A := 46988) (B := 52228) (by decide) (by decide) low_31824_32336 low_32336_32848

private theorem low_32848_33872 : part 32848 33872 ≤ (95037 : ℝ)/10^12 :=
  join (A := 46896) (B := 48141) (by decide) (by decide) low_32848_33360 low_33360_33872

private theorem low_33872_34896 : part 33872 34896 ≤ (81724 : ℝ)/10^12 :=
  join (A := 40588) (B := 41136) (by decide) (by decide) low_33872_34384 low_34384_34896

private theorem low_34896_35920 : part 34896 35920 ≤ (73168 : ℝ)/10^12 :=
  join (A := 38323) (B := 34845) (by decide) (by decide) low_34896_35408 low_35408_35920

private theorem low_35920_36944 : part 35920 36944 ≤ (78809 : ℝ)/10^12 :=
  join (A := 35424) (B := 43385) (by decide) (by decide) low_35920_36432 low_36432_36944

private theorem low_36944_37968 : part 36944 37968 ≤ (67474 : ℝ)/10^12 :=
  join (A := 32740) (B := 34734) (by decide) (by decide) low_36944_37456 low_37456_37968

private theorem low_37968_38992 : part 37968 38992 ≤ (63199 : ℝ)/10^12 :=
  join (A := 30995) (B := 32204) (by decide) (by decide) low_37968_38480 low_38480_38992

private theorem low_38992_40016 : part 38992 40016 ≤ (63877 : ℝ)/10^12 :=
  join (A := 32699) (B := 31178) (by decide) (by decide) low_38992_39504 low_39504_40016

private theorem low_40016_41040 : part 40016 41040 ≤ (55114 : ℝ)/10^12 :=
  join (A := 26696) (B := 28418) (by decide) (by decide) low_40016_40528 low_40528_41040

private theorem low_41040_42064 : part 41040 42064 ≤ (60033 : ℝ)/10^12 :=
  join (A := 30112) (B := 29921) (by decide) (by decide) low_41040_41552 low_41552_42064

private theorem low_42064_43088 : part 42064 43088 ≤ (57750 : ℝ)/10^12 :=
  join (A := 30323) (B := 27427) (by decide) (by decide) low_42064_42576 low_42576_43088

private theorem low_43088_44112 : part 43088 44112 ≤ (47038 : ℝ)/10^12 :=
  join (A := 21419) (B := 25619) (by decide) (by decide) low_43088_43600 low_43600_44112

private theorem low_44112_45136 : part 44112 45136 ≤ (47490 : ℝ)/10^12 :=
  join (A := 24012) (B := 23478) (by decide) (by decide) low_44112_44624 low_44624_45136

private theorem low_45136_46160 : part 45136 46160 ≤ (43458 : ℝ)/10^12 :=
  join (A := 21974) (B := 21484) (by decide) (by decide) low_45136_45648 low_45648_46160

private theorem low_46160_47184 : part 46160 47184 ≤ (42489 : ℝ)/10^12 :=
  join (A := 21930) (B := 20559) (by decide) (by decide) low_46160_46672 low_46672_47184

private theorem low_47184_48208 : part 47184 48208 ≤ (42448 : ℝ)/10^12 :=
  join (A := 21446) (B := 21002) (by decide) (by decide) low_47184_47696 low_47696_48208

private theorem low_48208_49232 : part 48208 49232 ≤ (41463 : ℝ)/10^12 :=
  join (A := 19256) (B := 22207) (by decide) (by decide) low_48208_48720 low_48720_49232

private theorem low_49232_50256 : part 49232 50256 ≤ (38998 : ℝ)/10^12 :=
  join (A := 19294) (B := 19704) (by decide) (by decide) low_49232_49744 low_49744_50256

private theorem low_50256_51280 : part 50256 51280 ≤ (34709 : ℝ)/10^12 :=
  join (A := 17338) (B := 17371) (by decide) (by decide) low_50256_50768 low_50768_51280

private theorem low_51280_52304 : part 51280 52304 ≤ (37862 : ℝ)/10^12 :=
  join (A := 19685) (B := 18177) (by decide) (by decide) low_51280_51792 low_51792_52304

private theorem low_52304_53328 : part 52304 53328 ≤ (33466 : ℝ)/10^12 :=
  join (A := 15634) (B := 17832) (by decide) (by decide) low_52304_52816 low_52816_53328

private theorem low_53328_54352 : part 53328 54352 ≤ (30501 : ℝ)/10^12 :=
  join (A := 15386) (B := 15115) (by decide) (by decide) low_53328_53840 low_53840_54352

private theorem low_54352_55376 : part 54352 55376 ≤ (32076 : ℝ)/10^12 :=
  join (A := 16860) (B := 15216) (by decide) (by decide) low_54352_54864 low_54864_55376

private theorem low_55376_56400 : part 55376 56400 ≤ (29914 : ℝ)/10^12 :=
  join (A := 15247) (B := 14667) (by decide) (by decide) low_55376_55888 low_55888_56400

private theorem low_56400_57424 : part 56400 57424 ≤ (32576 : ℝ)/10^12 :=
  join (A := 16898) (B := 15678) (by decide) (by decide) low_56400_56912 low_56912_57424

private theorem low_57424_58448 : part 57424 58448 ≤ (28710 : ℝ)/10^12 :=
  join (A := 13881) (B := 14829) (by decide) (by decide) low_57424_57936 low_57936_58448

private theorem low_58448_59472 : part 58448 59472 ≤ (27705 : ℝ)/10^12 :=
  join (A := 11662) (B := 16043) (by decide) (by decide) low_58448_58960 low_58960_59472

private theorem low_59472_60000 : part 59472 60000 ≤ (12107 : ℝ)/10^12 :=
  join (A := 11829) (B := 278) (by decide) (by decide) low_59472_59984 low_59984_60000

private theorem low_5200_7248 : part 5200 7248 ≤ (6514132 : ℝ)/10^12 :=
  join (A := 3816929) (B := 2697203) (by decide) (by decide) low_5200_6224 low_6224_7248

private theorem low_7248_9296 : part 7248 9296 ≤ (3418456 : ℝ)/10^12 :=
  join (A := 1893687) (B := 1524769) (by decide) (by decide) low_7248_8272 low_8272_9296

private theorem low_9296_11344 : part 9296 11344 ≤ (2138525 : ℝ)/10^12 :=
  join (A := 1221219) (B := 917306) (by decide) (by decide) low_9296_10320 low_10320_11344

private theorem low_11344_13392 : part 11344 13392 ≤ (1456611 : ℝ)/10^12 :=
  join (A := 764560) (B := 692051) (by decide) (by decide) low_11344_12368 low_12368_13392

private theorem low_13392_15440 : part 13392 15440 ≤ (1060598 : ℝ)/10^12 :=
  join (A := 539692) (B := 520906) (by decide) (by decide) low_13392_14416 low_14416_15440

private theorem low_15440_17488 : part 15440 17488 ≤ (783048 : ℝ)/10^12 :=
  join (A := 420458) (B := 362590) (by decide) (by decide) low_15440_16464 low_16464_17488

private theorem low_17488_19536 : part 17488 19536 ≤ (606183 : ℝ)/10^12 :=
  join (A := 338110) (B := 268073) (by decide) (by decide) low_17488_18512 low_18512_19536

private theorem low_19536_21584 : part 19536 21584 ≤ (496988 : ℝ)/10^12 :=
  join (A := 264548) (B := 232440) (by decide) (by decide) low_19536_20560 low_20560_21584

private theorem low_21584_23632 : part 21584 23632 ≤ (412891 : ℝ)/10^12 :=
  join (A := 211900) (B := 200991) (by decide) (by decide) low_21584_22608 low_22608_23632

private theorem low_23632_25680 : part 23632 25680 ≤ (331647 : ℝ)/10^12 :=
  join (A := 172256) (B := 159391) (by decide) (by decide) low_23632_24656 low_24656_25680

private theorem low_25680_27728 : part 25680 27728 ≤ (274371 : ℝ)/10^12 :=
  join (A := 147257) (B := 127114) (by decide) (by decide) low_25680_26704 low_26704_27728

private theorem low_27728_29776 : part 27728 29776 ≤ (251107 : ℝ)/10^12 :=
  join (A := 137988) (B := 113119) (by decide) (by decide) low_27728_28752 low_28752_29776

private theorem low_29776_31824 : part 29776 31824 ≤ (205184 : ℝ)/10^12 :=
  join (A := 101168) (B := 104016) (by decide) (by decide) low_29776_30800 low_30800_31824

private theorem low_31824_33872 : part 31824 33872 ≤ (194253 : ℝ)/10^12 :=
  join (A := 99216) (B := 95037) (by decide) (by decide) low_31824_32848 low_32848_33872

private theorem low_33872_35920 : part 33872 35920 ≤ (154892 : ℝ)/10^12 :=
  join (A := 81724) (B := 73168) (by decide) (by decide) low_33872_34896 low_34896_35920

private theorem low_35920_37968 : part 35920 37968 ≤ (146283 : ℝ)/10^12 :=
  join (A := 78809) (B := 67474) (by decide) (by decide) low_35920_36944 low_36944_37968

private theorem low_37968_40016 : part 37968 40016 ≤ (127076 : ℝ)/10^12 :=
  join (A := 63199) (B := 63877) (by decide) (by decide) low_37968_38992 low_38992_40016

private theorem low_40016_42064 : part 40016 42064 ≤ (115147 : ℝ)/10^12 :=
  join (A := 55114) (B := 60033) (by decide) (by decide) low_40016_41040 low_41040_42064

private theorem low_42064_44112 : part 42064 44112 ≤ (104788 : ℝ)/10^12 :=
  join (A := 57750) (B := 47038) (by decide) (by decide) low_42064_43088 low_43088_44112

private theorem low_44112_46160 : part 44112 46160 ≤ (90948 : ℝ)/10^12 :=
  join (A := 47490) (B := 43458) (by decide) (by decide) low_44112_45136 low_45136_46160

private theorem low_46160_48208 : part 46160 48208 ≤ (84937 : ℝ)/10^12 :=
  join (A := 42489) (B := 42448) (by decide) (by decide) low_46160_47184 low_47184_48208

private theorem low_48208_50256 : part 48208 50256 ≤ (80461 : ℝ)/10^12 :=
  join (A := 41463) (B := 38998) (by decide) (by decide) low_48208_49232 low_49232_50256

private theorem low_50256_52304 : part 50256 52304 ≤ (72571 : ℝ)/10^12 :=
  join (A := 34709) (B := 37862) (by decide) (by decide) low_50256_51280 low_51280_52304

private theorem low_52304_54352 : part 52304 54352 ≤ (63967 : ℝ)/10^12 :=
  join (A := 33466) (B := 30501) (by decide) (by decide) low_52304_53328 low_53328_54352

private theorem low_54352_56400 : part 54352 56400 ≤ (61990 : ℝ)/10^12 :=
  join (A := 32076) (B := 29914) (by decide) (by decide) low_54352_55376 low_55376_56400

private theorem low_56400_58448 : part 56400 58448 ≤ (61286 : ℝ)/10^12 :=
  join (A := 32576) (B := 28710) (by decide) (by decide) low_56400_57424 low_57424_58448

private theorem low_58448_60000 : part 58448 60000 ≤ (39812 : ℝ)/10^12 :=
  join (A := 27705) (B := 12107) (by decide) (by decide) low_58448_59472 low_59472_60000

private theorem low_5200_9296 : part 5200 9296 ≤ (9932588 : ℝ)/10^12 :=
  join (A := 6514132) (B := 3418456) (by decide) (by decide) low_5200_7248 low_7248_9296

private theorem low_9296_13392 : part 9296 13392 ≤ (3595136 : ℝ)/10^12 :=
  join (A := 2138525) (B := 1456611) (by decide) (by decide) low_9296_11344 low_11344_13392

private theorem low_13392_17488 : part 13392 17488 ≤ (1843646 : ℝ)/10^12 :=
  join (A := 1060598) (B := 783048) (by decide) (by decide) low_13392_15440 low_15440_17488

private theorem low_17488_21584 : part 17488 21584 ≤ (1103171 : ℝ)/10^12 :=
  join (A := 606183) (B := 496988) (by decide) (by decide) low_17488_19536 low_19536_21584

private theorem low_21584_25680 : part 21584 25680 ≤ (744538 : ℝ)/10^12 :=
  join (A := 412891) (B := 331647) (by decide) (by decide) low_21584_23632 low_23632_25680

private theorem low_25680_29776 : part 25680 29776 ≤ (525478 : ℝ)/10^12 :=
  join (A := 274371) (B := 251107) (by decide) (by decide) low_25680_27728 low_27728_29776

private theorem low_29776_33872 : part 29776 33872 ≤ (399437 : ℝ)/10^12 :=
  join (A := 205184) (B := 194253) (by decide) (by decide) low_29776_31824 low_31824_33872

private theorem low_33872_37968 : part 33872 37968 ≤ (301175 : ℝ)/10^12 :=
  join (A := 154892) (B := 146283) (by decide) (by decide) low_33872_35920 low_35920_37968

private theorem low_37968_42064 : part 37968 42064 ≤ (242223 : ℝ)/10^12 :=
  join (A := 127076) (B := 115147) (by decide) (by decide) low_37968_40016 low_40016_42064

private theorem low_42064_46160 : part 42064 46160 ≤ (195736 : ℝ)/10^12 :=
  join (A := 104788) (B := 90948) (by decide) (by decide) low_42064_44112 low_44112_46160

private theorem low_46160_50256 : part 46160 50256 ≤ (165398 : ℝ)/10^12 :=
  join (A := 84937) (B := 80461) (by decide) (by decide) low_46160_48208 low_48208_50256

private theorem low_50256_54352 : part 50256 54352 ≤ (136538 : ℝ)/10^12 :=
  join (A := 72571) (B := 63967) (by decide) (by decide) low_50256_52304 low_52304_54352

private theorem low_54352_58448 : part 54352 58448 ≤ (123276 : ℝ)/10^12 :=
  join (A := 61990) (B := 61286) (by decide) (by decide) low_54352_56400 low_56400_58448

private theorem low_5200_13392 : part 5200 13392 ≤ (13527724 : ℝ)/10^12 :=
  join (A := 9932588) (B := 3595136) (by decide) (by decide) low_5200_9296 low_9296_13392

private theorem low_13392_21584 : part 13392 21584 ≤ (2946817 : ℝ)/10^12 :=
  join (A := 1843646) (B := 1103171) (by decide) (by decide) low_13392_17488 low_17488_21584

private theorem low_21584_29776 : part 21584 29776 ≤ (1270016 : ℝ)/10^12 :=
  join (A := 744538) (B := 525478) (by decide) (by decide) low_21584_25680 low_25680_29776

private theorem low_29776_37968 : part 29776 37968 ≤ (700612 : ℝ)/10^12 :=
  join (A := 399437) (B := 301175) (by decide) (by decide) low_29776_33872 low_33872_37968

private theorem low_37968_46160 : part 37968 46160 ≤ (437959 : ℝ)/10^12 :=
  join (A := 242223) (B := 195736) (by decide) (by decide) low_37968_42064 low_42064_46160

private theorem low_46160_54352 : part 46160 54352 ≤ (301936 : ℝ)/10^12 :=
  join (A := 165398) (B := 136538) (by decide) (by decide) low_46160_50256 low_50256_54352

private theorem low_54352_60000 : part 54352 60000 ≤ (163088 : ℝ)/10^12 :=
  join (A := 123276) (B := 39812) (by decide) (by decide) low_54352_58448 low_58448_60000

private theorem low_5200_21584 : part 5200 21584 ≤ (16474541 : ℝ)/10^12 :=
  join (A := 13527724) (B := 2946817) (by decide) (by decide) low_5200_13392 low_13392_21584

private theorem low_21584_37968 : part 21584 37968 ≤ (1970628 : ℝ)/10^12 :=
  join (A := 1270016) (B := 700612) (by decide) (by decide) low_21584_29776 low_29776_37968

private theorem low_37968_54352 : part 37968 54352 ≤ (739895 : ℝ)/10^12 :=
  join (A := 437959) (B := 301936) (by decide) (by decide) low_37968_46160 low_46160_54352

private theorem low_5200_37968 : part 5200 37968 ≤ (18445169 : ℝ)/10^12 :=
  join (A := 16474541) (B := 1970628) (by decide) (by decide) low_5200_21584 low_21584_37968

private theorem low_37968_60000 : part 37968 60000 ≤ (902983 : ℝ)/10^12 :=
  join (A := 739895) (B := 163088) (by decide) (by decide) low_37968_54352 low_54352_60000

private theorem low_5200_60000 : part 5200 60000 ≤ (19348152 : ℝ)/10^12 :=
  join (A := 18445169) (B := 902983) (by decide) (by decide) low_5200_37968 low_37968_60000

theorem low_sum : (∑ q ∈ (Ico 5200 60000).filter Nat.Prime, (1 : ℝ)/(q : ℝ)^2) ≤ 1/50000 := by
  rw [sum_filter]
  exact low_5200_60000.trans (by norm_num)

end SiftedSquareLow
end

section
namespace SiftedSquare
open Finset

theorem budget_parameters (n : ℕ) (hn : 4000000000000000000 < n)
    (hu : (n : ℝ) < Real.exp (Real.exp (19/5))) :
    let z := ⌈(n : ℝ) ^ ((1:ℝ)/5)⌉₊
    let y := max ⌈(n : ℝ) ^ ((1:ℝ)/3)⌉₊ ⌈Real.sqrt ((n:ℝ)/z)⌉₊
    5200 ≤ z ∧ (y:ℝ) ≤ n/100000000000 ∧ Real.log n ≤ 45 := by
  intro z y
  have hn' : (4000000000000000000:ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < (n:ℝ) := by linarith only [hn']
  have hz₁ : (5200:ℝ) ≤ (n:ℝ)^((1:ℝ)/5) := by
    apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (Real.rpow_nonneg hpos.le _)
    have ht : ((n:ℝ)^((1:ℝ)/5))^5 = n := by
      simpa only [one_div, Nat.cast_ofNat] using Real.rpow_inv_natCast_pow hpos.le (by decide : (5:ℕ) ≠ 0)
    rw [ht]
    linarith only [hn']
  have hz : (5200:ℝ) ≤ z := hz₁.trans (Nat.le_ceil _)
  have hz' : (0:ℝ) < z := by linarith only [hz]
  let u := (n:ℝ)^((1:ℝ)/3)
  have hc : u^3 = n := by
    simpa only [u, one_div, Nat.cast_ofNat] using Real.rpow_inv_natCast_pow hpos.le (by decide : (3:ℕ) ≠ 0)
  have hc' : (1000000:ℝ) ≤ u := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (Real.rpow_nonneg hpos.le _)
    rw [hc]
    linarith only [hn']
  have hc'' : (1000000:ℝ)^2 ≤ u^2 := pow_le_pow_left₀ (by norm_num) hc' _
  have hy₁ : (⌈u⌉₊ : ℝ) ≤ n/100000000000 := by
    have hmult := mul_le_mul_of_nonneg_right hc'' (show 0 ≤ u by linarith only [hc'])
    nlinarith only [Nat.ceil_lt_add_one (Real.rpow_nonneg hpos.le ((1:ℝ)/3)), hmult, hc, hc']
  have hdiv : (n:ℝ)/z ≤ n/5200 := div_le_div_of_nonneg_left hpos.le (by norm_num) hz
  have hmul := mul_le_mul_of_nonneg_right hn'.le hpos.le
  have hroot : Real.sqrt ((n:ℝ)/z) ≤ n/120000000000 := by
    apply (Real.sqrt_le_left (by positivity)).2
    exact hdiv.trans (by nlinarith only [hmul])
  have hy₂ := Nat.ceil_lt_add_one (Real.sqrt_nonneg ((n:ℝ)/z))
  have hexp : Real.exp (19/5) < 45 := by
    apply lt_of_pow_lt_pow_left₀ 5 (by norm_num)
    have he : Real.exp 1 < 27183/10000 := Real.exp_one_lt_d9.trans (by norm_num)
    calc
      Real.exp (19/5)^5 = Real.exp 1 ^ 19 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        norm_num
      _ < (27183/10000:ℝ)^19 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)
      _ < _ := by norm_num
  have hlog := (Real.log_lt_iff_lt_exp hpos).mpr hu
  refine ⟨by exact_mod_cast hz, ?_, (hlog.trans hexp).le⟩
  change ((max ⌈u⌉₊ ⌈Real.sqrt ((n:ℝ)/z)⌉₊ : ℕ) : ℝ) ≤ _
  rw [Nat.cast_max]
  exact max_le hy₁ (by linarith only [hroot, hy₂, hn'])

theorem sum_budget (n z y : ℕ) (B : Finset ℕ) (hn : 1 < n)
    (hz : 5200 ≤ z) (hy : (y:ℝ) ≤ n/100000000000) (hl : Real.log n ≤ 45)
    (hB : ∀ p ∈ B, p ≤ n ∧ 2 ≤ n-p ∧
      ((Finset.Ico 2 z).filter (fun r => r.Prime ∧ r ∣ n-p)) = ∅)
    (low : ∑ q ∈ (Ico 5200 60000).filter Nat.Prime, 1/(q:ℝ)^2 ≤ 1/50000)
    (tail : ∀ b : ℕ, (∑ q ∈ (Ico 60000 b).filter Nat.Prime, 1/(q:ℝ)^2) ≤ 8/(30*59970)) :
    (∑ q ∈ (Ico z y).filter Nat.Prime, ((B.filter (fun p => q^2 ∣ n-p)).card : ℝ)) <
      n/(100*(Real.log n)^2) := by
  let P := (Ico z y).filter Nat.Prime
  let L := (Ico 5200 60000).filter Nat.Prime
  let U := (Ico 60000 y).filter Nat.Prime
  let f := fun q : ℕ => 1/(q:ℝ)^2
  have hsub : P ⊆ L ∪ U := by
    intro q hq
    obtain ⟨hi,hp⟩ := mem_filter.mp hq
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    by_cases h : q < 60000
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨hz.trans h1,h⟩,hp⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.le_of_not_gt h,h2⟩,hp⟩)
  have hdis : Disjoint L U := by
    apply disjoint_left.mpr
    intro q hl hu
    exact (Nat.not_lt_of_ge (mem_Ico.mp (mem_filter.mp hu).1).1) (mem_Ico.mp (mem_filter.mp hl).1).2
  have hsum : ∑ q ∈ P, f q ≤ 1/50000 + 8/(30*59970) := by
    calc
      _ ≤ ∑ q ∈ L ∪ U, f q := sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by dsimp only [f]; positivity)
      _ = _ := sum_union hdis
      _ ≤ _ := add_le_add low (tail y)
  have hcard : P.card ≤ y := by
    rw [← card_range y]
    exact card_le_card (fun q hq => mem_range.mpr (mem_Ico.mp (mem_filter.mp hq).1).2)
  have hcard' : (P.card:ℝ) ≤ n/100000000000 := (Nat.cast_le.mpr hcard).trans hy
  let a := (5760/30030:ℝ)*n
  have hsq : (∑ q ∈ P, ((B.filter (fun p => q^2 ∣ n-p)).card : ℝ)) ≤
      a * (∑ q ∈ P, f q) + (P.card:ℝ)*5760 := by
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    apply sum_le_sum
    intro q hq
    simpa only [a, f, mul_one_div] using
      fiber_le n z q B (by omega) (mem_filter.mp hq).2.pos hB
  have hA : 0 ≤ a := by dsimp only [a]; positivity
  have hbudget := mul_le_mul_of_nonneg_left hsum hA
  have hN : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hnorm : 100 * (Real.log n)^2 ≤ 202500 := by
    have hh := pow_le_pow_left₀ hlog.le hl 2
    linarith only [hh]
  apply lt_of_lt_of_le (b := (n:ℝ)/202500)
  · dsimp only [a] at hbudget hsq
    linarith only [hbudget, hcard', hsq, hN]
  · exact div_le_div_of_nonneg_left hN.le (by positivity) hnorm

end SiftedSquare
end

open Finset in
theorem Conjectures.Goldbach.FiniteSiftedSquareCostHandoff :
∀ n : ℕ, 4000000000000000000<n → (n:ℝ)<Real.exp (Real.exp (19/5)) →
let z := ⌈(n:ℝ)^((1:ℝ)/5)⌉₊
let y := max ⌈(n:ℝ)^((1:ℝ)/3)⌉₊ ⌈Real.sqrt ((n:ℝ)/(z:ℝ))⌉₊
let A := (Finset.range (n+1)).filter (fun p => p.Prime ∧ ¬p∣n ∧
  ((Finset.Ico 2 z).filter (fun q => q.Prime ∧ q∣n-p))=∅)
let B := A.filter (fun p => 2≤n-p)
let P := (Finset.Ico z y).filter Nat.Prime
let W (s : ℕ) : ℤ := 2-((P.filter (fun q => q∣s)).card:ℤ)-
  ((P.filter (fun q => q^2∣s)).card:ℤ)
2<z ∧ z<y ∧ n≤y^3 ∧ n≤z*y^2 ∧
(∑ q∈P, ((B.filter (fun p => q^2∣n-p)).card:ℝ)) < (n:ℝ)/(100*(Real.log n)^2) ∧
((n:ℝ)/(100*(Real.log n)^2) ≤ 2*(B.card:ℝ)-
  (∑ q∈P, ((B.filter (fun p => q∣n-p)).card:ℝ)) →
  0<(∑ p∈B,W (n-p))) := by
  intro n hn hu z y A B P W
  obtain ⟨hz, hzy, hy3, hzy2⟩ := SiftedSquareEdge.parameters n hn
  obtain ⟨hz5, hy, hlog⟩ := SiftedSquare.budget_parameters n hn hu
  have hB (p : ℕ) (hp : p ∈ B) : p ≤ n ∧ 2 ≤ n-p ∧
      ((Ico 2 z).filter (fun r => r.Prime ∧ r ∣ n-p)) = ∅ := by
    obtain ⟨hpa, hpn⟩ := mem_filter.mp hp
    obtain ⟨hpr,_,_,hrough⟩ := mem_filter.mp hpa
    exact ⟨Nat.le_of_lt_succ (mem_range.mp hpr), hpn, hrough⟩
  have hsmall : 1 < n := lt_trans (by decide : 1 < 4000000000000000000) hn
  have hsq := SiftedSquare.sum_budget n z y B hsmall hz5 hy hlog hB
    SiftedSquareLow.low_sum SiftedSquareTail.prime_tail
  refine ⟨hz,hzy,hy3,hzy2,hsq,?_⟩
  exact SiftedSquareEdge.positive_weight n B P _ hsq
