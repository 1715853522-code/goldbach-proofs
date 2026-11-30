import Mathlib
import Main
import Conjectures.Goldbach.GmUnsmoothPsiAp
import Conjectures.Goldbach.RamanujanCoprimeMoebius
import Conjectures.Goldbach.FiniteFixedNonunitMangoldt

namespace Conjectures.Goldbach.Cut9e04Aux

open ArithmeticFunction Finset
open scoped BigOperators

private noncomputable def cutE (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

private theorem cutE_add (x y : ℝ) : cutE (x + y) = cutE x * cutE y := by
  unfold cutE
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, mul_add (2 * Real.pi) x y]

private theorem cutE_norm (x : ℝ) : ‖cutE x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem cutE_sub_one (x : ℝ) : ‖cutE x - 1‖ ≤ 2 * Real.pi * |x| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * x)
  simpa [cutE, mul_comm Complex.I, Real.norm_eq_abs, abs_mul, Real.pi_pos.le] using h

private theorem cut_sum_range_succ_eq_Icc {G : Type*} [AddCommMonoid G] {f : ℕ → G}
    (m : ℕ) (hf : f 0 = 0) : (∑ k ∈ range (m + 1), f k) = ∑ k ∈ Icc 1 m, f k := by
  have h : insert 0 (Icc 1 m) = range (m + 1) := by
    ext k
    simp only [mem_insert, mem_Icc, mem_range]
    omega
  rw [← h, sum_insert (by simp), hf, zero_add]

private theorem cut_abel_bound (d : ℕ → ℂ) (n : ℕ) (β : ℝ) {B : ℝ}
    (hp : ∀ m ≤ n, ‖∑ k ∈ range (m + 1), d k‖ ≤ B) :
    ‖∑ k ∈ range (n + 1), d k * cutE ((k : ℝ) * β)‖ ≤
      B * (1 + (n : ℝ) * ‖cutE β - 1‖) := by
  let w (k : ℕ) : ℂ := cutE ((k : ℝ) * β)
  let P (m : ℕ) : ℂ := ∑ k ∈ range (m + 1), d k
  have hstep (k : ℕ) : ‖w (k + 1) - w k‖ = ‖cutE β - 1‖ := by
    have hw : w (k + 1) = w k * cutE β := by
      simp only [w, Nat.cast_add, Nat.cast_one, add_mul, one_mul, cutE_add]
    rw [hw, ← mul_sub_one, norm_mul, cutE_norm, one_mul]
  have hab := Finset.sum_range_by_parts' d w (n + 1)
  simp only [smul_eq_mul, Nat.add_sub_cancel] at hab
  change (∑ k ∈ range (n + 1), d k * w k) =
    P n * w n - ∑ k ∈ range n, P k * (w (k + 1) - w k) at hab
  change ‖∑ k ∈ range (n + 1), d k * w k‖ ≤ _
  rw [hab]
  calc
    _ ≤ ‖P n * w n‖ + ∑ k ∈ range n, ‖P k * (w (k + 1) - w k)‖ :=
      (norm_sub_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    _ ≤ B + ∑ _k ∈ range n, B * ‖cutE β - 1‖ := by
      apply add_le_add
      · simpa only [w, norm_mul, cutE_norm, mul_one] using hp n le_rfl
      · exact sum_le_sum fun k hk => by
          rw [norm_mul, hstep]
          exact mul_le_mul_of_nonneg_right (hp k (le_of_lt (mem_range.mp hk))) (norm_nonneg _)
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; ring

private theorem cut_window_bound (n q a : ℕ) (hn : 0 < n) (hq : 0 < q) (hqmax : q ≤ 105)
    (β : ℝ) (hβ : |β| ≤ 105 / ((q : ℝ) * n))
    (hp : ∀ m ≤ n,
      ‖(∑ k ∈ Icc 1 m, (vonMangoldt k : ℂ) * cutE ((k : ℝ) * ((a : ℝ) / q))) -
        (m : ℂ) * ((moebius q : ℂ) / (q.totient : ℂ))‖ ≤ 2001 * (q : ℝ) * Real.sqrt n) :
    ‖(∑ k ∈ Icc 1 n, (vonMangoldt k : ℂ) * cutE ((k : ℝ) * ((a : ℝ) / q + β))) -
      (moebius q : ℂ) / (q.totient : ℂ) * (∑ k ∈ Icc 1 n, cutE ((k : ℝ) * β))‖ ≤
      2000000 * Real.sqrt n := by
  let c : ℂ := (moebius q : ℂ) / (q.totient : ℂ)
  let d (k : ℕ) : ℂ :=
    if k = 0 then 0 else (vonMangoldt k : ℂ) * cutE ((k : ℝ) * ((a : ℝ) / q)) - c
  have hd0 : d 0 = 0 := by simp [d]
  have hd {m k : ℕ} (hk : k ∈ Icc 1 m) :
      d k = (vonMangoldt k : ℂ) * cutE ((k : ℝ) * ((a : ℝ) / q)) - c := by
    have hk0 : k ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hk).1
    simp only [d, ite_eq_right hk0]
  have hprefix (m : ℕ) (hm : m ≤ n) :
      ‖∑ k ∈ range (m + 1), d k‖ ≤ 2001 * (q : ℝ) * Real.sqrt n := by
    rw [cut_sum_range_succ_eq_Icc m hd0, sum_congr rfl (fun _ hk => hd hk), sum_sub_distrib]
    simpa only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, c] using hp m hm
  have hweight :
      (∑ k ∈ Icc 1 n, (vonMangoldt k : ℂ) * cutE ((k : ℝ) * ((a : ℝ) / q + β))) -
        c * (∑ k ∈ Icc 1 n, cutE ((k : ℝ) * β)) =
      ∑ k ∈ range (n + 1), d k * cutE ((k : ℝ) * β) := by
    rw [cut_sum_range_succ_eq_Icc n (show d 0 * cutE ((↑(0 : ℕ) : ℝ) * β) = 0 by simp [hd0]),
      mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [hd hk, mul_add, cutE_add, sub_mul, mul_assoc]
  change ‖(∑ k ∈ Icc 1 n, (vonMangoldt k : ℂ) * cutE ((k : ℝ) * ((a : ℝ) / q + β))) -
    c * (∑ k ∈ Icc 1 n, cutE ((k : ℝ) * β))‖ ≤ _
  rw [hweight]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hqmaxR : (q : ℝ) ≤ 105 := by exact_mod_cast hqmax
  have hvariation : (n : ℝ) * ‖cutE β - 1‖ ≤ 840 / (q : ℝ) := by
    calc
      _ ≤ (n : ℝ) * (2 * Real.pi * |β|) := mul_le_mul_of_nonneg_left (cutE_sub_one β) hnR.le
      _ ≤ (n : ℝ) * (8 * |β|) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg β)) hnR.le
      _ ≤ (n : ℝ) * (8 * (105 / ((q : ℝ) * n))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hβ (by norm_num)) hnR.le
      _ = _ := by
        field_simp [hqR.ne', hnR.ne']
        norm_num
  calc
    _ ≤ (2001 * (q : ℝ) * Real.sqrt n) * (1 + (n : ℝ) * ‖cutE β - 1‖) :=
      cut_abel_bound d n β hprefix
    _ ≤ (2001 * (q : ℝ) * Real.sqrt n) * (1 + 840 / (q : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hvariation 1) (by positivity)
    _ = 2001 * ((q : ℝ) + 840) * Real.sqrt n := by field_simp [hqR.ne']
    _ ≤ 2000000 * Real.sqrt n :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

private theorem cutEnergy_of_prefix (n : ℕ) (hn : 4000000000000000000 < n)
    (hp : ∀ q ∈ Icc 1 105, ∀ a ∈ (range q).filter (fun a => a.Coprime q), ∀ m ≤ n,
      ‖(∑ k ∈ Icc 1 m, (vonMangoldt k : ℂ) * cutE ((k : ℝ) * ((a : ℝ) / q))) -
        (m : ℂ) * ((moebius q : ℂ) / (q.totient : ℂ))‖ ≤ 2001 * (q : ℝ) * Real.sqrt n) :
    ∑ q ∈ Icc 1 105, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
      ∫ β in -(105 / ((q : ℝ) * n))..105 / ((q : ℝ) * n),
        ‖(∑ k ∈ Icc 1 n, (vonMangoldt k : ℂ) * cutE ((k : ℝ) * ((a : ℝ) / q + β))) -
          (moebius q : ℂ) / (q.totient : ℂ) * (∑ k ∈ Icc 1 n, cutE ((k : ℝ) * β))‖ ^ (2 : ℕ) ≤
      (n : ℝ) / 10 := by
  let r (q : ℕ) : ℝ := 105 / ((q : ℝ) * n)
  let F (q a : ℕ) (β : ℝ) : ℝ :=
    ‖(∑ k ∈ Icc 1 n, (vonMangoldt k : ℂ) * cutE ((k : ℝ) * ((a : ℝ) / q + β))) -
      (moebius q : ℂ) / (q.totient : ℂ) * (∑ k ∈ Icc 1 n, cutE ((k : ℝ) * β))‖ ^ (2 : ℕ)
  let C : ℝ := 210 * (2000000 : ℝ) ^ 2
  change (∑ q ∈ Icc 1 105, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
    ∫ β in -(r q)..r q, F q a β) ≤ _
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hq0 (q : ℕ) (hq : q ∈ Icc 1 105) : 0 < (q : ℝ) := by
    exact_mod_cast (mem_Icc.mp hq).1
  have hwindow (q : ℕ) (hq : q ∈ Icc 1 105) (a : ℕ)
      (ha : a ∈ (range q).filter (fun a => a.Coprime q)) :
      (∫ β in -(r q)..r q, F q a β) ≤ C / q := by
    have hr : 0 ≤ r q := by unfold r; positivity
    have hab : -(r q) ≤ r q := by linarith
    have hf (β : ℝ) (hβ : β ∈ Set.uIoc (-(r q)) (r q)) :
        ‖F q a β‖ ≤ (2000000 : ℝ) ^ 2 * n := by
      rw [Set.uIoc_of_le hab] at hβ
      have hβR : |β| ≤ r q := abs_le.mpr ⟨hβ.1.le, hβ.2⟩
      have h := cut_window_bound n q a hn0 (mem_Icc.mp hq).1 (mem_Icc.mp hq).2 β hβR (hp q hq a ha)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [mul_pow, Real.sq_sqrt hnR.le] at hsq
      rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [F]; positivity)]
      exact hsq
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hf
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h
    calc
      _ ≤ _ := (le_abs_self _).trans h
      _ = C / q := by
        dsimp only [C, r]
        field_simp [(hq0 q hq).ne', hnR.ne']
        ring
  have hmodulus (q : ℕ) (hq : q ∈ Icc 1 105) :
      (∑ a ∈ (range q).filter (fun a => a.Coprime q), ∫ β in -(r q)..r q, F q a β) ≤ C := by
    have hcard : (((range q).filter (fun a => a.Coprime q)).card : ℝ) ≤ q := by
      exact_mod_cast (card_filter_le (range q) (fun a => a.Coprime q)).trans_eq (card_range q)
    have hC : 0 ≤ C / (q : ℝ) := by dsimp [C]; positivity
    calc
      _ ≤ ∑ _a ∈ (range q).filter (fun a => a.Coprime q), C / (q : ℝ) :=
        sum_le_sum fun a ha => hwindow q hq a ha
      _ ≤ (q : ℝ) * (C / (q : ℝ)) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard hC
      _ = C := by field_simp [(hq0 q hq).ne']
  calc
    _ ≤ ∑ _q ∈ Icc 1 105, C := sum_le_sum hmodulus
    _ = (105 : ℝ) * C := by norm_num [Nat.card_Icc, nsmul_eq_mul]
    _ ≤ (n : ℝ) / 10 := by
      have hnBig : (4000000000000000000 : ℝ) < n := by exact_mod_cast hn
      dsimp [C]
      linarith

end Conjectures.Goldbach.Cut9e04Aux

noncomputable section

namespace Conjectures.Goldbach.Cut9e04Aux

open Finset ArithmeticFunction

private theorem logNatLeHundred {n : ℕ} (hn : 0 < n)
    (hN : (n : ℝ) < Real.exp (Real.exp (19 / 5 : ℝ))) : Real.log (n : ℝ) ≤ 100 := by
  have hExp : Real.exp (19 / 5 : ℝ) ≤ 100 := calc
    Real.exp (19 / 5 : ℝ) ≤ Real.exp 4 := Real.exp_le_exp.mpr (by norm_num)
    _ = Real.exp 1 ^ 4 := by norm_num [← Real.exp_nat_mul]
    _ ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le _
    _ ≤ 100 := by norm_num
  exact ((Real.log_lt_iff_lt_exp (by exact_mod_cast hn)).mpr hN).le.trans hExp

private theorem logNatLeSeven {q : ℕ} (hq : 0 < q) (hq105 : q ≤ 105) :
    Real.log (q : ℝ) ≤ 7 := by
  apply (Real.log_le_iff_le_exp (by exact_mod_cast hq)).mpr
  calc
    (q : ℝ) ≤ 105 := by exact_mod_cast hq105
    _ ≤ (2 : ℝ) ^ 7 := by norm_num
    _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
    _ = Real.exp 7 := by norm_num [← Real.exp_nat_mul]

private def apPrefix (q b m : ℕ) : ℝ :=
  ∑ k ∈ (range (m + 1)).filter (fun k => Nat.mod k q = Nat.mod b q), vonMangoldt k

private theorem apPrefixNonneg (q b m : ℕ) : 0 ≤ apPrefix q b m :=
  Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg

private theorem apPrefixIcc (q b m : ℕ) :
    apPrefix q b m = ∑ k ∈ (Icc 1 m).filter (fun k => Nat.ModEq q k b), vonMangoldt k := by
  have hset : insert 0 (Icc 1 m) = range (m + 1) := by
    ext k
    simp only [mem_insert, mem_Icc, mem_range]
    omega
  rw [apPrefix, ← hset]
  change (∑ k ∈ (insert 0 (Icc 1 m)).filter (fun k => Nat.mod k q = Nat.mod b q), vonMangoldt k) =
    ∑ k ∈ (Icc 1 m).filter (fun k => Nat.mod k q = Nat.mod b q), vonMangoldt k
  by_cases h0 : Nat.mod 0 q = Nat.mod b q
  · simp [filter_insert, h0, mem_Icc]
  · simp [filter_insert, h0]

private theorem apPrefixSmall {q b m : ℕ} (hq : 1 ≤ q) (hm : m < 100) :
    |apPrefix q b m - (m : ℝ) / q.totient| ≤ 10000 := by
  let s := (range (m + 1)).filter (fun k => Nat.mod k q = Nat.mod b q)
  have hsum : apPrefix q b m ≤ 10000 := by
    calc
      apPrefix q b m ≤ ∑ _k ∈ s, (100 : ℝ) := by
        refine sum_le_sum fun k hk => ?_
        have hk100 : k < 100 := by
          have hklt := mem_range.mp (mem_filter.mp hk).1
          omega
        have hkR : (k : ℝ) ≤ 100 := by exact_mod_cast hk100.le
        exact vonMangoldt_le_log.trans ((Real.log_le_self (Nat.cast_nonneg k)).trans hkR)
      _ ≤ 10000 := by
        have hc : s.card ≤ 100 := (card_filter_le _ _).trans (card_range _ ▸ (by omega))
        have hcR : (s.card : ℝ) ≤ 100 := by exact_mod_cast hc
        rw [sum_const, nsmul_eq_mul]
        linarith
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast (Nat.totient_pos.mpr hq)
  have hmain : (m : ℝ) / q.totient ≤ 100 := by
    calc
      (m : ℝ) / q.totient ≤ (m : ℝ) :=
        div_le_self (Nat.cast_nonneg m) hφ
      _ ≤ 100 := by exact_mod_cast hm.le
  have hmain0 : 0 ≤ (m : ℝ) / q.totient := by positivity
  rw [abs_le]
  constructor <;> linarith [apPrefixNonneg q b m]

private theorem apPrefixLarge {n q b m : ℕ}
    (hN : (n : ℝ) < Real.exp (Real.exp (19 / 5 : ℝ))) (hq : 3 ≤ q) (hq105 : q ≤ 105)
    (hb : b.Coprime q) (hm100 : 100 ≤ m) (hm : m ≤ n) :
    |apPrefix q b m - (m : ℝ) / q.totient| ≤ 700 * Real.sqrt (n : ℝ) := by
  have hmR : (m : ℝ) ≤ n := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hx : 100 ≤ (m : ℝ) := by exact_mod_cast hm100
  have hlogM : Real.log (m : ℝ) ≤ 100 :=
    logNatLeHundred (by omega) (hmR.trans_lt hN)
  have hlogQ : Real.log (q : ℝ) ≤ 7 := logNatLeSeven (by omega) hq105
  have hlogM0 := Real.log_nonneg hm1
  have hlogQ0 := Real.log_nonneg hq1
  have hpi := Real.pi_gt_three
  have hSquare : (Real.log (m : ℝ)) ^ 2 / (8 * Real.pi) ≤ (10000 : ℝ) / 24 := calc
    _ ≤ (Real.log (m : ℝ)) ^ 2 / 24 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith [pow_le_pow_left₀ hlogM0 hlogM 2]) (by norm_num)
  have hMixed : Real.log (q : ℝ) * Real.log (m : ℝ) / (2 * Real.pi) ≤ (700 : ℝ) / 6 := calc
    _ ≤ Real.log (q : ℝ) * Real.log (m : ℝ) / 6 :=
      div_le_div_of_nonneg_left (mul_nonneg hlogQ0 hlogM0) (by norm_num) (by linarith)
    _ ≤ _ := div_le_div_of_nonneg_right
      (by nlinarith [mul_le_mul hlogQ hlogM hlogM0 (by norm_num : (0 : ℝ) ≤ 7)]) (by norm_num)
  have hGM := Conjectures.Goldbach.GmUnsmoothPsiAp LFunction_ne_zero_of_half_lt_re
    (m : ℝ) q b hx hq hb
  rw [Nat.floor_natCast] at hGM
  rw [apPrefixIcc]
  refine hGM.trans ?_
  calc
    _ ≤ Real.sqrt (m : ℝ) * 700 := mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    _ = 700 * Real.sqrt (m : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmR) (by norm_num)

private theorem apPrefixOdd (m : ℕ) :
    apPrefix 2 1 m = apPrefix 4 1 m + apPrefix 4 3 m := by
  let s := range (m + 1)
  have h₁ : (s.filter (fun k => Nat.mod k 2 = 1)).filter (fun k => Nat.mod k 4 = 1) =
      s.filter (fun k => Nat.mod k 4 = 1) := by
    ext k
    simp only [mem_filter]
    exact ⟨fun ⟨⟨hks, _⟩, hk4⟩ => ⟨hks, hk4⟩,
      fun ⟨hks, hk4⟩ => ⟨⟨hks, Nat.odd_of_mod_four_eq_one hk4⟩, hk4⟩⟩
  have h₃ : (s.filter (fun k => Nat.mod k 2 = 1)).filter (fun k => ¬ Nat.mod k 4 = 1) =
      s.filter (fun k => Nat.mod k 4 = 3) := by
    ext k
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hks, hk2⟩, hn4⟩
      exact ⟨hks, (Nat.odd_mod_four_iff.mp hk2).resolve_left hn4⟩
    · rintro ⟨hks, hk4⟩
      exact ⟨⟨hks, Nat.odd_of_mod_four_eq_three hk4⟩,
        fun hk1 => (by decide : (3 : ℕ) ≠ 1) (hk4.symm.trans hk1)⟩
  change (∑ k ∈ s.filter (fun k => Nat.mod k 2 = 1), vonMangoldt k) =
    (∑ k ∈ s.filter (fun k => Nat.mod k 4 = 1), vonMangoldt k) +
      ∑ k ∈ s.filter (fun k => Nat.mod k 4 = 3), vonMangoldt k
  simpa only [h₁, h₃] using
    (sum_filter_add_sum_filter_not (s.filter (fun k => Nat.mod k 2 = 1))
      (fun k => Nat.mod k 4 = 1) vonMangoldt).symm

private theorem apPrefixOne (b m : ℕ) : apPrefix 1 b m = ∑ k ∈ range (m + 1), vonMangoldt k := by
  have hmod (k : ℕ) : Nat.mod k 1 = 0 := Nat.mod_one k
  simp [apPrefix, hmod]

private theorem apPrefixEvenOdd (m : ℕ) :
    apPrefix 1 0 m = apPrefix 2 1 m + apPrefix 2 0 m := by
  let s := range (m + 1)
  have hEven : s.filter (fun k => ¬ Nat.mod k 2 = 1) = s.filter (fun k => Nat.mod k 2 = 0) := by
    ext k
    simp only [mem_filter]
    have hParity : ¬ Nat.mod k 2 = 1 ↔ Nat.mod k 2 = 0 := Nat.mod_two_not_eq_one
    rw [hParity]
  rw [apPrefixOne]
  change (∑ k ∈ s, vonMangoldt k) =
    (∑ k ∈ s.filter (fun k => Nat.mod k 2 = 1), vonMangoldt k) +
      ∑ k ∈ s.filter (fun k => Nat.mod k 2 = 0), vonMangoldt k
  simpa only [hEven] using
    (sum_filter_add_sum_filter_not s (fun k => Nat.mod k 2 = 1) vonMangoldt).symm

private theorem apPrefixEvenBound {m : ℕ} (hm : 1 ≤ m) :
    apPrefix 2 0 m ≤ Real.log (m : ℝ) := by
  have hEven : (range (m + 1)).filter (fun k => Nat.mod k 2 = Nat.mod 0 2) =
      (range (m + 1)).filter (fun k => ¬ k.Coprime 2) := by
    ext k
    simp only [mem_filter]
    change (k ∈ range (m + 1) ∧ Nat.mod k 2 = 0) ↔ k ∈ range (m + 1) ∧ ¬ k.Coprime 2
    have hCoprime : k.Coprime 2 ↔ Nat.mod k 2 = 1 := Nat.coprime_two_right.trans Nat.odd_iff
    have hParity : ¬ Nat.mod k 2 = 1 ↔ Nat.mod k 2 = 0 := Nat.mod_two_not_eq_one
    rw [hCoprime, hParity]
  rw [apPrefix, hEven]
  simpa [Nat.prime_two.primeFactors] using
    Conjectures.Goldbach.FiniteFixedNonunitMangoldt 2 m (by decide) hm

private theorem apPrefixBound {n q b m : ℕ}
    (hn : 4000000000000000000 < n) (hN : (n : ℝ) < Real.exp (Real.exp (19 / 5 : ℝ)))
    (hq : 1 ≤ q) (hq105 : q ≤ 105) (hb : b.Coprime q) (hm : m ≤ n) :
    |(∑ k ∈ (range (m + 1)).filter (fun k => Nat.mod k q = Nat.mod b q), vonMangoldt k) -
      (m : ℝ) / q.totient| ≤ 2000 * Real.sqrt (n : ℝ) := by
  change |apPrefix q b m - (m : ℝ) / q.totient| ≤ _
  have hsqrt : 100 ≤ Real.sqrt (n : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
    exact_mod_cast (show 10000 ≤ n by omega)
  by_cases hsmall : m < 100
  · exact (apPrefixSmall hq hsmall).trans (by linarith)
  have hm100 : 100 ≤ m := by omega
  by_cases hlarge : 3 ≤ q
  · exact (apPrefixLarge hN hlarge hq105 hb hm100 hm).trans (by linarith)
  have ha₁ := apPrefixLarge hN (q := 4) (b := 1) (by decide) (by decide) (by decide) hm100 hm
  have ha₃ := apPrefixLarge hN (q := 4) (b := 3) (by decide) (by decide) (by decide) hm100 hm
  have hφ4 : (4 : ℕ).totient = 2 := by decide
  norm_num only [hφ4, Nat.cast_ofNat] at ha₁ ha₃
  have hOdd : |apPrefix 2 1 m - (m : ℝ)| ≤ 1400 * Real.sqrt (n : ℝ) := by
    rw [apPrefixOdd, show apPrefix 4 1 m + apPrefix 4 3 m - (m : ℝ) =
      (apPrefix 4 1 m - (m : ℝ) / 2) + (apPrefix 4 3 m - (m : ℝ) / 2) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  rcases (show q = 1 ∨ q = 2 by omega) with rfl | rfl
  · have hLog : Real.log (m : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have hmR : (m : ℝ) ≤ n := by exact_mod_cast hm
      exact (logNatLeHundred (by omega) (hmR.trans_lt hN)).trans hsqrt
    have hEven := (apPrefixEvenBound (show 1 ≤ m by omega)).trans hLog
    have hAll : |apPrefix 1 0 m - (m : ℝ)| ≤ 2000 * Real.sqrt (n : ℝ) := by
      rw [apPrefixEvenOdd, show apPrefix 2 1 m + apPrefix 2 0 m - (m : ℝ) =
        (apPrefix 2 1 m - (m : ℝ)) + apPrefix 2 0 m by ring]
      apply (abs_add_le _ _).trans
      rw [abs_of_nonneg (apPrefixNonneg 2 0 m)]
      linarith
    rw [apPrefixOne] at hAll
    rw [apPrefixOne, Nat.totient_one, Nat.cast_one, div_one]
    exact hAll
  · have hmodB : Nat.mod b 2 = 1 := Nat.odd_iff.mp (Nat.coprime_two_right.mp hb)
    have hClass : apPrefix 2 b m = apPrefix 2 1 m := by rw [apPrefix, apPrefix, hmodB]
    rw [hClass, Nat.totient_two, Nat.cast_one, div_one]
    exact hOdd.trans (by linarith)

end Conjectures.Goldbach.Cut9e04Aux

namespace Conjectures.Goldbach.Cut9e04Aux

open Finset ArithmeticFunction

private def cutUnits (q : ℕ) : Finset ℕ := (range q).filter (fun b => b.Coprime q)

private noncomputable def cutPhase (q a k : ℕ) : ℂ := cutE ((a : ℝ) * k / q)

private theorem cutPhase_mod {q : ℕ} (hq : 0 < q) (a k : ℕ) :
    cutPhase q a (Nat.mod k q) = cutPhase q a k := by
  let : NeZero q := ⟨hq.ne'⟩
  have hchar (j : ℕ) : ZMod.stdAddChar ((a : ZMod q) * (j : ZMod q)) = cutPhase q a j := by
    have hcast : (a : ZMod q) * (j : ZMod q) = (((a * j : ℕ) : ℤ) : ZMod q) := by
      push_cast
      rfl
    rw [hcast, ZMod.stdAddChar_coe]
    dsimp [cutPhase, cutE]
    push_cast
    congr 1
    ring
  have hmod : ((Nat.mod k q : ℕ) : ZMod q) = k := ZMod.natCast_mod k q
  rw [← hchar, ← hchar, hmod]

private theorem cutCoprime_mod (q k : ℕ) :
    (Nat.mod k q).Coprime q ↔ k.Coprime q := ZMod.coprime_mod_iff_coprime k q

private theorem cutGoodSum {q : ℕ} (hq : 0 < q) (m a : ℕ) :
    (∑ k ∈ (range (m + 1)).filter (fun k => k.Coprime q),
      (vonMangoldt k : ℂ) * cutPhase q a k) =
    ∑ b ∈ cutUnits q, (apPrefix q b m : ℂ) * cutPhase q a b := by
  have hmaps : ∀ k ∈ (range (m + 1)).filter (fun k => k.Coprime q),
      Nat.mod k q ∈ cutUnits q := by
    intro k hk
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt k hq),
      (cutCoprime_mod q k).mpr (mem_filter.mp hk).2⟩
  rw [← sum_fiberwise_of_maps_to hmaps (fun k => (vonMangoldt k : ℂ) * cutPhase q a k)]
  apply sum_congr rfl
  intro b hb
  obtain ⟨hbr, hbc⟩ := mem_filter.mp hb
  have hbmod : Nat.mod b q = b := Nat.mod_eq_of_lt (mem_range.mp hbr)
  have hfiber : ((range (m + 1)).filter (fun k => k.Coprime q)).filter
        (fun k => Nat.mod k q = b) =
      (range (m + 1)).filter (fun k => Nat.mod k q = Nat.mod b q) := by
    ext k
    simp only [mem_filter, hbmod]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · intro h
      exact ⟨⟨h.1, (cutCoprime_mod q k).mp (by rwa [h.2])⟩, h.2⟩
  rw [hfiber]
  calc
    _ = ∑ k ∈ (range (m + 1)).filter (fun k => Nat.mod k q = Nat.mod b q),
        (vonMangoldt k : ℂ) * cutPhase q a b := by
      apply sum_congr rfl
      intro k hk
      have hkmod : Nat.mod k q = b := by simpa only [hbmod] using (mem_filter.mp hk).2
      rw [← cutPhase_mod hq a k, hkmod]
    _ = _ := by simp [apPrefix, sum_mul]

private theorem cutBadSum_le {q m n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) (hm : m ≤ n)
    (hlog : Real.log (n : ℝ) ≤ Real.sqrt n) (a : ℕ) :
    ‖∑ k ∈ (range (m + 1)).filter (fun k => ¬k.Coprime q),
        (vonMangoldt k : ℂ) * cutPhase q a k‖ ≤ (q : ℝ) * Real.sqrt n := by
  have hcard : (q.primeFactors.card : ℝ) ≤ q := by
    exact_mod_cast (show q.primeFactors.card ≤ q from calc
      _ ≤ (Icc 1 q).card := by
        apply card_le_card
        intro p hp
        exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le,
          Nat.le_of_dvd hq (Nat.dvd_of_mem_primeFactors hp)⟩
      _ = q := by simp [Nat.card_Icc])
  calc
    _ ≤ ∑ k ∈ (range (m + 1)).filter (fun k => ¬k.Coprime q),
        ‖(vonMangoldt k : ℂ) * cutPhase q a k‖ := norm_sum_le _ _
    _ = ∑ k ∈ (range (m + 1)).filter (fun k => ¬k.Coprime q), vonMangoldt k := by
      apply sum_congr rfl
      intro k _
      rw [norm_mul, cutPhase, cutE_norm, mul_one, Complex.norm_of_nonneg vonMangoldt_nonneg]
    _ ≤ ∑ k ∈ (range (n + 1)).filter (fun k => ¬k.Coprime q), vonMangoldt k := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
      intro k hk
      obtain ⟨hkm, hkc⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hkm).trans_le (Nat.succ_le_succ hm)), hkc⟩
    _ ≤ (q.primeFactors.card : ℝ) * Real.log n :=
      Conjectures.Goldbach.FiniteFixedNonunitMangoldt q n hq hn
    _ ≤ (q : ℝ) * Real.sqrt n :=
      mul_le_mul hcard hlog (Real.log_natCast_nonneg n) (Nat.cast_nonneg q)

private theorem cutRationalPrefix {n q a m : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (ha : a.Coprime q) (hm : m ≤ n) (hlog : Real.log (n : ℝ) ≤ Real.sqrt n)
    (hAP : ∀ b ∈ cutUnits q,
      |apPrefix q b m - (m : ℝ) / q.totient| ≤ 2000 * Real.sqrt n) :
    ‖(∑ k ∈ Icc 1 m, (vonMangoldt k : ℂ) * cutE ((k : ℝ) * ((a : ℝ) / q))) -
      (m : ℂ) * ((moebius q : ℂ) / (q.totient : ℂ))‖ ≤ 2001 * (q : ℝ) * Real.sqrt n := by
  let C : ℂ := (m : ℂ) * ((moebius q : ℂ) / (q.totient : ℂ))
  let G : ℂ := ∑ k ∈ (range (m + 1)).filter (fun k => k.Coprime q),
    (vonMangoldt k : ℂ) * cutPhase q a k
  let H : ℂ := ∑ k ∈ (range (m + 1)).filter (fun k => ¬ k.Coprime q),
    (vonMangoldt k : ℂ) * cutPhase q a k
  have hram : (∑ b ∈ cutUnits q, cutPhase q a b) = (moebius q : ℂ) :=
    Conjectures.Goldbach.RamanujanCoprimeMoebius q a hq ha
  have hmain : G - C = ∑ b ∈ cutUnits q,
      ((apPrefix q b m : ℂ) - (m : ℂ) / (q.totient : ℂ)) * cutPhase q a b := by
    dsimp only [G, C]
    rw [cutGoodSum hq]
    simp_rw [sub_mul]
    rw [sum_sub_distrib, ← mul_sum, hram]
    ring
  have hgood : ‖G - C‖ ≤ (q : ℝ) * (2000 * Real.sqrt n) := by
    rw [hmain]
    calc
      _ ≤ ∑ b ∈ cutUnits q,
          ‖((apPrefix q b m : ℂ) - (m : ℂ) / (q.totient : ℂ)) * cutPhase q a b‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _b ∈ cutUnits q, 2000 * Real.sqrt n := by
        apply sum_le_sum
        intro b hb
        rw [norm_mul, cutPhase, cutE_norm, mul_one]
        simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs] using hAP b hb
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (card_filter_le (range q) (fun b => b.Coprime q)).trans_eq (card_range q)
  have hphase (k : ℕ) : cutE ((k : ℝ) * ((a : ℝ) / q)) = cutPhase q a k := by
    unfold cutPhase
    congr 1
    ring
  simp_rw [hphase]
  change ‖(∑ k ∈ Icc 1 m, (vonMangoldt k : ℂ) * cutPhase q a k) - C‖ ≤ _
  rw [← cut_sum_range_succ_eq_Icc m (f := fun k => (vonMangoldt k : ℂ) * cutPhase q a k) (by simp)]
  have hsplit : (∑ k ∈ range (m + 1), (vonMangoldt k : ℂ) * cutPhase q a k) = G + H :=
    (sum_filter_add_sum_filter_not (range (m + 1)) (fun k => k.Coprime q)
      (fun k => (vonMangoldt k : ℂ) * cutPhase q a k)).symm
  rw [hsplit, show G + H - C = (G - C) + H by ring]
  calc
    _ ≤ ‖G - C‖ + ‖H‖ := norm_add_le _ _
    _ ≤ (q : ℝ) * (2000 * Real.sqrt n) + (q : ℝ) * Real.sqrt n :=
      (add_le_add hgood (cutBadSum_le hq hn hm hlog a))
    _ = _ := by ring

end Conjectures.Goldbach.Cut9e04Aux

open Conjectures.Goldbach.Cut9e04Aux in
theorem Conjectures.Cuts.Task9e04cd08156dd8dd0d687232 : (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) x2, ↑(ArithmeticFunction.vonMangoldt x4) * x1 (↑x4 * x3); ∀ (x3 : ℕ), (4000000000000000000 : ℕ) < x3 → (30 : ℕ) ∣ x3 → ↑x3 < Real.exp (Real.exp (19 / 5 : ℝ)) → ∑ x7 ∈ Finset.Icc (1 : ℕ) (105 : ℕ), ∑ x8 ∈ Finset.range x7 with x8.Coprime x7, ∫ (x9 : ℝ) in -((105 : ℝ) / (↑x7 * ↑x3))..(105 : ℝ) / (↑x7 * ↑x3), ‖x2 x3 (↑x8 / ↑x7 + x9) - ↑(ArithmeticFunction.moebius x7) / ↑x7.totient * ∑ x10 ∈ Finset.Icc (1 : ℕ) x3, x1 (↑x10 * x9)‖ ^ (2 : ℕ) ≤ ↑x3 / (10 : ℝ)) := by
  dsimp only
  intro n hn _ hN
  have hnpos : 1 ≤ n := by omega
  have hnLarge : (4000000000000000000 : ℝ) < n := by exact_mod_cast hn
  have hsqrt : (100 : ℝ) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hlog : Real.log (n : ℝ) ≤ Real.sqrt n := (logNatLeHundred hnpos hN).trans hsqrt
  refine cutEnergy_of_prefix n hn ?_
  intro q hq a ha m hm
  obtain ⟨hqpos, hqmax⟩ := Finset.mem_Icc.mp hq
  refine cutRationalPrefix hnpos hqpos (Finset.mem_filter.mp ha).2 hm hlog ?_
  intro b hb
  exact apPrefixBound hn hN hqpos hqmax (Finset.mem_filter.mp hb).2 hm
