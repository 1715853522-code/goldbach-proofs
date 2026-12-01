import Mathlib

open Finset
open scoped BigOperators Interval
open ArithmeticFunction MeasureTheory

namespace Conjectures.Goldbach.CollarSignedBudgetAux


open scoped BigOperators


private theorem abelTwo :
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let D := fun (q a n : ℕ) => (∑ k ∈ (Finset.range (n+1)).filter (fun k => k % q=a % q), ArithmeticFunction.vonMangoldt k) - (n:ℝ)/(Nat.totient q:ℝ); let F := fun (q a n : ℕ) (β : ℝ) => ∑ k ∈ Finset.Icc 1 n, (((if k % q=a % q then ArithmeticFunction.vonMangoldt k else 0) - 1/(Nat.totient q:ℝ):ℝ):ℂ)*E ((k:ℝ)*β); let J := fun (q a l u : ℕ) (β : ℝ) => 2 * Real.pi * |β| * (∑ m ∈ Finset.Ico l u, |D q a m|); ∀ (q a n t : ℕ) (β : ℝ), 0 < q → t ≤ n → ‖F q a n β‖ ≤ |D q a n| + J q a 0 t β + J q a t n β := by
  dsimp only
  intro q a n t β _ ht
  let E (x : ℝ) := Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
  let w (k : ℕ) : ℝ := if k % q=a % q then ArithmeticFunction.vonMangoldt k else 0
  let d (m : ℕ) : ℝ := (∑ k ∈ (Finset.range (m+1)).filter (fun k => k % q=a % q),
    ArithmeticFunction.vonMangoldt k) - (m:ℝ)/(Nat.totient q:ℝ)
  let bReal (k : ℕ) : ℝ := w (k+1) - 1 / (Nat.totient q : ℝ)
  let b (k : ℕ) : ℂ := (bReal k : ℂ)
  let phase (k : ℕ) : ℂ := E (((k+1 : ℕ) : ℝ)*β)
  let B : ℝ := 2 * Real.pi * |β|
  have hB : 0 ≤ B := by unfold B; positivity
  have hunit (k : ℕ) : ‖phase k‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hstep (k : ℕ) : phase (k+1) = phase k * E β := by
    dsimp only [phase, E]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hdiff (k : ℕ) : ‖phase (k+1) - phase k‖ ≤ B := by
    rw [hstep, show phase k * E β - phase k = phase k * (E β - 1) by ring,
      norm_mul, hunit, one_mul]
    have hE : E β = Complex.exp (Complex.I * ((2*Real.pi*β : ℝ) : ℂ)) := by
      dsimp [E]
      rw [mul_comm]
    rw [hE]
    simpa [B, Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*β))
  have hPrefixReal (m : ℕ) : (∑ k ∈ Finset.range m, bReal k) = d m := by
    have hzero : w 0 = 0 := by simp [w]
    have hshift := Finset.sum_range_succ' w m
    simp only [hzero, add_zero, zero_add] at hshift
    dsimp only [bReal]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hshift]
    simp only [d, Finset.sum_filter, w]
    ring
  have hPrefix (m : ℕ) : ‖∑ k ∈ Finset.range m, b k‖ = |d m| := by
    change ‖∑ k ∈ Finset.range m, (bReal k : ℂ)‖ = _
    rw [← Complex.ofReal_sum, hPrefixReal, Complex.norm_real, Real.norm_eq_abs]
  have hMain : ‖phase (n-1) • ∑ k ∈ Finset.range n, b k‖ = |d n| := by
    rw [norm_smul, hunit, one_mul, hPrefix]
  have hTerms : (∑ j ∈ Finset.range (n-1), |d (j+1)|) ≤
      ∑ m ∈ Finset.range n, |d m| := by
    have hReindex : (∑ j ∈ Finset.range (n-1), |d (j+1)|) =
        ∑ m ∈ Finset.Ico 1 n, |d m| := by
      refine Finset.sum_bij (fun j _ => j+1) ?_ ?_ ?_ ?_
      · intro j hj
        have := Finset.mem_range.mp hj
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro i _ j _ hij
        omega
      · intro j hj
        have := Finset.mem_Ico.mp hj
        exact ⟨j-1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _
        rfl
    rw [hReindex]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2
    · intro m _ _
      exact abs_nonneg (d m)
  have hTail : ‖∑ j ∈ Finset.range (n-1),
      (phase (j+1) - phase j) • ∑ k ∈ Finset.range (j+1), b k‖ ≤
      B * (∑ m ∈ Finset.range n, |d m|) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (n-1),
          ‖(phase (j+1) - phase j) • ∑ k ∈ Finset.range (j+1), b k‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (n-1), B * |d (j+1)| := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_smul, hPrefix]
        exact mul_le_mul_of_nonneg_right (hdiff j) (abs_nonneg _)
      _ = B * (∑ j ∈ Finset.range (n-1), |d (j+1)|) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hTerms hB
  have hReindex : (∑ j ∈ Finset.range n, phase j • b j) =
      ∑ k ∈ Finset.Icc 1 n, ((w k - 1/(Nat.totient q:ℝ):ℝ):ℂ) * E ((k:ℝ)*β) := by
    refine Finset.sum_bij (fun j _ => j+1) ?_ ?_ ?_ ?_
    · intro j hj
      have := Finset.mem_range.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i _ j _ hij
      omega
    · intro j hj
      have := Finset.mem_Icc.mp hj
      exact ⟨j-1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      simp only [phase, b, bReal, smul_eq_mul, mul_comm]
  change ‖∑ k ∈ Finset.Icc 1 n, ((w k - 1/(Nat.totient q:ℝ):ℝ):ℂ) * E ((k:ℝ)*β)‖ ≤
    |d n| + B * (∑ m ∈ Finset.Ico 0 t, |d m|) + B * (∑ m ∈ Finset.Ico t n, |d m|)
  rw [← hReindex, Finset.sum_range_by_parts]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ |d n| + B * (∑ m ∈ Finset.range n, |d m|) := add_le_add hMain.le hTail
    _ = _ := by
      rw [← Finset.range_eq_Ico, ← Finset.sum_range_add_sum_Ico _ ht]
      ring

open scoped BigOperators

private theorem earlyCost :
    let D := fun (q a n : ℕ) => (∑ k ∈ (Finset.range (n+1)).filter (fun k => k % q=a % q), ArithmeticFunction.vonMangoldt k) - (n:ℝ)/(Nat.totient q:ℝ); let J := fun (q a l u : ℕ) (β : ℝ) => 2 * Real.pi * |β| * (∑ m ∈ Finset.Ico l u, |D q a m|); let T : ℕ := 8000000000; ∀ (q a n : ℕ) (β : ℝ), 3 ≤ q → q ≤ 105 → a < q → Nat.Coprime a q → 4000000000000000000 ≤ n → |β| ≤ 140/(n:ℝ) → J q a 0 T β ≤ (n:ℝ)/10^12 := by

  dsimp only
  intro q a n β hq hqmax ha hcop hn hβ
  let T : ℕ := 8000000000
  let D : ℕ → ℝ := fun m => (∑ k ∈ (Finset.range (m+1)).filter (fun k => k % q=a % q), ArithmeticFunction.vonMangoldt k) - (m:ℝ)/Nat.totient q
  change 2 * Real.pi * |β| * (∑ m ∈ Finset.Ico 0 T, |D m|) ≤ (n:ℝ)/10^12
  have hT : (T:ℝ) ≤ (2:ℝ)^34 := by norm_num [T]
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
    linarith
  have hlog : Real.log (T:ℝ) ≤ 50 := by
    calc
      _ ≤ Real.log ((2:ℝ)^34) := Real.log_le_log (by norm_num [T]) hT
      _ = (34:ℝ)*Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ 50 := by linarith
  have hΛ (k : ℕ) (hk : k ≤ T) : ArithmeticFunction.vonMangoldt k ≤ 50 := by
    by_cases hk0 : k = 0
    · subst k
      simp
    · exact ArithmeticFunction.vonMangoldt_le_log.trans ((Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hk0) (by exact_mod_cast hk)).trans hlog)
  have htot : (1:ℝ) ≤ Nat.totient q := by
    exact_mod_cast (show 1 ≤ Nat.totient q from Nat.totient_pos.mpr (by omega))
  have hD (m : ℕ) (hm : m ∈ Finset.Ico 0 T) : |D m| ≤ 51*(T:ℝ) := by
    have hmt : m < T := (Finset.mem_Ico.mp hm).2
    let s := (Finset.range (m+1)).filter (fun k => k % q=a % q)
    have hs : s.card ≤ T := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simpa using (show m+1 ≤ T by omega))
    have hsum0 : 0 ≤ ∑ k ∈ s, ArithmeticFunction.vonMangoldt k :=
      Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have hsum : (∑ k ∈ s, ArithmeticFunction.vonMangoldt k) ≤ 50*(T:ℝ) := by
      calc
        _ ≤ ∑ k ∈ s, (50:ℝ) := by
          apply Finset.sum_le_sum
          intro k hk
          have hkm := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
          exact hΛ k (by omega)
        _ = (s.card:ℝ)*50 := by simp
        _ ≤ _ := by
          have hh : (s.card:ℝ) ≤ T := by exact_mod_cast hs
          linarith
    have hmR : (m:ℝ) ≤ T := by exact_mod_cast hmt.le
    have hdiv0 : 0 ≤ (m:ℝ)/Nat.totient q := by positivity
    have hdiv : (m:ℝ)/Nat.totient q ≤ (T:ℝ) := by
      apply (div_le_iff₀ (by linarith : (0:ℝ)<Nat.totient q)).mpr
      calc
        _ ≤ (T:ℝ) := hmR
        _ = (T:ℝ)*1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left htot (by positivity)
    change |(∑ k ∈ s, ArithmeticFunction.vonMangoldt k)-(m:ℝ)/Nat.totient q| ≤ _
    rw [abs_le]
    have hT0 : (0:ℝ) ≤ (T:ℝ) := by positivity
    constructor
    · linarith only [hsum0, hdiv, hT0]
    · calc
        _ ≤ ∑ k ∈ s, ArithmeticFunction.vonMangoldt k := sub_le_self _ hdiv0
        _ ≤ 50*(T:ℝ) := hsum
        _ ≤ 51*(T:ℝ) := mul_le_mul_of_nonneg_right (by norm_num) hT0
  have hS : (∑ m ∈ Finset.Ico 0 T, |D m|) ≤ 51*(T:ℝ)^2 := by
    calc
      _ ≤ ∑ m ∈ Finset.Ico 0 T, 51*(T:ℝ) := Finset.sum_le_sum hD
      _ = _ := by simp [Nat.card_Ico]; ring
  have hnR : (4000000000000000000:ℝ) ≤ n := by exact_mod_cast hn
  have hqR : (1:ℝ) ≤ q := by exact_mod_cast (show 1≤q by omega)
  have hden : (4000000000000000000:ℝ) ≤ (q:ℝ)*n := by
    calc
      _ ≤ (n:ℝ) := hnR
      _ = 1*(n:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hqR (by positivity)
  have hβ' : |β| ≤ (140:ℝ)/4000000000000000000 :=
    hβ.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hnR)
  have hpi : 2*Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
  calc
    _ ≤ 8*((140:ℝ)/4000000000000000000)*(51*(T:ℝ)^2) := by
      exact mul_le_mul (mul_le_mul hpi hβ' (abs_nonneg _) (by norm_num))
        hS (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity)
    _ ≤ (4000000000000000000:ℝ)/10^12 := by norm_num [T]
    _ ≤ _ := div_le_div_of_nonneg_right hnR (by norm_num)



private noncomputable def ph (M j k : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * ((j : ℝ) * (k : ℝ) / M) : ℝ) : ℂ) * Complex.I)

private theorem parseval_range (M : ℕ) (f : ℕ → ℂ) :
    (∑ j ∈ Finset.range M, ‖∑ k ∈ Finset.range M, f k * ph M j k‖ ^ 2)
      = (M : ℝ) * ∑ k ∈ Finset.range M, ‖f k‖ ^ 2 := by
  by_cases hM : M = 0
  · subst M
    simp
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / M)
  have hζ : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M hM
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have phase (j k : ℕ) : ph M j k = (ζ ^ k) ^ j := by
    unfold ph
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have unit (j k : ℕ) : ‖ph M j k‖ = 1 := by
    unfold ph
    exact Complex.norm_exp_ofReal_mul_I _
  have orth (k l : ℕ) (hk : k < M) (hl : l < M) :
      ∑ j ∈ Finset.range M, ph M j k * (starRingEnd ℂ) (ph M j l) =
        if k = l then (M : ℂ) else 0 := by
    have term (j : ℕ) : ph M j k * (starRingEnd ℂ) (ph M j l) = (ζ ^ k / ζ ^ l) ^ j := by
      rw [← Complex.inv_eq_conj (unit j l), phase, phase, div_pow, div_eq_mul_inv]
    simp_rw [term]
    by_cases hkl : k = l
    · subst l
      simp [div_self (pow_ne_zero k hζ0)]
    · rw [ite_eq_right hkl, geom_sum_eq]
      · have hpow (i : ℕ) : (ζ ^ i) ^ M = 1 := by
          rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
        simp [div_pow, hpow]
      · exact fun h => hkl (hζ.pow_inj hk hl ((div_eq_one_iff_eq (pow_ne_zero _ hζ0)).mp h))
  have expand (j : ℕ) :
      (∑ k ∈ Finset.range M, f k * ph M j k) * (starRingEnd ℂ) (∑ k ∈ Finset.range M, f k * ph M j k) =
        ∑ k ∈ Finset.range M, ∑ l ∈ Finset.range M,
          f k * (starRingEnd ℂ) (f l) * (ph M j k * (starRingEnd ℂ) (ph M j l)) := by
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [map_mul]
    ring
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', expand]
  change (∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M, ∑ l ∈ Finset.range M, _) = _
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_comm]
  have inner (l : ℕ) (hl : l ∈ Finset.range M) :
      ∑ j ∈ Finset.range M, f k * (starRingEnd ℂ) (f l) * (ph M j k * (starRingEnd ℂ) (ph M j l)) =
        if k = l then (M : ℂ) * (f k * (starRingEnd ℂ) (f k)) else 0 := by
    rw [← Finset.mul_sum, orth k l (Finset.mem_range.mp hk) (Finset.mem_range.mp hl)]
    split_ifs with h
    · rw [h, mul_comm]
    · exact mul_zero _
  rw [Finset.sum_congr rfl inner]
  simp [hk]


private theorem constantMode :
    ∀ a q : ℕ, 0 < q → Nat.Coprime a q → (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), Complex.exp (Complex.I*((2*Real.pi*(a:ℝ)*(r:ℝ)/(q:ℝ):ℝ):ℂ))) = (ArithmeticFunction.moebius q:ℂ) := by
  intro a q hq haq
  let E : ℕ → ℂ := fun r =>
    Complex.exp (Complex.I * ((2 * Real.pi * (a : ℝ) * (r : ℝ) / (q : ℝ) : ℝ) : ℂ))
  have hq0 : q ≠ 0 := hq.ne'
  have hind : ∀ r : ℕ, (if Nat.Coprime r q then (1 : ℂ) else 0) =
      ∑ d ∈ q.divisors, if d ∣ r then (ArithmeticFunction.moebius d : ℂ) else 0 := by
    intro r
    have hg0 : Nat.gcd r q ≠ 0 := (Nat.gcd_pos_of_pos_right r hq).ne'
    have hdiv : (Nat.gcd r q).divisors = q.divisors.filter (fun d => d ∣ r) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff, hq0, hg0,
        ne_eq, not_false_eq_true, and_true]
      tauto
    have hmz : ((ArithmeticFunction.moebius * ArithmeticFunction.zeta : ArithmeticFunction ℤ) (Nat.gcd r q)) =
        (1 : ArithmeticFunction ℤ) (Nat.gcd r q) := by
      rw [ArithmeticFunction.moebius_mul_coe_zeta]
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hmz
    have hmzC : (∑ d ∈ (Nat.gcd r q).divisors, (ArithmeticFunction.moebius d : ℂ)) =
        if Nat.gcd r q = 1 then (1 : ℂ) else 0 := by
      have hc := congrArg (Int.cast (R := ℂ)) hmz
      rw [Int.cast_sum] at hc
      rw [hc]
      split_ifs <;> simp
    rw [hdiv, Finset.sum_filter] at hmzC
    simpa only [Nat.coprime_iff_gcd_eq_one] using hmzC.symm
  have hswap : ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), E r =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
        ∑ r ∈ (Finset.range q).filter (fun r => d ∣ r), E r := by
    calc
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), E r
        = ∑ r ∈ Finset.range q, (if Nat.Coprime r q then (1 : ℂ) else 0) * E r := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun r _ => ?_
          split_ifs <;> simp [E]
      _ = ∑ r ∈ Finset.range q,
            (∑ d ∈ q.divisors, if d ∣ r then (ArithmeticFunction.moebius d : ℂ) else 0) * E r := by
          refine Finset.sum_congr rfl fun r _ => by rw [hind r]
      _ = ∑ r ∈ Finset.range q, ∑ d ∈ q.divisors,
            (if d ∣ r then (ArithmeticFunction.moebius d : ℂ) * E r else 0) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          split_ifs <;> simp
      _ = ∑ d ∈ q.divisors, ∑ r ∈ Finset.range q,
            (if d ∣ r then (ArithmeticFunction.moebius d : ℂ) * E r else 0) := Finset.sum_comm
      _ = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
            ∑ r ∈ (Finset.range q).filter (fun r => d ∣ r), E r := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum, Finset.sum_filter]
  have hinner : ∀ d ∈ q.divisors,
      (∑ r ∈ (Finset.range q).filter (fun r => d ∣ r), E r) = if d = q then (1 : ℂ) else 0 := by
    intro d hd
    have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    let m : ℕ := q / d
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hq hd_dvd) hd_pos
    have hdm : d * m = q := Nat.mul_div_cancel' hd_dvd
    let z : ℂ := Complex.exp (((2 * Real.pi * (a : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I)
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hbij : (∑ r ∈ (Finset.range q).filter (fun r => d ∣ r), E r) =
        ∑ k ∈ Finset.range m, z ^ k := by
      symm
      refine Finset.sum_bij (fun k _ => d * k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_filter, Finset.mem_range]
        rw [Finset.mem_range] at hk
        refine ⟨?_, dvd_mul_right d k⟩
        rw [← hdm]
        exact Nat.mul_lt_mul_of_pos_left hk hd_pos
      · intro k₁ _ k₂ _ hkeq
        exact Nat.eq_of_mul_eq_mul_left hd_pos hkeq
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_range] at hr
        rcases hr with ⟨hrq, ⟨k, rfl⟩⟩
        refine ⟨k, Finset.mem_range.mpr ?_, rfl⟩
        rw [← hdm] at hrq
        exact Nat.lt_of_mul_lt_mul_left hrq
      · intro k _
        simp only [z, E, ← Complex.exp_nat_mul]
        apply congrArg Complex.exp
        have hqC : (q : ℂ) = (d : ℂ) * (m : ℂ) := by
          rw [← hdm, Nat.cast_mul]
        simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
          Complex.ofReal_natCast, Nat.cast_mul]
        rw [hqC]
        field_simp [hd0, hm0]
    rw [hbij]
    by_cases hdq : d = q
    · rw [ite_eq_left_iff.mpr fun h => False.elim (h hdq)]
      have hm1 : m = 1 := by
        dsimp [m]
        rw [hdq, Nat.div_self hq]
      rw [hm1, Finset.range_one, Finset.sum_singleton, pow_zero]
    · rw [ite_eq_right_iff.mpr fun h => False.elim (hdq h)]
      have hm_ne1 : m ≠ 1 := by
        intro hm1
        apply hdq
        have := hdm
        rw [hm1, mul_one] at this
        exact this
      have hz_ne1 : z ≠ 1 := by
        intro hz1
        have hz1' : Complex.exp (2 * ↑Real.pi * Complex.I * (a : ℂ) / (m : ℂ)) = 1 := by
          rw [← hz1]
          apply congrArg Complex.exp
          simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
            Complex.ofReal_natCast]
          ring
        have hma : m ∣ a :=
          (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := a) (N := m) hm_pos.ne').mp hz1'
        have hmq : m ∣ q := ⟨d, by rw [mul_comm, hdm]⟩
        have hmg : m ∣ Nat.gcd a q := Nat.dvd_gcd hma hmq
        rw [haq.gcd_eq_one] at hmg
        exact hm_ne1 (Nat.eq_one_of_dvd_one hmg)
      rw [geom_sum_eq hz_ne1 m]
      have hzm : z ^ m = 1 := by
        have hexp : z ^ m = Complex.exp ((a : ℕ) * (2 * ↑Real.pi * Complex.I)) := by
          dsimp [z]
          rw [← Complex.exp_nat_mul]
          apply congrArg Complex.exp
          simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
            Complex.ofReal_natCast]
          field_simp [hm0]
        rw [hexp, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
      rw [hzm, sub_self, zero_div]
  rw [hswap]
  have hq_mem : q ∈ q.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hq0⟩
  calc
    ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
        ∑ r ∈ (Finset.range q).filter (fun r => d ∣ r), E r
      = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) * (if d = q then (1 : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun d hd => by rw [hinner d hd]
    _ = ∑ d ∈ q.divisors, if d = q then (ArithmeticFunction.moebius d : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
    _ = (ArithmeticFunction.moebius q : ℂ) := by
        rw [Finset.sum_ite_eq']
        simp [hq_mem]

private theorem nonunitMass :
    ∀ q n : ℕ, 1 ≤ q → 1 ≤ n → (∑ k ∈ (Finset.range (n+1)).filter (fun k => ¬ Nat.Coprime k q), ArithmeticFunction.vonMangoldt k) ≤ (q.primeFactors.card:ℝ)*Real.log n := by
  intro q n hq hn
  let K := (Finset.range (n+1)).filter (fun k => ¬k.Coprime q)
  let T := K.filter IsPrimePow
  let E (p : ℕ) := (Finset.Icc 1 (Nat.log p n))
  have repr {k : ℕ} (hk : k ∈ T) :
      k.minFac ∈ q.primeFactors ∧ ∃ a ∈ E k.minFac, k.minFac^a = k := by
    obtain ⟨hkK,hpp⟩ := Finset.mem_filter.mp hk
    obtain ⟨hkN,hbad⟩ := Finset.mem_filter.mp hkK
    obtain ⟨p,a,hp,ha,rfl⟩ := (isPrimePow_nat_iff k).1 hpp
    rw [Nat.pow_minFac ha.ne',hp.minFac_eq]
    have hd : p ∣ q := by
      by_contra h
      exact hbad ((hp.coprime_iff_not_dvd.2 h).pow_left a)
    refine ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩,a,Finset.mem_Icc.mpr ⟨ha,?_⟩,rfl⟩
    exact Nat.le_log_of_pow_le hp.one_lt (by have := Finset.mem_range.mp hkN; omega)
  have fiber (p : ℕ) (hp : p ∈ q.primeFactors) :
      (∑ k ∈ T.filter (fun k => k.minFac=p), ArithmeticFunction.vonMangoldt k) ≤ Real.log n := by
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hsub : T.filter (fun k => k.minFac=p) ⊆ (E p).image (fun a => p^a) := by
      intro k hk
      obtain ⟨hkT,hbase⟩ := Finset.mem_filter.mp hk
      have hrep := (repr hkT).2
      rw [hbase] at hrep
      exact Finset.mem_image.mpr hrep
    have hc : (T.filter (fun k => k.minFac=p)).card ≤ Nat.log p n := by
      have := (Finset.card_le_card hsub).trans Finset.card_image_le
      simpa [E,Nat.card_Icc] using this
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpprime.one_le)
    calc
      _ = ∑ _k ∈ T.filter (fun k => k.minFac=p), Real.log (p:ℝ) := by
        apply Finset.sum_congr rfl
        intro k hk
        obtain ⟨hkT,hbase⟩ := Finset.mem_filter.mp hk
        rw [ArithmeticFunction.vonMangoldt_apply,ite_eq_left (Finset.mem_filter.mp hkT).2,hbase]
      _ ≤ (Nat.log p n:ℝ)*Real.log p := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hlog
      _ = Real.log ((p:ℝ)^(Nat.log p n)) := (Real.log_pow _ _).symm
      _ ≤ Real.log n := Real.log_le_log (by exact_mod_cast pow_pos hpprime.pos _)
        (by exact_mod_cast Nat.pow_log_le_self p (by omega))
  change (∑ k ∈ K, ArithmeticFunction.vonMangoldt k) ≤ _
  calc
    _ = ∑ k ∈ T, ArithmeticFunction.vonMangoldt k := by
      symm
      exact Finset.sum_subset (Finset.filter_subset _ _) (fun k hk hout =>
        ArithmeticFunction.vonMangoldt_eq_zero_iff.2 (fun h => hout (Finset.mem_filter.mpr ⟨hk,h⟩)))
    _ = ∑ p ∈ q.primeFactors, ∑ k ∈ T.filter (fun k => k.minFac=p), ArithmeticFunction.vonMangoldt k :=
      (Finset.sum_fiberwise_of_maps_to (fun k hk => (repr hk).1) _).symm
    _ ≤ ∑ _p ∈ q.primeFactors, Real.log n := Finset.sum_le_sum fiber
    _ = _ := by simp


private noncomputable def E (x : ℝ) : ℂ :=
  Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)

private noncomputable def P (q a m : ℕ) : ℝ :=
  (∑ k ∈ (range (m+1)).filter (fun k => k % q=a % q), vonMangoldt k) -
    (m:ℝ)/Nat.totient q

private def BMOR : Prop := ∀ (q a m : ℕ), 3 ≤ q → q ≤ 105 → a < q →
  Nat.Coprime a q → 8000000000 ≤ m →
    |(∑ k ∈ (range (m+1)).filter (fun k => k % q=a % q), vonMangoldt k) -
      (m:ℝ)/Nat.totient q| ≤ (m:ℝ)/(840*Real.log (m:ℝ))

private theorem logT : 22 ≤ Real.log (8000000000:ℝ) := by
  rw [show (8000000000:ℝ) = 2^12*5^9 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  norm_num
  linarith [Real.log_two_gt_d9,Real.log_five_gt_d9]

private theorem logL : 34 ≤ Real.log (600000000000000:ℝ) := by
  rw [show (600000000000000:ℝ) = 2^15*3*5^14 by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow,Real.log_pow]
  norm_num
  linarith [Real.log_two_gt_d9,Real.log_three_gt_d9,Real.log_five_gt_d9]

private theorem logN (n : ℕ) (hn : 4000000000000000000 ≤ n) :
    42 ≤ Real.log (n:ℝ) := by
  have h : Real.log (4000000000000000000:ℝ) ≤ Real.log (n:ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  rw [show (4000000000000000000:ℝ) = 2^20*5^18 by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow,Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_gt_d9,Real.log_five_gt_d9]

private theorem log40 : 40 ≤ Real.log (400000000000000000:ℝ) := by
  rw [show (400000000000000000:ℝ) = 2^19*5^17 by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow,Real.log_pow]
  norm_num
  linarith [Real.log_two_gt_d9,Real.log_five_gt_d9]

private theorem logFive : 40 ≤ Real.log (500000000000000000:ℝ) := by
  rw [show (500000000000000000:ℝ) = 2^17*5^18 by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow,Real.log_pow]
  norm_num
  linarith [Real.log_two_gt_d9,Real.log_five_gt_d9]

private theorem Mbound : ∀ n : ℕ, 4000000000000000000 ≤ n →
    (40:ℝ)*(500000000000000000:ℝ)^2 ≤ (n:ℝ)^2 := by
  intro n hn
  have hnR : (4000000000000000000:ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (16000000000000000000000000000000000000:ℝ) ≤ (n:ℝ)^2 := by nlinarith [hnR]
  have he : (40:ℝ)*(500000000000000000:ℝ)^2 = 10000000000000000000000000000000000000 := by norm_num
  rw [he]; linarith [hn2]

private theorem Mlen : ∀ n : ℕ, 4000000000000000000 ≤ n → (500000000000000000:ℕ) ≤ n := by
  intro n hn; omega

private theorem prefixSum (n : ℕ) : (∑ m ∈ range n, (m:ℝ)) ≤ (n:ℝ)^2/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    nlinarith only [ih]

private theorem prefixBound (h : BMOR) (q a m : ℕ) (hq : 3 ≤ q) (hq' : q ≤ 105)
    (ha : a < q) (hc : Nat.Coprime a q) (hm : 8000000000 ≤ m)
    (t : ℝ) (ht : 0 < t) (htm : t ≤ Real.log (m:ℝ)) :
    |P q a m| ≤ (m:ℝ)/(840*t) := by
  apply (h q a m hq hq' ha hc hm).trans
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left htm (by norm_num))

private theorem piBound : Real.pi ≤ 22/7 := by
  linarith [Real.pi_lt_d4]

private theorem logM1 : 36 ≤ Real.log (5000000000000000:ℝ) := by
  rw [show (5000000000000000:ℝ) = 2^15*5^16 by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow,Real.log_pow]
  norm_num
  linarith [Real.log_two_gt_d9,Real.log_five_gt_d9]

private theorem logM2 : 38 ≤ Real.log (40000000000000000:ℝ) := by
  rw [show (40000000000000000:ℝ) = 2^18*5^16 by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow,Real.log_pow]
  norm_num
  linarith [Real.log_two_gt_d9,Real.log_five_gt_d9]

private theorem logM3 : 40 ≤ Real.log (250000000000000000:ℝ) := by
  rw [show (250000000000000000:ℝ) = 2^16*5^18 by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow,Real.log_pow]
  norm_num
  linarith [Real.log_two_gt_d9,Real.log_five_gt_d9]

private theorem logM4 : 42 ≤ Real.log (2000000000000000000:ℝ) := by
  rw [show (2000000000000000000:ℝ) = 2^19*5^18 by norm_num,
    Real.log_mul (by norm_num) (by norm_num),Real.log_pow,Real.log_pow]
  norm_num
  linarith [Real.log_two_gt_d9,Real.log_five_gt_d9]

private theorem sum_Ico_id_le (a b : ℕ) (h : a ≤ b) :
    (∑ m ∈ Finset.Ico a b, (m:ℝ)) ≤ ((b:ℝ)^2 - (a:ℝ)^2)/2 := by
  have hab : (a:ℝ) ≤ (b:ℝ) := by exact_mod_cast h
  have key : ∀ n : ℕ, (∑ m ∈ Finset.range n, (m:ℝ)) = (n:ℝ)*((n:ℝ)-1)/2 := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hb := key b; have ha := key a
  have hsplit := Finset.sum_range_add_sum_Ico (fun m : ℕ => (m:ℝ)) h
  rw [hb, ha] at hsplit
  nlinarith [hsplit, hab]

set_option maxHeartbeats 2000000 in
private theorem tailSplit (h : BMOR) (q a n L M1 M2 M3 M4 : ℕ)
    (hq : 3 ≤ q) (hq' : q ≤ 105) (ha : a < q) (hc : Nat.Coprime a q)
    (hn : 4000000000000000000 ≤ n)
    (hL1 : L ≤ M1) (h12 : M1 ≤ M2) (h23 : M2 ≤ M3) (h34 : M3 ≤ M4) (h4n : M4 ≤ n)
    (hLbig : 8000000000 ≤ L)
    (hlogL : 34 ≤ Real.log (L:ℝ)) (hlog1 : 36 ≤ Real.log (M1:ℝ))
    (hlog2 : 38 ≤ Real.log (M2:ℝ)) (hlog3 : 40 ≤ Real.log (M3:ℝ))
    (hlog4 : 42 ≤ Real.log (M4:ℝ))
    (hb1 : 640000*(M1:ℝ)^2 ≤ (n:ℝ)^2) (hb2 : 10000*(M2:ℝ)^2 ≤ (n:ℝ)^2)
    (hb3 : 256*(M3:ℝ)^2 ≤ (n:ℝ)^2) (hb4 : 4*(M4:ℝ)^2 ≤ (n:ℝ)^2) :
    (∑ m ∈ Ico L n, |P q a m|) ≤ (5/6)*(n:ℝ)^2/(2*(840*34)) := by
  have segBound : ∀ (aa bb tt : ℕ), aa ≤ bb → 0 < tt → (tt:ℝ) ≤ Real.log (aa:ℝ) → 8000000000 ≤ aa →
      (∑ m ∈ Ico aa bb, |P q a m|) ≤ ((bb:ℝ)^2-(aa:ℝ)^2)/(2*(840*(tt:ℝ))) := by
    intro aa bb tt hab ht hlog hbig
    have htr : (0:ℝ) < (tt:ℝ) := by exact_mod_cast ht
    have haa : (0:ℝ) < (aa:ℝ) := by exact_mod_cast (by omega : 0<aa)
    have hpt : ∀ m ∈ Finset.Ico aa bb, |P q a m| ≤ (m:ℝ)/(840*(tt:ℝ)) := by
      intro m hm
      have hma := (mem_Ico.mp hm).1
      have hlogm : (tt:ℝ) ≤ Real.log (m:ℝ) := hlog.trans (Real.log_le_log haa (by exact_mod_cast hma))
      exact prefixBound h q a m hq hq' ha hc (hbig.trans hma) (tt:ℝ) htr hlogm
    calc (∑ m ∈ Finset.Ico aa bb, |P q a m|)
        ≤ ∑ m ∈ Finset.Ico aa bb, (m:ℝ)/(840*(tt:ℝ)) := Finset.sum_le_sum hpt
      _ = (∑ m ∈ Finset.Ico aa bb, (m:ℝ))/(840*(tt:ℝ)) := by rw [sum_div]
      _ ≤ ((bb:ℝ)^2-(aa:ℝ)^2)/(2*(840*(tt:ℝ))) := by
          have hd := div_le_div_of_nonneg_right (sum_Ico_id_le aa bb hab)
            (show (0:ℝ) ≤ 840*(tt:ℝ) by positivity)
          calc (∑ m ∈ Finset.Ico aa bb, (m:ℝ))/(840*(tt:ℝ))
              ≤ ((bb:ℝ)^2-(aa:ℝ)^2)/2/(840*(tt:ℝ)) := hd
            _ = ((bb:ℝ)^2-(aa:ℝ)^2)/(2*(840*(tt:ℝ))) := by ring
  have h1 := segBound L M1 34 hL1 (by norm_num) hlogL hLbig
  have h2 := segBound M1 M2 36 h12 (by norm_num) hlog1 (le_trans hLbig hL1)
  have h3 := segBound M2 M3 38 h23 (by norm_num) hlog2 (le_trans hLbig (le_trans hL1 h12))
  have h4 := segBound M3 M4 40 h34 (by norm_num) hlog3 (le_trans hLbig (le_trans hL1 (le_trans h12 h23)))
  have h5 := segBound M4 n 42 h4n (by norm_num) hlog4 (le_trans hLbig (le_trans hL1 (le_trans h12 (le_trans h23 h34))))
  have hs1 : (∑ m ∈ Ico L n, |P q a m|) = (∑ m ∈ Ico L M1, |P q a m|) + (∑ m ∈ Ico M1 n, |P q a m|) :=
    (sum_Ico_consecutive _ hL1 (le_trans h12 (le_trans h23 (le_trans h34 h4n)))).symm
  have hs2 : (∑ m ∈ Ico M1 n, |P q a m|) = (∑ m ∈ Ico M1 M2, |P q a m|) + (∑ m ∈ Ico M2 n, |P q a m|) :=
    (sum_Ico_consecutive _ h12 (le_trans h23 (le_trans h34 h4n))).symm
  have hs3 : (∑ m ∈ Ico M2 n, |P q a m|) = (∑ m ∈ Ico M2 M3, |P q a m|) + (∑ m ∈ Ico M3 n, |P q a m|) :=
    (sum_Ico_consecutive _ h23 (le_trans h34 h4n)).symm
  have hs4 : (∑ m ∈ Ico M3 n, |P q a m|) = (∑ m ∈ Ico M3 M4, |P q a m|) + (∑ m ∈ Ico M4 n, |P q a m|) :=
    (sum_Ico_consecutive _ h34 h4n).symm
  rw [hs1, hs2, hs3, hs4]
  have hLn : (0:ℝ) ≤ (L:ℝ)^2 := sq_nonneg _
  nlinarith [h1, h2, h3, h4, h5, hb1, hb2, hb3, hb4, hLn]


set_option maxHeartbeats 2000000 in
private theorem threeRanges (h : BMOR) (q a n : ℕ) (β : ℝ)
    (hq : 3 ≤ q) (hq' : q ≤ 105) (ha : a < q) (hc : Nat.Coprime a q)
    (hn : 4000000000000000000 ≤ n) (hβ : |β| ≤ 140/(n:ℝ)) :
    ‖∑ k ∈ Icc 1 n, (((if k % q=a then vonMangoldt k else 0) -
      1/(Nat.totient q:ℝ):ℝ):ℂ)*E ((k:ℝ)*β)‖ ≤
      (n:ℝ)*(2/(10^9:ℝ)+1/(840*42)) +
        Real.pi* |β| *(5/6)*(n:ℝ)^2/(840*34) := by
  let T : ℕ := 8000000000
  let L : ℕ := 600000000000000
  let B := 2*Real.pi* |β|
  have hB : 0 ≤ B := by positivity
  have hnR : (4000000000000000000:ℝ) ≤ n := by exact_mod_cast hn
  have hβ' : |β| ≤ (140:ℝ)/4000000000000000000 :=
    hβ.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hnR)
  have hA := abelTwo q a n T β (by omega) (by dsimp [T]; omega)
  dsimp only at hA
  change ‖∑ k ∈ Icc 1 n, (((if k % q=a % q then vonMangoldt k else 0) -
      1/(Nat.totient q:ℝ):ℝ):ℂ)*E ((k:ℝ)*β)‖ ≤
      |P q a n| + B*(∑ m ∈ Ico 0 T, |P q a m|) +
        B*(∑ m ∈ Ico T n, |P q a m|) at hA
  have hmod : a % q = a := Nat.mod_eq_of_lt ha
  simp only [hmod] at hA
  have hEarly := earlyCost q a n β hq hq' ha hc hn hβ
  change B*(∑ m ∈ Ico 0 T, |P q a m|) ≤ (n:ℝ)/10^12 at hEarly
  have hEnd : |P q a n| ≤ (n:ℝ)/(840*42) :=
    prefixBound h q a n hq hq' ha hc (by omega) 42 (by norm_num) (logN n hn)
  have hmid : (∑ m ∈ Ico T L, |P q a m|) ≤ (L:ℝ)^2/(840*22) := by
    calc
      _ ≤ ∑ m ∈ Ico T L, (L:ℝ)/(840*22) := by
        apply sum_le_sum
        intro m hm
        have hmt := (mem_Ico.mp hm).1
        have hml := (mem_Ico.mp hm).2
        have hlog : 22 ≤ Real.log (m:ℝ) := logT.trans
          (Real.log_le_log (by norm_num) (by exact_mod_cast hmt))
        exact (prefixBound h q a m hq hq' ha hc hmt 22 (by norm_num) hlog).trans
          (div_le_div_of_nonneg_right (by exact_mod_cast hml.le) (by norm_num))
      _ = ((L-T:ℕ):ℝ)*((L:ℝ)/(840*22)) := by
        simp only [sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ _ := by
        have hlt : ((L-T:ℕ):ℝ) ≤ L := by exact_mod_cast Nat.sub_le L T
        calc
          _ ≤ (L:ℝ)*((L:ℝ)/(840*22)) := mul_le_mul_of_nonneg_right hlt (by positivity)
          _ = _ := by ring
  have hMidCost : B*(∑ m ∈ Ico T L, |P q a m|) ≤
      (n:ℝ)*(2/10^9-1/10^12) := by
    have hb : B ≤ 7*((140:ℝ)/4000000000000000000) := by
      dsimp only [B]
      exact mul_le_mul (by linarith [piBound] : 2*Real.pi ≤ 7) hβ'
        (abs_nonneg _) (by norm_num)
    calc
      _ ≤ 7*((140:ℝ)/4000000000000000000)*((L:ℝ)^2/(840*22)) :=
        mul_le_mul hb hmid (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ ≤ (4000000000000000000:ℝ)*(2/10^9-1/10^12) := by norm_num [L]
      _ ≤ _ := mul_le_mul_of_nonneg_right hnR (by norm_num)
  have htail : (∑ m ∈ Ico L n, |P q a m|) ≤ (5/6)*(n:ℝ)^2/(2*(840*34)) := by
    have hb1 : (640000:ℝ)*(5000000000000000:ℝ)^2 ≤ (n:ℝ)^2 := by
      have hfac : (640000:ℝ)*(5000000000000000:ℝ)^2 = ((800:ℝ)*5000000000000000)^2 := by ring
      rw [hfac]
      have h8 : (800:ℝ)*5000000000000000 = 4000000000000000000 := by norm_num
      rw [h8]
      exact pow_le_pow_left₀ (by norm_num) hnR 2
    have hb2 : (10000:ℝ)*(40000000000000000:ℝ)^2 ≤ (n:ℝ)^2 := by
      have hfac : (10000:ℝ)*(40000000000000000:ℝ)^2 = ((100:ℝ)*40000000000000000)^2 := by ring
      rw [hfac]
      have h8 : (100:ℝ)*40000000000000000 = 4000000000000000000 := by norm_num
      rw [h8]
      exact pow_le_pow_left₀ (by norm_num) hnR 2
    have hb3 : (256:ℝ)*(250000000000000000:ℝ)^2 ≤ (n:ℝ)^2 := by
      have hfac : (256:ℝ)*(250000000000000000:ℝ)^2 = ((16:ℝ)*250000000000000000)^2 := by ring
      rw [hfac]
      have h8 : (16:ℝ)*250000000000000000 = 4000000000000000000 := by norm_num
      rw [h8]
      exact pow_le_pow_left₀ (by norm_num) hnR 2
    have hb4 : (4:ℝ)*(2000000000000000000:ℝ)^2 ≤ (n:ℝ)^2 := by
      have hfac : (4:ℝ)*(2000000000000000000:ℝ)^2 = ((2:ℝ)*2000000000000000000)^2 := by ring
      rw [hfac]
      have h8 : (2:ℝ)*2000000000000000000 = 4000000000000000000 := by norm_num
      rw [h8]
      exact pow_le_pow_left₀ (by norm_num) hnR 2
    exact tailSplit h q a n L 5000000000000000 40000000000000000 250000000000000000 2000000000000000000 hq hq' ha hc hn
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
      (by show (34:ℝ) ≤ Real.log ((600000000000000:ℕ):ℝ); exact logL)
      logM1 logM2 logM3 logM4 hb1 hb2 hb3 hb4
  have hTailCost : B*(∑ m ∈ Ico L n, |P q a m|) ≤
      Real.pi* |β| *(5/6)*(n:ℝ)^2/(840*34) := by
    calc
      _ ≤ B*((5/6)*(n:ℝ)^2/(2*(840*34))) := mul_le_mul_of_nonneg_left htail hB
      _ = _ := by rw [show B = 2*Real.pi* |β| from rfl]; ring
  have hs : (∑ m ∈ Ico T L, |P q a m|) + (∑ m ∈ Ico L n, |P q a m|) =
      ∑ m ∈ Ico T n, |P q a m| :=
    sum_Ico_consecutive _ (by norm_num [T,L]) (by dsimp [L]; omega)
  rw [← hs, mul_add] at hA
  linarith only [hA,hEarly,hEnd,hMidCost,hTailCost]


private noncomputable def V (n : ℕ) (β : ℝ) : ℂ :=
  ∑ k ∈ Icc 1 n, E ((k:ℝ)*β)

private noncomputable def S (n : ℕ) (α : ℝ) : ℂ :=
  ∑ k ∈ Icc 1 n, (vonMangoldt k:ℂ)*E ((k:ℝ)*α)

private noncomputable def M (n q : ℕ) (β : ℝ) : ℂ :=
  ((moebius q:ℤ):ℂ)/(Nat.totient q:ℂ)*V n β

private def A (q : ℕ) : Finset ℕ := (range q).filter (fun a => Nat.Coprime a q)

private noncomputable def G (n p r : ℕ) (β : ℝ) : ℂ :=
  ∑ k ∈ (Icc 1 n).filter (fun k => k % p = r), (vonMangoldt k:ℂ)*E ((k:ℝ)*β)

private noncomputable def F (n p r : ℕ) (β : ℝ) : ℂ :=
  G n p r β - (if Nat.Coprime r p then V n β/(Nat.totient p:ℂ) else 0)

private noncomputable def B (n : ℕ) (β : ℝ) : ℝ :=
  (n:ℝ)*(2/(10^9:ℝ)+1/(840*42)) + Real.pi* |β| *(5/6)*(n:ℝ)^2/(840*34)

private noncomputable def δ (n : ℕ) : ℝ := (n:ℝ)/10^9

private noncomputable def c (q : ℕ) : ℝ := if q ≤ 2 then 2 else 1

private noncomputable def a (q : ℕ) : ℝ := c q/(840*42)+2/10^8

private noncomputable def d (q : ℕ) : ℝ := c q*105*22/(7*840*34*(q:ℝ))

private noncomputable def H (n q : ℕ) : ℝ := 105/((q:ℝ)*(n:ℝ))

private noncomputable def budget (q : ℕ) : ℝ :=
  210*(Nat.totient q:ℝ)*(a q^2+a q*d q+d q^2/3)

private theorem cardA (q : ℕ) : (A q).card = q.totient := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext x
  simp only [A,mem_filter,Nat.coprime_comm]

private theorem normE (t : ℝ) : ‖E t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem Eadd (x y : ℝ) : E (x+y) = E x * E y := by
  unfold E
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem Enat (n : ℕ) : E (n:ℝ) = 1 := by
  unfold E
  have he : (((2*Real.pi*(n:ℝ):ℝ):ℂ)*Complex.I) = (n:ℕ)*(2*Real.pi*Complex.I) := by
    push_cast
    ring
  rw [he,Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow]

private theorem phaseMod (p q a k : ℕ) (hp : 0 < p) (hq : 0 < q) (hd : q ∣ p) (β : ℝ) :
    E ((k:ℝ)*((a:ℝ)/q+β)) =
      E ((k:ℝ)*β)*E ((a:ℝ)*((k % p:ℕ):ℝ)/q) := by
  obtain ⟨j,hj⟩ := hd
  have hk : (k:ℝ) = (p:ℝ)*(k/p:ℕ)+(k % p:ℕ) := by
    exact_mod_cast (Nat.div_add_mod k p).symm
  have hq0 : (q:ℝ) ≠ 0 := by positivity
  have he : (k:ℝ)*((a:ℝ)/q+β) = (k:ℝ)*β+(a:ℝ)*((k % p:ℕ):ℝ)/q+
      ((a*j*(k/p):ℕ):ℝ) := by
    have hpc : (p:ℝ)=(q:ℝ)*j := by exact_mod_cast hj
    have hk' : (k:ℝ) = (q:ℝ)*j*(k/p:ℕ)+(k % p:ℕ) := by rw [hk,hpc]
    push_cast
    field_simp
    linear_combination (a:ℝ)*hk'
  rw [he,Eadd,Eadd,Enat,mul_one]

private theorem phaseGroup (n p q a : ℕ) (hp : 0 < p) (hq : 0 < q) (hd : q ∣ p) (β : ℝ) :
    S n ((a:ℝ)/q+β) = ∑ r ∈ range p, G n p r β * E ((a:ℝ)*(r:ℝ)/q) := by
  unfold S
  calc
    _ = ∑ k ∈ Icc 1 n, (vonMangoldt k:ℂ)*E ((k:ℝ)*β)*
        E ((a:ℝ)*((k % p:ℕ):ℝ)/q) := by
      apply sum_congr rfl
      intro k hk
      rw [phaseMod p q a k hp hq hd β]
      ring
    _ = ∑ r ∈ range p, ∑ k ∈ (Icc 1 n).filter (fun k => k % p=r),
        (vonMangoldt k:ℂ)*E ((k:ℝ)*β)*E ((a:ℝ)*((k % p:ℕ):ℝ)/q) :=
      (sum_fiberwise_of_maps_to (fun k _ => mem_range.mpr (Nat.mod_lt k hp)) _).symm
    _ = _ := by
      apply sum_congr rfl
      intro r hr
      rw [G,sum_mul]
      apply sum_congr rfl
      intro k hk
      rw [(mem_filter.mp hk).2]

private theorem unitError (h : BMOR) (n p r : ℕ) (β : ℝ)
    (hp : 3 ≤ p) (hp' : p ≤ 105) (hr : r < p) (hc : Nat.Coprime r p)
    (hn : 4000000000000000000 ≤ n) (hb : |β| ≤ 105/(n:ℝ)) :
    ‖F n p r β‖ ≤ B n β := by
  have hb140 : |β| ≤ 140/(n:ℝ) := hb.trans (by
    apply div_le_div_of_nonneg_right (by norm_num : (105:ℝ) ≤ 140); positivity)
  have h3 := threeRanges h p r n β hp hp' hr hc hn hb140
  have he : F n p r β =
      ∑ k ∈ Icc 1 n, (((if k % p=r then vonMangoldt k else 0) -
        1/(Nat.totient p:ℝ):ℝ):ℂ)*E ((k:ℝ)*β) := by
    unfold F G V
    rw [if_pos hc,Finset.sum_filter,Finset.sum_div,← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro k hk
    have hp0 : (p.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < p)).ne'
    by_cases hm : k % p=r
    · simp only [if_pos hm,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast]
      ring
    · simp only [if_neg hm,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_one,
        Complex.ofReal_natCast,Complex.ofReal_zero]
      ring
  rw [he]
  exact h3

private theorem logSmall (n : ℕ) (hn : 4000000000000000000 ≤ n) :
    106*Real.log (n:ℝ) ≤ δ n := by
  have hnR : (4000000000000000000:ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0:ℝ) < n := by linarith
  have hlog : Real.log (10^12:ℝ) ≤ 36 := by
    rw [Real.log_pow,Real.log_ten_eq]
    norm_num
    linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]
  have hs : Real.log ((n:ℝ)/10^12) ≤ (n:ℝ)/10^12-1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at hs
  unfold δ
  norm_num at hs hlog ⊢
  linarith only [hnR,hs,hlog]

private theorem nonunitError (n p r : ℕ) (β : ℝ)
    (hp : 1 ≤ p) (hp' : p ≤ 105) (hr : r < p) (hc : ¬Nat.Coprime r p)
    (hn : 4000000000000000000 ≤ n) :
    ‖F n p r β‖ ≤ δ n := by
  rw [F,if_neg hc,sub_zero]
  unfold G
  have hcard : p.primeFactors.card ≤ 106 := by
    have hs : p.primeFactors ⊆ range 106 := by
      intro z hz
      exact mem_range.mpr (by
        have hh := Nat.le_of_dvd (by omega : 0 < p) (Nat.dvd_of_mem_primeFactors hz)
        omega)
    simpa using card_le_card hs
  have hsub : (Icc 1 n).filter (fun k => k % p=r) ⊆
      (range (n+1)).filter (fun k => ¬Nat.Coprime k p) := by
    intro k hk
    obtain ⟨hkn,hkr⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp hkn).2; omega),?_⟩
    intro hcop
    apply hc
    rw [← hkr]
    change Nat.gcd (k % p) p = 1
    rw [← Nat.gcd_rec p k, Nat.gcd_comm]
    exact hcop.gcd_eq_one
  calc
    _ ≤ ∑ k ∈ (Icc 1 n).filter (fun k => k % p=r), ‖(vonMangoldt k:ℂ)*E ((k:ℝ)*β)‖ :=
      norm_sum_le _ _
    _ = ∑ k ∈ (Icc 1 n).filter (fun k => k % p=r), vonMangoldt k := by
      apply sum_congr rfl
      intro k hk
      rw [norm_mul,normE,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
    _ ≤ ∑ k ∈ (range (n+1)).filter (fun k => ¬Nat.Coprime k p), vonMangoldt k :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
    _ ≤ (p.primeFactors.card:ℝ)*Real.log (n:ℝ) := nonunitMass p n hp (by omega)
    _ ≤ 106*Real.log (n:ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by linarith [logN n hn])
    _ ≤ _ := logSmall n hn

private theorem mode (p q a : ℕ) (hp : 0 < p) (hq : 0 < q) (ha : a < q)
    (hc : Nat.Coprime a q) (h : p=q ∨ (p=4 ∧ q ≤ 2)) :
    (∑ r ∈ A p, E ((a:ℝ)*(r:ℝ)/q)) = ((moebius q:ℤ):ℂ)*(p.totient:ℂ)/(q.totient:ℂ) := by
  rcases h with hpq | ⟨rfl,hsmall⟩
  · subst p
    have he : ∀ r : ℕ, E ((a:ℝ)*(r:ℝ)/q) =
        Complex.exp (Complex.I*((2*Real.pi*(a:ℝ)*(r:ℝ)/(q:ℝ):ℝ):ℂ)) := by
      intro r
      unfold E
      congr 1
      push_cast
      ring
    simp_rw [he]
    change (∑ r ∈ (range q).filter (fun r => Nat.Coprime r q), _) = _
    rw [constantMode a q hq hc]
    have ht : (q.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
    field_simp
  · have hA4 : A 4 = ({1,3}:Finset ℕ) := by decide
    have hφ4 : Nat.totient 4=2 := by decide
    rw [hA4,hφ4,sum_pair (by decide : (1:ℕ)≠3)]
    have hEhalf : E (1/2) = -1 := by
      unfold E
      have he : (((2*Real.pi*(1/2):ℝ):ℂ)*Complex.I) = Real.pi*Complex.I := by push_cast; ring
      rw [he,Complex.exp_pi_mul_I]
    have hEthree : E (3/2) = -1 := by
      rw [show (3/2:ℝ)=1/2+1 by norm_num,Eadd,hEhalf,show E (1:ℝ)=1 from Enat 1,mul_one]
    interval_cases q
    · have ha0 : a=0 := by omega
      subst a
      have hμ : moebius 1 = 1 := by simp
      have hφ : Nat.totient 1 = 1 := by decide
      norm_num [E,hμ,hφ]
    · have ha1 : a=1 := by
        interval_cases a
        · norm_num at hc
        · rfl
      subst a
      have hμ : moebius 2 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_two
      have hφ : Nat.totient 2 = 1 := by decide
      norm_num [hμ,hφ,hEhalf,hEthree]

private theorem errorGroup (n p q a : ℕ) (β : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hd : q ∣ p) (ha : a < q) (hc : Nat.Coprime a q)
    (h : p=q ∨ (p=4 ∧ q ≤ 2)) :
    S n ((a:ℝ)/q+β)-M n q β = ∑ r ∈ range p, F n p r β*E ((a:ℝ)*(r:ℝ)/q) := by
  rw [phaseGroup n p q a hp hq hd β]
  have ht : (p.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hp).ne'
  have hu : (q.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  have he : (∑ r ∈ range p, (if Nat.Coprime r p then V n β/(p.totient:ℂ) else 0) *
      E ((a:ℝ)*(r:ℝ)/q)) = M n q β := by
    calc
      _ = ∑ r ∈ A p, (V n β/(p.totient:ℂ))*E ((a:ℝ)*(r:ℝ)/q) := by
        rw [A,sum_filter]
        apply sum_congr rfl
        intro r hr
        split_ifs <;> simp
      _ = (V n β/(p.totient:ℂ))*(∑ r ∈ A p, E ((a:ℝ)*(r:ℝ)/q)) := by rw [mul_sum]
      _ = _ := by rw [mode p q a hp hq ha hc h]; unfold M; field_simp <;> ring
  unfold F
  simp_rw [sub_mul]
  rw [sum_sub_distrib,he]

private theorem Blarge (n : ℕ) (β : ℝ) :
    100*δ n ≤ B n β := by
  unfold B δ
  have hn : (0:ℝ) ≤ n := by positivity
  have hp : 0 ≤ Real.pi* |β| *(n:ℝ)^2/(840*34) := by positivity
  linarith

private theorem affineCompare (n q : ℕ) (β : ℝ) (hn : 0 < n) (hq : 0 < q) :
    c q*B n β + (10-c q)*δ n ≤ (n:ℝ)*a q + c q*(55/21)* |β| *(n:ℝ)^2/(840*34) := by
  have hc : 0 ≤ c q := by unfold c; split_ifs <;> norm_num
  have hc2 : c q ≤ 2 := by unfold c; split_ifs <;> norm_num
  have hp78 : Real.pi*(5/6) ≤ (55/21) := by
    have := piBound; nlinarith
  have h := mul_le_mul_of_nonneg_right hp78
      (show 0 ≤ c q* |β| *(n:ℝ)^2/(840*34) by positivity)
  unfold B δ a
  nlinarith only [h, hc, hc2, hn]

private theorem energyPoint (h : BMOR) (n q : ℕ) (β : ℝ)
    (hn : 4000000000000000000 ≤ n) (hq : 1 ≤ q) (hq' : q ≤ 105) (hb : |β| ≤ 105/(n:ℝ)) :
    (∑ i ∈ A q, ‖S n ((i:ℝ)/q+β)-M n q β‖^2) ≤
      (q:ℝ)*(q.totient:ℝ)*((n:ℝ)*a q + c q*(55/21)* |β| *(n:ℝ)^2/(840*34))^2 := by
  have hnp : 0 < n := by omega
  have hqp : 0 < q := by omega
  have hnR : (0:ℝ) < n := by positivity
  have hqR : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hφ : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hqp
  have hβ : |β| ≤ 105/(n:ℝ) := hb
  have hδ : 0 ≤ δ n := by unfold δ; positivity
  have hB : 0 ≤ B n β := by linarith [Blarge n β]
  have hD : 0 ≤ B n β+9*δ n := by positivity
  by_cases hsmall : q ≤ 2
  · have hsum (i : ℕ) (hi : i ∈ A q) :
        ‖S n ((i:ℝ)/q+β)-M n q β‖ ≤ 2*B n β+8*δ n := by
      obtain ⟨hil,hic⟩ := mem_filter.mp hi
      have hq4 : q ∣ 4 := by interval_cases q <;> decide
      rw [errorGroup n 4 q i β (by decide) hqp hq4 (mem_range.mp hil) hic (Or.inr ⟨rfl,hsmall⟩)]
      have hterm (r : ℕ) (hr : r ∈ range 4) :
          ‖F n 4 r β*E ((i:ℝ)*(r:ℝ)/q)‖ ≤
            if Nat.Coprime r 4 then B n β else δ n := by
        rw [norm_mul,normE,mul_one]
        split_ifs with hc
        · exact unitError h n 4 r β (by decide) (by decide) (mem_range.mp hr) hc hn hβ
        · exact nonunitError n 4 r β (by decide) (by decide) (mem_range.mp hr) hc hn
      calc
        _ ≤ ∑ r ∈ range 4, ‖F n 4 r β*E ((i:ℝ)*(r:ℝ)/q)‖ := norm_sum_le _ _
        _ ≤ ∑ r ∈ range 4, if Nat.Coprime r 4 then B n β else δ n := sum_le_sum hterm
        _ = 2*B n β+2*δ n := by norm_num [sum_range_succ]; ring
        _ ≤ _ := by linarith
    have hh (i : ℕ) (hi : i ∈ A q) :
        ‖S n ((i:ℝ)/q+β)-M n q β‖ ≤
          (n:ℝ)*a q+c q*(55/21)* |β| *(n:ℝ)^2/(840*34) := by
      apply (hsum i hi).trans
      simpa [c,hsmall,show (10:ℝ)-2=8 by norm_num,show (10:ℝ)-1=9 by norm_num] using affineCompare n q β hnp hqp
    let W := (n:ℝ)*a q+c q*(55/21)* |β| *(n:ℝ)^2/(840*34)
    calc
      _ ≤ ∑ i ∈ A q, W^2 := sum_le_sum (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hh i hi) 2)
      _ = (q.totient:ℝ)*W^2 := by simp [cardA,nsmul_eq_mul]
      _ ≤ _ := by
        change _ ≤ (q:ℝ)*(q.totient:ℝ)*W^2
        have he := mul_le_mul_of_nonneg_right hqR (show 0 ≤ (q.totient:ℝ)*W^2 by positivity)
        linarith only [he]
  · have hq3 : 3 ≤ q := by omega
    have he (i : ℕ) (hi : i ∈ A q) :
        S n ((i:ℝ)/q+β)-M n q β =
          ∑ r ∈ range q, F n q r β*ph q i r :=
      errorGroup n q q i β hqp hqp dvd_rfl (mem_range.mp (mem_filter.mp hi).1)
        (mem_filter.mp hi).2 (Or.inl rfl)
    have hsum : (∑ r ∈ range q, ‖F n q r β‖^2) ≤
        (q.totient:ℝ)*(B n β)^2 + (q:ℝ)*(δ n)^2 := by
      calc
        _ ≤ ∑ r ∈ range q, ((if Nat.Coprime r q then (B n β)^2 else 0)+(δ n)^2) := by
          apply sum_le_sum
          intro r hr
          by_cases hc : Nat.Coprime r q
          · rw [if_pos hc]
            exact (pow_le_pow_left₀ (norm_nonneg _) (unitError h n q r β hq3 hq' (mem_range.mp hr) hc hn hβ) 2).trans
              (le_add_of_nonneg_right (sq_nonneg _))
          · rw [if_neg hc,zero_add]
            exact pow_le_pow_left₀ (norm_nonneg _) (nonunitError n q r β hq hq' (mem_range.mp hr) hc hn) 2
        _ = _ := by
          rw [sum_add_distrib, ← sum_filter]
          change (∑ r ∈ A q, (B n β)^2) + (∑ r ∈ range q, (δ n)^2) = _
          rw [sum_const, sum_const, cardA, card_range, nsmul_eq_mul, nsmul_eq_mul]
    have hbudget : (q.totient:ℝ)*(B n β)^2+(q:ℝ)*(δ n)^2 ≤
        (q.totient:ℝ)*(B n β+9*δ n)^2 := by
      have hq105 : (q:ℝ) ≤ 105 := by exact_mod_cast hq'
      have h0 := mul_le_mul_of_nonneg_right hq105 (sq_nonneg (δ n))
      have h1 := mul_le_mul_of_nonneg_right (Blarge n β) hδ
      have h2 : (105:ℝ)*(δ n)^2 ≤ (B n β+9*δ n)^2-(B n β)^2 := by
        nlinarith only [h1,sq_nonneg (δ n)]
      have h3 := mul_le_mul_of_nonneg_right hφ (show 0 ≤ (B n β+9*δ n)^2-(B n β)^2 by linarith [h2,sq_nonneg (δ n)])
      nlinarith only [h0,h2,h3]
    have hcomp : B n β+9*δ n ≤ (n:ℝ)*a q+c q*(55/21)* |β| *(n:ℝ)^2/(840*34) := by
      simpa [c,hsmall,show (10:ℝ)-1=9 by norm_num] using affineCompare n q β hnp hqp
    calc
      _ = ∑ i ∈ A q, ‖∑ r ∈ range q, F n q r β*ph q i r‖^2 := by
        apply sum_congr rfl
        intro i hi
        rw [he i hi]
      _ ≤ ∑ i ∈ range q, ‖∑ r ∈ range q, F n q r β*ph q i r‖^2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
      _ = (q:ℝ)*∑ r ∈ range q, ‖F n q r β‖^2 := parseval_range q _
      _ ≤ (q:ℝ)*((q.totient:ℝ)*(B n β+9*δ n)^2) :=
        mul_le_mul_of_nonneg_left (hsum.trans hbudget) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD hcomp 2) (by positivity)


private theorem polyIntegral (X Y l u : ℝ) :
    (∫ t in l..u, (X+Y*t)^2) =
      (u-l)*X^2+X*Y*(u^2-l^2)+Y^2*(u^3-l^3)/3 := by
  have he : (fun t : ℝ => (X+Y*t)^2) =
      fun t => X^2+(2*X*Y)*t+Y^2*t^2 := by
    funext t
    ring
  rw [he,intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,integral_id,integral_pow]
  simp only [smul_eq_mul]
  norm_num
  ring

private theorem absIntegral (X Y h : ℝ) (hh : 0 ≤ h) :
    (∫ t in -h..h, (X+Y* |t|)^2) =
      2*h*(X^2+X*Y*h+Y^2*h^2/3) := by
  have hneg : (∫ t in -h..0, (X+Y* |t|)^2) =
      ∫ t in -h..0, (X+(-Y)*t)^2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith : -h ≤ 0)] at ht
    dsimp only
    rw [abs_of_nonpos ht.2]
    ring
  have hpos : (∫ t in 0..h, (X+Y* |t|)^2) =
      ∫ t in 0..h, (X+Y*t)^2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hh] at ht
    dsimp only
    rw [abs_of_nonneg ht.1]
  have hf : Continuous (fun t : ℝ => (X+Y* |t|)^2) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-h) 0)
    (hf.intervalIntegrable 0 h),hneg,hpos,polyIntegral,polyIntegral]
  ring


/- ===== Collar geometry layer ===== -/

private def arcsG (n : ℕ) (w : ℝ) : Set ℝ :=
  {t : ℝ | ∃ (q a : ℕ) (z : ℤ), 1≤q ∧ q≤105 ∧ a<q ∧ Nat.Coprime a q ∧
    |t-((a:ℝ)/q+(z:ℝ))| ≤ w/((q:ℝ)*(n:ℝ))}

private def collarG (n : ℕ) : Set ℝ := (Set.Icc (0:ℝ) 1 \ arcsG n 105) ∩ arcsG n 140

private def BAnn (n q : ℕ) : Set ℝ :=
  {β : ℝ | 105/((q:ℝ)*(n:ℝ)) < |β| ∧ |β| ≤ 140/((q:ℝ)*(n:ℝ))}

private def UAnn (n q a : ℕ) (z : ℤ) : Set ℝ :=
  {t : ℝ | t - ((a:ℝ)/q+(z:ℝ)) ∈ BAnn n q}

private theorem measurable_abs : Measurable (fun β : ℝ => |β|) := continuous_abs.measurable

private theorem measurable_arcsG (n : ℕ) (w : ℝ) : MeasurableSet (arcsG n w) := by
  have h : arcsG n w = ⋃ (q : ℕ), ⋃ (a : ℕ), ⋃ (z : ℤ),
      ({t : ℝ | 1≤q ∧ q≤105 ∧ a<q ∧ Nat.Coprime a q} ∩
        {t : ℝ | |t-((a:ℝ)/q+(z:ℝ))| ≤ w/((q:ℝ)*(n:ℝ))}) := by
    ext t
    simp only [arcsG, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨q,a,z,h1,h2,h3,h4,h5⟩
      exact ⟨q,a,z,⟨h1,h2,h3,h4⟩,h5⟩
    · rintro ⟨q,a,z,⟨h1,h2,h3,h4⟩,h5⟩
      exact ⟨q,a,z,h1,h2,h3,h4,h5⟩
  rw [h]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun z => ?_
  exact (MeasurableSet.const _).inter
    (measurableSet_le (by fun_prop : Measurable (fun t : ℝ => |t-((a:ℝ)/q+(z:ℝ))|))
      measurable_const)

private theorem measurable_collarG (n : ℕ) : MeasurableSet (collarG n) :=
  (measurableSet_Icc.diff (measurable_arcsG n 105)).inter (measurable_arcsG n 140)

private theorem measurable_BAnn (n q : ℕ) : MeasurableSet (BAnn n q) := by
  have h : BAnn n q
      = {β : ℝ | 105/((q:ℝ)*(n:ℝ)) < |β|} ∩ {β : ℝ | |β| ≤ 140/((q:ℝ)*(n:ℝ))} := by
    ext β; simp [BAnn, Set.mem_inter_iff]
  rw [h]
  exact (measurableSet_lt measurable_const measurable_abs).inter
    (measurableSet_le measurable_abs measurable_const)

private theorem collar_subset_union (n : ℕ) :
    collarG n ⊆ ⋃ (q : ℕ), ⋃ (a : ℕ), ⋃ (z : ℤ), UAnn n q a z := by
  intro t ht
  obtain ⟨ht1, ht140⟩ := ht
  obtain ⟨q,a,z,h1,h2,h3,h4,h5⟩ := ht140
  have hgt : 105/((q:ℝ)*(n:ℝ)) < |t-((a:ℝ)/q+(z:ℝ))| := by
    by_contra hle
    push_neg at hle
    exact ht1.2 ⟨q,a,z,h1,h2,h3,h4,hle⟩
  exact Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨z, ⟨hgt, h5⟩⟩⟩⟩


private noncomputable def eAnn (q : ℕ) : ℝ := c q*(55/21)/(840*34*(q:ℝ))

private noncomputable def budgetAnn (q : ℕ) : ℝ :=
  2*(q.totient:ℝ)*(35*(a q)^2 + 8575*(a q)*(eAnn q) + 1586375*(eAnn q)^2/3)

set_option maxHeartbeats 1000000 in
private theorem annulus_budget (n q : ℕ) (hn : 0 < n) (hq : 0 < q) :
    2*((q:ℝ)*(q.totient:ℝ))*
      ((140/((q:ℝ)*(n:ℝ))-105/((q:ℝ)*(n:ℝ)))*((n:ℝ)*a q)^2
       + ((n:ℝ)*a q)*(c q*(55/21)*(n:ℝ)^2/(840*34))*((140/((q:ℝ)*(n:ℝ)))^2-(105/((q:ℝ)*(n:ℝ)))^2)
       + (c q*(55/21)*(n:ℝ)^2/(840*34))^2*((140/((q:ℝ)*(n:ℝ)))^3-(105/((q:ℝ)*(n:ℝ)))^3)/3)
    = (n:ℝ)*budgetAnn q := by
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hq)
  unfold budgetAnn eAnn
  field_simp
  ring



/- ===== Periodicity over integers ===== -/
private theorem E_int (m : ℤ) : E ((m:ℝ)) = 1 := by
  unfold E
  have he : (((2*Real.pi*(m:ℝ):ℝ):ℂ)*Complex.I) = (m:ℂ)*(2*Real.pi*Complex.I) := by push_cast; ring
  rw [he, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

private theorem S_period (n : ℕ) (t : ℝ) (z : ℤ) : S n (t + (z:ℝ)) = S n t := by
  unfold S
  apply Finset.sum_congr rfl
  intro k hk
  have h1 : (((k:ℤ)*z : ℤ):ℝ) = (k:ℝ)*(z:ℝ) := by push_cast; ring
  have harg : (k:ℝ)*(t+(z:ℝ)) = (k:ℝ)*t + (((k:ℤ)*z : ℤ):ℝ) := by
    rw [mul_add, h1]
  rw [harg, Eadd, E_int ((k:ℤ)*z), mul_one]

private theorem S_period_norm (n : ℕ) (t : ℝ) (z : ℤ) :
    ‖S n (t + (z:ℝ))‖ = ‖S n t‖ := by rw [S_period]

/- ===== Annulus-restricted energy bound ===== -/


set_option maxHeartbeats 2000000 in
private theorem energyIntegralAnnulus (h : BMOR) (n q : ℕ)
    (hn : 4000000000000000000 ≤ n) (hq : 2 ≤ q) (hq' : q ≤ 105) :
    (∑ i ∈ A q, ((∫ β in (105/((q:ℝ)*(n:ℝ)))..(140/((q:ℝ)*(n:ℝ))), ‖S n ((i:ℝ)/q+β)-M n q β‖^2)
        + (∫ β in -(140/((q:ℝ)*(n:ℝ)))..-(105/((q:ℝ)*(n:ℝ))), ‖S n ((i:ℝ)/q+β)-M n q β‖^2)))
    ≤ (n:ℝ)*budgetAnn q := by
  have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hq1 : (2:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
  set b1 : ℝ := 105/((q:ℝ)*(n:ℝ)) with hb1def
  set b2 : ℝ := 140/((q:ℝ)*(n:ℝ)) with hb2def
  have hb1 : 0 < b1 := by rw [hb1def]; positivity
  have hb2 : b1 ≤ b2 := by
    rw [hb1def, hb2def]; apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hle105 : b2 ≤ 105/(n:ℝ) := by
    rw [hb2def, div_le_div_iff₀ (by positivity) hn0]; nlinarith [hq1, hn0.le]
  set X : ℝ := (n:ℝ)*a q with hXdef
  set Y : ℝ := c q*(55/21)*(n:ℝ)^2/(840*34) with hYdef
  have hcontg (i : ℕ) : Continuous (fun β : ℝ => ‖S n ((i:ℝ)/q+β)-M n q β‖^2) := by
    unfold S M V E; fun_prop
  have hsum : Continuous (fun β : ℝ => ∑ i ∈ A q, ‖S n ((i:ℝ)/q+β)-M n q β‖^2) := by
    unfold S M V E; fun_prop
  have hp1 : Continuous (fun β : ℝ => ((q:ℝ)*(q.totient:ℝ))*(X+Y*β)^2) := by fun_prop
  have hp2 : Continuous (fun β : ℝ => ((q:ℝ)*(q.totient:ℝ))*(X+(-Y)*β)^2) := by fun_prop
  have hpt1 : ∀ β ∈ Set.Icc b1 b2,
      (∑ i ∈ A q, ‖S n ((i:ℝ)/q+β)-M n q β‖^2) ≤ ((q:ℝ)*(q.totient:ℝ))*(X+Y*β)^2 := by
    intro β hβ
    have habs : |β| = β := abs_of_nonneg (le_trans hb1.le hβ.1)
    have hb : |β| ≤ 105/(n:ℝ) := by rw [habs]; exact le_trans hβ.2 hle105
    have he := energyPoint h n q β hn (show 1≤q by omega) hq' hb
    have hc : ((n:ℝ)*a q + c q*(55/21) * |β| * (n:ℝ)^2/(840*34)) = (X+Y*β) := by
      rw [habs, hXdef, hYdef]; ring
    exact le_trans he (le_of_eq (by rw [hc]))
  have hpt2 : ∀ β ∈ Set.Icc (-b2) (-b1),
      (∑ i ∈ A q, ‖S n ((i:ℝ)/q+β)-M n q β‖^2) ≤ ((q:ℝ)*(q.totient:ℝ))*(X+(-Y)*β)^2 := by
    intro β hβ
    have hβle : β ≤ 0 := le_trans hβ.2 (by linarith)
    have habs : |β| = -β := abs_of_nonpos hβle
    have hb : |β| ≤ 105/(n:ℝ) := by rw [habs]; exact le_trans (by linarith [hβ.1]) hle105
    have he := energyPoint h n q β hn (show 1≤q by omega) hq' hb
    have hc : ((n:ℝ)*a q + c q*(55/21) * |β| * (n:ℝ)^2/(840*34)) = (X+(-Y)*β) := by
      rw [habs, hXdef, hYdef]; ring
    exact le_trans he (le_of_eq (by rw [hc]))
  have s1 : (∑ i ∈ A q, ∫ β in b1..b2, ‖S n ((i:ℝ)/q+β)-M n q β‖^2)
      = ∫ β in b1..b2, ∑ i ∈ A q, ‖S n ((i:ℝ)/q+β)-M n q β‖^2 :=
    (intervalIntegral.integral_finsetSum (fun i _ => (hcontg i).intervalIntegrable b1 b2)).symm
  have s2 : (∑ i ∈ A q, ∫ β in -b2..-b1, ‖S n ((i:ℝ)/q+β)-M n q β‖^2)
      = ∫ β in -b2..-b1, ∑ i ∈ A q, ‖S n ((i:ℝ)/q+β)-M n q β‖^2 :=
    (intervalIntegral.integral_finsetSum (fun i _ => (hcontg i).intervalIntegrable (-b2) (-b1))).symm
  have e1 : (∫ β in b1..b2, ∑ i ∈ A q, ‖S n ((i:ℝ)/q+β)-M n q β‖^2)
      ≤ ((q:ℝ)*(q.totient:ℝ))*((b2-b1)*X^2+X*Y*(b2^2-b1^2)+Y^2*(b2^3-b1^3)/3) := by
    have hm : (∫ β in b1..b2, ∑ i ∈ A q, ‖S n ((i:ℝ)/q+β)-M n q β‖^2)
        ≤ ∫ β in b1..b2, ((q:ℝ)*(q.totient:ℝ))*(X+Y*β)^2 := by
      apply intervalIntegral.integral_mono_on hb2 (hsum.intervalIntegrable _ _) (hp1.intervalIntegrable _ _)
      intro β hβ; exact hpt1 β hβ
    calc (∫ β in b1..b2, ∑ i ∈ A q, ‖S n ((i:ℝ)/q+β)-M n q β‖^2)
        ≤ ∫ β in b1..b2, ((q:ℝ)*(q.totient:ℝ))*(X+Y*β)^2 := hm
      _ = ((q:ℝ)*(q.totient:ℝ)) * ∫ β in b1..b2, (X+Y*β)^2 := by
          rw [intervalIntegral.integral_const_mul]
      _ = ((q:ℝ)*(q.totient:ℝ))*((b2-b1)*X^2+X*Y*(b2^2-b1^2)+Y^2*(b2^3-b1^3)/3) := by
          rw [polyIntegral X Y b1 b2]
  have e2 : (∫ β in -b2..-b1, ∑ i ∈ A q, ‖S n ((i:ℝ)/q+β)-M n q β‖^2)
      ≤ ((q:ℝ)*(q.totient:ℝ))*(((-b1)-(-b2))*X^2+X*(-Y)*((-b1)^2-(-b2)^2)+(-Y)^2*((-b1)^3-(-b2)^3)/3) := by
    have hm : (∫ β in -b2..-b1, ∑ i ∈ A q, ‖S n ((i:ℝ)/q+β)-M n q β‖^2)
        ≤ ∫ β in -b2..-b1, ((q:ℝ)*(q.totient:ℝ))*(X+(-Y)*β)^2 := by
      apply intervalIntegral.integral_mono_on (by linarith) (hsum.intervalIntegrable _ _) (hp2.intervalIntegrable _ _)
      intro β hβ; exact hpt2 β hβ
    calc (∫ β in -b2..-b1, ∑ i ∈ A q, ‖S n ((i:ℝ)/q+β)-M n q β‖^2)
        ≤ ∫ β in -b2..-b1, ((q:ℝ)*(q.totient:ℝ))*(X+(-Y)*β)^2 := hm
      _ = ((q:ℝ)*(q.totient:ℝ)) * ∫ β in -b2..-b1, (X+(-Y)*β)^2 := by
          rw [intervalIntegral.integral_const_mul]
      _ = ((q:ℝ)*(q.totient:ℝ))*(((-b1)-(-b2))*X^2+X*(-Y)*((-b1)^2-(-b2)^2)+(-Y)^2*((-b1)^3-(-b2)^3)/3) := by
          rw [polyIntegral X (-Y) (-b2) (-b1)]
  have hPeq : ((-b1)-(-b2))*X^2+X*(-Y)*((-b1)^2-(-b2)^2)+(-Y)^2*((-b1)^3-(-b2)^3)/3
      = (b2-b1)*X^2+X*Y*(b2^2-b1^2)+Y^2*(b2^3-b1^3)/3 := by ring
  have hPval : (b2-b1)*X^2+X*Y*(b2^2-b1^2)+Y^2*(b2^3-b1^3)/3
      = ((140/((q:ℝ)*(n:ℝ))-105/((q:ℝ)*(n:ℝ)))*((n:ℝ)*a q)^2
         + ((n:ℝ)*a q)*(c q*(55/21)*(n:ℝ)^2/(840*34))*((140/((q:ℝ)*(n:ℝ)))^2-(105/((q:ℝ)*(n:ℝ)))^2)
         + (c q*(55/21)*(n:ℝ)^2/(840*34))^2*((140/((q:ℝ)*(n:ℝ)))^3-(105/((q:ℝ)*(n:ℝ)))^3)/3) := by
    rw [hb1def, hb2def, hXdef, hYdef]
  rw [Finset.sum_add_distrib, s1, s2]
  calc (∫ β in b1..b2, ∑ i ∈ A q, ‖S n ((i:ℝ)/q+β)-M n q β‖^2)
        + (∫ β in -b2..-b1, ∑ i ∈ A q, ‖S n ((i:ℝ)/q+β)-M n q β‖^2)
      ≤ ((q:ℝ)*(q.totient:ℝ))*((b2-b1)*X^2+X*Y*(b2^2-b1^2)+Y^2*(b2^3-b1^3)/3)
        + ((q:ℝ)*(q.totient:ℝ))*(((-b1)-(-b2))*X^2+X*(-Y)*((-b1)^2-(-b2)^2)+(-Y)^2*((-b1)^3-(-b2)^3)/3) := add_le_add e1 e2
    _ = 2*((q:ℝ)*(q.totient:ℝ))*((b2-b1)*X^2+X*Y*(b2^2-b1^2)+Y^2*(b2^3-b1^3)/3) := by rw [hPeq]; ring
    _ = (n:ℝ)*budgetAnn q := by rw [hPval]; exact annulus_budget n q (by omega) (by omega)


noncomputable def bA (q : ℕ) : ℝ := (if q ≤ 2 then 2 else 1) / (840 * 42) + 2 / 10 ^ 8
noncomputable def bE (q : ℕ) : ℝ := (if q ≤ 2 then 2 else 1) * (55 / 21) / (840 * 34 * (q : ℝ))
noncomputable def budgetT (q : ℕ) : ℝ :=
  2 * (q.totient : ℝ) * (35 * (bA q) ^ 2 + 8575 * (bA q) * (bE q) + 1586375 * (bE q) ^ 2 / 3)

lemma tot_1 : Nat.totient 1 = 1 := by decide
lemma tot_2 : Nat.totient 2 = 1 := by decide
lemma tot_3 : Nat.totient 3 = 2 := by decide
lemma tot_4 : Nat.totient 4 = 2 := by decide
lemma tot_5 : Nat.totient 5 = 4 := by decide
lemma tot_6 : Nat.totient 6 = 2 := by decide
lemma tot_7 : Nat.totient 7 = 6 := by decide
lemma tot_8 : Nat.totient 8 = 4 := by decide
lemma tot_9 : Nat.totient 9 = 6 := by decide
lemma tot_10 : Nat.totient 10 = 4 := by decide
lemma tot_11 : Nat.totient 11 = 10 := by decide
lemma tot_12 : Nat.totient 12 = 4 := by decide
lemma tot_13 : Nat.totient 13 = 12 := by decide
lemma tot_14 : Nat.totient 14 = 6 := by decide
lemma tot_15 : Nat.totient 15 = 8 := by decide
lemma tot_16 : Nat.totient 16 = 8 := by decide
lemma tot_17 : Nat.totient 17 = 16 := by decide
lemma tot_18 : Nat.totient 18 = 6 := by decide
lemma tot_19 : Nat.totient 19 = 18 := by decide
lemma tot_20 : Nat.totient 20 = 8 := by decide
lemma tot_21 : Nat.totient 21 = 12 := by decide
lemma tot_22 : Nat.totient 22 = 10 := by decide
lemma tot_23 : Nat.totient 23 = 22 := by decide
lemma tot_24 : Nat.totient 24 = 8 := by decide
lemma tot_25 : Nat.totient 25 = 20 := by decide
lemma tot_26 : Nat.totient 26 = 12 := by decide
lemma tot_27 : Nat.totient 27 = 18 := by decide
lemma tot_28 : Nat.totient 28 = 12 := by decide
lemma tot_29 : Nat.totient 29 = 28 := by decide
lemma tot_30 : Nat.totient 30 = 8 := by decide
lemma tot_31 : Nat.totient 31 = 30 := by decide
lemma tot_32 : Nat.totient 32 = 16 := by decide
lemma tot_33 : Nat.totient 33 = 20 := by decide
lemma tot_34 : Nat.totient 34 = 16 := by decide
lemma tot_35 : Nat.totient 35 = 24 := by decide
lemma tot_36 : Nat.totient 36 = 12 := by decide
lemma tot_37 : Nat.totient 37 = 36 := by decide
lemma tot_38 : Nat.totient 38 = 18 := by decide
lemma tot_39 : Nat.totient 39 = 24 := by decide
lemma tot_40 : Nat.totient 40 = 16 := by decide
lemma tot_41 : Nat.totient 41 = 40 := by decide
lemma tot_42 : Nat.totient 42 = 12 := by decide
lemma tot_43 : Nat.totient 43 = 42 := by decide
lemma tot_44 : Nat.totient 44 = 20 := by decide
lemma tot_45 : Nat.totient 45 = 24 := by decide
lemma tot_46 : Nat.totient 46 = 22 := by decide
lemma tot_47 : Nat.totient 47 = 46 := by decide
lemma tot_48 : Nat.totient 48 = 16 := by decide
lemma tot_49 : Nat.totient 49 = 42 := by decide
lemma tot_50 : Nat.totient 50 = 20 := by decide
lemma tot_51 : Nat.totient 51 = 32 := by decide
lemma tot_52 : Nat.totient 52 = 24 := by decide
lemma tot_53 : Nat.totient 53 = 52 := by decide
lemma tot_54 : Nat.totient 54 = 18 := by decide
lemma tot_55 : Nat.totient 55 = 40 := by decide
lemma tot_56 : Nat.totient 56 = 24 := by decide
lemma tot_57 : Nat.totient 57 = 36 := by decide
lemma tot_58 : Nat.totient 58 = 28 := by decide
lemma tot_59 : Nat.totient 59 = 58 := by decide
lemma tot_60 : Nat.totient 60 = 16 := by decide
lemma tot_61 : Nat.totient 61 = 60 := by decide
lemma tot_62 : Nat.totient 62 = 30 := by decide
lemma tot_63 : Nat.totient 63 = 36 := by decide
lemma tot_64 : Nat.totient 64 = 32 := by decide
lemma tot_65 : Nat.totient 65 = 48 := by decide
lemma tot_66 : Nat.totient 66 = 20 := by decide
lemma tot_67 : Nat.totient 67 = 66 := by decide
lemma tot_68 : Nat.totient 68 = 32 := by decide
lemma tot_69 : Nat.totient 69 = 44 := by decide
lemma tot_70 : Nat.totient 70 = 24 := by decide
lemma tot_71 : Nat.totient 71 = 70 := by decide
lemma tot_72 : Nat.totient 72 = 24 := by decide
lemma tot_73 : Nat.totient 73 = 72 := by decide
lemma tot_74 : Nat.totient 74 = 36 := by decide
lemma tot_75 : Nat.totient 75 = 40 := by decide
lemma tot_76 : Nat.totient 76 = 36 := by decide
lemma tot_77 : Nat.totient 77 = 60 := by decide
lemma tot_78 : Nat.totient 78 = 24 := by decide
lemma tot_79 : Nat.totient 79 = 78 := by decide
lemma tot_80 : Nat.totient 80 = 32 := by decide
lemma tot_81 : Nat.totient 81 = 54 := by decide
lemma tot_82 : Nat.totient 82 = 40 := by decide
lemma tot_83 : Nat.totient 83 = 82 := by decide
lemma tot_84 : Nat.totient 84 = 24 := by decide
lemma tot_85 : Nat.totient 85 = 64 := by decide
lemma tot_86 : Nat.totient 86 = 42 := by decide
lemma tot_87 : Nat.totient 87 = 56 := by decide
lemma tot_88 : Nat.totient 88 = 40 := by decide
lemma tot_89 : Nat.totient 89 = 88 := by decide
lemma tot_90 : Nat.totient 90 = 24 := by decide
lemma tot_91 : Nat.totient 91 = 72 := by decide
lemma tot_92 : Nat.totient 92 = 44 := by decide
lemma tot_93 : Nat.totient 93 = 60 := by decide
lemma tot_94 : Nat.totient 94 = 46 := by decide
lemma tot_95 : Nat.totient 95 = 72 := by decide
lemma tot_96 : Nat.totient 96 = 32 := by decide
lemma tot_97 : Nat.totient 97 = 96 := by decide
lemma tot_98 : Nat.totient 98 = 42 := by decide
lemma tot_99 : Nat.totient 99 = 60 := by decide
lemma tot_100 : Nat.totient 100 = 40 := by decide
lemma tot_101 : Nat.totient 101 = 100 := by decide
lemma tot_102 : Nat.totient 102 = 32 := by decide
lemma tot_103 : Nat.totient 103 = 102 := by decide
lemma tot_104 : Nat.totient 104 = 48 := by decide
lemma tot_105 : Nat.totient 105 = 48 := by decide

theorem budget_table_strong : ∑ q ∈ Finset.Icc 1 105, budgetT q ≤ 17 / 250 := by
  norm_num [budgetT, bA, bE, Finset.sum_Icc_succ_top, tot_1, tot_2, tot_3, tot_4, tot_5, tot_6, tot_7, tot_8, tot_9, tot_10, tot_11, tot_12, tot_13, tot_14, tot_15, tot_16, tot_17, tot_18, tot_19, tot_20, tot_21, tot_22, tot_23, tot_24, tot_25, tot_26, tot_27, tot_28, tot_29, tot_30, tot_31, tot_32, tot_33, tot_34, tot_35, tot_36, tot_37, tot_38, tot_39, tot_40, tot_41, tot_42, tot_43, tot_44, tot_45, tot_46, tot_47, tot_48, tot_49, tot_50, tot_51, tot_52, tot_53, tot_54, tot_55, tot_56, tot_57, tot_58, tot_59, tot_60, tot_61, tot_62, tot_63, tot_64, tot_65, tot_66, tot_67, tot_68, tot_69, tot_70, tot_71, tot_72, tot_73, tot_74, tot_75, tot_76, tot_77, tot_78, tot_79, tot_80, tot_81, tot_82, tot_83, tot_84, tot_85, tot_86, tot_87, tot_88, tot_89, tot_90, tot_91, tot_92, tot_93, tot_94, tot_95, tot_96, tot_97, tot_98, tot_99, tot_100, tot_101, tot_102, tot_103, tot_104, tot_105]

theorem budget_table : ∑ q ∈ Finset.Icc 1 105, budgetT q ≤ 7 / 100 := by
  linarith [budget_table_strong]

private theorem Ec_budget_le (q : ℕ) (hq : q ∈ Finset.Icc 1 105) : budgetAnn q = budgetT q := by
  simp [budgetAnn, budgetT, a, eAnn, c, bA, bE]
private theorem Ec_sum_le : (∑ q ∈ Finset.Icc 1 105, budgetAnn q) ≤ 17 / 250 := by
  rw [Finset.sum_congr rfl Ec_budget_le]
  exact budget_table_strong


private theorem final_arith :
    (17/250:ℝ) + 2*Real.sqrt ((17/250:ℝ)*(431/10000:ℝ)) + 431/10000 < 9/40 := by
  have hnn : (0:ℝ) ≤ (17/250:ℝ)*(431/10000:ℝ) := by norm_num
  have hab : Real.sqrt ((17/250:ℝ)*(431/10000:ℝ)) ≤ ((17/250:ℝ)+(431/10000:ℝ))/2 := by
    have hsq : (Real.sqrt ((17/250:ℝ)*(431/10000:ℝ)))^2 ≤ (((17/250:ℝ)+(431/10000:ℝ))/2)^2 := by
      rw [Real.sq_sqrt hnn]
      nlinarith [sq_nonneg ((17/250:ℝ)-(431/10000:ℝ))]
    have hb0 : (0:ℝ) ≤ ((17/250:ℝ)+(431/10000:ℝ))/2 := by norm_num
    nlinarith [hsq, Real.sqrt_nonneg ((17/250:ℝ)*(431/10000:ℝ)), hb0]
  nlinarith [hab]


set_option maxHeartbeats 2000000 in
private theorem q1_residual (h : BMOR) (n : ℕ) (hn : 4000000000000000000 ≤ n) :
    (∫ β in (105/((1:ℝ)*(n:ℝ)))..(140/((1:ℝ)*(n:ℝ))), ‖S n β - V n β‖^2)
      + (∫ β in -(140/((1:ℝ)*(n:ℝ)))..-(105/((1:ℝ)*(n:ℝ))), ‖S n β - V n β‖^2)
    ≤ (n:ℝ)*budgetAnn 1 := by
  have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  set b1 : ℝ := 105/((1:ℝ)*(n:ℝ)) with hb1def
  set b2 : ℝ := 140/((1:ℝ)*(n:ℝ)) with hb2def
  have hb1 : 0 < b1 := by rw [hb1def]; positivity
  have hb2 : b1 ≤ b2 := by
    rw [hb1def, hb2def]; apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
  set X : ℝ := (n:ℝ)*a 1 with hXdef
  set Y : ℝ := c 1*(55/21)*(n:ℝ)^2/(840*34) with hYdef
  have hcont : Continuous (fun β : ℝ => ‖S n β - V n β‖^2) := by unfold S V E; fun_prop
  have hp1 : Continuous (fun β : ℝ => (X+Y*β)^2) := by fun_prop
  have hp2 : Continuous (fun β : ℝ => (X+(-Y)*β)^2) := by fun_prop
  have hSV : ∀ β : ℝ, S n β - V n β = F n 3 0 β + F n 3 1 β + F n 3 2 β := by
    intro β
    have hS : S n β = G n 3 0 β + G n 3 1 β + G n 3 2 β := by
      unfold S G
      rw [← Finset.sum_fiberwise_of_maps_to
        (fun k _ => Finset.mem_range.mpr (Nat.mod_lt k (by norm_num : (0:ℕ) < 3)))
        (fun k => (vonMangoldt k : ℂ) * E ((k:ℝ)*β))]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      ring
    unfold F
    rw [hS]
    rw [if_neg (by decide : ¬ Nat.Coprime 0 3),
        if_pos (by decide : Nat.Coprime 1 3),
        if_pos (by decide : Nat.Coprime 2 3)]
    have ht3 : (Nat.totient 3 : ℂ) = 2 := by
      have h3 : Nat.totient 3 = 2 := by decide
      rw [h3]; norm_num
    rw [ht3]
    ring
  have hle : ∀ β : ℝ, |β| ≤ 140/(n:ℝ) → ‖S n β - V n β‖ ≤ X + Y * |β| := by
    intro β hβ
    have he1 : F n 3 1 β = ∑ k ∈ Icc 1 n,
        (((if k % 3=1 then vonMangoldt k else 0) - 1/(Nat.totient 3:ℝ):ℝ):ℂ)*E ((k:ℝ)*β) := by
      unfold F G V
      rw [if_pos (by decide : Nat.Coprime 1 3), Finset.sum_filter, Finset.sum_div, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k hk
      have hp0 : (Nat.totient 3:ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < 3)).ne' 
      by_cases hm : k % 3 = 1
      · simp only [if_pos hm, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]; ring
      · simp only [if_neg hm, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_zero]; ring
    have he2 : F n 3 2 β = ∑ k ∈ Icc 1 n,
        (((if k % 3=2 then vonMangoldt k else 0) - 1/(Nat.totient 3:ℝ):ℝ):ℂ)*E ((k:ℝ)*β) := by
      unfold F G V
      rw [if_pos (by decide : Nat.Coprime 2 3), Finset.sum_filter, Finset.sum_div, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k hk
      have hp0 : (Nat.totient 3:ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < 3)).ne' 
      by_cases hm : k % 3 = 2
      · simp only [if_pos hm, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]; ring
      · simp only [if_neg hm, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_zero]; ring
    have hF0 : ‖F n 3 0 β‖ ≤ (n:ℝ)/10^9 :=
      nonunitError n 3 0 β (by norm_num) (by norm_num) (by norm_num) (by decide : ¬ Nat.Coprime 0 3) hn
    have hF1 : ‖F n 3 1 β‖ ≤ (n:ℝ)*(2/(10^9:ℝ)+1/(840*42)) + Real.pi * |β| * (5/6)*(n:ℝ)^2/(840*34) := by
      rw [he1]; exact threeRanges h 3 1 n β (by norm_num) (by norm_num) (by norm_num) (by decide) hn hβ
    have hF2 : ‖F n 3 2 β‖ ≤ (n:ℝ)*(2/(10^9:ℝ)+1/(840*42)) + Real.pi * |β| * (5/6)*(n:ℝ)^2/(840*34) := by
      rw [he2]; exact threeRanges h 3 2 n β (by norm_num) (by norm_num) (by norm_num) (by decide) hn hβ
    rw [hSV β]
    have htri : ‖F n 3 0 β + F n 3 1 β + F n 3 2 β‖ ≤ ‖F n 3 0 β‖ + ‖F n 3 1 β‖ + ‖F n 3 2 β‖ := by
      calc ‖F n 3 0 β + F n 3 1 β + F n 3 2 β‖
          ≤ ‖F n 3 0 β + F n 3 1 β‖ + ‖F n 3 2 β‖ := norm_add_le _ _
        _ ≤ (‖F n 3 0 β‖ + ‖F n 3 1 β‖) + ‖F n 3 2 β‖ := by
            linarith [norm_add_le (F n 3 0 β) (F n 3 1 β)]
    have hcomb : ‖F n 3 0 β‖ + ‖F n 3 1 β‖ + ‖F n 3 2 β‖ ≤ X + Y * |β| := by
      have ha1 : a 1 = 2/(840*42)+2/10^8 := by simp [a, c]
      have hc1 : c 1 = 2 := by simp [c]
      have hpi2 : 2 * Real.pi * (5/6) ≤ 2*(55/21) := by nlinarith [piBound]
      have hmul : (2 * Real.pi * (5/6)) * (|β| * ((n:ℝ)^2/(840*34)))
          ≤ (2*(55/21)) * (|β| * ((n:ℝ)^2/(840*34))) :=
        mul_le_mul_of_nonneg_right hpi2 (mul_nonneg (abs_nonneg β) (by positivity))
      rw [hXdef, hYdef, ha1, hc1]
      nlinarith [hF0, hF1, hF2, hmul]
    linarith [htri, hcomb]
  have hb2val : b2 = 140/(n:ℝ) := by rw [hb2def]; norm_num
  have hpt1 : ∀ β ∈ Set.Icc b1 b2, ‖S n β - V n β‖^2 ≤ (X+Y*β)^2 := by
    intro β hβb
    have habs : |β| = β := abs_of_nonneg (le_trans hb1.le hβb.1)
    have hβ : |β| ≤ 140/(n:ℝ) := by
      rw [habs]; rw [hb2val] at hβb; exact hβb.2
    have hle' : ‖S n β - V n β‖ ≤ X+Y*β := by
      have h' := hle β hβ
      rw [habs] at h'
      exact h'
    exact pow_le_pow_left₀ (norm_nonneg _) hle' 2
  have hpt2 : ∀ β ∈ Set.Icc (-b2) (-b1), ‖S n β - V n β‖^2 ≤ (X+(-Y)*β)^2 := by
    intro β hβb
    have hβle : β ≤ 0 := le_trans hβb.2 (by linarith)
    have habs : |β| = -β := abs_of_nonpos hβle
    have hβ : |β| ≤ 140/(n:ℝ) := by
      rw [habs]; rw [hb2val] at hβb; linarith [hβb.1]
    have hle' : ‖S n β - V n β‖ ≤ X+(-Y)*β := by
      have h' := hle β hβ
      rw [habs] at h'
      calc ‖S n β - V n β‖ ≤ X + Y * (-β) := h'
        _ = X + (-Y)*β := by ring
    exact pow_le_pow_left₀ (norm_nonneg _) hle' 2
  have hI1 : (∫ β in b1..b2, (X+Y*β)^2)
      = (b2-b1)*X^2+X*Y*(b2^2-b1^2)+Y^2*(b2^3-b1^3)/3 := polyIntegral X Y b1 b2
  have hI2 : (∫ β in -b2..-b1, (X+(-Y)*β)^2)
      = ((-b1)-(-b2))*X^2+X*(-Y)*((-b1)^2-(-b2)^2)+(-Y)^2*((-b1)^3-(-b2)^3)/3 := polyIntegral X (-Y) (-b2) (-b1)
  have e1 : (∫ β in b1..b2, ‖S n β - V n β‖^2)
      ≤ (b2-b1)*X^2+X*Y*(b2^2-b1^2)+Y^2*(b2^3-b1^3)/3 := by
    calc (∫ β in b1..b2, ‖S n β - V n β‖^2)
        ≤ ∫ β in b1..b2, (X+Y*β)^2 := by
          apply intervalIntegral.integral_mono_on hb2 (hcont.intervalIntegrable _ _) (hp1.intervalIntegrable _ _)
          intro β hβb; exact hpt1 β hβb
      _ = (b2-b1)*X^2+X*Y*(b2^2-b1^2)+Y^2*(b2^3-b1^3)/3 := hI1
  have e2 : (∫ β in -b2..-b1, ‖S n β - V n β‖^2)
      ≤ ((-b1)-(-b2))*X^2+X*(-Y)*((-b1)^2-(-b2)^2)+(-Y)^2*((-b1)^3-(-b2)^3)/3 := by
    calc (∫ β in -b2..-b1, ‖S n β - V n β‖^2)
        ≤ ∫ β in -b2..-b1, (X+(-Y)*β)^2 := by
          apply intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _) (hp2.intervalIntegrable _ _)
          intro β hβb; exact hpt2 β hβb
      _ = ((-b1)-(-b2))*X^2+X*(-Y)*((-b1)^2-(-b2)^2)+(-Y)^2*((-b1)^3-(-b2)^3)/3 := hI2
  have hPeq : ((-b1)-(-b2))*X^2+X*(-Y)*((-b1)^2-(-b2)^2)+(-Y)^2*((-b1)^3-(-b2)^3)/3
      = (b2-b1)*X^2+X*Y*(b2^2-b1^2)+Y^2*(b2^3-b1^3)/3 := by ring
  have hPval : (b2-b1)*X^2+X*Y*(b2^2-b1^2)+Y^2*(b2^3-b1^3)/3
      = ((140/((1:ℝ)*(n:ℝ))-105/((1:ℝ)*(n:ℝ)))*((n:ℝ)*a 1)^2
         + ((n:ℝ)*a 1)*(c 1*(55/21)*(n:ℝ)^2/(840*34))*((140/((1:ℝ)*(n:ℝ)))^2-(105/((1:ℝ)*(n:ℝ)))^2)
         + (c 1*(55/21)*(n:ℝ)^2/(840*34))^2*((140/((1:ℝ)*(n:ℝ)))^3-(105/((1:ℝ)*(n:ℝ)))^3)/3) := by
    rw [hb1def, hb2def, hXdef, hYdef]
  calc (∫ β in b1..b2, ‖S n β - V n β‖^2) + (∫ β in -b2..-b1, ‖S n β - V n β‖^2)
      ≤ ((b2-b1)*X^2+X*Y*(b2^2-b1^2)+Y^2*(b2^3-b1^3)/3)
        + (((-b1)-(-b2))*X^2+X*(-Y)*((-b1)^2-(-b2)^2)+(-Y)^2*((-b1)^3-(-b2)^3)/3) := add_le_add e1 e2
    _ = 2*((b2-b1)*X^2+X*Y*(b2^2-b1^2)+Y^2*(b2^3-b1^3)/3) := by rw [hPeq]; ring
    _ = (n:ℝ)*budgetAnn 1 := by
        rw [hPval]
        have := annulus_budget n 1 (by omega) (by omega)
        simpa using this


private noncomputable def annErr (n q : ℕ) : ℝ :=
  ∑ i ∈ A q,
    ((∫ β in (105/((q:ℝ)*(n:ℝ)))..(140/((q:ℝ)*(n:ℝ))), ‖S n ((i:ℝ)/q+β) - M n q β‖^2)
     + (∫ β in -(140/((q:ℝ)*(n:ℝ)))..-(105/((q:ℝ)*(n:ℝ))), ‖S n ((i:ℝ)/q+β) - M n q β‖^2))

private theorem annErr_le (h : BMOR) (n q : ℕ)
    (hn : 4000000000000000000 ≤ n) (hq1 : 1 ≤ q) (hq' : q ≤ 105) :
    annErr n q ≤ (n:ℝ)*budgetAnn q := by
  rcases eq_or_lt_of_le hq1 with hq | hq
  · subst hq
    unfold annErr
    have hA1 : A 1 = {0} := by
      ext i
      simp only [A, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨h, _⟩; omega
      · rintro rfl; exact ⟨by norm_num, by decide⟩
    rw [hA1, Finset.sum_singleton]
    have hM1 : ∀ β : ℝ, M n 1 β = V n β := by
      intro β
      unfold M
      have hm : moebius 1 = 1 := by simp
      have ht : Nat.totient 1 = 1 := Nat.totient_one
      simp [hm, ht]
    simp only [hM1]
    simpa using q1_residual h n hn
  · exact energyIntegralAnnulus h n q hn (by omega) hq'

private noncomputable def EcSum (h : BMOR) (n : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 105, annErr n q

set_option maxHeartbeats 1000000 in
private theorem EcSum_le (h : BMOR) (n : ℕ) (hn : 4000000000000000000 ≤ n) :
    EcSum h n ≤ (n:ℝ)*(17/250) := by
  unfold EcSum
  have hb : ∀ q ∈ Finset.Icc 1 105, annErr n q ≤ (n:ℝ)*budgetAnn q := by
    intro q hq
    exact annErr_le h n q hn (Finset.mem_Icc.mp hq).1 (Finset.mem_Icc.mp hq).2
  have hsum : (∑ q ∈ Finset.Icc 1 105, annErr n q)
      ≤ (n:ℝ) * (∑ q ∈ Finset.Icc 1 105, budgetAnn q) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hb
  have hE : (∑ q ∈ Finset.Icc 1 105, budgetAnn q) ≤ 17/250 := Ec_sum_le
  have hn0 : (0:ℝ) ≤ (n:ℝ) := by positivity
  calc (∑ q ∈ Finset.Icc 1 105, annErr n q)
      ≤ (n:ℝ) * (∑ q ∈ Finset.Icc 1 105, budgetAnn q) := hsum
    _ ≤ (n:ℝ) * (17/250) := mul_le_mul_of_nonneg_left hE hn0

private theorem Ec_le (h : BMOR) (n : ℕ) (Ec : ℝ)
    (hdecomp : Ec = EcSum h n) (hn : 4000000000000000000 ≤ n) :
    Ec ≤ (17/250) * (n:ℝ) := by
  rw [hdecomp]
  have h' := EcSum_le h n hn
  linarith [h']

end Conjectures.Goldbach.CollarSignedBudgetAux

namespace CollarGeom
noncomputable section

def arcs (n : ℕ) (w : ℝ) : Set ℝ :=
  {t | ∃ (q a : ℕ) (z : ℤ), 1 ≤ q ∧ q ≤ 105 ∧ a < q ∧ Nat.Coprime a q ∧
       |t - ((a:ℝ)/q + (z:ℝ))| ≤ w/((q:ℝ)*(n:ℝ))}

def collar (n : ℕ) : Set ℝ := (Set.Icc 0 1 \ arcs n 105) ∩ arcs n 140

def BAnn (n q : ℕ) : Set ℝ :=
  {β : ℝ | 105/((q:ℝ)*(n:ℝ)) < |β| ∧ |β| ≤ 140/((q:ℝ)*(n:ℝ))}

/-- The centre of the Farey annulus attached to `a/q`. -/
def ctr (q a : ℕ) : ℝ := (a:ℝ)/q

/-- The right half of the annulus around `a/q`. -/
def annPos (n q a : ℕ) : Set ℝ :=
  Set.Ioc (ctr q a + 105/((q:ℝ)*(n:ℝ))) (ctr q a + 140/((q:ℝ)*(n:ℝ)))

/-- The left half of the annulus around `a/q`. -/
def annNeg (n q a : ℕ) : Set ℝ :=
  Set.Ico (ctr q a - 140/((q:ℝ)*(n:ℝ))) (ctr q a - 105/((q:ℝ)*(n:ℝ)))

/-- The full annulus around `a/q`. -/
def cell (n q a : ℕ) : Set ℝ := annPos n q a ∪ annNeg n q a

/-- Translation by `1` of a set. -/
def shift1 (S : Set ℝ) : Set ℝ := {t : ℝ | t - 1 ∈ S}

/-- The index set of pairs `(q,a)` with `1 <= q <= 105` and `a` reduced modulo `q`. -/
def fareyIdx : Finset (Sigma fun _ : ℕ => ℕ) :=
  (Finset.Icc 1 105).sigma (fun q => (Finset.range q).filter (fun a => Nat.Coprime a q))

namespace CollarStep

/-! ## Basic arithmetic bounds -/

lemma nat_pos_of_big {n : ℕ} (hn : 4000000000000000000 ≤ n) : 0 < n := by omega

lemma real_pos_of_big {n : ℕ} (hn : 4000000000000000000 ≤ n) : (0:ℝ) < (n:ℝ) := by
  exact_mod_cast nat_pos_of_big hn

lemma real_gt_140_of_big {n : ℕ} (hn : 4000000000000000000 ≤ n) : (140:ℝ) < (n:ℝ) := by
  have h : (140:ℕ) < n := by omega
  exact_mod_cast h

lemma small_bound {n : ℕ} (hn : 4000000000000000000 ≤ n) :
    (280:ℝ)/(n:ℝ) < 1/11025 := by
  have hp : (0:ℝ) < (n:ℝ) := real_pos_of_big hn
  have hb : (3087000:ℝ) < (n:ℝ) := by
    have h : (3087000:ℕ) < n := by omega
    exact_mod_cast h
  rw [div_lt_div_iff₀ hp (by norm_num : (0:ℝ) < 11025)]
  nlinarith

lemma small_105 {n : ℕ} (hn : 4000000000000000000 ≤ n) :
    (105:ℝ)/(n:ℝ) < 1/11025 := by
  have hp : (0:ℝ) < (n:ℝ) := real_pos_of_big hn
  have : (105:ℝ)/(n:ℝ) ≤ 280/(n:ℝ) := by
    apply div_le_div_of_nonneg_right (by norm_num) (le_of_lt hp)
  linarith [small_bound hn]

lemma small_140 {n : ℕ} (hn : 4000000000000000000 ≤ n) :
    (140:ℝ)/(n:ℝ) < 1/11025 := by
  have hp : (0:ℝ) < (n:ℝ) := real_pos_of_big hn
  have : (140:ℝ)/(n:ℝ) ≤ 280/(n:ℝ) := by
    apply div_le_div_of_nonneg_right (by norm_num) (le_of_lt hp)
  linarith [small_bound hn]

lemma small_245 {n : ℕ} (hn : 4000000000000000000 ≤ n) :
    (245:ℝ)/(n:ℝ) < 1/11025 := by
  have hp : (0:ℝ) < (n:ℝ) := real_pos_of_big hn
  have : (245:ℝ)/(n:ℝ) ≤ 280/(n:ℝ) := by
    apply div_le_div_of_nonneg_right (by norm_num) (le_of_lt hp)
  linarith [small_bound hn]

lemma one105_gt_small {n : ℕ} (hn : 4000000000000000000 ≤ n) :
    (245:ℝ)/(n:ℝ) < 1/105 := by
  have h := small_245 hn
  have h2 : (1:ℝ)/11025 < 1/105 := by norm_num
  linarith

/-- The denominator `q*n` is positive. -/
lemma qn_pos {n q : ℕ} (hn : 4000000000000000000 ≤ n) (hq : 1 ≤ q) :
    (0:ℝ) < (q:ℝ)*(n:ℝ) := by
  have hn' : (0:ℝ) < (n:ℝ) := real_pos_of_big hn
  have hq' : (0:ℝ) < (q:ℝ) := by exact_mod_cast (by omega : (0:ℕ) < q)
  positivity

lemma div_qn_le_div_n {n q : ℕ} (hn : 4000000000000000000 ≤ n) (hq : 1 ≤ q)
    {w : ℝ} (hw : 0 ≤ w) : w/((q:ℝ)*(n:ℝ)) ≤ w/(n:ℝ) := by
  have hp : (0:ℝ) < (n:ℝ) := real_pos_of_big hn
  have hqn : (0:ℝ) < (q:ℝ)*(n:ℝ) := qn_pos hn hq
  rw [div_le_div_iff₀ hqn hp]
  have hq1 : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
  have hle : (n:ℝ) ≤ (q:ℝ)*(n:ℝ) := by nlinarith
  calc w * (n:ℝ) ≤ w * ((q:ℝ)*(n:ℝ)) := mul_le_mul_of_nonneg_left hle hw

lemma small_qn_140 {n q : ℕ} (hn : 4000000000000000000 ≤ n) (hq : 1 ≤ q) :
    (140:ℝ)/((q:ℝ)*(n:ℝ)) < 1/11025 := by
  have h1 : (140:ℝ)/((q:ℝ)*(n:ℝ)) ≤ 140/(n:ℝ) :=
    div_qn_le_div_n hn hq (by norm_num)
  linarith [small_140 hn]

lemma small_qn_105 {n q : ℕ} (hn : 4000000000000000000 ≤ n) (hq : 1 ≤ q) :
    (105:ℝ)/((q:ℝ)*(n:ℝ)) < 1/105 := by
  have h1 : (105:ℝ)/((q:ℝ)*(n:ℝ)) ≤ 105/(n:ℝ) :=
    div_qn_le_div_n hn hq (by norm_num)
  have h2 : (105:ℝ)/(n:ℝ) < 1/11025 := small_105 hn
  have h3 : (1:ℝ)/11025 < 1/105 := by norm_num
  linarith

/-- `140/(q*n) < 1/q`. -/
lemma div140_lt_inv {n q : ℕ} (hn : 4000000000000000000 ≤ n) (hq : 1 ≤ q) :
    (140:ℝ)/((q:ℝ)*(n:ℝ)) < 1/(q:ℝ) := by
  have hp : (0:ℝ) < (n:ℝ) := real_pos_of_big hn
  have hq' : (0:ℝ) < (q:ℝ) := by exact_mod_cast (by omega : (0:ℕ) < q)
  have hqn : (0:ℝ) < (q:ℝ)*(n:ℝ) := qn_pos hn hq
  rw [div_lt_div_iff₀ hqn hq']
  have hn140 : (140:ℝ) < (n:ℝ) := real_gt_140_of_big hn
  nlinarith

/-! ## The annulus as an absolute-value condition -/

lemma abs_ann_iff {L U β : ℝ} (hL : 0 < L) (hLU : L < U) :
    (L < |β| ∧ |β| ≤ U) ↔ ((L < β ∧ β ≤ U) ∨ (-U ≤ β ∧ β < -L)) := by
  rw [lt_abs, abs_le]
  constructor
  · rintro ⟨h1 | h1, h2, h3⟩
    · exact Or.inl ⟨h1, h3⟩
    · exact Or.inr ⟨h2, by linarith⟩
  · rintro (⟨h1, h3⟩ | ⟨h2, h1⟩)
    · exact ⟨Or.inl h1, by linarith, h3⟩
    · exact ⟨Or.inr (by linarith), h2, by linarith⟩

lemma mem_cell_iff {n q a : ℕ} (hn : 0 < n) (hq : 0 < q) {t : ℝ} :
    t ∈ cell n q a ↔
      105/((q:ℝ)*(n:ℝ)) < |t - ctr q a| ∧ |t - ctr q a| ≤ 140/((q:ℝ)*(n:ℝ)) := by
  have hn' : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  have hq' : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hden : (0:ℝ) < (q:ℝ)*(n:ℝ) := by positivity
  have hLU : (105:ℝ)/((q:ℝ)*(n:ℝ)) < 140/((q:ℝ)*(n:ℝ)) :=
    div_lt_div_of_pos_right (by norm_num) hden
  have hL : (0:ℝ) < 105/((q:ℝ)*(n:ℝ)) := div_pos (by norm_num) hden
  simp only [cell, annPos, annNeg, ctr, Set.mem_union, Set.mem_Ioc, Set.mem_Ico]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact (abs_ann_iff hL hLU).mpr (Or.inl ⟨by linarith, by linarith⟩)
    · exact (abs_ann_iff hL hLU).mpr (Or.inr ⟨by linarith, by linarith⟩)
  · intro h
    rcases (abs_ann_iff hL hLU).mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩

lemma mem_cell_abs {n q a : ℕ} (hn : 0 < n) (hq : 0 < q) {t : ℝ} :
    t ∈ cell n q a ↔
      105/((q:ℝ)*(n:ℝ)) < |t - ctr q a| ∧ |t - ctr q a| ≤ 140/((q:ℝ)*(n:ℝ)) :=
  mem_cell_iff hn hq

lemma ctr_nonneg (q a : ℕ) : 0 ≤ ctr q a := by
  unfold ctr; positivity

lemma ctr_lt_one {q a : ℕ} (hq : 0 < q) (ha : a < q) : ctr q a < 1 := by
  unfold ctr
  rw [div_lt_one (by exact_mod_cast hq)]
  exact_mod_cast ha

lemma ctr_ge_inv {q a : ℕ} (ha : 1 ≤ a) : 1/(q:ℝ) ≤ ctr q a := by
  unfold ctr
  apply div_le_div_of_nonneg_right (by exact_mod_cast ha) (by positivity)

lemma ctr_le_sub {q a : ℕ} (hq : 1 ≤ q) (ha : a < q) : ctr q a ≤ 1 - 1/(q:ℝ) := by
  unfold ctr
  have hq' : (0:ℝ) < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have ha' : (a:ℝ) + 1 ≤ (q:ℝ) := by
    have : a + 1 ≤ q := by omega
    exact_mod_cast this
  rw [div_eq_mul_inv]
  have : (a:ℝ) * (q:ℝ)⁻¹ ≤ ((q:ℝ) - 1) * (q:ℝ)⁻¹ := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  have hqne : (q:ℝ) ≠ 0 := ne_of_gt hq'
  calc (a:ℝ) * (q:ℝ)⁻¹ ≤ ((q:ℝ) - 1) * (q:ℝ)⁻¹ := this
    _ = 1 - 1/(q:ℝ) := by field_simp

/-! ## Membership in the arc unions -/

lemma not_mem_arcs_iff {n : ℕ} {w t : ℝ} :
    t ∉ arcs n w ↔
      ∀ (q a : ℕ) (z : ℤ), 1 ≤ q → q ≤ 105 → a < q → Nat.Coprime a q →
        w/((q:ℝ)*(n:ℝ)) < |t - ((a:ℝ)/q + (z:ℝ))| := by
  unfold arcs
  simp only [Set.mem_setOf_eq, not_exists]
  constructor
  · intro h q a z h1 h2 h3 h4
    exact not_le.mp (fun hle => h q a z ⟨h1, h2, h3, h4, hle⟩)
  · rintro h q a z ⟨h1, h2, h3, h4, h5⟩
    exact absurd h5 (not_le.mpr (h q a z h1 h2 h3 h4))

/-- For `t` in the unit interval and `z` an integer index of a Farey arc that reaches `t`,
the integer shift is one of `-1, 0, 1`. -/
lemma int_bound {n : ℕ} (hn : 4000000000000000000 ≤ n) {t : ℝ} {q a : ℕ} {z : ℤ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hq : 1 ≤ q) (ha : a < q)
    (h140 : |t - ((a:ℝ)/q + (z:ℝ))| ≤ 140/((q:ℝ)*(n:ℝ))) :
    z = -1 ∨ z = 0 ∨ z = 1 := by
  have hn' : (0:ℝ) < (n:ℝ) := real_pos_of_big hn
  have hq' : (0:ℝ) < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hden : (0:ℝ) < (q:ℝ)*(n:ℝ) := qn_pos hn hq
  have h140lt : (140:ℝ)/((q:ℝ)*(n:ℝ)) < 1 := by
    have h1 : (140:ℝ)/((q:ℝ)*(n:ℝ)) ≤ 140/(n:ℝ) := div_qn_le_div_n hn hq (by norm_num)
    have h2 : (140:ℝ)/(n:ℝ) < 1 := by
      rw [div_lt_one hn']; exact real_gt_140_of_big hn
    linarith
  have htac : |t - (a:ℝ)/q| ≤ 1 := by
    have h1 : 0 ≤ (a:ℝ)/q := by positivity
    have h2 : (a:ℝ)/q < 1 := by
      rw [div_lt_one hq']; exact_mod_cast ha
    rw [abs_le]; constructor <;> linarith
  have htri : |(z:ℝ)| ≤ |t - (a:ℝ)/q| + |t - ((a:ℝ)/q + (z:ℝ))| := by
    calc |(z:ℝ)| = |(t - (a:ℝ)/q) + (-(t - ((a:ℝ)/q + (z:ℝ))))| := by ring_nf
      _ ≤ |t - (a:ℝ)/q| + |-(t - ((a:ℝ)/q + (z:ℝ)))| := abs_add_le _ _
      _ = |t - (a:ℝ)/q| + |t - ((a:ℝ)/q + (z:ℝ))| := by rw [abs_neg]
  have key : |(z:ℝ)| < 2 := by linarith
  have h1 : (z:ℝ) < 2 := lt_of_le_of_lt (le_abs_self _) key
  have h2 : (-2:ℝ) < (z:ℝ) := by have h := neg_abs_le (z:ℝ); linarith
  have hzlt : z < 2 := Int.cast_lt.mp h1
  have hzgt : (-2:ℤ) < z := Int.cast_lt.mp h2
  interval_cases z
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-! ## Farey separation -/

lemma farey_sep {q q' a a' : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q') (hq105 : q ≤ 105)
    (hq'105 : q' ≤ 105) (hne : (a:ℝ)/q ≠ (a':ℝ)/q') :
    1/11025 ≤ |(a:ℝ)/q - (a':ℝ)/q'| := by
  have hqpos : (0:ℝ) < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq'pos : (0:ℝ) < (q':ℝ) := by exact_mod_cast (by omega : 0 < q')
  have hDne : ((a:ℤ) * (q':ℤ) - (a':ℤ) * (q:ℤ)) ≠ 0 := by
    intro h
    apply hne
    have hreal : (a:ℝ) * q' = (a':ℝ) * q := by
      have h' := congrArg (fun x : ℤ => (x:ℝ)) h
      push_cast at h'
      linarith
    rw [div_eq_div_iff (ne_of_gt hqpos) (ne_of_gt hq'pos)]
    linarith
  have hnum : (1:ℝ) ≤ |(a:ℝ) * q' - (a':ℝ) * q| := by
    have h := Int.one_le_abs hDne
    have h2 : (1:ℝ) ≤ ((|((a:ℤ) * (q':ℤ) - (a':ℤ) * (q:ℤ))| : ℤ) : ℝ) := by
      exact_mod_cast h
    rw [Int.cast_abs] at h2
    push_cast at h2
    linarith
  have hqden : (0:ℝ) < (q:ℝ)*(q':ℝ) := by positivity
  have hmain : |(a:ℝ)/q - (a':ℝ)/q'|
      = |(a:ℝ)*q' - (a':ℝ)*q| / ((q:ℝ)*(q':ℝ)) := by
    have h1 : (a:ℝ)/q - (a':ℝ)/q' = ((a:ℝ)*q' - (a':ℝ)*q)/((q:ℝ)*(q':ℝ)) := by
      field_simp
    rw [h1, abs_div, abs_of_pos hqden]
  rw [hmain]
  have h1 : (1:ℝ)/((q:ℝ)*(q':ℝ)) ≤ |(a:ℝ)*q' - (a':ℝ)*q| / ((q:ℝ)*(q':ℝ)) :=
    div_le_div_of_nonneg_right hnum (le_of_lt hqden)
  have h2 : (1:ℝ)/11025 ≤ 1/((q:ℝ)*(q':ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 11025) hqden]
    have hq1 : (q:ℝ) ≤ 105 := by exact_mod_cast hq105
    have hq'1 : (q':ℝ) ≤ 105 := by exact_mod_cast hq'105
    have hq0 : (0:ℝ) ≤ (q:ℝ) := le_of_lt hqpos
    have hq'0 : (0:ℝ) ≤ (q':ℝ) := le_of_lt hq'pos
    nlinarith
  linarith

lemma farey_eq {q q' a a' : ℕ} (hq : 0 < q) (hq' : 0 < q')
    (hcop : Nat.Coprime a q) (hcop' : Nat.Coprime a' q')
    (h : (a:ℝ)/q = (a':ℝ)/q') : a = a' ∧ q = q' := by
  have hqpos : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hq'pos : (0:ℝ) < (q':ℝ) := by exact_mod_cast hq'
  have hqq' : a * q' = a' * q := by
    have h2 := h
    rw [div_eq_div_iff (ne_of_gt hqpos) (ne_of_gt hq'pos)] at h2
    exact_mod_cast h2
  have hdvd : q ∣ q' := by
    have h1 : q ∣ a * q' := by rw [hqq']; exact dvd_mul_left q a'
    exact Nat.Coprime.dvd_of_dvd_mul_left hcop.symm h1
  have hdvd' : q' ∣ q := by
    have h1 : q' ∣ a' * q := by rw [← hqq']; exact dvd_mul_left q' a
    exact Nat.Coprime.dvd_of_dvd_mul_left hcop'.symm h1
  have hqeq : q = q' := Nat.dvd_antisymm hdvd hdvd'
  subst hqeq
  exact ⟨Nat.eq_of_mul_eq_mul_right hq hqq', rfl⟩

/-! ## The central exclusion lemma -/

/-- If `t` lies in the interior-sized annulus of width `140/(q*n)` around a permitted
centre and outside the `105/(q*n)` core, and is far enough from `1`, then `t` is not in
`arcs n 105`. -/
lemma not_mem_arcs105_core {n : ℕ} (hn : 4000000000000000000 ≤ n) {t : ℝ} {q : ℕ} {c : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hq1 : 1 ≤ q) (hq105 : q ≤ 105)
    (hne : 105/((q:ℝ)*(n:ℝ)) < |t - c|) (hle : |t - c| ≤ 140/((q:ℝ)*(n:ℝ)))
    (hfar1 : 105/(n:ℝ) < |t - 1|)
    (hrep : (∃ a : ℕ, a < q ∧ Nat.Coprime a q ∧ c = (a:ℝ)/q) ∨ (c = 1 ∧ q = 1)) :
    t ∉ arcs n 105 := by
  rw [not_mem_arcs_iff]
  intro q' a' z' hq'1 hq'105 ha' hcop'
  by_contra hlt
  have harc : |t - ((a':ℝ)/q' + (z':ℝ))| ≤ 105/((q':ℝ)*(n:ℝ)) := not_lt.mp hlt
  have hn' : (0:ℝ) < (n:ℝ) := real_pos_of_big hn
  have hq'pos : (0:ℝ) < (q':ℝ) := by exact_mod_cast (by omega : 0 < q')
  have hden' : (0:ℝ) < (q':ℝ)*(n:ℝ) := qn_pos hn hq'1
  have h140' : |t - ((a':ℝ)/q' + (z':ℝ))| ≤ 140/((q':ℝ)*(n:ℝ)) := by
    have h : 105/((q':ℝ)*(n:ℝ)) ≤ 140/((q':ℝ)*(n:ℝ)) :=
      div_le_div_of_nonneg_right (by norm_num) (le_of_lt hden')
    linarith
  have hzb := int_bound hn ht0 ht1 hq'1 ha' h140'
  have hac' : (a':ℝ)/q' < 1 := by
    rw [div_lt_one hq'pos]; exact_mod_cast ha'
  rcases hzb with rfl | rfl | rfl
  · -- z' = -1
    have hz1 : ((-1:ℤ):ℝ) = (-1:ℝ) := by norm_num
    rw [hz1] at harc
    have hge : 1/(q':ℝ) ≤ 1 - (a':ℝ)/q' := by
      have hsum : (1:ℝ)/(q':ℝ) + (a':ℝ)/(q':ℝ) ≤ 1 := by
        rw [← add_div, div_le_one hq'pos]
        exact_mod_cast (by omega : 1 + a' ≤ q')
      linarith
    have hmid : 1 - (a':ℝ)/q' ≤ 105/((q':ℝ)*(n:ℝ)) := by
      have h := (abs_le.mp harc).2
      have ht0' : (0:ℝ) ≤ t := ht0
      linarith
    have hkey : (1:ℝ)/(q':ℝ) ≤ 105/((q':ℝ)*(n:ℝ)) := le_trans hge hmid
    have hkey2 : (n:ℝ) * (q':ℝ) ≤ 105 * (q':ℝ) := by
      rw [div_le_div_iff₀ hq'pos hden'] at hkey
      nlinarith
    have hq'le : (n:ℝ) ≤ 105 := le_of_mul_le_mul_right hkey2 hq'pos
    have : (105:ℝ) < (n:ℝ) := by exact_mod_cast (by omega : 105 < n)
    linarith
  · -- z' = 0
    simp only [Int.cast_zero, add_zero] at harc
    have htri : |c - (a':ℝ)/q'| ≤ 245/(n:ℝ) := by
      have h1 : |c - (a':ℝ)/q'| ≤ |c - t| + |t - (a':ℝ)/q'| := by
        calc |c - (a':ℝ)/q'| = |(c - t) + (t - (a':ℝ)/q')| := by ring_nf
          _ ≤ |c - t| + |t - (a':ℝ)/q'| := abs_add_le _ _
      rw [abs_sub_comm c t] at h1
      have h3 : (140:ℝ)/((q:ℝ)*(n:ℝ)) ≤ 140/(n:ℝ) := div_qn_le_div_n hn hq1 (by norm_num)
      have h4 : (105:ℝ)/((q':ℝ)*(n:ℝ)) ≤ 105/(n:ℝ) := div_qn_le_div_n hn hq'1 (by norm_num)
      have h5 : |t - c| ≤ 140/(n:ℝ) := le_trans hle h3
      have h6 : |t - (a':ℝ)/q'| ≤ 105/(n:ℝ) := le_trans harc h4
      have hsum : (140:ℝ)/(n:ℝ) + 105/(n:ℝ) = 245/(n:ℝ) := by ring
      linarith
    rcases hrep with ⟨a, ha, hcop, hc⟩ | ⟨hc, hq1'⟩
    · have hlt : |(a:ℝ)/q - (a':ℝ)/q'| < 1/11025 := by
        rw [hc] at htri
        have hs := small_245 hn
        linarith
      have heq : (a:ℝ)/q = (a':ℝ)/q' := by
        by_contra hne'
        have hs := farey_sep hq1 hq'1 hq105 hq'105 hne'
        linarith
      obtain ⟨haeq, hqeq⟩ := farey_eq (by omega : 0 < q) (by omega : 0 < q') hcop hcop' heq
      have harc'' : |t - (a:ℝ)/q| ≤ 105/((q:ℝ)*(n:ℝ)) := by
        rw [← haeq, ← hqeq] at harc
        exact harc
      rw [hc] at hne
      linarith
    · have hge : 1/(q':ℝ) ≤ 1 - (a':ℝ)/q' := by
        have hsum : (1:ℝ)/(q':ℝ) + (a':ℝ)/(q':ℝ) ≤ 1 := by
          rw [← add_div, div_le_one hq'pos]
          exact_mod_cast (by omega : 1 + a' ≤ q')
        linarith
      have hq'le105 : (q':ℝ) ≤ 105 := by exact_mod_cast hq'105
      have hinv : (1:ℝ)/105 ≤ 1/(q':ℝ) := one_div_le_one_div_of_le hq'pos hq'le105
      have habs : 1 - (a':ℝ)/q' ≤ |1 - (a':ℝ)/q'| := le_abs_self _
      rw [hc] at htri
      have hs := one105_gt_small hn
      linarith
  · -- z' = 1
    have hz1 : ((1:ℤ):ℝ) = (1:ℝ) := by norm_num
    rw [hz1] at harc
    have hlow : -(105/((q':ℝ)*(n:ℝ))) ≤ t - (a':ℝ)/q' - 1 := by
      have h := (abs_le.mp harc).1
      have he : t - ((a':ℝ)/q' + (1:ℝ)) = t - (a':ℝ)/q' - 1 := by ring
      rw [he] at h
      exact h
    have ha'le : (a':ℝ)/q' ≤ 105/((q':ℝ)*(n:ℝ)) := by linarith
    have ha'small : (a':ℝ) ≤ 105/(n:ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left ha'le (le_of_lt hq'pos)
      have e1 : (q':ℝ) * ((a':ℝ)/(q':ℝ)) = (a':ℝ) := by field_simp
      have e2 : (q':ℝ) * (105/((q':ℝ)*(n:ℝ))) = 105/(n:ℝ) := by field_simp
      rw [e1, e2] at hmul
      exact hmul
    have ha'lt : (a':ℝ) < 1 := by
      have h105 : (105:ℝ)/(n:ℝ) < 1 := by
        rw [div_lt_one hn']
        exact_mod_cast (by omega : (105:ℕ) < n)
      linarith
    have ha'0 : a' = 0 := by
      have h : a' < 1 := by exact_mod_cast ha'lt
      omega
    subst ha'0
    have hq'1' : q' = 1 := (Nat.coprime_zero_left q').mp hcop'
    subst hq'1'
    have harc1 : |t - 1| ≤ 105/(n:ℝ) := by simpa using harc
    linarith

end CollarStep

namespace CollarStep

lemma collar_subset_cells (n : ℕ) (hn : 4000000000000000000 ≤ n) :
    collar n ⊆ ⋃ q ∈ Finset.Icc 1 105,
        ⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          (cell n q a ∪ shift1 (cell n 1 0)) := by
  intro t ht
  have hn0 : 0 < n := nat_pos_of_big hn
  have ht0 : 0 ≤ t := ht.1.1.1
  have ht1 : t ≤ 1 := ht.1.1.2
  have hnot : t ∉ arcs n 105 := ht.1.2
  rcases ht.2 with ⟨q, a, z, hq1, hq105, ha, hcop, hz⟩
  have h105 : 105 / ((q : ℝ) * (n : ℝ)) < |t - ((a : ℝ) / q + (z : ℝ))| := by
    rw [not_mem_arcs_iff] at hnot
    exact hnot q a z hq1 hq105 ha hcop
  have hz3 := int_bound hn ht0 ht1 hq1 ha hz
  have hqpos : 0 < q := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := real_pos_of_big hn
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hinv : (1 : ℝ) / 11025 < 1 / (q : ℝ) := by
    have hqle : (q : ℝ) ≤ 105 := by exact_mod_cast hq105
    have h1 : (1 : ℝ) / 105 ≤ 1 / (q : ℝ) := one_div_le_one_div_of_le hqR hqle
    have h2 : (1 : ℝ) / 11025 < 1 / 105 := by norm_num
    linarith
  rcases hz3 with rfl | rfl | rfl
  · -- z = -1 would force t - (a/q - 1) >= 1/q > 140/(qn)
    have hc_le : ctr q a ≤ 1 - 1 / (q : ℝ) := ctr_le_sub hq1 ha
    have hdiff0 : (1 : ℝ) / (q : ℝ) ≤ t - (ctr q a - 1) := by
      linarith
    have hdiff : (1 : ℝ) / (q : ℝ) ≤ |t - ((a : ℝ) / q + ((-1 : ℤ) : ℝ))| := by
      have h0 : (1 : ℝ) / (q : ℝ) ≤ t - ((a : ℝ) / q - 1) := by
        simpa [ctr] using hdiff0
      have h1 : t - ((a : ℝ) / q - 1) ≤ |t - ((a : ℝ) / q - 1)| := le_abs_self _
      simpa [sub_eq_add_neg] using (le_trans h0 h1)
    have hbig : (140 : ℝ) / ((q : ℝ) * (n : ℝ)) < 1 / (q : ℝ) := div140_lt_inv hn hq1
    linarith
  · -- z = 0: t lies in cell n q a
    have hcell : t ∈ cell n q a := (mem_cell_iff hn0 hqpos).mpr ⟨by simpa [ctr] using h105, by simpa [ctr] using hz⟩
    refine Set.mem_iUnion.mpr ⟨q, ?_⟩
    refine Set.mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hq105⟩, ?_⟩
    refine Set.mem_iUnion.mpr ⟨a, ?_⟩
    refine Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, hcop⟩, ?_⟩
    exact Or.inl hcell
  · -- z = 1 forces a = 0 and q = 1, giving the translate of cell n 1 0
    have ha0 : a = 0 := by
      by_contra hane
      have ha1 : 1 ≤ a := by omega
      have hctr1 : (1 : ℝ) / (q : ℝ) ≤ ctr q a := ctr_ge_inv ha1
      have hdiff0 : t - (ctr q a + 1) ≤ - ((1 : ℝ) / (q : ℝ)) := by
        linarith
      have hdiff : t - ((a : ℝ) / q + (1 : ℝ)) ≤ - ((1 : ℝ) / (q : ℝ)) := by
        simpa [ctr] using hdiff0
      have hneg : (1 : ℝ) / (q : ℝ) ≤ -(t - ((a : ℝ) / q + (1 : ℝ))) := by
        linarith
      have hself : -(t - ((a : ℝ) / q + (1 : ℝ))) ≤ |t - ((a : ℝ) / q + (1 : ℝ))| := by
        have hx := le_abs_self (-(t - ((a : ℝ) / q + (1 : ℝ))))
        rw [abs_neg] at hx
        exact hx
      have habs : (1 : ℝ) / (q : ℝ) ≤ |t - ((a : ℝ) / q + (1 : ℝ))| := le_trans hneg hself
      have hbig : (140 : ℝ) / ((q : ℝ) * (n : ℝ)) < 1 / (q : ℝ) := div140_lt_inv hn hq1
      linarith
    subst ha0
    have hq1' : q = 1 := (Nat.coprime_zero_left q).mp hcop
    subst hq1'
    have hcell : t - 1 ∈ cell n 1 0 := by
      apply (mem_cell_iff hn0 (by norm_num : 0 < 1)).mpr
      constructor
      · simpa [ctr] using h105
      · simpa [ctr] using hz
    refine Set.mem_iUnion.mpr ⟨1, ?_⟩
    refine Set.mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩, ?_⟩
    refine Set.mem_iUnion.mpr ⟨0, ?_⟩
    refine Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num⟩, ?_⟩
    exact Or.inr (by simpa [shift1] using hcell)

end CollarStep

namespace CollarStep

lemma cells_disjoint (n : ℕ) (hn : 4000000000000000000 ≤ n)
    {q a q' a' : ℕ} (hq : 1 ≤ q) (hq105 : q ≤ 105) (ha : a < q) (hcop : Nat.Coprime a q)
    (hq' : 1 ≤ q') (hq'105 : q' ≤ 105) (ha' : a' < q') (hcop' : Nat.Coprime a' q')
    (hne : (q, a) ≠ (q', a')) : Disjoint (cell n q a) (cell n q' a') := by
  rw [Set.disjoint_left]
  intro t ht ht'
  have hn0 : 0 < n := nat_pos_of_big hn
  have hqpos : 0 < q := by omega
  have hq'pos : 0 < q' := by omega
  have h1 := (mem_cell_iff hn0 hqpos).mp ht
  have h2 := (mem_cell_iff hn0 hq'pos).mp ht'
  have hclose : |ctr q a - ctr q' a'| ≤ (280 : ℝ) / (n : ℝ) := by
    have tri : |ctr q a - ctr q' a'| ≤ |ctr q a - t| + |t - ctr q' a'| := by
      calc |ctr q a - ctr q' a'| = |(ctr q a - t) + (t - ctr q' a')| := by ring_nf
        _ ≤ |ctr q a - t| + |t - ctr q' a'| := abs_add_le _ _
    rw [abs_sub_comm (ctr q a) t] at tri
    have hd1 : (140 : ℝ) / ((q : ℝ) * (n : ℝ)) ≤ 140 / (n : ℝ) :=
      div_qn_le_div_n hn hq (by norm_num)
    have hd2 : (140 : ℝ) / ((q' : ℝ) * (n : ℝ)) ≤ 140 / (n : ℝ) :=
      div_qn_le_div_n hn hq' (by norm_num)
    have hle1 : |t - ctr q a| ≤ 140 / (n : ℝ) := le_trans h1.2 hd1
    have hle2 : |t - ctr q' a'| ≤ 140 / (n : ℝ) := le_trans h2.2 hd2
    have sum : (140 : ℝ) / (n : ℝ) + 140 / (n : ℝ) = 280 / (n : ℝ) := by ring_nf
    linarith
  by_cases heq : (a : ℝ) / q = (a' : ℝ) / q'
  · obtain ⟨haeq, hqeq⟩ := farey_eq hqpos hq'pos hcop hcop' heq
    exact hne (by cases hqeq; cases haeq; rfl)
  · have hsep := farey_sep hq hq' hq105 hq'105 heq
    have hsmall := small_bound hn
    unfold ctr at hclose
    linarith

end CollarStep

namespace CollarStep

lemma shift_disjoint_cell (n : ℕ) (hn : 4000000000000000000 ≤ n)
    {q a : ℕ} (hq : 1 ≤ q) (hq105 : q ≤ 105) (ha : a < q) (hcop : Nat.Coprime a q) :
    Disjoint (shift1 (cell n 1 0)) (cell n q a) := by
  rw [Set.disjoint_left]
  intro t ht htcell
  have hn0 : 0 < n := nat_pos_of_big hn
  have htmem : t - 1 ∈ cell n 1 0 := by simpa [shift1] using ht
  have h1 := (mem_cell_iff hn0 (by norm_num : 0 < 1)).mp htmem
  norm_num [ctr] at h1
  have hlo : (1 : ℝ) - 140 / (n : ℝ) ≤ t := by
    have hneg := (abs_le.mp h1.2).1
    linarith
  have hqpos : 0 < q := by omega
  have h2 := (mem_cell_iff hn0 hqpos).mp htcell
  have hc_le : ctr q a ≤ 1 - 1 / (q : ℝ) := ctr_le_sub hq ha
  have htupper : t ≤ (1 : ℝ) - 1 / (q : ℝ) + 140 / ((q : ℝ) * (n : ℝ)) := by
    have hp := (abs_le.mp h2.2).2
    linarith
  have hqle : (q : ℝ) ≤ 105 := by exact_mod_cast hq105
  have hinv : (1 : ℝ) / 105 ≤ 1 / (q : ℝ) := one_div_le_one_div_of_le (by positivity) hqle
  have hb := small_bound hn
  have hbig : (1 : ℝ) / 11025 < 1 / 105 := by norm_num
  have hqn : (140 : ℝ) / ((q : ℝ) * (n : ℝ)) ≤ 140 / (n : ℝ) :=
    div_qn_le_div_n hn hq (by norm_num)
  have hupper' : t ≤ (1 : ℝ) - 1 / 105 + 140 / (n : ℝ) := by
    linarith [htupper, hinv, hqn]
  have hsum : (140 : ℝ) / (n : ℝ) + 140 / (n : ℝ) = 280 / (n : ℝ) := by ring
  have hcontra : (1 : ℝ) / 105 ≤ 280 / (n : ℝ) := by
    linarith [hlo, hupper', hsum]
  linarith [hcontra, hb, hbig]

end CollarStep

namespace CollarStep

lemma annPos_integral (n q a : ℕ) (hn : 0 < n) (hq : 0 < q) (f : ℝ → ℝ) :
    ∫ t in annPos n q a, f t =
      ∫ β in (105 / ((q : ℝ) * (n : ℝ)))..(140 / ((q : ℝ) * (n : ℝ))), f (ctr q a + β) := by
  set L : ℝ := 105 / ((q : ℝ) * (n : ℝ)) with hL
  set U : ℝ := 140 / ((q : ℝ) * (n : ℝ)) with hU
  have hden : (0 : ℝ) < (q : ℝ) * (n : ℝ) := by positivity
  have hLU : L ≤ U := by
    rw [hL, hU]
    exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hden)
  have hLU' : ctr q a + L ≤ ctr q a + U := by linarith
  calc
    ∫ t in annPos n q a, f t = ∫ t in (ctr q a + L)..(ctr q a + U), f t := by
      unfold annPos
      rw [hL, hU]
      exact (intervalIntegral.integral_of_le hLU').symm
    _ = ∫ β in L..U, f (ctr q a + β) := by
      have h := intervalIntegral.integral_comp_add_right (fun x => f x) (ctr q a) (a := L) (b := U)
      simpa [add_comm, add_left_comm, add_assoc] using h.symm

lemma annNeg_integral (n q a : ℕ) (hn : 0 < n) (hq : 0 < q) (f : ℝ → ℝ) :
    ∫ t in annNeg n q a, f t =
      ∫ β in (-(140 / ((q : ℝ) * (n : ℝ))))..(-(105 / ((q : ℝ) * (n : ℝ)))), f (ctr q a + β) := by
  set L : ℝ := 105 / ((q : ℝ) * (n : ℝ)) with hL
  set U : ℝ := 140 / ((q : ℝ) * (n : ℝ)) with hU
  have hden : (0 : ℝ) < (q : ℝ) * (n : ℝ) := by positivity
  have hLU0 : L ≤ U := by
    rw [hL, hU]
    exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hden)
  have hLU : -U ≤ -L := by linarith
  have hLU' : ctr q a - U ≤ ctr q a - L := by linarith
  calc
    ∫ t in annNeg n q a, f t = ∫ t in Set.Ioc (ctr q a - U) (ctr q a - L), f t := by
      unfold annNeg
      rw [hL, hU]
      exact MeasureTheory.integral_Ico_eq_integral_Ioc
    _ = ∫ t in (ctr q a - U)..(ctr q a - L), f t := by
      exact (intervalIntegral.integral_of_le hLU').symm
    _ = ∫ β in (-U)..(-L), f (ctr q a + β) := by
      have h := intervalIntegral.integral_comp_add_right (fun x => f x) (ctr q a) (a := -U) (b := -L)
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h.symm

end CollarStep

namespace CollarStep

set_option maxRecDepth 100000 in
lemma cells_pairwise (n : ℕ) (hn : 4000000000000000000 ≤ n) :
    Set.Pairwise (↑fareyIdx : Set (Sigma fun _ : ℕ => ℕ))
      (fun i j => Disjoint (cell n i.1 i.2) (cell n j.1 j.2)) := by
  intro i hi j hj hij
  rcases Finset.mem_sigma.mp hi with ⟨hiq, hia⟩
  rcases Finset.mem_sigma.mp hj with ⟨hjq, hja⟩
  have hq1 : 1 ≤ i.1 := (Finset.mem_Icc.mp hiq).1
  have hq105 : i.1 ≤ 105 := (Finset.mem_Icc.mp hiq).2
  have hq1' : 1 ≤ j.1 := (Finset.mem_Icc.mp hjq).1
  have hq105' : j.1 ≤ 105 := (Finset.mem_Icc.mp hjq).2
  rcases Finset.mem_filter.mp hia with ⟨hia', hcop⟩
  rcases Finset.mem_filter.mp hja with ⟨hja', hcop'⟩
  have ha : i.2 < i.1 := Finset.mem_range.mp hia'
  have ha' : j.2 < j.1 := Finset.mem_range.mp hja'
  have hne : (i.1, i.2) ≠ (j.1, j.2) := by
    intro h
    apply hij
    cases i; cases j
    simp_all
  exact cells_disjoint n hn hq1 hq105 ha hcop hq1' hq105' ha' hcop' hne

set_option maxRecDepth 100000 in
lemma union_cells_disjoint_shift (n : ℕ) (hn : 4000000000000000000 ≤ n) :
    Disjoint (⋃ i ∈ fareyIdx, cell n i.1 i.2) (shift1 (cell n 1 0)) := by
  rw [Set.disjoint_left]
  intro t ht hs
  simp only [Set.mem_iUnion] at ht
  rcases ht with ⟨i, hi, htcell⟩
  rcases Finset.mem_sigma.mp hi with ⟨hiq, hia⟩
  have hq1 : 1 ≤ i.1 := (Finset.mem_Icc.mp hiq).1
  have hq105 : i.1 ≤ 105 := (Finset.mem_Icc.mp hiq).2
  rcases Finset.mem_filter.mp hia with ⟨hia', hcop⟩
  have ha : i.2 < i.1 := Finset.mem_range.mp hia'
  exact (Set.disjoint_left.mp (shift_disjoint_cell n hn hq1 hq105 ha hcop)) hs htcell

lemma cell_measurable (n q a : ℕ) : MeasurableSet (cell n q a) := by
  unfold cell annPos annNeg
  exact measurableSet_Ioc.union measurableSet_Ico

lemma shift_measurable (n : ℕ) : MeasurableSet (shift1 (cell n 1 0)) := by
  unfold shift1
  exact (cell_measurable n 1 0).preimage (measurable_id.sub measurable_const)

set_option maxRecDepth 100000 in
lemma collar_le_parts (n : ℕ) (hn : 4000000000000000000 ≤ n) (f : ℝ → ℝ)
    (hnonneg : ∀ t, 0 ≤ f t)
    (hintCells : ∀ i ∈ fareyIdx, IntegrableOn f (cell n i.1 i.2))
    (hintShift : IntegrableOn f (shift1 (cell n 1 0))) :
    ∫ t in collar n, f t
      ≤ (∑ i ∈ fareyIdx, (∫ t in cell n i.1 i.2, f t))
        + (∫ t in shift1 (cell n 1 0), f t) := by
  have hcov : collar n ⊆ (⋃ i ∈ fareyIdx, cell n i.1 i.2) ∪ shift1 (cell n 1 0) := by
    intro t ht
    have h := collar_subset_cells n hn ht
    simp only [Set.mem_iUnion] at h
    rcases h with ⟨q, hq, a, ha, hmem⟩
    rcases hmem with hcell | hshift
    · apply Or.inl
      exact Set.mem_iUnion.mpr ⟨Sigma.mk q a,
        Set.mem_iUnion.mpr ⟨by simp [fareyIdx, hq, ha], hcell⟩⟩
    · exact Or.inr hshift
  have hintUnion : IntegrableOn f ((⋃ i ∈ fareyIdx, cell n i.1 i.2) ∪ shift1 (cell n 1 0)) := by
    have h1 : IntegrableOn f (⋃ i ∈ fareyIdx, cell n i.1 i.2) := by
      exact integrableOn_finset_iUnion.2 hintCells
    exact h1.union hintShift
  have hmono : ∫ t in collar n, f t
      ≤ ∫ t in ((⋃ i ∈ fareyIdx, cell n i.1 i.2) ∪ shift1 (cell n 1 0)), f t := by
    apply setIntegral_mono_set hintUnion
    · exact Filter.Eventually.of_forall (fun t => hnonneg t)
    · exact Filter.Eventually.of_forall (fun t ht => hcov ht)
  have hsplit : ∫ t in ((⋃ i ∈ fareyIdx, cell n i.1 i.2) ∪ shift1 (cell n 1 0)), f t
      = (∫ t in (⋃ i ∈ fareyIdx, cell n i.1 i.2), f t)
        + (∫ t in shift1 (cell n 1 0), f t) := by
    rw [MeasureTheory.setIntegral_union (union_cells_disjoint_shift n hn) (shift_measurable n)
      (integrableOn_finset_iUnion.2 hintCells) hintShift]
  have hsum : ∫ t in (⋃ i ∈ fareyIdx, cell n i.1 i.2), f t
      = ∑ i ∈ fareyIdx, ∫ t in cell n i.1 i.2, f t := by
    exact MeasureTheory.integral_biUnion_finset fareyIdx
      (fun i hi => cell_measurable n i.1 i.2) (cells_pairwise n hn) hintCells
  calc
    ∫ t in collar n, f t ≤ ∫ t in ((⋃ i ∈ fareyIdx, cell n i.1 i.2) ∪ shift1 (cell n 1 0)), f t := hmono
    _ = (∫ t in (⋃ i ∈ fareyIdx, cell n i.1 i.2), f t) + (∫ t in shift1 (cell n 1 0), f t) := hsplit
    _ = (∑ i ∈ fareyIdx, (∫ t in cell n i.1 i.2, f t)) + (∫ t in shift1 (cell n 1 0), f t) := by
      simpa only using (congrArg (fun x : ℝ => x + (∫ t in shift1 (cell n 1 0), f t)) hsum)

end CollarStep
namespace CollarStep

set_option maxRecDepth 100000 in
lemma cell_integral_eq (n q a : ℕ) (hn : 0 < n) (hq : 0 < q) (f : ℝ → ℝ)
    (hint : IntegrableOn f (cell n q a)) :
    ∫ t in cell n q a, f t =
      (∫ β in (105 / ((q : ℝ) * (n : ℝ)))..(140 / ((q : ℝ) * (n : ℝ))), f (ctr q a + β))
      + (∫ β in (-(140 / ((q : ℝ) * (n : ℝ))))..(-(105 / ((q : ℝ) * (n : ℝ)))), f (ctr q a + β)) := by
  have hdisj : Disjoint (annPos n q a) (annNeg n q a) := by
    rw [Set.disjoint_left]
    intro t hp hn'
    simp only [annPos, annNeg, Set.mem_Ioc, Set.mem_Ico] at hp hn'
    have hL : (0 : ℝ) < 105 / ((q : ℝ) * (n : ℝ)) := by positivity
    linarith
  have hintP : IntegrableOn f (annPos n q a) := hint.mono_set (by
    unfold cell; intro t ht; exact Or.inl ht)
  have hintN : IntegrableOn f (annNeg n q a) := hint.mono_set (by
    unfold cell; intro t ht; exact Or.inr ht)
  calc
    ∫ t in cell n q a, f t = (∫ t in annPos n q a, f t) + (∫ t in annNeg n q a, f t) := by
      unfold cell
      rw [MeasureTheory.setIntegral_union hdisj measurableSet_Ico hintP hintN]
    _ = _ := by
      rw [annPos_integral n q a hn hq f, annNeg_integral n q a hn hq f]

lemma shift_integral_eq (n : ℕ) (f : ℝ → ℝ)
    (hper : ∀ (t : ℝ) (z : ℤ), f (t + (z : ℝ)) = f t)
    (hint : IntegrableOn f (shift1 (cell n 1 0))) :
    ∫ t in shift1 (cell n 1 0), f t = ∫ t in cell n 1 0, f t := by
  have hmeas : MeasurableSet (shift1 (cell n 1 0)) := shift_measurable n
  calc
    ∫ t in shift1 (cell n 1 0), f t
        = ∫ t, (shift1 (cell n 1 0)).indicator f t := by
            rw [MeasureTheory.integral_indicator hmeas]
    _ = ∫ t, (shift1 (cell n 1 0)).indicator f (t + 1) := by
            rw [MeasureTheory.integral_add_right_eq_self]
    _ = ∫ t, (cell n 1 0).indicator (fun t => f (t + 1)) t := by
            congr 1
            funext t
            unfold shift1
            by_cases ht : t ∈ cell n 1 0 <;> simp [ht]
    _ = ∫ t in cell n 1 0, f (t + 1) := by
            rw [MeasureTheory.integral_indicator (cell_measurable n 1 0)]
    _ = ∫ t in cell n 1 0, f t := by
            congr 1
            funext t
            exact hper t 1

end CollarStep

namespace CollarStep

/-- The distinguished index `(q,a) = (1,0)`, whose annulus sits next to the endpoints
`0` and `1` of the unit interval. -/
abbrev idx10 : Sigma fun _ : ℕ => ℕ := Sigma.mk 1 0

/-- The Farey index set with the distinguished index removed. -/
abbrev fareyIdx' : Finset (Sigma fun _ : ℕ => ℕ) := fareyIdx.erase idx10

lemma idx10_mem_fareyIdx : idx10 ∈ fareyIdx := by
  simp [idx10, fareyIdx]

lemma annPos_subset_cell (n q a : ℕ) : annPos n q a ⊆ cell n q a := by
  intro t ht
  unfold cell
  exact Or.inl ht

lemma annNeg_subset_cell (n q a : ℕ) : annNeg n q a ⊆ cell n q a := by
  intro t ht
  unfold cell
  exact Or.inr ht

lemma shift1_annNeg_subset_cell (n : ℕ) : shift1 (annNeg n 1 0) ⊆ shift1 (cell n 1 0) := by
  intro t ht
  change t - 1 ∈ cell n 1 0
  change t - 1 ∈ annNeg n 1 0 at ht
  exact annNeg_subset_cell n 1 0 ht

lemma cell10_mem_annNeg_of_le_one {n : ℕ} (hn : 0 < n) {t : ℝ} (ht1 : t ≤ 1)
    (ht : t - 1 ∈ cell n 1 0) : t - 1 ∈ annNeg n 1 0 := by
  have hparts : t - 1 ∈ annPos n 1 0 ∨ t - 1 ∈ annNeg n 1 0 := by
    simpa [cell] using ht
  rcases hparts with hp | hn'
  · simp [annPos, ctr] at hp
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hp0 : (0 : ℝ) < 105 / (n : ℝ) := by positivity
    linarith
  · exact hn'

lemma cell10_mem_annPos_of_nonneg {n : ℕ} (hn : 0 < n) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ∈ cell n 1 0) : t ∈ annPos n 1 0 := by
  have hparts : t ∈ annPos n 1 0 ∨ t ∈ annNeg n 1 0 := by
    simpa [cell] using ht
  rcases hparts with hp | hn'
  · exact hp
  · simp [annNeg, ctr] at hn'
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hp0 : (0 : ℝ) < 105 / (n : ℝ) := by positivity
    linarith

lemma annNeg10_neg {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ∈ annNeg n 1 0) : t < 0 := by
  simp [annNeg, ctr] at ht
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hp0 : (0 : ℝ) < 105 / (n : ℝ) := by positivity
  linarith

lemma annPos_measurable (n : ℕ) : MeasurableSet (annPos n 1 0) := by
  unfold annPos
  exact measurableSet_Ioc

lemma annNeg_measurable (n : ℕ) : MeasurableSet (annNeg n 1 0) := by
  unfold annNeg
  exact measurableSet_Ico

lemma shift_annNeg_measurable (n : ℕ) : MeasurableSet (shift1 (annNeg n 1 0)) := by
  unfold shift1
  exact (annNeg_measurable n).preimage (measurable_id.sub measurable_const)

end CollarStep

namespace CollarStep

/-- The `z = 1` arc around `0/1` that meets the unit interval lies in the translated
negative half of the annulus at `(1,0)`. -/
lemma shift_arc10_mem_annNeg {n : ℕ} (hn : 4000000000000000000 ≤ n)
    {t : ℝ} {q a : ℕ} (ht1 : t ≤ 1) (hq1 : 1 ≤ q) (ha : a < q) (hcop : Nat.Coprime a q)
    (h105 : 105 / ((q : ℝ) * (n : ℝ)) < |t - ((a : ℝ) / q + (1 : ℝ))|)
    (hz : |t - ((a : ℝ) / q + (1 : ℝ))| ≤ 140 / ((q : ℝ) * (n : ℝ))) :
    t - 1 ∈ annNeg n 1 0 := by
  have ha0 : a = 0 := by
    by_contra hane
    have ha1 : 1 ≤ a := by omega
    have hctr1 : (1 : ℝ) / (q : ℝ) ≤ ctr q a := ctr_ge_inv ha1
    have hdiff0 : t - (ctr q a + 1) ≤ - ((1 : ℝ) / (q : ℝ)) := by
      linarith
    have hdiff : t - ((a : ℝ) / q + (1 : ℝ)) ≤ - ((1 : ℝ) / (q : ℝ)) := by
      simpa [ctr] using hdiff0
    have hneg : (1 : ℝ) / (q : ℝ) ≤ -(t - ((a : ℝ) / q + (1 : ℝ))) := by
      linarith
    have hself : -(t - ((a : ℝ) / q + (1 : ℝ))) ≤ |t - ((a : ℝ) / q + (1 : ℝ))| := by
      have hx := le_abs_self (-(t - ((a : ℝ) / q + (1 : ℝ))))
      rw [abs_neg] at hx
      exact hx
    have habs : (1 : ℝ) / (q : ℝ) ≤ |t - ((a : ℝ) / q + (1 : ℝ))| := le_trans hneg hself
    have hbig : (140 : ℝ) / ((q : ℝ) * (n : ℝ)) < 1 / (q : ℝ) := div140_lt_inv hn hq1
    linarith
  subst ha0
  have hq1' : q = 1 := (Nat.coprime_zero_left q).mp hcop
  subst hq1'
  have htcell : t - 1 ∈ cell n 1 0 := by
    apply (mem_cell_iff (nat_pos_of_big hn) (by norm_num : 0 < 1)).mpr
    constructor
    · simpa [ctr] using h105
    · simpa [ctr] using hz
  exact cell10_mem_annNeg_of_le_one (nat_pos_of_big hn) ht1 htcell

set_option maxRecDepth 100000 in
/-- Covering of the collar by the Farey cells with `(1,0)` deleted, the positive half of
the annulus at `(1,0)`, and the full translate of that annulus. -/
lemma collar_subset_erase_full (n : ℕ) (hn : 4000000000000000000 ≤ n) :
    collar n ⊆ (⋃ i ∈ fareyIdx', cell n i.1 i.2) ∪ annPos n 1 0 ∪ shift1 (cell n 1 0) := by
  intro t ht
  have h := collar_subset_cells n hn ht
  simp only [Set.mem_iUnion] at h
  rcases h with ⟨q, hq, a, ha, hmem⟩
  have ht0 : 0 ≤ t := ht.1.1.1
  rcases hmem with hcell | hshift
  · by_cases hqa : (q, a) = (1, 0)
    · have hqeq : q = 1 := congrArg Prod.fst hqa
      have haeq : a = 0 := congrArg Prod.snd hqa
      have htcell10 : t ∈ cell n 1 0 := by simpa [hqeq, haeq] using hcell
      exact Or.inl (Or.inr (cell10_mem_annPos_of_nonneg (nat_pos_of_big hn) ht0 htcell10))
    · apply Or.inl
      apply Or.inl
      refine Set.mem_iUnion.mpr ⟨(Sigma.mk q a : Sigma fun _ : ℕ => ℕ), ?_⟩
      refine Set.mem_iUnion.mpr ⟨?_, hcell⟩
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro hsig
        apply hqa
        cases hsig
        rfl
      · have hmem : (Sigma.mk q a : Sigma fun _ : ℕ => ℕ) ∈ fareyIdx := by
          unfold fareyIdx
          exact Finset.mem_sigma.mpr ⟨hq, ha⟩
        exact hmem
  · exact Or.inr hshift

set_option maxRecDepth 100000 in
/-- The refined covering: the translate is restricted to the half that actually meets
the unit interval. -/
lemma collar_subset_erase_refined (n : ℕ) (hn : 4000000000000000000 ≤ n) :
    collar n ⊆ (⋃ i ∈ fareyIdx', cell n i.1 i.2) ∪ (annPos n 1 0 ∪ shift1 (annNeg n 1 0)) := by
  intro t ht
  have hn0 : 0 < n := nat_pos_of_big hn
  have ht0 : 0 ≤ t := ht.1.1.1
  have ht1 : t ≤ 1 := ht.1.1.2
  have hnot : t ∉ arcs n 105 := ht.1.2
  rcases ht.2 with ⟨q, a, z, hq1, hq105, ha, hcop, hzarc⟩
  have h105 : 105 / ((q : ℝ) * (n : ℝ)) < |t - ((a : ℝ) / q + (z : ℝ))| := by
    rw [not_mem_arcs_iff] at hnot
    exact hnot q a z hq1 hq105 ha hcop
  have hz3 := int_bound hn ht0 ht1 hq1 ha hzarc
  rcases hz3 with rfl | rfl | rfl
  · have hc_le : ctr q a ≤ 1 - 1 / (q : ℝ) := ctr_le_sub hq1 ha
    have hdiff0 : (1 : ℝ) / (q : ℝ) ≤ t - (ctr q a - 1) := by
      linarith
    have hdiff : (1 : ℝ) / (q : ℝ) ≤ |t - ((a : ℝ) / q + ((-1 : ℤ) : ℝ))| := by
      have h0 : (1 : ℝ) / (q : ℝ) ≤ t - ((a : ℝ) / q - 1) := by
        simpa [ctr] using hdiff0
      have h1 : t - ((a : ℝ) / q - 1) ≤ |t - ((a : ℝ) / q - 1)| := le_abs_self _
      simpa [sub_eq_add_neg] using (le_trans h0 h1)
    have hbig : (140 : ℝ) / ((q : ℝ) * (n : ℝ)) < 1 / (q : ℝ) := div140_lt_inv hn hq1
    linarith
  · have hcell : t ∈ cell n q a := (mem_cell_iff hn0 (by omega : 0 < q)).mpr
      ⟨by simpa [ctr] using h105, by simpa [ctr] using hzarc⟩
    by_cases hqa : (q, a) = (1, 0)
    · have hqeq : q = 1 := congrArg Prod.fst hqa
      have haeq : a = 0 := congrArg Prod.snd hqa
      have htcell10 : t ∈ cell n 1 0 := by simpa [hqeq, haeq] using hcell
      exact Or.inr (Or.inl (cell10_mem_annPos_of_nonneg hn0 ht0 htcell10))
    · apply Or.inl
      refine Set.mem_iUnion.mpr ⟨(Sigma.mk q a : Sigma fun _ : ℕ => ℕ), ?_⟩
      refine Set.mem_iUnion.mpr ⟨?_, hcell⟩
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro hsig
        apply hqa
        cases hsig
        rfl
      · have hmem : (Sigma.mk q a : Sigma fun _ : ℕ => ℕ) ∈ fareyIdx := by
          unfold fareyIdx
          apply Finset.mem_sigma.mpr
          constructor
          · exact Finset.mem_Icc.mpr ⟨hq1, hq105⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, hcop⟩
        exact hmem
  · have htann : t - 1 ∈ annNeg n 1 0 := by
      apply shift_arc10_mem_annNeg hn ht1 hq1 ha hcop
      · exact h105
      · exact hzarc
    exact Or.inr (Or.inr (by simpa [shift1] using htann))

end CollarStep

namespace CollarStep

/-- The positive half of the annulus at `(1,0)` is disjoint from the translate of the
full annulus: the former lies below `1/11025`, the latter's unit-interval part lies above
`1 - 1/11025`, and its other part lies above `1`. -/
lemma annPos_disjoint_shift (n : ℕ) (hn : 4000000000000000000 ≤ n) :
    Disjoint (annPos n 1 0) (shift1 (cell n 1 0)) := by
  rw [Set.disjoint_left]
  intro t htpos htshift
  have htmem : t - 1 ∈ cell n 1 0 := by simpa [shift1] using htshift
  have htparts : t - 1 ∈ annPos n 1 0 ∨ t - 1 ∈ annNeg n 1 0 := by
    simpa [cell] using htmem
  have ht_le : t < 1 / 11025 := by
    have hp := htpos
    simp [annPos, ctr] at hp
    have hs := small_140 hn
    linarith
  rcases htparts with hp | hn'
  · simp [annPos, ctr] at hp
    have hnR : (0 : ℝ) < (n : ℝ) := real_pos_of_big hn
    have hp0 : (0 : ℝ) < 105 / (n : ℝ) := by positivity
    linarith
  · simp [annNeg, ctr] at hn'
    have hs := small_140 hn
    have hfrac : (1 : ℝ) / 11025 < 1 - 1 / 11025 := by norm_num
    linarith

lemma annPos_disjoint_shift_annNeg (n : ℕ) (hn : 4000000000000000000 ≤ n) :
    Disjoint (annPos n 1 0) (shift1 (annNeg n 1 0)) := by
  rw [Set.disjoint_left]
  intro t htpos htshift
  exact Set.disjoint_left.mp (annPos_disjoint_shift n hn) htpos (shift1_annNeg_subset_cell n htshift)

set_option maxRecDepth 100000 in
lemma annPos_disjoint_cell_erase (n : ℕ) (hn : 4000000000000000000 ≤ n)
    {i : Sigma fun _ : ℕ => ℕ} (hi : i ∈ fareyIdx') :
    Disjoint (annPos n 1 0) (cell n i.1 i.2) := by
  have hiFarey : i ∈ fareyIdx := (Finset.mem_erase.mp hi).2
  rcases Finset.mem_sigma.mp hiFarey with ⟨hiq, hia⟩
  have hiq1 : 1 ≤ i.1 := (Finset.mem_Icc.mp hiq).1
  have hiq105 : i.1 ≤ 105 := (Finset.mem_Icc.mp hiq).2
  rcases Finset.mem_filter.mp hia with ⟨hiaR, hcop⟩
  have hia_lt : i.2 < i.1 := Finset.mem_range.mp hiaR
  have hpairne : (i.1, i.2) ≠ (1, 0) := by
    intro h
    have hine : i ≠ idx10 := (Finset.mem_erase.mp hi).1
    apply hine
    cases i with
    | mk q a =>
      simp only at h
      have hqeq : q = 1 := congrArg Prod.fst h
      have haeq : a = 0 := congrArg Prod.snd h
      subst hqeq
      subst haeq
      rfl
  have hd : Disjoint (cell n 1 0) (cell n i.1 i.2) :=
    cells_disjoint n hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hiq1 hiq105 hia_lt hcop (fun h => hpairne h.symm)
  exact Disjoint.mono (annPos_subset_cell n 1 0) le_rfl hd

set_option maxRecDepth 100000 in
lemma union_cells_erase_disjoint_annPos (n : ℕ) (hn : 4000000000000000000 ≤ n) :
    Disjoint (⋃ i ∈ fareyIdx', cell n i.1 i.2) (annPos n 1 0) := by
  rw [Set.disjoint_left]
  intro t ht hpa
  simp only [Set.mem_iUnion] at ht
  rcases ht with ⟨i, hi, htcell⟩
  exact Set.disjoint_left.mp (annPos_disjoint_cell_erase n hn hi) hpa htcell

set_option maxRecDepth 100000 in
lemma union_cells_erase_disjoint_shift (n : ℕ) (hn : 4000000000000000000 ≤ n) :
    Disjoint (⋃ i ∈ fareyIdx', cell n i.1 i.2) (shift1 (cell n 1 0)) := by
  rw [Set.disjoint_left]
  intro t ht hs
  simp only [Set.mem_iUnion] at ht
  rcases ht with ⟨i, hi, htcell⟩
  have hiFarey : i ∈ fareyIdx := (Finset.mem_erase.mp hi).2
  rcases Finset.mem_sigma.mp hiFarey with ⟨hiq, hia⟩
  have hiq1 : 1 ≤ i.1 := (Finset.mem_Icc.mp hiq).1
  have hiq105 : i.1 ≤ 105 := (Finset.mem_Icc.mp hiq).2
  rcases Finset.mem_filter.mp hia with ⟨hiaR, hcop⟩
  have hia_lt : i.2 < i.1 := Finset.mem_range.mp hiaR
  exact Set.disjoint_left.mp (shift_disjoint_cell n hn hiq1 hiq105 hia_lt hcop) hs htcell

lemma union_cells_erase_disjoint_shift_annNeg (n : ℕ) (hn : 4000000000000000000 ≤ n) :
    Disjoint (⋃ i ∈ fareyIdx', cell n i.1 i.2) (shift1 (annNeg n 1 0)) := by
  rw [Set.disjoint_left]
  intro t ht hs
  exact Set.disjoint_left.mp (union_cells_erase_disjoint_shift n hn) ht
    (shift1_annNeg_subset_cell n hs)

lemma union_cells_erase_disjoint_union (n : ℕ) (hn : 4000000000000000000 ≤ n) :
    Disjoint (⋃ i ∈ fareyIdx', cell n i.1 i.2) (annPos n 1 0 ∪ shift1 (annNeg n 1 0)) := by
  rw [Set.disjoint_left]
  intro t ht hu
  rcases hu with hpa | hsa
  · exact Set.disjoint_left.mp (union_cells_erase_disjoint_annPos n hn) ht hpa
  · exact Set.disjoint_left.mp (union_cells_erase_disjoint_shift_annNeg n hn) ht hsa

/-- Periodicity transports the integral over the translate of the negative half of the
`n 1 0` annulus back to that half. -/
lemma shift_annNeg_integral_eq (n : ℕ) (f : ℝ → ℝ)
    (hper : ∀ {t : ℝ}, t ∈ annNeg n 1 0 → f (t + 1) = f t)
    (hint : IntegrableOn f (shift1 (annNeg n 1 0))) :
    ∫ t in shift1 (annNeg n 1 0), f t = ∫ t in annNeg n 1 0, f t := by
  have hmeas : MeasurableSet (shift1 (annNeg n 1 0)) := shift_annNeg_measurable n
  calc
    ∫ t in shift1 (annNeg n 1 0), f t
        = ∫ t, (shift1 (annNeg n 1 0)).indicator f t := by
            rw [MeasureTheory.integral_indicator hmeas]
    _ = ∫ t, (shift1 (annNeg n 1 0)).indicator f (t + 1) := by
            rw [MeasureTheory.integral_add_right_eq_self]
    _ = ∫ t, (annNeg n 1 0).indicator (fun t => f (t + 1)) t := by
            congr 1
            funext t
            unfold shift1
            by_cases ht : t ∈ annNeg n 1 0 <;> simp [ht]
    _ = ∫ t in annNeg n 1 0, f (t + 1) := by
            rw [MeasureTheory.integral_indicator (annNeg_measurable n)]
    _ = ∫ t in annNeg n 1 0, f t := by
            apply MeasureTheory.setIntegral_congr_fun (annNeg_measurable n)
            intro t ht
            exact hper ht

end CollarStep

namespace CollarStep

set_option maxRecDepth 100000 in
lemma collar_le_sum (n : ℕ) (hn : 4000000000000000000 ≤ n) (f : ℝ → ℝ)
    (hnonneg : ∀ t, 0 ≤ f t) (hper : ∀ {t : ℝ}, t ∈ annNeg n 1 0 → f (t + 1) = f t)
    (hintCells : ∀ i ∈ fareyIdx, IntegrableOn f (cell n i.1 i.2))
    (hintShift : IntegrableOn f (shift1 (cell n 1 0))) :
    ∫ t in collar n, f t
      ≤ ∑ q ∈ Finset.Icc 1 105, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ((∫ β in (105 / ((q:ℝ)*(n:ℝ)))..(140 / ((q:ℝ)*(n:ℝ))), f ((a:ℝ)/q + β))
           + (∫ β in (-(140 / ((q:ℝ)*(n:ℝ))))..(-(105 / ((q:ℝ)*(n:ℝ)))), f ((a:ℝ)/q + β))) := by
  have hn0 : 0 < n := nat_pos_of_big hn
  let termVal : (Sigma fun _ : ℕ => ℕ) → ℝ := fun i =>
      (∫ β in (105 / ((i.1 : ℝ) * (n : ℝ)))..(140 / ((i.1 : ℝ) * (n : ℝ))),
        f ((i.2 : ℝ) / i.1 + β))
      + (∫ β in (-(140 / ((i.1 : ℝ) * (n : ℝ))))..(-(105 / ((i.1 : ℝ) * (n : ℝ)))),
        f ((i.2 : ℝ) / i.1 + β))
  have hintU1 : IntegrableOn f (⋃ i ∈ fareyIdx', cell n i.1 i.2) := by
    apply integrableOn_finset_iUnion.2
    intro i hi
    exact hintCells i (Finset.mem_of_mem_erase hi)
  have hintAnnPos : IntegrableOn f (annPos n 1 0) :=
    (hintCells idx10 idx10_mem_fareyIdx).mono_set (annPos_subset_cell n 1 0)
  have hintShiftAN : IntegrableOn f (shift1 (annNeg n 1 0)) :=
    hintShift.mono_set (shift1_annNeg_subset_cell n)
  have hintU2 : IntegrableOn f (annPos n 1 0 ∪ shift1 (annNeg n 1 0)) :=
    hintAnnPos.union hintShiftAN
  have hintUnion : IntegrableOn f
      ((⋃ i ∈ fareyIdx', cell n i.1 i.2) ∪ (annPos n 1 0 ∪ shift1 (annNeg n 1 0))) :=
    hintU1.union hintU2
  have hcov := collar_subset_erase_refined n hn
  have hmono : ∫ t in collar n, f t
      ≤ ∫ t in ((⋃ i ∈ fareyIdx', cell n i.1 i.2) ∪ (annPos n 1 0 ∪ shift1 (annNeg n 1 0))), f t := by
    apply setIntegral_mono_set hintUnion
    · exact Filter.Eventually.of_forall (fun t => hnonneg t)
    · exact Filter.Eventually.of_forall (fun t ht => hcov ht)
  have hmeasU2 : MeasurableSet (annPos n 1 0 ∪ shift1 (annNeg n 1 0)) :=
    (annPos_measurable n).union (shift_annNeg_measurable n)
  have hsplit1 :
      ∫ t in ((⋃ i ∈ fareyIdx', cell n i.1 i.2) ∪ (annPos n 1 0 ∪ shift1 (annNeg n 1 0))), f t
        = (∫ t in (⋃ i ∈ fareyIdx', cell n i.1 i.2), f t)
          + (∫ t in (annPos n 1 0 ∪ shift1 (annNeg n 1 0)), f t) := by
    rw [MeasureTheory.setIntegral_union (union_cells_erase_disjoint_union n hn) hmeasU2 hintU1 hintU2]
  have hsplit2 :
      ∫ t in (annPos n 1 0 ∪ shift1 (annNeg n 1 0)), f t
        = (∫ t in annPos n 1 0, f t) + (∫ t in shift1 (annNeg n 1 0), f t) := by
    rw [MeasureTheory.setIntegral_union (annPos_disjoint_shift_annNeg n hn)
      (shift_annNeg_measurable n) hintAnnPos hintShiftAN]
  have hsumU1 : ∫ t in (⋃ i ∈ fareyIdx', cell n i.1 i.2), f t
      = ∑ i ∈ fareyIdx', (∫ t in cell n i.1 i.2, f t) := by
    apply MeasureTheory.integral_biUnion_finset
    · intro i hi
      exact cell_measurable n i.1 i.2
    · exact Set.Pairwise.mono (by
        intro i hi
        exact (Finset.mem_erase.mp hi).2) (cells_pairwise n hn)
    · intro i hi
      exact hintCells i (Finset.mem_of_mem_erase hi)
  have hbound : ∫ t in collar n, f t
      ≤ (∑ i ∈ fareyIdx', (∫ t in cell n i.1 i.2, f t))
        + (∫ t in annPos n 1 0, f t)
        + (∫ t in shift1 (annNeg n 1 0), f t) := by
    calc
      ∫ t in collar n, f t
          ≤ ∫ t in ((⋃ i ∈ fareyIdx', cell n i.1 i.2) ∪ (annPos n 1 0 ∪ shift1 (annNeg n 1 0))), f t := hmono
      _ = (∫ t in (⋃ i ∈ fareyIdx', cell n i.1 i.2), f t)
          + (∫ t in (annPos n 1 0 ∪ shift1 (annNeg n 1 0)), f t) := hsplit1
      _ = (∑ i ∈ fareyIdx', (∫ t in cell n i.1 i.2, f t))
          + ((∫ t in annPos n 1 0, f t) + (∫ t in shift1 (annNeg n 1 0), f t)) := by
        rw [hsumU1, hsplit2]
      _ = (∑ i ∈ fareyIdx', (∫ t in cell n i.1 i.2, f t))
          + (∫ t in annPos n 1 0, f t)
          + (∫ t in shift1 (annNeg n 1 0), f t) := by ring
  have hcellTerm : ∀ i ∈ fareyIdx, (∫ t in cell n i.1 i.2, f t) = termVal i := by
    intro i hi
    rcases Finset.mem_sigma.mp hi with ⟨hiq, hia⟩
    have hi1 : 1 ≤ i.1 := (Finset.mem_Icc.mp hiq).1
    have hi0 : 0 < i.1 := by omega
    have h := cell_integral_eq n i.1 i.2 hn0 hi0 f (hintCells i hi)
    simpa [termVal, ctr] using h
  have hAPaddS : (∫ t in annPos n 1 0, f t) + (∫ t in shift1 (annNeg n 1 0), f t)
      = termVal idx10 := by
    have hp := annPos_integral n 1 0 hn0 (by norm_num : 0 < 1) f
    have hs := shift_annNeg_integral_eq n f hper hintShiftAN
    have hn' := annNeg_integral n 1 0 hn0 (by norm_num : 0 < 1) f
    rw [hp, hs, hn']
    simp [termVal, idx10, ctr]
  have hsumEq : (∑ i ∈ fareyIdx', (∫ t in cell n i.1 i.2, f t))
        + (∫ t in annPos n 1 0, f t) + (∫ t in shift1 (annNeg n 1 0), f t)
      = ∑ i ∈ fareyIdx, termVal i := by
    have h1 : (∑ i ∈ fareyIdx', (∫ t in cell n i.1 i.2, f t))
        = ∑ i ∈ fareyIdx', termVal i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hcellTerm i (Finset.mem_of_mem_erase hi)
    rw [h1]
    have hassoc : (∑ i ∈ fareyIdx', termVal i) + (∫ t in annPos n 1 0, f t)
          + (∫ t in shift1 (annNeg n 1 0), f t)
        = (∑ i ∈ fareyIdx', termVal i)
          + ((∫ t in annPos n 1 0, f t) + (∫ t in shift1 (annNeg n 1 0), f t)) := by ring
    rw [hassoc, hAPaddS]
    exact Finset.sum_erase_add fareyIdx termVal idx10_mem_fareyIdx
  calc
    ∫ t in collar n, f t
        ≤ (∑ i ∈ fareyIdx', (∫ t in cell n i.1 i.2, f t))
          + (∫ t in annPos n 1 0, f t)
          + (∫ t in shift1 (annNeg n 1 0), f t) := hbound
    _ = ∑ i ∈ fareyIdx, termVal i := hsumEq
    _ = ∑ q ∈ Finset.Icc 1 105, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ((∫ β in (105 / ((q : ℝ) * (n : ℝ)))..(140 / ((q : ℝ) * (n : ℝ))), f ((a : ℝ) / q + β))
           + (∫ β in (-(140 / ((q : ℝ) * (n : ℝ))))..(-(105 / ((q : ℝ) * (n : ℝ)))), f ((a : ℝ) / q + β))) := by
      simpa [fareyIdx, termVal] using
        (Finset.sum_sigma (Finset.Icc 1 105)
          (fun q => (Finset.range q).filter (fun a => Nat.Coprime a q)) termVal)

end CollarStep

end
end CollarGeom

namespace MassModel
noncomputable section

def E (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

/-- The finite geometric exponential sum `sum_{k=1}^{n} E (k beta)`. -/
def V (n : ℕ) (β : ℝ) : ℂ := ∑ k ∈ Finset.Icc 1 n, E ((k : ℝ) * β)

/-- The sharp chord lower bound for the sine on `[0, 1/2]`. -/
lemma sine_lower (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1 / 2) :
    2 * β ≤ Real.sin (Real.pi * β) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hle : Real.pi * β ≤ Real.pi / 2 := by nlinarith
  have h := Real.mul_le_sin (x := Real.pi * β) (by positivity) hle
  have hcalc : 2 / Real.pi * (Real.pi * β) = 2 * β := by
    field_simp
  linarith [h, hcalc]

/-- The requested form with coefficient 99/100 is false: it fails at `β = 1/2`. -/
lemma sine_99_false :
    ¬ ∀ β : ℝ, 0 < β → β ≤ 1 / 2 →
      (99 / 100 : ℝ) * Real.pi * β ≤ Real.sin (Real.pi * β) := by
  intro h
  have h1 := h (1 / 2) (by norm_num) (by norm_num)
  have h2 : Real.pi * (1 / 2) = Real.pi / 2 := by ring
  rw [h2, Real.sin_pi_div_two] at h1
  nlinarith [Real.pi_gt_three]

lemma E_nat_cast (k : ℕ) (β : ℝ) : E ((k : ℝ) * β) = (E β) ^ k := by
  unfold E
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma V_eq_pow (n : ℕ) (β : ℝ) : V n β = ∑ k ∈ Finset.Icc 1 n, (E β) ^ k :=
  Finset.sum_congr rfl fun k _ => E_nat_cast k β

/-- Geometric series bound for a point on the unit circle. -/
lemma geometric_norm_bound (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) (hn : 1 ≤ n) :
    ‖∑ k ∈ Finset.Icc 1 n, z ^ k‖ * ‖1 - z‖ ≤ 2 := by
  have hIcc : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext x
    simp
  rw [hIcc]
  have hmn : 1 ≤ n + 1 := by omega
  have hkey := geom_sum_Ico_mul_neg z hmn
  have hnorm : ‖∑ i ∈ Finset.Ico 1 (n + 1), z ^ i‖ * ‖1 - z‖
      = ‖z ^ 1 - z ^ (n + 1)‖ := by
    rw [← norm_mul, hkey]
  have hle : ‖z ^ 1 - z ^ (n + 1)‖ ≤ 2 := by
    have h1 : ‖z ^ (n + 1)‖ = 1 := by
      rw [norm_pow, hz, one_pow]
    calc ‖z ^ 1 - z ^ (n + 1)‖ ≤ ‖z ^ 1‖ + ‖z ^ (n + 1)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz, one_pow, h1]; norm_num
  linarith

lemma norm_one_sub_E (β : ℝ) (hβ : 0 < β) (hβ2 : β ≤ 1 / 2) :
    ‖1 - E β‖ = 2 * Real.sin (Real.pi * β) := by
  have hE : E β = Complex.exp (Complex.I * (((2 * Real.pi * β : ℝ)) : ℂ)) := by
    unfold E
    rw [mul_comm]
  rw [hE, ← norm_neg, neg_sub]
  rw [Complex.norm_exp_I_mul_ofReal_sub_one]
  have hsin : (2 * Real.pi * β) / 2 = Real.pi * β := by ring
  rw [hsin, Real.norm_eq_abs, abs_of_pos]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hlt : Real.pi * β < Real.pi := by nlinarith
  have hpos : 0 < Real.sin (Real.pi * β) := Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt
  linarith

lemma norm_V_le_one_sub (n : ℕ) (hn : 1 ≤ n) (β : ℝ) (hβ : 0 < β) (hβ2 : β ≤ 1 / 2) :
    ‖V n β‖ ≤ 1 / Real.sin (Real.pi * β) := by
  have hz : ‖E β‖ = 1 := by
    unfold E
    exact Complex.norm_exp_ofReal_mul_I _
  have hb := geometric_norm_bound (E β) hz n hn
  rw [← V_eq_pow n β] at hb
  have hden : ‖1 - E β‖ = 2 * Real.sin (Real.pi * β) := norm_one_sub_E β hβ hβ2
  have hsin : 0 < Real.sin (Real.pi * β) := by
    have hlt : Real.pi * β < Real.pi := by nlinarith [Real.pi_pos]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt
  have hpos : 0 < ‖1 - E β‖ := by rw [hden]; linarith
  have hstep : ‖V n β‖ ≤ 2 / ‖1 - E β‖ := (le_div_iff₀ hpos).mpr hb
  calc ‖V n β‖ ≤ 2 / ‖1 - E β‖ := hstep
    _ = 1 / Real.sin (Real.pi * β) := by
      rw [hden]
      field_simp

lemma norm_V_le (n : ℕ) (hn : 1 ≤ n) (β : ℝ) (hβ : 0 < β) (hβ2 : β ≤ 1 / 2) :
    ‖V n β‖ ≤ 1 / (2 * β) := by
  have h1 : ‖V n β‖ ≤ 1 / Real.sin (Real.pi * β) := norm_V_le_one_sub n hn β hβ hβ2
  have h2 : 2 * β ≤ Real.sin (Real.pi * β) := sine_lower β hβ.le hβ2
  have hpos : 0 < 2 * β := by linarith
  have h3 : 1 / Real.sin (Real.pi * β) ≤ 1 / (2 * β) := one_div_le_one_div_of_le hpos h2
  linarith


lemma integral_inv_sq_Ioc (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in Set.Ioc a b, (x ^ 2)⁻¹ = a⁻¹ - b⁻¹ := by
  rw [← intervalIntegral.integral_of_le hab]
  have hderiv : deriv (fun x : ℝ => -x⁻¹) = fun x : ℝ => (x ^ 2)⁻¹ := by
    funext x
    simp [deriv_inv]
  have hdiff : ∀ x ∈ Set.uIcc a b, DifferentiableAt ℝ (fun x : ℝ => -x⁻¹) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := by
      have : a ≤ x := hx.1
      linarith
    exact (hasDerivAt_inv hx0).neg.differentiableAt
  have hint : IntervalIntegrable (deriv (fun x : ℝ => -x⁻¹)) volume a b := by
    rw [hderiv]
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.inv₀
    · exact (continuous_pow 2).continuousOn
    · intro x hx
      rw [Set.uIcc_of_le hab] at hx
      have hx0 : x ≠ 0 := by
        have : a ≤ x := hx.1
        linarith
      exact pow_ne_zero 2 hx0
  have hftc := intervalIntegral.integral_deriv_eq_sub hdiff hint
  rw [hderiv] at hftc
  rw [hftc]
  ring

/-- Mass of the model bound on the annulus `(105 / (q n), 140 / (q n)]`.
The value `q n / 1680` is exactly `(1 / 8) * (q n) / 210`. -/

lemma sin_sq_half_sub_cos (x : ℝ) : Real.sin x ^ 2 = (1 - Real.cos (2 * x)) / 2 := by
  have h2 := Real.cos_two_mul x
  have h1 := Real.sin_sq x
  nlinarith [h1, h2]

/-- The general (unsigned) form of the kernel identity, without sign hypotheses. -/
lemma norm_one_sub_E_abs (β : ℝ) : ‖1 - E β‖ = 2 * |Real.sin (Real.pi * β)| := by
  have hE : E β = Complex.exp (Complex.I * (((2 * Real.pi * β : ℝ)) : ℂ)) := by
    unfold E
    rw [mul_comm]
  rw [hE, ← norm_neg, neg_sub, Complex.norm_exp_I_mul_ofReal_sub_one]
  have hsin : (2 * Real.pi * β) / 2 = Real.pi * β := by ring
  rw [hsin, Real.norm_eq_abs, abs_mul]
  norm_num

/-- The exact Fejer-type identity: the modulus of the sum is the sine ratio. -/
lemma norm_V_mul_abs_sin (n : ℕ) (β : ℝ) :
    ‖V n β‖ * |Real.sin (Real.pi * β)| = |Real.sin (Real.pi * (n : ℝ) * β)| := by
  have hz : ‖E β‖ = 1 := by
    unfold E
    exact Complex.norm_exp_ofReal_mul_I _
  have hIcc : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext x
    simp
  have hsum : V n β = ∑ i ∈ Finset.Ico 1 (n + 1), (E β) ^ i := by
    rw [V_eq_pow n β, hIcc]
  have hkey := geom_sum_Ico_mul_neg (E β) (by omega : 1 ≤ n + 1)
  have hprod : ‖V n β‖ * ‖1 - E β‖ = ‖1 - (E β) ^ n‖ := by
    rw [hsum, ← norm_mul, hkey, pow_one]
    have hsplit : E β - (E β) ^ (n + 1) = E β * (1 - (E β) ^ n) := by
      rw [pow_succ]
      ring
    rw [hsplit, norm_mul, hz, one_mul]
  have hleft : ‖1 - E β‖ = 2 * |Real.sin (Real.pi * β)| := norm_one_sub_E_abs β
  have hright : ‖1 - (E β) ^ n‖ = 2 * |Real.sin (Real.pi * (n : ℝ) * β)| := by
    rw [← E_nat_cast n β, norm_one_sub_E_abs]
    have harg : Real.pi * ((n : ℝ) * β) = Real.pi * (n : ℝ) * β := by ring
    rw [harg]
  rw [hleft, hright] at hprod
  linarith
lemma integral_cos_mul (a b c : ℝ) (hc : c ≠ 0) :
    ∫ x in a..b, Real.cos (c * x) = (Real.sin (c * b) - Real.sin (c * a)) / c := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hc, smul_eq_mul, integral_cos]
  ring

lemma integral_inv_cube_Ioc (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in Set.Ioc a b, (x ^ 3)⁻¹ = (1 / 2) * (a ^ 2)⁻¹ - (1 / 2) * (b ^ 2)⁻¹ := by
  rw [← intervalIntegral.integral_of_le hab]
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ => -(1/2) * (x ^ 2)⁻¹) ((x ^ 3)⁻¹) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hinv := h2.inv (pow_ne_zero 2 hx0)
    have hmul := hinv.const_mul (-(1/2))
    have hderiv_eq : -(1/2 : ℝ) * (-(2*x)/(x^2)^2) = (x^3)⁻¹ := by
      field_simp
    rw [hderiv_eq] at hmul
    exact hmul
  have hint : IntervalIntegrable (fun x : ℝ => (x ^ 3)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.inv₀
    · exact (continuous_pow 3).continuousOn
    · intro x hx
      rw [Set.uIcc_of_le hab] at hx
      exact pow_ne_zero 3 (by linarith [hx.1])
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [h]
  ring

lemma abs_integral_cos_mul_inv_sq_le (c h H : ℝ) (hc : 0 < c) (hh : 0 < h) (hhH : h ≤ H) :
    |∫ β in Set.Ioc h H, Real.cos (c * β) * (β ^ 2)⁻¹| ≤ 2 / (c * h ^ 2) := by
  have hH : 0 < H := lt_of_lt_of_le hh hhH
  rw [← intervalIntegral.integral_of_le hhH]
  have hcont_cube : ContinuousOn (fun x : ℝ => (x ^ 3)⁻¹) (Set.uIcc h H) := by
    apply ContinuousOn.inv₀ (continuous_pow 3).continuousOn
    intro x hx
    rw [Set.uIcc_of_le hhH] at hx
    exact pow_ne_zero 3 (by linarith [hx.1])
  have hu : ∀ x ∈ Set.uIcc h H, HasDerivAt (fun y : ℝ => Real.sin (c * y) / c) (Real.cos (c * x)) x := by
    intro x hx
    have hid : HasDerivAt (fun y : ℝ => c * y) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have h1 : HasDerivAt (fun y : ℝ => Real.sin (c * y)) (Real.cos (c * x) * c) x := by
      have := (Real.hasDerivAt_sin (c * x)).comp x hid
      simpa [Function.comp_def] using this
    have h2 := h1.div_const c
    have heq : Real.cos (c * x) * c / c = Real.cos (c * x) := by field_simp
    rw [heq] at h2
    exact h2
  have hv : ∀ x ∈ Set.uIcc h H, HasDerivAt (fun y : ℝ => (y ^ 2)⁻¹) (-2 * (x ^ 3)⁻¹) x := by
    intro x hx
    rw [Set.uIcc_of_le hhH] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hinv := h2.inv (pow_ne_zero 2 hx0)
    have heq : -(2 * x) / (x ^ 2) ^ 2 = -2 * (x ^ 3)⁻¹ := by field_simp
    rw [heq] at hinv
    exact hinv
  have hu' : IntervalIntegrable (fun x : ℝ => Real.cos (c * x)) volume h H := by
    apply ContinuousOn.intervalIntegrable
    exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  have hv' : IntervalIntegrable (fun x : ℝ => -2 * (x ^ 3)⁻¹) volume h H :=
    (hcont_cube.const_mul (-2)).intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun y : ℝ => (y ^ 2)⁻¹) (u' := fun x : ℝ => -2 * (x ^ 3)⁻¹)
    (v := fun y : ℝ => Real.sin (c * y) / c)
    (v' := fun x : ℝ => Real.cos (c * x)) hv hu hv' hu'
  have hcomm : (fun β : ℝ => Real.cos (c * β) * (β ^ 2)⁻¹)
      = fun β : ℝ => (β ^ 2)⁻¹ * Real.cos (c * β) := by
    funext β
    ring
  have hsinle : ∀ x : ℝ, |Real.sin (c * x) / c| ≤ c⁻¹ := by
    intro x
    calc |Real.sin (c * x) / c| = |Real.sin (c * x)| / c := by rw [abs_div, abs_of_pos hc]
      _ ≤ 1 / c := by gcongr; exact Real.abs_sin_le_one (c * x)
      _ = c⁻¹ := by rw [one_div]
  have hb1 : |(H ^ 2)⁻¹ * (Real.sin (c * H) / c)| ≤ c⁻¹ * (1 / H ^ 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (H ^ 2)⁻¹)]
    calc (H ^ 2)⁻¹ * |Real.sin (c * H) / c| ≤ (H ^ 2)⁻¹ * c⁻¹ :=
          mul_le_mul_of_nonneg_left (hsinle H) (by positivity)
      _ = c⁻¹ * (1 / H ^ 2) := by ring
  have hb2 : |(h ^ 2)⁻¹ * (Real.sin (c * h) / c)| ≤ c⁻¹ * (1 / h ^ 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (h ^ 2)⁻¹)]
    calc (h ^ 2)⁻¹ * |Real.sin (c * h) / c| ≤ (h ^ 2)⁻¹ * c⁻¹ :=
          mul_le_mul_of_nonneg_left (hsinle h) (by positivity)
      _ = c⁻¹ * (1 / h ^ 2) := by ring
  have hb3 : |∫ x in h..H, (-2 * (x ^ 3)⁻¹) * (Real.sin (c * x) / c)|
      ≤ (2 / c) * ((1 / 2) * (h ^ 2)⁻¹ - (1 / 2) * (H ^ 2)⁻¹) := by
    have hpt : ∀ x ∈ Set.Icc h H, |(-2 * (x ^ 3)⁻¹) * (Real.sin (c * x) / c)|
        ≤ 2 * (x ^ 3)⁻¹ * (1 / c) := by
      intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le hh hx.1
      have hx3 : (0 : ℝ) < (x ^ 3)⁻¹ := by positivity
      rw [abs_mul, abs_mul, abs_of_pos hx3]
      norm_num
      exact mul_le_mul_of_nonneg_left (hsinle x) (by positivity)
    have hcont_abs : ContinuousOn (fun x : ℝ => |(-2 * (x ^ 3)⁻¹) * (Real.sin (c * x) / c)|)
        (Set.uIcc h H) := by
      apply ContinuousOn.abs
      exact (hcont_cube.const_mul (-2)).mul
        (ContinuousOn.div_const (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn c)
    have hcont_rhs : ContinuousOn (fun x : ℝ => 2 * (x ^ 3)⁻¹ * (1 / c)) (Set.uIcc h H) :=
      (hcont_cube.const_mul 2).mul continuous_const.continuousOn
    have hint_abs : IntervalIntegrable
        (fun x : ℝ => |(-2 * (x ^ 3)⁻¹) * (Real.sin (c * x) / c)|) volume h H :=
      hcont_abs.intervalIntegrable
    have hint_rhs : IntervalIntegrable (fun x : ℝ => 2 * (x ^ 3)⁻¹ * (1 / c)) volume h H :=
      hcont_rhs.intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hhH hint_abs hint_rhs hpt
    have hcube : ∫ x in h..H, (x ^ 3)⁻¹ = (1 / 2) * (h ^ 2)⁻¹ - (1 / 2) * (H ^ 2)⁻¹ := by
      rw [intervalIntegral.integral_of_le hhH]
      exact integral_inv_cube_Ioc h H hh hhH
    calc |∫ x in h..H, (-2 * (x ^ 3)⁻¹) * (Real.sin (c * x) / c)|
        ≤ ∫ x in h..H, |(-2 * (x ^ 3)⁻¹) * (Real.sin (c * x) / c)| :=
          intervalIntegral.abs_integral_le_integral_abs hhH
      _ ≤ ∫ x in h..H, 2 * (x ^ 3)⁻¹ * (1 / c) := hmono
      _ = (2 / c) * ∫ x in h..H, (x ^ 3)⁻¹ := by
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro x _
          ring
      _ = (2 / c) * ((1 / 2) * (h ^ 2)⁻¹ - (1 / 2) * (H ^ 2)⁻¹) := by rw [hcube]
  have hstep : |(H ^ 2)⁻¹ * (Real.sin (c * H) / c) - (h ^ 2)⁻¹ * (Real.sin (c * h) / c) -
      ∫ x in h..H, (-2 * (x ^ 3)⁻¹) * (Real.sin (c * x) / c)|
      ≤ |(H ^ 2)⁻¹ * (Real.sin (c * H) / c)| + |(h ^ 2)⁻¹ * (Real.sin (c * h) / c)| +
        |∫ x in h..H, (-2 * (x ^ 3)⁻¹) * (Real.sin (c * x) / c)| := by
    have htri : ∀ x y : ℝ, |x - y| ≤ |x| + |y| := by
      intro x y
      simpa using (abs_sub_le x 0 y)
    have h1 := htri ((H ^ 2)⁻¹ * (Real.sin (c * H) / c) - (h ^ 2)⁻¹ * (Real.sin (c * h) / c))
      (∫ x in h..H, (-2 * (x ^ 3)⁻¹) * (Real.sin (c * x) / c))
    have h2 := htri ((H ^ 2)⁻¹ * (Real.sin (c * H) / c)) ((h ^ 2)⁻¹ * (Real.sin (c * h) / c))
    linarith
  have hsum : c⁻¹ * (1 / H ^ 2) + c⁻¹ * (1 / h ^ 2) +
      (2 / c) * ((1 / 2) * (h ^ 2)⁻¹ - (1 / 2) * (H ^ 2)⁻¹) = 2 / (c * h ^ 2) := by
    field_simp
    ring
  rw [hcomm, hibp]
  linarith [hstep, hb1, hb2, hb3, hsum]
lemma integral_sin_sq_mul_inv_sq_le (c h H : ℝ) (hc : 0 < c) (hh : 0 < h) (hhH : h ≤ H) :
    ∫ β in Set.Ioc h H, Real.sin (c * β) ^ 2 * (β ^ 2)⁻¹
      ≤ (1 / 2) * (1 / h - 1 / H) + 1 / (2 * c * h ^ 2) := by
  have hH : 0 < H := lt_of_lt_of_le hh hhH
  have hcont_sq : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹) (Set.Icc h H) := by
    apply ContinuousOn.inv₀ (continuous_pow 2).continuousOn
    intro x hx
    exact pow_ne_zero 2 (by linarith [hx.1])
  have hcont_cos : ContinuousOn (fun x : ℝ => Real.cos (2 * c * x) * (x ^ 2)⁻¹) (Set.Icc h H) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.mul hcont_sq
  have hI1 : IntegrableOn (fun x : ℝ => (x ^ 2)⁻¹) (Set.Ioc h H) volume :=
    hcont_sq.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hI2 : IntegrableOn (fun x : ℝ => Real.cos (2 * c * x) * (x ^ 2)⁻¹) (Set.Ioc h H) volume :=
    hcont_cos.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hpt : ∀ β : ℝ, Real.sin (c * β) ^ 2 * (β ^ 2)⁻¹
      = (1 / 2) * ((β ^ 2)⁻¹ - Real.cos (2 * c * β) * (β ^ 2)⁻¹) := by
    intro β
    have h := sin_sq_half_sub_cos (c * β)
    have harg : 2 * (c * β) = 2 * c * β := by ring
    rw [harg] at h
    rw [h]
    ring
  have hA : ∫ x in Set.Ioc h H, (x ^ 2)⁻¹ = 1 / h - 1 / H := by
    have h := integral_inv_sq_Ioc h H hh hhH
    simpa [one_div] using h
  have hBabs : |∫ x in Set.Ioc h H, Real.cos (2 * c * x) * (x ^ 2)⁻¹| ≤ 1 / (c * h ^ 2) := by
    have h0 := abs_integral_cos_mul_inv_sq_le (2 * c) h H (by positivity) hh hhH
    have heq : 2 / (2 * c * h ^ 2) = 1 / (c * h ^ 2) := by field_simp
    rwa [heq] at h0
  have hB : -(1 / (c * h ^ 2)) ≤ ∫ x in Set.Ioc h H, Real.cos (2 * c * x) * (x ^ 2)⁻¹ :=
    (abs_le.mp hBabs).1
  have hK : ∫ x in Set.Ioc h H, ((x ^ 2)⁻¹ - Real.cos (2 * c * x) * (x ^ 2)⁻¹)
      = (∫ x in Set.Ioc h H, (x ^ 2)⁻¹) - (∫ x in Set.Ioc h H, Real.cos (2 * c * x) * (x ^ 2)⁻¹) :=
    integral_sub hI1 hI2
  have hkey : ∫ β in Set.Ioc h H, Real.sin (c * β) ^ 2 * (β ^ 2)⁻¹
      = (1 / 2) * ∫ x in Set.Ioc h H, ((x ^ 2)⁻¹ - Real.cos (2 * c * x) * (x ^ 2)⁻¹) := by
    rw [show (fun β : ℝ => Real.sin (c * β) ^ 2 * (β ^ 2)⁻¹)
        = fun β : ℝ => (1 / 2) * ((β ^ 2)⁻¹ - Real.cos (2 * c * β) * (β ^ 2)⁻¹) from
          funext hpt]
    exact integral_const_mul (1 / 2) _
  rw [hkey]
  have h1 : ∫ x in Set.Ioc h H, ((x ^ 2)⁻¹ - Real.cos (2 * c * x) * (x ^ 2)⁻¹)
      ≤ (1 / h - 1 / H) + 1 / (c * h ^ 2) := by
    rw [hK]
    linarith [hA, hB]
  calc (1 / 2 : ℝ) * ∫ x in Set.Ioc h H, ((x ^ 2)⁻¹ - Real.cos (2 * c * x) * (x ^ 2)⁻¹)
      ≤ (1 / 2) * ((1 / h - 1 / H) + 1 / (c * h ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = (1 / 2) * (1 / h - 1 / H) + 1 / (2 * c * h ^ 2) := by ring

lemma sin_lower_099 (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 0.24) :
    (99 / 100) * x ≤ Real.sin x := by
  have h := Real.sin_ge_sub_cube h0
  have hx2 : x ^ 2 ≤ 0.24 ^ 2 := by nlinarith
  have hx3 : x ^ 3 / 6 ≤ (1 / 100) * x := by nlinarith [h0, hx2]
  linarith

lemma mass_le_sin_sq (n : ℕ) (β : ℝ) (hβ : 0 < β) (hβ2 : β ≤ 1 / 2) :
    ‖V n β‖ ^ 2 ≤ (1 / 4) * (Real.sin (Real.pi * (n : ℝ) * β) ^ 2 * (β ^ 2)⁻¹) := by
  have h1 := norm_V_mul_abs_sin n β
  have hsin : 0 < Real.sin (Real.pi * β) := by
    have hlt : Real.pi * β < Real.pi := by nlinarith [Real.pi_pos]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt
  have hsq : ‖V n β‖ ^ 2 * (Real.sin (Real.pi * β)) ^ 2 =
      (Real.sin (Real.pi * (n : ℝ) * β)) ^ 2 := by
    have h := congrArg (fun t : ℝ => t ^ 2) h1
    rw [mul_pow, sq_abs, sq_abs] at h
    exact h
  have h4 : (2 * β) ^ 2 ≤ (Real.sin (Real.pi * β)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (sine_lower β hβ.le hβ2) 2
  have hsin2pos : 0 < (Real.sin (Real.pi * β)) ^ 2 := by positivity
  have hinv : ((Real.sin (Real.pi * β)) ^ 2)⁻¹ ≤ ((2 * β) ^ 2)⁻¹ := by
    simpa [one_div] using one_div_le_one_div_of_le (a := (2 * β) ^ 2) (b := (Real.sin (Real.pi * β)) ^ 2) (by positivity) h4
  have hstep : ‖V n β‖ ^ 2 =
      (Real.sin (Real.pi * (n : ℝ) * β)) ^ 2 * ((Real.sin (Real.pi * β)) ^ 2)⁻¹ := by
    rw [← hsq, mul_assoc, mul_inv_cancel₀ hsin2pos.ne', mul_one]
  calc ‖V n β‖ ^ 2
      = (Real.sin (Real.pi * (n : ℝ) * β)) ^ 2 * ((Real.sin (Real.pi * β)) ^ 2)⁻¹ := hstep
    _ ≤ (Real.sin (Real.pi * (n : ℝ) * β)) ^ 2 * ((2 * β) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (1 / 4) * (Real.sin (Real.pi * (n : ℝ) * β) ^ 2 * (β ^ 2)⁻¹) := by
        field_simp
        ring

lemma mass_le_sin_sq_refined (n : ℕ) (β : ℝ) (hβ : 0 < β) (hπβ : Real.pi * β ≤ 0.24) :
    ‖V n β‖ ^ 2 ≤ (100 / (99 * Real.pi)) ^ 2 *
      (Real.sin (Real.pi * (n : ℝ) * β) ^ 2 * (β ^ 2)⁻¹) := by
  have h1 := norm_V_mul_abs_sin n β
  have hsin : 0 < Real.sin (Real.pi * β) := by
    have hπpos : 0 < Real.pi * β := by positivity
    have hlt : Real.pi * β < Real.pi := by nlinarith [Real.pi_gt_three, hβ]
    exact Real.sin_pos_of_pos_of_lt_pi hπpos hlt
  have hsq : ‖V n β‖ ^ 2 * (Real.sin (Real.pi * β)) ^ 2 =
      (Real.sin (Real.pi * (n : ℝ) * β)) ^ 2 := by
    have h := congrArg (fun t : ℝ => t ^ 2) h1
    rw [mul_pow, sq_abs, sq_abs] at h
    exact h
  have h4 : ((99 / 100) * (Real.pi * β)) ^ 2 ≤ (Real.sin (Real.pi * β)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (sin_lower_099 (Real.pi * β) (by positivity) hπβ) 2
  have hsin2pos : 0 < (Real.sin (Real.pi * β)) ^ 2 := by positivity
  have hinv : ((Real.sin (Real.pi * β)) ^ 2)⁻¹ ≤ (((99 / 100) * (Real.pi * β)) ^ 2)⁻¹ := by
    simpa [one_div] using one_div_le_one_div_of_le (a := ((99 / 100) * (Real.pi * β)) ^ 2)
      (b := (Real.sin (Real.pi * β)) ^ 2) (by positivity) h4
  have hstep : ‖V n β‖ ^ 2 =
      (Real.sin (Real.pi * (n : ℝ) * β)) ^ 2 * ((Real.sin (Real.pi * β)) ^ 2)⁻¹ := by
    rw [← hsq, mul_assoc, mul_inv_cancel₀ hsin2pos.ne', mul_one]
  calc ‖V n β‖ ^ 2
      = (Real.sin (Real.pi * (n : ℝ) * β)) ^ 2 * ((Real.sin (Real.pi * β)) ^ 2)⁻¹ := hstep
    _ ≤ (Real.sin (Real.pi * (n : ℝ) * β)) ^ 2 * (((99 / 100) * (Real.pi * β)) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (100 / (99 * Real.pi)) ^ 2 * (Real.sin (Real.pi * (n : ℝ) * β) ^ 2 * (β ^ 2)⁻¹) := by
        field_simp


lemma annulus_mass_osc_sharp (q n : ℕ) (hq : 1 ≤ q) (hn : 2000 ≤ n) :
    ∫ β in Set.Ioc (105 / ((q : ℝ) * (n : ℝ))) (140 / ((q : ℝ) * (n : ℝ))), ‖V n β‖ ^ 2
      ≤ (100 / (99 * Real.pi)) ^ 2 *
        (((q : ℝ) * (n : ℝ)) / 840 +
          ((q : ℝ) * (n : ℝ)) ^ 2 / (2 * Real.pi * (n : ℝ) * 11025)) := by
  set Q : ℝ := (q : ℝ) * (n : ℝ) with hQdef
  have hq1 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hn1 : (0 : ℝ) < (n : ℝ) := by
    have h0 : (0 : ℕ) < n := by omega
    exact_mod_cast h0
  have hQ : 0 < Q := by rw [hQdef]; positivity
  have hQ2000 : (2000 : ℝ) ≤ Q := by
    rw [hQdef]
    have h1 : (2000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  have hpos : (0 : ℝ) < 105 / Q := by positivity
  have hhH : 105 / Q ≤ 140 / Q := by
    rw [div_le_div_iff₀ hQ hQ]
    nlinarith
  have hb : 140 / Q ≤ 7 / 100 := by
    rw [div_le_iff₀ hQ]
    nlinarith
  have hbound : ∀ β ∈ Set.Ioc (105 / Q) (140 / Q),
      ‖V n β‖ ^ 2 ≤ (100 / (99 * Real.pi)) ^ 2 *
        (Real.sin (Real.pi * (n : ℝ) * β) ^ 2 * (β ^ 2)⁻¹) := by
    intro β hβ
    have hβa : 0 < β := lt_of_lt_of_le hpos hβ.1.le
    have h1 : Real.pi * β ≤ Real.pi * (140 / Q) :=
      mul_le_mul_of_nonneg_left hβ.2 Real.pi_pos.le
    have h2 : Real.pi * (140 / Q) ≤ 3.15 * (7 / 100) :=
      mul_le_mul Real.pi_lt_d2.le hb (by positivity) (by norm_num)
    have h3 : (3.15 : ℝ) * (7 / 100) ≤ 0.24 := by norm_num
    exact mass_le_sin_sq_refined n β hβa (by linarith)
  have hcontV : Continuous fun β : ℝ => ‖V n β‖ ^ 2 := by
    have hV : Continuous fun β : ℝ => V n β := by
      unfold V E
      fun_prop
    exact hV.norm.pow 2
  have hInt1 : IntegrableOn (fun β : ℝ => ‖V n β‖ ^ 2) (Set.Ioc (105 / Q) (140 / Q)) volume :=
    hcontV.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hcontG : ContinuousOn
      (fun β : ℝ => (100 / (99 * Real.pi)) ^ 2 *
        (Real.sin (Real.pi * (n : ℝ) * β) ^ 2 * (β ^ 2)⁻¹))
      (Set.Icc (105 / Q) (140 / Q)) := by
    apply ContinuousOn.const_mul
    apply ContinuousOn.mul
    · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.pow 2
    · apply ContinuousOn.inv₀ (continuous_pow 2).continuousOn
      intro x hx
      exact pow_ne_zero 2 (by linarith [hx.1, hpos])
  have hInt2 : IntegrableOn
      (fun β : ℝ => (100 / (99 * Real.pi)) ^ 2 *
        (Real.sin (Real.pi * (n : ℝ) * β) ^ 2 * (β ^ 2)⁻¹))
      (Set.Ioc (105 / Q) (140 / Q)) volume :=
    hcontG.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hmono := setIntegral_mono_on hInt1 hInt2 measurableSet_Ioc hbound
  have hkey : ∫ β in Set.Ioc (105 / Q) (140 / Q),
        (100 / (99 * Real.pi)) ^ 2 * (Real.sin (Real.pi * (n : ℝ) * β) ^ 2 * (β ^ 2)⁻¹)
      = (100 / (99 * Real.pi)) ^ 2 * ∫ β in Set.Ioc (105 / Q) (140 / Q),
        (Real.sin (Real.pi * (n : ℝ) * β) ^ 2 * (β ^ 2)⁻¹) :=
    integral_const_mul ((100 / (99 * Real.pi)) ^ 2) _
  have hsin : ∫ β in Set.Ioc (105 / Q) (140 / Q),
        (Real.sin (Real.pi * (n : ℝ) * β) ^ 2 * (β ^ 2)⁻¹)
      ≤ (1 / 2) * (1 / (105 / Q) - 1 / (140 / Q)) +
        1 / (2 * (Real.pi * (n : ℝ)) * (105 / Q) ^ 2) :=
    integral_sin_sq_mul_inv_sq_le (Real.pi * (n : ℝ)) (105 / Q) (140 / Q)
      (by positivity) hpos hhH
  have harith : (100 / (99 * Real.pi)) ^ 2 *
        ((1 / 2) * (1 / (105 / Q) - 1 / (140 / Q)) +
          1 / (2 * (Real.pi * (n : ℝ)) * (105 / Q) ^ 2))
      = (100 / (99 * Real.pi)) ^ 2 * (Q / 840 + Q ^ 2 / (2 * Real.pi * (n : ℝ) * 11025)) := by
    have hQ0 : Q ≠ 0 := ne_of_gt hQ
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn1
    have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    congr 1
    field_simp
    ring
  have h2 : (100 / (99 * Real.pi)) ^ 2 * ∫ β in Set.Ioc (105 / Q) (140 / Q),
        (Real.sin (Real.pi * (n : ℝ) * β) ^ 2 * (β ^ 2)⁻¹)
      ≤ (100 / (99 * Real.pi)) ^ 2 *
        ((1 / 2) * (1 / (105 / Q) - 1 / (140 / Q)) +
          1 / (2 * (Real.pi * (n : ℝ)) * (105 / Q) ^ 2)) :=
    mul_le_mul_of_nonneg_left hsin (by positivity)
  rw [hQdef] at harith
  linarith [hmono, hkey, h2, harith]

/-- The model term `(mu(q)/phi(q)) * V n beta`. -/
noncomputable def Model (n q : ℕ) (β : ℝ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℤ) : ℂ) / ((Nat.totient q : ℕ) : ℂ) * V n β

/-- The real value of `mu(q)`. -/
noncomputable def muR (q : ℕ) : ℝ := ((ArithmeticFunction.moebius q : ℤ) : ℝ)

lemma abs_muR_le_one (q : ℕ) : |muR q| ≤ 1 := by
  have h : |ArithmeticFunction.moebius q| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
  unfold muR
  exact_mod_cast h

/-- The per-q mass constant of the sharp annulus estimate. -/
noncomputable def massC (q : ℕ) : ℝ :=
  (100 / (99 * Real.pi)) ^ 2 * ((q : ℝ) / 840 + (q : ℝ) ^ 2 / (2 * Real.pi * 11025))

/-- The reduced numerators `A q = {a < q : gcd a q = 1}`. -/
def ArcSet (q : ℕ) : Finset ℕ := (Finset.range q).filter (fun a => Nat.Coprime a q)

lemma ArcSet_card (q : ℕ) : (ArcSet q).card = Nat.totient q := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext x
  simp only [ArcSet, Finset.mem_filter, Nat.coprime_comm]

lemma totient_pos_real (q : ℕ) (hq : 1 ≤ q) : (0 : ℝ) < (Nat.totient q : ℝ) := by
  have h : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
  exact_mod_cast h

lemma norm_Model (n q : ℕ) (β : ℝ) :
    ‖Model n q β‖ = |muR q| / (Nat.totient q : ℝ) * ‖V n β‖ := by
  unfold Model muR
  rw [norm_mul, norm_div, norm_natCast,
    show ‖((ArithmeticFunction.moebius q : ℤ) : ℂ)‖ = |((ArithmeticFunction.moebius q : ℤ) : ℝ)| by simp]

lemma norm_V_neg (n : ℕ) (β : ℝ) (hβ : |Real.sin (Real.pi * β)| ≠ 0) :
    ‖V n (-β)‖ = ‖V n β‖ := by
  have h1 := norm_V_mul_abs_sin n β
  have h2 := norm_V_mul_abs_sin n (-β)
  have hs : |Real.sin (Real.pi * (-β))| = |Real.sin (Real.pi * β)| := by
    rw [mul_neg, Real.sin_neg, abs_neg]
  have ht : |Real.sin (Real.pi * (n : ℝ) * (-β))| = |Real.sin (Real.pi * (n : ℝ) * β)| := by
    rw [mul_neg, Real.sin_neg, abs_neg]
  rw [hs, ht] at h2
  exact mul_right_cancel₀ hβ (h2.trans h1.symm)

/-- The mass on the negative annulus equals the mass on the positive one. -/
lemma integral_neg_annulus (n q : ℕ) (hq : 1 ≤ q) (hn : 1 ≤ n) (hqn : 280 ≤ q * n) :
    ∫ β in Set.Ioc (-(140 / ((q : ℝ) * (n : ℝ)))) (-(105 / ((q : ℝ) * (n : ℝ)))),
        ‖Model n q β‖ ^ 2
      = ∫ β in Set.Ioc (105 / ((q : ℝ) * (n : ℝ))) (140 / ((q : ℝ) * (n : ℝ))),
          ‖Model n q β‖ ^ 2 := by
  set Q : ℝ := (q : ℝ) * (n : ℝ) with hQdef
  have hq1 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hn1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hQ : 0 < Q := by rw [hQdef]; positivity
  have hQ280 : (280 : ℝ) ≤ Q := by rw [hQdef]; exact_mod_cast hqn
  have hh : (0 : ℝ) < 105 / Q := by positivity
  have hhH : 105 / Q ≤ 140 / Q := by
    rw [div_le_div_iff₀ hQ hQ]
    nlinarith
  have hb : 140 / Q ≤ 1 / 2 := by
    rw [div_le_iff₀ hQ]
    nlinarith
  have hsub : ∫ β in Set.Ioc (-(140 / Q)) (-(105 / Q)), ‖Model n q β‖ ^ 2
      = ∫ β in Set.Ioc (105 / Q) (140 / Q), ‖Model n q (-β)‖ ^ 2 := by
    rw [← intervalIntegral.integral_of_le (show -(140 / Q) ≤ -(105 / Q) by linarith)]
    rw [← intervalIntegral.integral_comp_neg (fun β : ℝ => ‖Model n q β‖ ^ 2)]
    rw [intervalIntegral.integral_of_le hhH]
  rw [hsub]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro β hβ
  have hβ1 : 0 < β := lt_trans hh hβ.1
  have hβ2 : β ≤ 1 / 2 := le_trans hβ.2 hb
  have hsin : 0 < Real.sin (Real.pi * β) := by
    have hlt : Real.pi * β < Real.pi := by nlinarith [Real.pi_pos]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt
  have habs : |Real.sin (Real.pi * β)| ≠ 0 := by
    have hpos : 0 < |Real.sin (Real.pi * β)| := abs_pos.mpr hsin.ne'
    exact hpos.ne'
  change ‖Model n q (-β)‖ ^ 2 = ‖Model n q β‖ ^ 2
  rw [norm_Model, norm_Model, norm_V_neg n β habs]

/-- The model mass on the positive annulus. -/
lemma annulus_mass_model (q n : ℕ) (hq : 1 ≤ q) (hn : 2000 ≤ n) :
    ∫ β in Set.Ioc (105 / ((q : ℝ) * (n : ℝ))) (140 / ((q : ℝ) * (n : ℝ))),
        ‖Model n q β‖ ^ 2
      ≤ (muR q) ^ 2 / (Nat.totient q : ℝ) ^ 2 * (massC q * (n : ℝ)) := by
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hφ : (0 : ℝ) < (Nat.totient q : ℝ) := totient_pos_real q hq
  have hmass := annulus_mass_osc_sharp q n hq hn
  have hfac : (100 / (99 * Real.pi)) ^ 2 *
      (((q : ℝ) * (n : ℝ)) / 840 +
        ((q : ℝ) * (n : ℝ)) ^ 2 / (2 * Real.pi * (n : ℝ) * 11025)) = massC q * (n : ℝ) := by
    unfold massC
    field_simp
  rw [hfac] at hmass
  have hpt : ∀ β : ℝ, ‖Model n q β‖ ^ 2
      = (muR q / (Nat.totient q : ℝ)) ^ 2 * ‖V n β‖ ^ 2 := by
    intro β
    rw [norm_Model]
    have h2 : (|muR q| / (Nat.totient q : ℝ)) ^ 2 = (muR q / (Nat.totient q : ℝ)) ^ 2 := by
      rw [div_pow, div_pow, sq_abs]
    rw [mul_pow, h2]
  have hint : IntegrableOn (fun β : ℝ => ‖V n β‖ ^ 2)
      (Set.Ioc (105 / ((q : ℝ) * (n : ℝ))) (140 / ((q : ℝ) * (n : ℝ)))) volume := by
    have hcont : Continuous fun β : ℝ => ‖V n β‖ ^ 2 := by
      have hV : Continuous fun β : ℝ => V n β := by
        unfold V E
        fun_prop
      exact hV.norm.pow 2
    exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  calc ∫ β in Set.Ioc (105 / ((q : ℝ) * (n : ℝ))) (140 / ((q : ℝ) * (n : ℝ))), ‖Model n q β‖ ^ 2
      = ∫ β in Set.Ioc (105 / ((q : ℝ) * (n : ℝ))) (140 / ((q : ℝ) * (n : ℝ))),
          ((muR q / (Nat.totient q : ℝ)) ^ 2 * ‖V n β‖ ^ 2) := by
        apply setIntegral_congr_fun measurableSet_Ioc (fun β _ => hpt β)
    _ = (muR q / (Nat.totient q : ℝ)) ^ 2 *
          ∫ β in Set.Ioc (105 / ((q : ℝ) * (n : ℝ))) (140 / ((q : ℝ) * (n : ℝ))), ‖V n β‖ ^ 2 :=
        integral_const_mul _ _
    _ ≤ (muR q / (Nat.totient q : ℝ)) ^ 2 * (massC q * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = (muR q) ^ 2 / (Nat.totient q : ℝ) ^ 2 * (massC q * (n : ℝ)) := by
        rw [div_pow]

/-- A prime square divisor destroys squarefreeness. -/
lemma not_squarefree_of_prime_sq_dvd (q p : ℕ) (hp : p.Prime) (hpq : p * p ∣ q) :
    ¬ Squarefree q := by
  intro h
  have hunit : IsUnit p := h p hpq
  rw [Nat.isUnit_iff] at hunit
  exact hp.ne_one hunit

/-- For `q <= 105`, `mu(q)^2` is dominated by the indicator of the four small
prime squares `4, 9, 25, 49`. -/
lemma mu_sq_indicator (q : ℕ) :
    (muR q) ^ 2 ≤ if (4 ∣ q ∨ 9 ∣ q ∨ 25 ∣ q ∨ 49 ∣ q) then (0 : ℝ) else 1 := by
  by_cases h : 4 ∣ q ∨ 9 ∣ q ∨ 25 ∣ q ∨ 49 ∣ q
  · rw [ite_eq_left h]
    have hnsf : ¬ Squarefree q := by
      rcases h with h4 | h9 | h25 | h49
      · exact not_squarefree_of_prime_sq_dvd q 2 (by norm_num) (by simpa using h4)
      · exact not_squarefree_of_prime_sq_dvd q 3 (by norm_num) (by simpa using h9)
      · exact not_squarefree_of_prime_sq_dvd q 5 (by norm_num) (by simpa using h25)
      · exact not_squarefree_of_prime_sq_dvd q 7 (by norm_num) (by simpa using h49)
    have hz : ArithmeticFunction.moebius q = 0 :=
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsf
    simp [muR, hz]
  · rw [ite_eq_right h]
    have h1 : |muR q| ≤ 1 := abs_muR_le_one q
    have h2 : (muR q) ^ 2 = |muR q| ^ 2 := by rw [sq_abs]
    rw [h2]
    exact pow_le_one₀ (abs_nonneg _) h1

/-- The rational upper bound for `(100/(99 pi))^2`. -/
lemma K1_bound : (100 / (99 * Real.pi)) ^ 2 ≤ 1000000000000 / 9672628707225 := by
  have hπ2 : (986902225 / 100000000 : ℝ) < Real.pi ^ 2 := by
    have h : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    nlinarith [h]
  have hden : (0 : ℝ) < 9801 * Real.pi ^ 2 := by positivity
  rw [div_pow, show ((99 : ℝ) * Real.pi) ^ 2 = 9801 * Real.pi ^ 2 by ring]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [hπ2]

/-- The rational upper bound for `1/(2 pi 11025)`. -/
lemma K2_bound : 1 / (2 * Real.pi * 11025) ≤ 10000 / 692700750 := by
  have h : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [h]

/-- `massC q` dominated by a rational quadratic in `q`. -/
lemma massC_le (q : ℕ) (hq : 1 ≤ q) :
    massC q ≤ 1000000000000 / 9672628707225 * ((q : ℝ) / 840) +
      (1000000000000 / 9672628707225) * (10000 / 692700750) * (q : ℝ) ^ 2 := by
  have hA := K1_bound
  have hB := K2_bound
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by positivity
  have h1 : (100 / (99 * Real.pi)) ^ 2 * ((q : ℝ) / 840)
      ≤ 1000000000000 / 9672628707225 * ((q : ℝ) / 840) :=
    mul_le_mul_of_nonneg_right hA (by positivity)
  have hprod : (100 / (99 * Real.pi)) ^ 2 * (1 / (2 * Real.pi * 11025))
      ≤ (1000000000000 / 9672628707225) * (10000 / 692700750) :=
    mul_le_mul hA hB (by positivity) (by norm_num)
  have h2 : (100 / (99 * Real.pi)) ^ 2 * ((q : ℝ) ^ 2 / (2 * Real.pi * 11025))
      ≤ ((1000000000000 / 9672628707225) * (10000 / 692700750)) * (q : ℝ) ^ 2 := by
    calc (100 / (99 * Real.pi)) ^ 2 * ((q : ℝ) ^ 2 / (2 * Real.pi * 11025))
        = ((100 / (99 * Real.pi)) ^ 2 * (1 / (2 * Real.pi * 11025))) * (q : ℝ) ^ 2 := by
          rw [div_eq_mul_inv]
          ring
      _ ≤ ((1000000000000 / 9672628707225) * (10000 / 692700750)) * (q : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hprod (by positivity)
  unfold massC
  linarith [h1, h2]

lemma S1_le : ∑ q ∈ (Finset.Icc 1 105 : Finset ℕ),
    (muR q) ^ 2 / (Nat.totient q : ℝ) * (q:ℝ) ≤ 108 := by
  have hpt : ∀ q ∈ Finset.Icc 1 105,
      (muR q) ^ 2 / (Nat.totient q : ℝ) * (q:ℝ)
      ≤ (if (4 ∣ q ∨ 9 ∣ q ∨ 25 ∣ q ∨ 49 ∣ q) then (0 : ℝ) else 1) * ((q:ℝ)/(Nat.totient q : ℝ)) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hφ : (0 : ℝ) < (Nat.totient q : ℝ) := totient_pos_real q hq1
    have h1 := mu_sq_indicator q
    calc (muR q) ^ 2 / (Nat.totient q : ℝ) * (q:ℝ)
        = (muR q) ^ 2 * (((q:ℝ)/(Nat.totient q : ℝ))) := by
          ring
      _ ≤ (if (4 ∣ q ∨ 9 ∣ q ∨ 25 ∣ q ∨ 49 ∣ q) then (0 : ℝ) else 1) * ((q:ℝ)/(Nat.totient q : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
  refine (Finset.sum_le_sum hpt).trans ?_
  have hsets : (Finset.Icc 1 105 : Finset ℕ) = Finset.Ico 1 106 := by
    ext x
    simp [Nat.lt_succ_iff]
  rw [hsets]
  rw [Finset.sum_Ico_eq_sum_range]
  repeat rw [Finset.sum_range_succ]
  simp only [show Nat.totient 1 = 1 from by decide,
    show Nat.totient 2 = 1 from by decide,
    show Nat.totient 3 = 2 from by decide,
    show Nat.totient 4 = 2 from by decide,
    show Nat.totient 5 = 4 from by decide,
    show Nat.totient 6 = 2 from by decide,
    show Nat.totient 7 = 6 from by decide,
    show Nat.totient 8 = 4 from by decide,
    show Nat.totient 9 = 6 from by decide,
    show Nat.totient 10 = 4 from by decide,
    show Nat.totient 11 = 10 from by decide,
    show Nat.totient 12 = 4 from by decide,
    show Nat.totient 13 = 12 from by decide,
    show Nat.totient 14 = 6 from by decide,
    show Nat.totient 15 = 8 from by decide,
    show Nat.totient 16 = 8 from by decide,
    show Nat.totient 17 = 16 from by decide,
    show Nat.totient 18 = 6 from by decide,
    show Nat.totient 19 = 18 from by decide,
    show Nat.totient 20 = 8 from by decide,
    show Nat.totient 21 = 12 from by decide,
    show Nat.totient 22 = 10 from by decide,
    show Nat.totient 23 = 22 from by decide,
    show Nat.totient 24 = 8 from by decide,
    show Nat.totient 25 = 20 from by decide,
    show Nat.totient 26 = 12 from by decide,
    show Nat.totient 27 = 18 from by decide,
    show Nat.totient 28 = 12 from by decide,
    show Nat.totient 29 = 28 from by decide,
    show Nat.totient 30 = 8 from by decide,
    show Nat.totient 31 = 30 from by decide,
    show Nat.totient 32 = 16 from by decide,
    show Nat.totient 33 = 20 from by decide,
    show Nat.totient 34 = 16 from by decide,
    show Nat.totient 35 = 24 from by decide,
    show Nat.totient 36 = 12 from by decide,
    show Nat.totient 37 = 36 from by decide,
    show Nat.totient 38 = 18 from by decide,
    show Nat.totient 39 = 24 from by decide,
    show Nat.totient 40 = 16 from by decide,
    show Nat.totient 41 = 40 from by decide,
    show Nat.totient 42 = 12 from by decide,
    show Nat.totient 43 = 42 from by decide,
    show Nat.totient 44 = 20 from by decide,
    show Nat.totient 45 = 24 from by decide,
    show Nat.totient 46 = 22 from by decide,
    show Nat.totient 47 = 46 from by decide,
    show Nat.totient 48 = 16 from by decide,
    show Nat.totient 49 = 42 from by decide,
    show Nat.totient 50 = 20 from by decide,
    show Nat.totient 51 = 32 from by decide,
    show Nat.totient 52 = 24 from by decide,
    show Nat.totient 53 = 52 from by decide,
    show Nat.totient 54 = 18 from by decide,
    show Nat.totient 55 = 40 from by decide,
    show Nat.totient 56 = 24 from by decide,
    show Nat.totient 57 = 36 from by decide,
    show Nat.totient 58 = 28 from by decide,
    show Nat.totient 59 = 58 from by decide,
    show Nat.totient 60 = 16 from by decide,
    show Nat.totient 61 = 60 from by decide,
    show Nat.totient 62 = 30 from by decide,
    show Nat.totient 63 = 36 from by decide,
    show Nat.totient 64 = 32 from by decide,
    show Nat.totient 65 = 48 from by decide,
    show Nat.totient 66 = 20 from by decide,
    show Nat.totient 67 = 66 from by decide,
    show Nat.totient 68 = 32 from by decide,
    show Nat.totient 69 = 44 from by decide,
    show Nat.totient 70 = 24 from by decide,
    show Nat.totient 71 = 70 from by decide,
    show Nat.totient 72 = 24 from by decide,
    show Nat.totient 73 = 72 from by decide,
    show Nat.totient 74 = 36 from by decide,
    show Nat.totient 75 = 40 from by decide,
    show Nat.totient 76 = 36 from by decide,
    show Nat.totient 77 = 60 from by decide,
    show Nat.totient 78 = 24 from by decide,
    show Nat.totient 79 = 78 from by decide,
    show Nat.totient 80 = 32 from by decide,
    show Nat.totient 81 = 54 from by decide,
    show Nat.totient 82 = 40 from by decide,
    show Nat.totient 83 = 82 from by decide,
    show Nat.totient 84 = 24 from by decide,
    show Nat.totient 85 = 64 from by decide,
    show Nat.totient 86 = 42 from by decide,
    show Nat.totient 87 = 56 from by decide,
    show Nat.totient 88 = 40 from by decide,
    show Nat.totient 89 = 88 from by decide,
    show Nat.totient 90 = 24 from by decide,
    show Nat.totient 91 = 72 from by decide,
    show Nat.totient 92 = 44 from by decide,
    show Nat.totient 93 = 60 from by decide,
    show Nat.totient 94 = 46 from by decide,
    show Nat.totient 95 = 72 from by decide,
    show Nat.totient 96 = 32 from by decide,
    show Nat.totient 97 = 96 from by decide,
    show Nat.totient 98 = 42 from by decide,
    show Nat.totient 99 = 60 from by decide,
    show Nat.totient 100 = 40 from by decide,
    show Nat.totient 101 = 100 from by decide,
    show Nat.totient 102 = 32 from by decide,
    show Nat.totient 103 = 102 from by decide,
    show Nat.totient 104 = 48 from by decide,
    show Nat.totient 105 = 48 from by decide]
  norm_num

lemma S2_le : ∑ q ∈ (Finset.Icc 1 105 : Finset ℕ),
    (muR q) ^ 2 / (Nat.totient q : ℝ) * (q:ℝ)^2 ≤ 5560 := by
  have hpt : ∀ q ∈ Finset.Icc 1 105,
      (muR q) ^ 2 / (Nat.totient q : ℝ) * (q:ℝ)^2
      ≤ (if (4 ∣ q ∨ 9 ∣ q ∨ 25 ∣ q ∨ 49 ∣ q) then (0 : ℝ) else 1) * ((q:ℝ)^2/(Nat.totient q : ℝ)) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hφ : (0 : ℝ) < (Nat.totient q : ℝ) := totient_pos_real q hq1
    have h1 := mu_sq_indicator q
    calc (muR q) ^ 2 / (Nat.totient q : ℝ) * (q:ℝ)^2
        = (muR q) ^ 2 * (((q:ℝ)^2/(Nat.totient q : ℝ))) := by
          ring
      _ ≤ (if (4 ∣ q ∨ 9 ∣ q ∨ 25 ∣ q ∨ 49 ∣ q) then (0 : ℝ) else 1) * ((q:ℝ)^2/(Nat.totient q : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
  refine (Finset.sum_le_sum hpt).trans ?_
  have hsets : (Finset.Icc 1 105 : Finset ℕ) = Finset.Ico 1 106 := by
    ext x
    simp [Nat.lt_succ_iff]
  rw [hsets]
  rw [Finset.sum_Ico_eq_sum_range]
  repeat rw [Finset.sum_range_succ]
  simp only [show Nat.totient 1 = 1 from by decide,
    show Nat.totient 2 = 1 from by decide,
    show Nat.totient 3 = 2 from by decide,
    show Nat.totient 4 = 2 from by decide,
    show Nat.totient 5 = 4 from by decide,
    show Nat.totient 6 = 2 from by decide,
    show Nat.totient 7 = 6 from by decide,
    show Nat.totient 8 = 4 from by decide,
    show Nat.totient 9 = 6 from by decide,
    show Nat.totient 10 = 4 from by decide,
    show Nat.totient 11 = 10 from by decide,
    show Nat.totient 12 = 4 from by decide,
    show Nat.totient 13 = 12 from by decide,
    show Nat.totient 14 = 6 from by decide,
    show Nat.totient 15 = 8 from by decide,
    show Nat.totient 16 = 8 from by decide,
    show Nat.totient 17 = 16 from by decide,
    show Nat.totient 18 = 6 from by decide,
    show Nat.totient 19 = 18 from by decide,
    show Nat.totient 20 = 8 from by decide,
    show Nat.totient 21 = 12 from by decide,
    show Nat.totient 22 = 10 from by decide,
    show Nat.totient 23 = 22 from by decide,
    show Nat.totient 24 = 8 from by decide,
    show Nat.totient 25 = 20 from by decide,
    show Nat.totient 26 = 12 from by decide,
    show Nat.totient 27 = 18 from by decide,
    show Nat.totient 28 = 12 from by decide,
    show Nat.totient 29 = 28 from by decide,
    show Nat.totient 30 = 8 from by decide,
    show Nat.totient 31 = 30 from by decide,
    show Nat.totient 32 = 16 from by decide,
    show Nat.totient 33 = 20 from by decide,
    show Nat.totient 34 = 16 from by decide,
    show Nat.totient 35 = 24 from by decide,
    show Nat.totient 36 = 12 from by decide,
    show Nat.totient 37 = 36 from by decide,
    show Nat.totient 38 = 18 from by decide,
    show Nat.totient 39 = 24 from by decide,
    show Nat.totient 40 = 16 from by decide,
    show Nat.totient 41 = 40 from by decide,
    show Nat.totient 42 = 12 from by decide,
    show Nat.totient 43 = 42 from by decide,
    show Nat.totient 44 = 20 from by decide,
    show Nat.totient 45 = 24 from by decide,
    show Nat.totient 46 = 22 from by decide,
    show Nat.totient 47 = 46 from by decide,
    show Nat.totient 48 = 16 from by decide,
    show Nat.totient 49 = 42 from by decide,
    show Nat.totient 50 = 20 from by decide,
    show Nat.totient 51 = 32 from by decide,
    show Nat.totient 52 = 24 from by decide,
    show Nat.totient 53 = 52 from by decide,
    show Nat.totient 54 = 18 from by decide,
    show Nat.totient 55 = 40 from by decide,
    show Nat.totient 56 = 24 from by decide,
    show Nat.totient 57 = 36 from by decide,
    show Nat.totient 58 = 28 from by decide,
    show Nat.totient 59 = 58 from by decide,
    show Nat.totient 60 = 16 from by decide,
    show Nat.totient 61 = 60 from by decide,
    show Nat.totient 62 = 30 from by decide,
    show Nat.totient 63 = 36 from by decide,
    show Nat.totient 64 = 32 from by decide,
    show Nat.totient 65 = 48 from by decide,
    show Nat.totient 66 = 20 from by decide,
    show Nat.totient 67 = 66 from by decide,
    show Nat.totient 68 = 32 from by decide,
    show Nat.totient 69 = 44 from by decide,
    show Nat.totient 70 = 24 from by decide,
    show Nat.totient 71 = 70 from by decide,
    show Nat.totient 72 = 24 from by decide,
    show Nat.totient 73 = 72 from by decide,
    show Nat.totient 74 = 36 from by decide,
    show Nat.totient 75 = 40 from by decide,
    show Nat.totient 76 = 36 from by decide,
    show Nat.totient 77 = 60 from by decide,
    show Nat.totient 78 = 24 from by decide,
    show Nat.totient 79 = 78 from by decide,
    show Nat.totient 80 = 32 from by decide,
    show Nat.totient 81 = 54 from by decide,
    show Nat.totient 82 = 40 from by decide,
    show Nat.totient 83 = 82 from by decide,
    show Nat.totient 84 = 24 from by decide,
    show Nat.totient 85 = 64 from by decide,
    show Nat.totient 86 = 42 from by decide,
    show Nat.totient 87 = 56 from by decide,
    show Nat.totient 88 = 40 from by decide,
    show Nat.totient 89 = 88 from by decide,
    show Nat.totient 90 = 24 from by decide,
    show Nat.totient 91 = 72 from by decide,
    show Nat.totient 92 = 44 from by decide,
    show Nat.totient 93 = 60 from by decide,
    show Nat.totient 94 = 46 from by decide,
    show Nat.totient 95 = 72 from by decide,
    show Nat.totient 96 = 32 from by decide,
    show Nat.totient 97 = 96 from by decide,
    show Nat.totient 98 = 42 from by decide,
    show Nat.totient 99 = 60 from by decide,
    show Nat.totient 100 = 40 from by decide,
    show Nat.totient 101 = 100 from by decide,
    show Nat.totient 102 = 32 from by decide,
    show Nat.totient 103 = 102 from by decide,
    show Nat.totient 104 = 48 from by decide,
    show Nat.totient 105 = 48 from by decide]
  norm_num

/-- The arithmetic mass sum with the rational constants. -/
lemma mass_sum_le (n : ℕ) (hn : 2000 ≤ n) :
    ∑ q ∈ Finset.Icc 1 105,
        (muR q) ^ 2 / (Nat.totient q : ℝ) * (massC q * (n : ℝ)) ≤ (89 / 4000) * (n : ℝ) := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have h1 : ∑ q ∈ Finset.Icc 1 105,
      (muR q) ^ 2 / (Nat.totient q : ℝ) * massC q ≤ 89 / 4000 := by
    calc ∑ q ∈ Finset.Icc 1 105, (muR q) ^ 2 / (Nat.totient q : ℝ) * massC q
        ≤ ∑ q ∈ Finset.Icc 1 105, (muR q) ^ 2 / (Nat.totient q : ℝ) *
            (1000000000000 / 9672628707225 * ((q : ℝ) / 840) +
              (1000000000000 / 9672628707225) * (10000 / 692700750) * (q : ℝ) ^ 2) := by
          apply Finset.sum_le_sum
          intro q hq
          exact mul_le_mul_of_nonneg_left (massC_le q (Finset.mem_Icc.mp hq).1) (by positivity)
      _ = 1000000000000 / 9672628707225 / 840 *
            (∑ q ∈ Finset.Icc 1 105, (muR q) ^ 2 / (Nat.totient q : ℝ) * (q : ℝ)) +
          ((1000000000000 / 9672628707225) * (10000 / 692700750)) *
            (∑ q ∈ Finset.Icc 1 105, (muR q) ^ 2 / (Nat.totient q : ℝ) * (q : ℝ) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro q _
          ring
      _ ≤ 1000000000000 / 9672628707225 / 840 * 108 +
          ((1000000000000 / 9672628707225) * (10000 / 692700750)) * 5560 := by
          have hc1 : (0 : ℝ) ≤ 1000000000000 / 9672628707225 / 840 := by norm_num
          have hc2 : (0 : ℝ) ≤ (1000000000000 / 9672628707225) * (10000 / 692700750) := by norm_num
          have e1 : 1000000000000 / 9672628707225 / 840 *
              (∑ q ∈ Finset.Icc 1 105, (muR q) ^ 2 / (Nat.totient q : ℝ) * (q : ℝ))
              ≤ 1000000000000 / 9672628707225 / 840 * 108 :=
            mul_le_mul_of_nonneg_left S1_le hc1
          have e2 : ((1000000000000 / 9672628707225) * (10000 / 692700750)) *
              (∑ q ∈ Finset.Icc 1 105, (muR q) ^ 2 / (Nat.totient q : ℝ) * (q : ℝ) ^ 2)
              ≤ ((1000000000000 / 9672628707225) * (10000 / 692700750)) * 5560 :=
            mul_le_mul_of_nonneg_left S2_le hc2
          linarith [e1, e2]
      _ ≤ 89 / 4000 := by norm_num
  calc ∑ q ∈ Finset.Icc 1 105, (muR q) ^ 2 / (Nat.totient q : ℝ) * (massC q * (n : ℝ))
      = (n : ℝ) * ∑ q ∈ Finset.Icc 1 105, (muR q) ^ 2 / (Nat.totient q : ℝ) * massC q := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        ring
    _ ≤ (n : ℝ) * (89 / 4000) := mul_le_mul_of_nonneg_left h1 hn0
    _ = (89 / 4000) * (n : ℝ) := by ring

end
end MassModel


namespace Conjectures.Goldbach.CollarSignedBudgetAux

/-- The piecewise model on the collar: on each reduced Farey cell `(q,a)` it is
`M n q (t - a/q)`, and on the translate of the `(1,0)` cell it is `M n 1 (t-1)`.
The cells and the translate are pairwise disjoint, so the sum has at most one
nonzero term. -/
noncomputable def model (n : ℕ) (t : ℝ) : ℂ :=
  (∑ i ∈ CollarGeom.fareyIdx,
      (CollarGeom.cell n i.1 i.2).indicator
        (fun t => M n i.1 (t - CollarGeom.ctr i.1 i.2)) t)
    + (CollarGeom.shift1 (CollarGeom.cell n 1 0)).indicator
        (fun t => M n 1 (t - 1)) t

set_option maxRecDepth 100000 in
lemma model_eq_cell (n : ℕ) (hn : 4000000000000000000 ≤ n)
    {i : Sigma fun _ : ℕ => ℕ} (hi : i ∈ CollarGeom.fareyIdx)
    {t : ℝ} (ht : t ∈ CollarGeom.cell n i.1 i.2) :
    model n t = M n i.1 (t - CollarGeom.ctr i.1 i.2) := by
  have hshift0 : t ∉ CollarGeom.shift1 (CollarGeom.cell n 1 0) := by
    intro htsh
    exact Set.disjoint_left.mp (CollarGeom.CollarStep.union_cells_disjoint_shift n hn)
      (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, ht⟩⟩) htsh
  have hother : ∀ j ∈ CollarGeom.fareyIdx, j ≠ i →
      (CollarGeom.cell n j.1 j.2).indicator
        (fun t => M n j.1 (t - CollarGeom.ctr j.1 j.2)) t = 0 := by
    intro j hj hji
    simp only [Set.indicator]
    split_ifs with htj
    · exfalso
      have hd := CollarGeom.CollarStep.cells_pairwise n hn hi hj (fun h => hji h.symm)
      exact Set.disjoint_left.mp hd ht htj
    · rfl
  rw [model, Finset.sum_eq_single i]
  · simp [hshift0, ht]
  · intro j hj hji
    exact hother j hj hji
  · intro hnot
    exact (hnot hi).elim

set_option maxRecDepth 100000 in
lemma model_eq_shift (n : ℕ) (hn : 4000000000000000000 ≤ n)
    {t : ℝ} (ht : t ∈ CollarGeom.shift1 (CollarGeom.cell n 1 0)) :
    model n t = M n 1 (t - 1) := by
  have hcells0 : ∀ j ∈ CollarGeom.fareyIdx,
      (CollarGeom.cell n j.1 j.2).indicator
        (fun t => M n j.1 (t - CollarGeom.ctr j.1 j.2)) t = 0 := by
    intro j hj
    simp only [Set.indicator]
    split_ifs with htj
    · exfalso
      exact Set.disjoint_left.mp (CollarGeom.CollarStep.union_cells_disjoint_shift n hn)
        (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, htj⟩⟩) ht
    · rfl
  rw [model, Finset.sum_eq_zero hcells0]
  simp [ht]

lemma V_period_one (n : ℕ) (t : ℝ) : V n (t + 1) = V n t := by
  unfold V
  apply Finset.sum_congr rfl
  intro k hk
  have harg : (k : ℝ) * (t + 1) = (k : ℝ) * t + (k : ℝ) := by ring
  rw [harg, Eadd]
  have hk1 : E (k : ℝ) = 1 := by
    simpa using E_int (k : ℤ)
  rw [hk1, mul_one]

lemma M_one_period (n : ℕ) (t : ℝ) : M n 1 (t + 1) = M n 1 t := by
  unfold M
  rw [V_period_one]

lemma M_one_eq_V (n : ℕ) (β : ℝ) : M n 1 β = V n β := by
  unfold M
  simp

set_option maxRecDepth 100000 in
/-- The only periodicity of the model needed by the collar decomposition. -/
lemma model_period_one_on_annNeg (n : ℕ) (hn : 4000000000000000000 ≤ n)
    {t : ℝ} (ht : t ∈ CollarGeom.annNeg n 1 0) :
    ‖S n (t + 1) - model n (t + 1)‖ ^ 2 = ‖S n t - model n t‖ ^ 2 := by
  have htcell : t ∈ CollarGeom.cell n 1 0 := CollarGeom.CollarStep.annNeg_subset_cell n 1 0 ht
  have htshift : t + 1 ∈ CollarGeom.shift1 (CollarGeom.cell n 1 0) := by
    simpa [CollarGeom.shift1] using htcell
  have hm_t : model n t = M n 1 t := by
    have h := model_eq_cell n hn (i := (Sigma.mk 1 0 : Sigma fun _ : ℕ => ℕ))
      (by exact CollarGeom.CollarStep.idx10_mem_fareyIdx) htcell
    simpa [CollarGeom.ctr] using h
  have hm_t1 : model n (t + 1) = M n 1 t := by
    have h := model_eq_shift n hn htshift
    simpa using h
  have hs : S n (t + 1) = S n t := by
    simpa using S_period n t 1
  rw [hm_t, hm_t1, hs]

end Conjectures.Goldbach.CollarSignedBudgetAux

namespace Conjectures.Goldbach.CollarSignedBudgetAux

lemma cell_subset_Icc (n q a : ℕ) (hn : 4000000000000000000 ≤ n)
    (hq : 0 < q) (ha : a < q) : CollarGeom.cell n q a ⊆ Set.Icc (-2 : ℝ) 2 := by
  intro t ht
  have hn0 := CollarGeom.CollarStep.nat_pos_of_big hn
  have hmem := (CollarGeom.CollarStep.mem_cell_iff hn0 hq).mp ht
  have hc0 : (0 : ℝ) ≤ CollarGeom.ctr q a := CollarGeom.CollarStep.ctr_nonneg q a
  have hc1 : CollarGeom.ctr q a ≤ 1 := le_of_lt (CollarGeom.CollarStep.ctr_lt_one hq ha)
  have hbound : (140 : ℝ) / ((q : ℝ) * (n : ℝ)) ≤ 1 := by
    have hle : (140 : ℝ) / ((q : ℝ) * (n : ℝ)) ≤ 140 / (n : ℝ) :=
      CollarGeom.CollarStep.div_qn_le_div_n hn (by omega : 1 ≤ q) (by norm_num)
    have hs := CollarGeom.CollarStep.small_140 hn
    linarith
  have habs : |t - CollarGeom.ctr q a| ≤ 1 := le_trans hmem.2 hbound
  rw [abs_le] at habs
  constructor <;> linarith

lemma shift_subset_Icc (n : ℕ) (hn : 4000000000000000000 ≤ n) :
    CollarGeom.shift1 (CollarGeom.cell n 1 0) ⊆ Set.Icc (-3 : ℝ) 4 := by
  intro t ht
  change t - 1 ∈ CollarGeom.cell n 1 0 at ht
  have hh := cell_subset_Icc n 1 0 hn (by norm_num : 0 < 1) (by norm_num : 0 < 1) ht
  constructor <;> linarith [hh.1, hh.2]

lemma continuous_cellErr (n q a : ℕ) :
    Continuous (fun t : ℝ => ‖S n t - M n q (t - CollarGeom.ctr q a)‖ ^ 2) := by
  unfold S M V E
  fun_prop

lemma continuous_shiftErr (n : ℕ) :
    Continuous (fun t : ℝ => ‖S n t - M n 1 (t - 1)‖ ^ 2) := by
  unfold S M V E
  fun_prop

set_option maxRecDepth 100000 in
lemma hintCellsErr (n : ℕ) (hn : 4000000000000000000 ≤ n) :
    ∀ i ∈ CollarGeom.fareyIdx,
      IntegrableOn (fun t : ℝ => ‖S n t - model n t‖ ^ 2) (CollarGeom.cell n i.1 i.2) := by
  intro i hi
  rcases Finset.mem_sigma.mp hi with ⟨hiq, hia⟩
  have hi1 : 1 ≤ i.1 := (Finset.mem_Icc.mp hiq).1
  have ha : i.2 < i.1 := Finset.mem_range.mp (Finset.mem_filter.mp hia).1
  have hInt : IntegrableOn
      (fun t : ℝ => ‖S n t - M n i.1 (t - CollarGeom.ctr i.1 i.2)‖ ^ 2)
      (Set.Icc (-2 : ℝ) 2) := (continuous_cellErr n i.1 i.2).integrableOn_Icc
  have hCell := hInt.mono_set (cell_subset_Icc n i.1 i.2 hn (by omega) ha)
  exact hCell.congr_fun (by
    intro t ht
    change ‖S n t - M n i.1 (t - CollarGeom.ctr i.1 i.2)‖ ^ 2 =
      ‖S n t - model n t‖ ^ 2
    rw [model_eq_cell n hn hi ht]) (CollarGeom.CollarStep.cell_measurable n i.1 i.2)

set_option maxRecDepth 100000 in
lemma hintShiftErr (n : ℕ) (hn : 4000000000000000000 ≤ n) :
    IntegrableOn (fun t : ℝ => ‖S n t - model n t‖ ^ 2)
      (CollarGeom.shift1 (CollarGeom.cell n 1 0)) := by
  have hInt : IntegrableOn (fun t : ℝ => ‖S n t - M n 1 (t - 1)‖ ^ 2)
      (Set.Icc (-3 : ℝ) 4) := (continuous_shiftErr n).integrableOn_Icc
  have hS := hInt.mono_set (shift_subset_Icc n hn)
  exact hS.congr_fun (by
    intro t ht
    change ‖S n t - M n 1 (t - 1)‖ ^ 2 = ‖S n t - model n t‖ ^ 2
    rw [model_eq_shift n hn ht]) (CollarGeom.CollarStep.shift_measurable n)

lemma err_period_one_on_annNeg (n : ℕ) (hn : 4000000000000000000 ≤ n) :
    ∀ {t : ℝ}, t ∈ CollarGeom.annNeg n 1 0 →
      (fun t : ℝ => ‖S n t - model n t‖ ^ 2) (t + 1) =
        (fun t : ℝ => ‖S n t - model n t‖ ^ 2) t := by
  intro t ht
  exact model_period_one_on_annNeg n hn ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
lemma collarErr_integral_le (h : BMOR) (n : ℕ) (hn : 4000000000000000000 ≤ n) :
    ∫ t in collarG n, ‖S n t - model n t‖ ^ 2 ≤ EcSum h n := by
  have hcoll : collarG n = CollarGeom.collar n := by rfl
  rw [hcoll]
  have hmain := CollarGeom.CollarStep.collar_le_sum n hn
    (fun t : ℝ => ‖S n t - model n t‖ ^ 2)
    (fun t => sq_nonneg _) (err_period_one_on_annNeg n hn)
    (hintCellsErr n hn) (hintShiftErr n hn)
  have hterm : ∀ q ∈ Finset.Icc 1 105, ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ((∫ β in (105 / ((q : ℝ) * (n : ℝ)))..(140 / ((q : ℝ) * (n : ℝ))),
          ‖S n ((a : ℝ) / q + β) - model n ((a : ℝ) / q + β)‖ ^ 2)
       + (∫ β in (-(140 / ((q : ℝ) * (n : ℝ))))..(-(105 / ((q : ℝ) * (n : ℝ)))),
          ‖S n ((a : ℝ) / q + β) - model n ((a : ℝ) / q + β)‖ ^ 2))
      = ((∫ β in (105 / ((q : ℝ) * (n : ℝ)))..(140 / ((q : ℝ) * (n : ℝ))),
          ‖S n ((a : ℝ) / q + β) - M n q β‖ ^ 2)
       + (∫ β in (-(140 / ((q : ℝ) * (n : ℝ))))..(-(105 / ((q : ℝ) * (n : ℝ)))),
          ‖S n ((a : ℝ) / q + β) - M n q β‖ ^ 2)) := by
    intro q hq a ha
    have hi : (Sigma.mk q a : Sigma fun _ : ℕ => ℕ) ∈ CollarGeom.fareyIdx := by
      unfold CollarGeom.fareyIdx
      exact Finset.mem_sigma.mpr ⟨hq, ha⟩
    have hle : 105 / ((q : ℝ) * (n : ℝ)) ≤ 140 / ((q : ℝ) * (n : ℝ)) := by
      apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have hleN : -(140 / ((q : ℝ) * (n : ℝ))) ≤ -(105 / ((q : ℝ) * (n : ℝ))) := by linarith
    have hpos : (∫ β in (105 / ((q : ℝ) * (n : ℝ)))..(140 / ((q : ℝ) * (n : ℝ))),
          ‖S n ((a : ℝ) / q + β) - model n ((a : ℝ) / q + β)‖ ^ 2)
        = (∫ β in (105 / ((q : ℝ) * (n : ℝ)))..(140 / ((q : ℝ) * (n : ℝ))),
          ‖S n ((a : ℝ) / q + β) - M n q β‖ ^ 2) := by
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
      intro β hβ
      have hcell : (a : ℝ) / q + β ∈ CollarGeom.cell n q a := by
        apply CollarGeom.CollarStep.annPos_subset_cell n q a
        simpa [CollarGeom.annPos, CollarGeom.ctr] using hβ
      change ‖S n ((a : ℝ) / q + β) - model n ((a : ℝ) / q + β)‖ ^ 2 =
        ‖S n ((a : ℝ) / q + β) - M n q β‖ ^ 2
      rw [model_eq_cell n hn hi hcell]
      simp [CollarGeom.ctr]
    have hneg : (∫ β in (-(140 / ((q : ℝ) * (n : ℝ))))..(-(105 / ((q : ℝ) * (n : ℝ)))),
          ‖S n ((a : ℝ) / q + β) - model n ((a : ℝ) / q + β)‖ ^ 2)
        = (∫ β in (-(140 / ((q : ℝ) * (n : ℝ))))..(-(105 / ((q : ℝ) * (n : ℝ)))),
          ‖S n ((a : ℝ) / q + β) - M n q β‖ ^ 2) := by
      rw [intervalIntegral.integral_of_le hleN, intervalIntegral.integral_of_le hleN,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
      intro β hβ
      have hcell : (a : ℝ) / q + β ∈ CollarGeom.cell n q a := by
        apply CollarGeom.CollarStep.annNeg_subset_cell n q a
        simp only [CollarGeom.annNeg, CollarGeom.ctr, Set.mem_Ico]
        constructor <;> linarith [hβ.1, hβ.2]
      change ‖S n ((a : ℝ) / q + β) - model n ((a : ℝ) / q + β)‖ ^ 2 =
        ‖S n ((a : ℝ) / q + β) - M n q β‖ ^ 2
      rw [model_eq_cell n hn hi hcell]
      simp [CollarGeom.ctr]
    rw [hpos, hneg]
  have hsum := Finset.sum_congr rfl (fun q hq => Finset.sum_congr rfl (fun a ha => hterm q hq a ha))
  rw [hsum] at hmain
  unfold EcSum annErr
  simpa [CollarGeom.fareyIdx, A] using hmain

set_option maxRecDepth 100000 in
lemma collarErr_le (h : BMOR) (n : ℕ) (hn : 4000000000000000000 ≤ n) :
    ∫ t in collarG n, ‖S n t - model n t‖ ^ 2 ≤ (17 / 250 : ℝ) * (n : ℝ) := by
  have h1 := collarErr_integral_le h n hn
  have h2 := EcSum_le h n hn
  linarith

end Conjectures.Goldbach.CollarSignedBudgetAux

namespace Conjectures.Goldbach.CollarSignedBudgetAux

lemma M_eq_Model (n q : ℕ) (β : ℝ) : M n q β = MassModel.Model n q β := by
  unfold M MassModel.Model V MassModel.V E MassModel.E
  rfl

lemma continuous_cellModel (n q a : ℕ) :
    Continuous (fun t : ℝ => ‖M n q (t - CollarGeom.ctr q a)‖ ^ 2) := by
  unfold M V E
  fun_prop

lemma continuous_shiftModel (n : ℕ) :
    Continuous (fun t : ℝ => ‖M n 1 (t - 1)‖ ^ 2) := by
  unfold M V E
  fun_prop

set_option maxRecDepth 100000 in
lemma hintCellsModel (n : ℕ) (hn : 4000000000000000000 ≤ n) :
    ∀ i ∈ CollarGeom.fareyIdx,
      IntegrableOn (fun t : ℝ => ‖model n t‖ ^ 2) (CollarGeom.cell n i.1 i.2) := by
  intro i hi
  rcases Finset.mem_sigma.mp hi with ⟨hiq, hia⟩
  have hi1 : 1 ≤ i.1 := (Finset.mem_Icc.mp hiq).1
  have ha : i.2 < i.1 := Finset.mem_range.mp (Finset.mem_filter.mp hia).1
  have hInt : IntegrableOn
      (fun t : ℝ => ‖M n i.1 (t - CollarGeom.ctr i.1 i.2)‖ ^ 2)
      (Set.Icc (-2 : ℝ) 2) := (continuous_cellModel n i.1 i.2).integrableOn_Icc
  have hCell := hInt.mono_set (cell_subset_Icc n i.1 i.2 hn (by omega) ha)
  exact hCell.congr_fun (by
    intro t ht
    change ‖M n i.1 (t - CollarGeom.ctr i.1 i.2)‖ ^ 2 = ‖model n t‖ ^ 2
    rw [model_eq_cell n hn hi ht]) (CollarGeom.CollarStep.cell_measurable n i.1 i.2)

set_option maxRecDepth 100000 in
lemma hintShiftModel (n : ℕ) (hn : 4000000000000000000 ≤ n) :
    IntegrableOn (fun t : ℝ => ‖model n t‖ ^ 2)
      (CollarGeom.shift1 (CollarGeom.cell n 1 0)) := by
  have hInt : IntegrableOn (fun t : ℝ => ‖M n 1 (t - 1)‖ ^ 2)
      (Set.Icc (-3 : ℝ) 4) := (continuous_shiftModel n).integrableOn_Icc
  have hS := hInt.mono_set (shift_subset_Icc n hn)
  exact hS.congr_fun (by
    intro t ht
    change ‖M n 1 (t - 1)‖ ^ 2 = ‖model n t‖ ^ 2
    rw [model_eq_shift n hn ht]) (CollarGeom.CollarStep.shift_measurable n)

lemma qn_ge_280 (q n : ℕ) (hq : 1 ≤ q) (hn : 2000 ≤ n) :
    (280 : ℝ) ≤ (q : ℝ) * (n : ℝ) := by
  have h1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h2n : 280 ≤ n := by omega
  have h2 : (280 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2n
  nlinarith

lemma qn_ge_280_nat (q n : ℕ) (hq : 1 ≤ q) (hn : 2000 ≤ n) : 280 ≤ q * n := by
  nlinarith

set_option maxRecDepth 100000 in
lemma model_period_norm_on_annNeg (n : ℕ) (hn : 4000000000000000000 ≤ n) :
    ∀ {t : ℝ}, t ∈ CollarGeom.annNeg n 1 0 →
      (fun t : ℝ => ‖model n t‖ ^ 2) (t + 1) = (fun t : ℝ => ‖model n t‖ ^ 2) t := by
  intro t ht
  have htcell : t ∈ CollarGeom.cell n 1 0 := CollarGeom.CollarStep.annNeg_subset_cell n 1 0 ht
  have htshift : t + 1 ∈ CollarGeom.shift1 (CollarGeom.cell n 1 0) := by
    simpa [CollarGeom.shift1] using htcell
  have hm_t : model n t = M n 1 t := by
    have h := model_eq_cell n hn (i := (Sigma.mk 1 0 : Sigma fun _ : ℕ => ℕ))
      (by exact CollarGeom.CollarStep.idx10_mem_fareyIdx) htcell
    simpa [CollarGeom.ctr] using h
  have hm_t1 : model n (t + 1) = M n 1 t := by
    have h := model_eq_shift n hn htshift
    simpa using h
  change ‖model n (t + 1)‖ ^ 2 = ‖model n t‖ ^ 2
  rw [hm_t, hm_t1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
lemma collarModel_integral_le (n : ℕ) (hn : 4000000000000000000 ≤ n) :
    ∫ t in collarG n, ‖model n t‖ ^ 2 ≤ (89 / 2000 : ℝ) * (n : ℝ) := by
  have hn2000 : 2000 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hcoll : collarG n = CollarGeom.collar n := by rfl
  rw [hcoll]
  have hmain := CollarGeom.CollarStep.collar_le_sum n hn (fun t : ℝ => ‖model n t‖ ^ 2)
    (fun t => sq_nonneg _) (model_period_norm_on_annNeg n hn)
    (hintCellsModel n hn) (hintShiftModel n hn)
  have hterm : ∀ q ∈ Finset.Icc 1 105, ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ((∫ β in (105 / ((q : ℝ) * (n : ℝ)))..(140 / ((q : ℝ) * (n : ℝ))),
          ‖model n ((a : ℝ) / q + β)‖ ^ 2)
       + (∫ β in (-(140 / ((q : ℝ) * (n : ℝ))))..(-(105 / ((q : ℝ) * (n : ℝ)))),
          ‖model n ((a : ℝ) / q + β)‖ ^ 2))
      ≤ 2 * ((MassModel.muR q) ^ 2 / (Nat.totient q : ℝ) ^ 2 *
          (MassModel.massC q * (n : ℝ))) := by
    intro q hq a ha
    have hi : (Sigma.mk q a : Sigma fun _ : ℕ => ℕ) ∈ CollarGeom.fareyIdx := by
      unfold CollarGeom.fareyIdx
      exact Finset.mem_sigma.mpr ⟨hq, ha⟩
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hle : 105 / ((q : ℝ) * (n : ℝ)) ≤ 140 / ((q : ℝ) * (n : ℝ)) := by
      apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have hleN : -(140 / ((q : ℝ) * (n : ℝ))) ≤ -(105 / ((q : ℝ) * (n : ℝ))) := by linarith
    have hposint : (∫ β in (105 / ((q : ℝ) * (n : ℝ)))..(140 / ((q : ℝ) * (n : ℝ))),
          ‖model n ((a : ℝ) / q + β)‖ ^ 2)
        = ∫ β in Set.Ioc (105 / ((q : ℝ) * (n : ℝ))) (140 / ((q : ℝ) * (n : ℝ))),
          ‖M n q β‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hle]
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
      intro β hβ
      have hcell : (a : ℝ) / q + β ∈ CollarGeom.cell n q a := by
        apply CollarGeom.CollarStep.annPos_subset_cell n q a
        simpa [CollarGeom.annPos, CollarGeom.ctr] using hβ
      have hm := model_eq_cell n hn hi hcell
      change ‖model n ((a : ℝ) / q + β)‖ ^ 2 = ‖M n q β‖ ^ 2
      rw [hm]
      simp [CollarGeom.ctr]
    have hnegint : (∫ β in (-(140 / ((q : ℝ) * (n : ℝ))))..(-(105 / ((q : ℝ) * (n : ℝ)))),
          ‖model n ((a : ℝ) / q + β)‖ ^ 2)
        = ∫ β in Set.Ioc (-(140 / ((q : ℝ) * (n : ℝ)))) (-(105 / ((q : ℝ) * (n : ℝ)))),
          ‖M n q β‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hleN,
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
      intro β hβ
      have hcell : (a : ℝ) / q + β ∈ CollarGeom.cell n q a := by
        apply CollarGeom.CollarStep.annNeg_subset_cell n q a
        simp only [CollarGeom.annNeg, CollarGeom.ctr, Set.mem_Ico]
        constructor <;> linarith [hβ.1, hβ.2]
      have hm := model_eq_cell n hn hi hcell
      change ‖model n ((a : ℝ) / q + β)‖ ^ 2 = ‖M n q β‖ ^ 2
      rw [hm]
      simp [CollarGeom.ctr]
    have hmassP : (∫ β in Set.Ioc (105 / ((q : ℝ) * (n : ℝ))) (140 / ((q : ℝ) * (n : ℝ))),
          ‖M n q β‖ ^ 2)
        ≤ (MassModel.muR q) ^ 2 / (Nat.totient q : ℝ) ^ 2 * (MassModel.massC q * (n : ℝ)) := by
      simpa [M_eq_Model] using MassModel.annulus_mass_model q n (by omega) hn2000
    have hmassN : (∫ β in Set.Ioc (-(140 / ((q : ℝ) * (n : ℝ)))) (-(105 / ((q : ℝ) * (n : ℝ)))),
          ‖M n q β‖ ^ 2) ≤
        (MassModel.muR q) ^ 2 / (Nat.totient q : ℝ) ^ 2 * (MassModel.massC q * (n : ℝ)) := by
      rw [show (∫ β in Set.Ioc (-(140 / ((q : ℝ) * (n : ℝ)))) (-(105 / ((q : ℝ) * (n : ℝ)))),
          ‖M n q β‖ ^ 2) =
          (∫ β in Set.Ioc (105 / ((q : ℝ) * (n : ℝ))) (140 / ((q : ℝ) * (n : ℝ))),
          ‖M n q β‖ ^ 2) by
        simpa [M_eq_Model] using MassModel.integral_neg_annulus n q (by omega) (by omega : 1 ≤ n)
          (by exact qn_ge_280_nat q n (by omega) hn2000)]
      exact hmassP
    rw [hposint, hnegint]
    linarith
  have hsumineq : (∑ q ∈ Finset.Icc 1 105,
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ((∫ β in (105 / ((q : ℝ) * (n : ℝ)))..(140 / ((q : ℝ) * (n : ℝ))),
              ‖model n ((a : ℝ) / q + β)‖ ^ 2)
           + (∫ β in (-(140 / ((q : ℝ) * (n : ℝ))))..(-(105 / ((q : ℝ) * (n : ℝ)))),
              ‖model n ((a : ℝ) / q + β)‖ ^ 2)))
      ≤ ∑ q ∈ Finset.Icc 1 105,
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            2 * ((MassModel.muR q) ^ 2 / (Nat.totient q : ℝ) ^ 2 *
              (MassModel.massC q * (n : ℝ))) := by
    apply Finset.sum_le_sum
    intro q hq
    apply Finset.sum_le_sum
    intro a ha
    exact hterm q hq a ha
  have hsig : (∑ q ∈ Finset.Icc 1 105,
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            2 * ((MassModel.muR q) ^ 2 / (Nat.totient q : ℝ) ^ 2 *
              (MassModel.massC q * (n : ℝ))))
      = 2 * (n : ℝ) * (∑ q ∈ Finset.Icc 1 105,
          (MassModel.muR q) ^ 2 / (Nat.totient q : ℝ) * MassModel.massC q) := by
    calc
      (∑ q ∈ Finset.Icc 1 105,
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            2 * ((MassModel.muR q) ^ 2 / (Nat.totient q : ℝ) ^ 2 *
              (MassModel.massC q * (n : ℝ))))
        = ∑ q ∈ Finset.Icc 1 105,
            2 * ((MassModel.muR q) ^ 2 / (Nat.totient q : ℝ) *
              (MassModel.massC q * (n : ℝ))) := by
          apply Finset.sum_congr rfl
          intro q hq
          have hcard : ((Finset.range q).filter (fun a => Nat.Coprime a q)).card = Nat.totient q := by
            simpa [MassModel.ArcSet] using MassModel.ArcSet_card q
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
          have hφ : (Nat.totient q : ℝ) ≠ 0 := by
            exact_mod_cast (ne_of_gt (Nat.totient_pos.mpr (by have := (Finset.mem_Icc.mp hq).1; omega)))
          field_simp
      _ = 2 * (n : ℝ) * (∑ q ∈ Finset.Icc 1 105,
          (MassModel.muR q) ^ 2 / (Nat.totient q : ℝ) * MassModel.massC q) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q hq
          have hφ : (Nat.totient q : ℝ) ≠ 0 := by
            exact_mod_cast (ne_of_gt (Nat.totient_pos.mpr (by have := (Finset.mem_Icc.mp hq).1; omega)))
          field_simp
  have hcoef : (∑ q ∈ Finset.Icc 1 105,
          (MassModel.muR q) ^ 2 / (Nat.totient q : ℝ) * MassModel.massC q) ≤ 89 / 4000 := by
    have hm := MassModel.mass_sum_le n hn2000
    have hm' : (n : ℝ) * (∑ q ∈ Finset.Icc 1 105,
          (MassModel.muR q) ^ 2 / (Nat.totient q : ℝ) * MassModel.massC q)
        ≤ (n : ℝ) * (89 / 4000) := by
      calc (n : ℝ) * (∑ q ∈ Finset.Icc 1 105,
          (MassModel.muR q) ^ 2 / (Nat.totient q : ℝ) * MassModel.massC q)
          = ∑ q ∈ Finset.Icc 1 105,
          (MassModel.muR q) ^ 2 / (Nat.totient q : ℝ) * (MassModel.massC q * (n : ℝ)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro q hq
            ring
        _ ≤ (89 / 4000 : ℝ) * (n : ℝ) := hm
        _ = (n : ℝ) * (89 / 4000) := by ring
    nlinarith [hm', hnpos]
  calc
    ∫ t in CollarGeom.collar n, ‖model n t‖ ^ 2
        ≤ ∑ q ∈ Finset.Icc 1 105,
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ((∫ β in (105 / ((q : ℝ) * (n : ℝ)))..(140 / ((q : ℝ) * (n : ℝ))),
              ‖model n ((a : ℝ) / q + β)‖ ^ 2)
           + (∫ β in (-(140 / ((q : ℝ) * (n : ℝ))))..(-(105 / ((q : ℝ) * (n : ℝ)))),
              ‖model n ((a : ℝ) / q + β)‖ ^ 2)) := hmain
    _ ≤ ∑ q ∈ Finset.Icc 1 105,
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            2 * ((MassModel.muR q) ^ 2 / (Nat.totient q : ℝ) ^ 2 *
              (MassModel.massC q * (n : ℝ))) := hsumineq
    _ = 2 * (n : ℝ) * (∑ q ∈ Finset.Icc 1 105,
          (MassModel.muR q) ^ 2 / (Nat.totient q : ℝ) * MassModel.massC q) := hsig
    _ ≤ 2 * (n : ℝ) * (89 / 4000) := mul_le_mul_of_nonneg_left hcoef (by positivity)
    _ = (89 / 2000 : ℝ) * (n : ℝ) := by ring

end Conjectures.Goldbach.CollarSignedBudgetAux

namespace Conjectures.Goldbach.CollarSignedBudgetAux

private theorem young_two_mul (a b lam : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hlam : 0 < lam) :
    2 * a * b ≤ lam * a ^ 2 + b ^ 2 / lam := by
  have hsq : (0 : ℝ) ≤ (lam * a - b) ^ 2 := sq_nonneg _
  have hmul : lam * (2 * a * b) ≤ lam * (lam * a ^ 2 + b ^ 2 / lam) := by
    have h2 : lam * (lam * a ^ 2 + b ^ 2 / lam) = lam ^ 2 * a ^ 2 + b ^ 2 := by
      field_simp
    rw [h2]
    nlinarith [hsq]
  exact (mul_le_mul_iff_of_pos_left hlam).mp hmul

private theorem cs_arith_89 :
    (89 / 2000 : ℝ) + 2 * Real.sqrt ((17 / 250 : ℝ) * (89 / 2000 : ℝ)) + 17 / 250 < 9 / 40 := by
  have hnn : (0 : ℝ) ≤ (17 / 250 : ℝ) * (89 / 2000 : ℝ) := by norm_num
  have hab : Real.sqrt ((17 / 250 : ℝ) * (89 / 2000 : ℝ)) <
      ((17 / 250 : ℝ) + (89 / 2000 : ℝ)) / 2 := by
    have hsq : (Real.sqrt ((17 / 250 : ℝ) * (89 / 2000 : ℝ))) ^ 2 <
        (((17 / 250 : ℝ) + (89 / 2000 : ℝ)) / 2) ^ 2 := by
      rw [Real.sq_sqrt hnn]
      have hpos : (0 : ℝ) < ((17 / 250 : ℝ) - (89 / 2000 : ℝ)) ^ 2 := by norm_num
      nlinarith [hpos]
    have hb0 : (0 : ℝ) ≤ ((17 / 250 : ℝ) + (89 / 2000 : ℝ)) / 2 := by norm_num
    nlinarith [hsq, Real.sqrt_nonneg ((17 / 250 : ℝ) * (89 / 2000 : ℝ)), hb0]
  nlinarith [hab]

set_option maxHeartbeats 1000000 in
private theorem collar_energy_le (n : ℕ) (R : ℝ → ℂ) (A B : ℝ)
    (hRint : IntegrableOn (fun t : ℝ => ‖R t‖ ^ 2) (collarG n))
    (hSRint : IntegrableOn (fun t : ℝ => ‖S n t - R t‖ ^ 2) (collarG n))
    (hn : 4000000000000000000 ≤ n)
    (hEc : (∫ t in collarG n, ‖S n t - R t‖ ^ 2) ≤ A * (n : ℝ))
    (hMc : (∫ t in collarG n, ‖R t‖ ^ 2) ≤ B * (n : ℝ))
    (harith : (1 + 5 / 4) * B + (1 + 4 / 5) * A < 9 / 40) :
    (∫ t in collarG n, ‖S n t‖ ^ 2) < (9 / 40 : ℝ) * (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsub : collarG n ⊆ Set.Icc (0 : ℝ) 1 :=
    (Set.inter_subset_left).trans Set.sdiff_subset
  have hScont : Continuous (fun t : ℝ => ‖S n t‖ ^ 2) := by
    unfold S E
    fun_prop
  have hSint : IntegrableOn (fun t : ℝ => ‖S n t‖ ^ 2) (collarG n) :=
    hScont.integrableOn_Icc.mono_set hsub
  have hpt : ∀ t : ℝ, ‖S n t‖ ^ 2 ≤
      (1 + 5 / 4) * ‖R t‖ ^ 2 + (1 + 4 / 5) * ‖S n t - R t‖ ^ 2 := by
    intro t
    have ha : (0 : ℝ) ≤ ‖R t‖ := norm_nonneg _
    have hb : (0 : ℝ) ≤ ‖S n t - R t‖ := norm_nonneg _
    have hy := young_two_mul ‖R t‖ ‖S n t - R t‖ (5 / 4) ha hb (by norm_num)
    have hs : ‖S n t‖ = ‖R t + (S n t - R t)‖ := by ring_nf
    rw [hs]
    have h2 := norm_add_le (R t) (S n t - R t)
    have hsq : ‖R t + (S n t - R t)‖ ^ 2 ≤ (‖R t‖ + ‖S n t - R t‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [hsq, hy, ha, hb]
  have hcomb : IntegrableOn
      (fun t : ℝ => (1 + 5 / 4) * ‖R t‖ ^ 2 + (1 + 4 / 5) * ‖S n t - R t‖ ^ 2)
      (collarG n) :=
    (hRint.const_mul (1 + 5 / 4)).add (hSRint.const_mul (1 + 4 / 5))
  have hmono : (∫ t in collarG n, ‖S n t‖ ^ 2)
      ≤ ∫ t in collarG n, ((1 + 5 / 4) * ‖R t‖ ^ 2 + (1 + 4 / 5) * ‖S n t - R t‖ ^ 2) :=
    setIntegral_mono_on hSint hcomb (measurable_collarG n) (fun t _ => hpt t)
  have hsplit : (∫ t in collarG n,
        ((1 + 5 / 4) * ‖R t‖ ^ 2 + (1 + 4 / 5) * ‖S n t - R t‖ ^ 2))
      = (1 + 5 / 4) * (∫ t in collarG n, ‖R t‖ ^ 2)
        + (1 + 4 / 5) * (∫ t in collarG n, ‖S n t - R t‖ ^ 2) := by
    rw [integral_add (hRint.const_mul _) (hSRint.const_mul _),
      integral_const_mul, integral_const_mul]
  have hb1 : (1 + 5 / 4) * (∫ t in collarG n, ‖R t‖ ^ 2) ≤ (1 + 5 / 4) * (B * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hMc (by norm_num)
  have hb2 : (1 + 4 / 5) * (∫ t in collarG n, ‖S n t - R t‖ ^ 2) ≤ (1 + 4 / 5) * (A * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hEc (by norm_num)
  have hbound : (1 + 5 / 4) * (∫ t in collarG n, ‖R t‖ ^ 2)
        + (1 + 4 / 5) * (∫ t in collarG n, ‖S n t - R t‖ ^ 2)
      ≤ ((1 + 5 / 4) * B + (1 + 4 / 5) * A) * (n : ℝ) := by
    calc
      (1 + 5 / 4) * (∫ t in collarG n, ‖R t‖ ^ 2)
          + (1 + 4 / 5) * (∫ t in collarG n, ‖S n t - R t‖ ^ 2)
        ≤ (1 + 5 / 4) * (B * (n : ℝ)) + (1 + 4 / 5) * (A * (n : ℝ)) := add_le_add hb1 hb2
      _ = ((1 + 5 / 4) * B + (1 + 4 / 5) * A) * (n : ℝ) := by ring
  calc
    (∫ t in collarG n, ‖S n t‖ ^ 2)
        ≤ ∫ t in collarG n, ((1 + 5 / 4) * ‖R t‖ ^ 2 + (1 + 4 / 5) * ‖S n t - R t‖ ^ 2) := hmono
    _ = (1 + 5 / 4) * (∫ t in collarG n, ‖R t‖ ^ 2)
        + (1 + 4 / 5) * (∫ t in collarG n, ‖S n t - R t‖ ^ 2) := hsplit
    _ ≤ ((1 + 5 / 4) * B + (1 + 4 / 5) * A) * (n : ℝ) := hbound
    _ < (9 / 40) * (n : ℝ) := mul_lt_mul_of_pos_right harith hnpos

set_option maxRecDepth 100000 in
lemma integrableOn_collar_of_parts (n : ℕ) (hn : 4000000000000000000 ≤ n) (f : ℝ → ℝ)
    (hcells : ∀ i ∈ CollarGeom.fareyIdx, IntegrableOn f (CollarGeom.cell n i.1 i.2))
    (hshift : IntegrableOn f (CollarGeom.shift1 (CollarGeom.cell n 1 0))) :
    IntegrableOn f (collarG n) := by
  have hcoll : collarG n = CollarGeom.collar n := by rfl
  rw [hcoll]
  have hu : IntegrableOn f ((⋃ i ∈ CollarGeom.fareyIdx, CollarGeom.cell n i.1 i.2) ∪
      CollarGeom.shift1 (CollarGeom.cell n 1 0)) :=
    (integrableOn_finset_iUnion.2 hcells).union hshift
  have hcov : CollarGeom.collar n ⊆
      (⋃ i ∈ CollarGeom.fareyIdx, CollarGeom.cell n i.1 i.2) ∪
        CollarGeom.shift1 (CollarGeom.cell n 1 0) := by
    intro t ht
    have h := CollarGeom.CollarStep.collar_subset_cells n hn ht
    simp only [Set.mem_iUnion] at h
    rcases h with ⟨q, hq, a, ha, hmem⟩
    rcases hmem with hcell | hshift
    · apply Or.inl
      refine Set.mem_iUnion.mpr ⟨(Sigma.mk q a : Sigma fun _ : ℕ => ℕ), ?_⟩
      refine Set.mem_iUnion.mpr ⟨?_, hcell⟩
      unfold CollarGeom.fareyIdx
      exact Finset.mem_sigma.mpr ⟨hq, ha⟩
    · exact Or.inr hshift
  exact hu.mono_set hcov

private theorem cs_arith_89' :
    (1 + 5 / 4 : ℝ) * (89 / 2000) + (1 + 4 / 5) * (17 / 250) < 9 / 40 := by
  norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
lemma collar_energy_lt (h : BMOR) (n : ℕ) (hn : 4000000000000000000 ≤ n) :
    (∫ t in collarG n, ‖S n t‖ ^ 2) < (9 / 40 : ℝ) * (n : ℝ) := by
  have hRint : IntegrableOn (fun t : ℝ => ‖model n t‖ ^ 2) (collarG n) :=
    integrableOn_collar_of_parts n hn _ (hintCellsModel n hn) (hintShiftModel n hn)
  have hSRint : IntegrableOn (fun t : ℝ => ‖S n t - model n t‖ ^ 2) (collarG n) :=
    integrableOn_collar_of_parts n hn _ (hintCellsErr n hn) (hintShiftErr n hn)
  exact collar_energy_le n (model n) (17 / 250) (89 / 2000) hRint hSRint hn
    (collarErr_le h n hn) (collarModel_integral_le n hn) cs_arith_89'

noncomputable def Z (n : ℕ) (t : ℝ) : ℂ := (S n t) ^ 2 * E (-(n : ℝ) * t)

noncomputable def off (n : ℕ) (w : ℝ) : ℝ :=
  (∫ t in Set.Icc (0 : ℝ) 1 \ arcsG n w, Z n t).re

lemma norm_Z (n : ℕ) (t : ℝ) : ‖Z n t‖ = ‖S n t‖ ^ 2 := by
  unfold Z
  rw [norm_mul, norm_pow, normE, mul_one]

lemma continuous_Z (n : ℕ) : Continuous (Z n) := by
  unfold Z
  exact ((by unfold S E; fun_prop : Continuous (fun t : ℝ => S n t)).pow 2).mul
    (by unfold E; fun_prop : Continuous (fun t : ℝ => E (-(n : ℝ) * t)))

lemma integrableOn_Icc_Z (n : ℕ) : IntegrableOn (Z n) (Set.Icc (0 : ℝ) 1) :=
  (continuous_Z n).integrableOn_Icc

lemma arcsG_mono {n : ℕ} {w w' : ℝ} (h : w ≤ w') : arcsG n w ⊆ arcsG n w' := by
  rintro t ⟨q, a, z, h1, h2, h3, h4, h5⟩
  exact ⟨q, a, z, h1, h2, h3, h4,
    h5.trans (div_le_div_of_nonneg_right h (by positivity))⟩

lemma arcsG105_subset_arcsG140 (n : ℕ) : arcsG n 105 ⊆ arcsG n 140 :=
  arcsG_mono (by norm_num : (105 : ℝ) ≤ 140)

lemma Icc_union_collarG (n : ℕ) :
    (Set.Icc (0 : ℝ) 1 \ arcsG n 140) ∪ collarG n = Set.Icc (0 : ℝ) 1 \ arcsG n 105 := by
  ext t
  simp only [collarG, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
  constructor
  · rintro (⟨hi, hna⟩ | ⟨⟨hi, hna⟩, hya⟩)
    · exact ⟨hi, fun h => hna (arcsG105_subset_arcsG140 n h)⟩
    · exact ⟨hi, hna⟩
  · rintro ⟨hi, hna⟩
    by_cases hya : t ∈ arcsG n 140
    · exact Or.inr ⟨⟨hi, hna⟩, hya⟩
    · exact Or.inl ⟨hi, hya⟩

lemma disjoint140_collarG (n : ℕ) :
    Disjoint (Set.Icc (0 : ℝ) 1 \ arcsG n 140) (collarG n) := by
  rw [Set.disjoint_left]
  intro t ht1 ht2
  exact ht1.2 ht2.2

lemma off_splitG (n : ℕ) :
    (∫ t in Set.Icc (0 : ℝ) 1 \ arcsG n 105, Z n t)
      = (∫ t in Set.Icc (0 : ℝ) 1 \ arcsG n 140, Z n t)
        + (∫ t in collarG n, Z n t) := by
  have hint1 : IntegrableOn (Z n) (Set.Icc (0 : ℝ) 1 \ arcsG n 140) :=
    (integrableOn_Icc_Z n).mono_set Set.sdiff_subset
  have hint2 : IntegrableOn (Z n) (collarG n) :=
    (integrableOn_Icc_Z n).mono_set ((Set.inter_subset_left).trans Set.sdiff_subset)
  rw [← Icc_union_collarG n,
    setIntegral_union (disjoint140_collarG n) (measurable_collarG n) hint1 hint2]

lemma re_ge_neg_normG (f : ℝ → ℂ) (s : Set ℝ) :
    -(∫ t in s, ‖f t‖) ≤ (∫ t in s, f t).re := by
  have h1 : -(‖∫ t in s, f t‖) ≤ (∫ t in s, f t).re := by
    have h := Complex.abs_re_le_norm (∫ t in s, f t)
    rw [abs_le] at h
    linarith [h.1]
  have h2 : ‖∫ t in s, f t‖ ≤ ∫ t in s, ‖f t‖ :=
    norm_integral_le_integral_norm (μ := volume.restrict s) f
  linarith

lemma energy_gives_signedG (n : ℕ)
    (h : (∫ t in collarG n, ‖S n t‖ ^ 2) < (9 / 40 : ℝ) * (n : ℝ)) :
    -(9 / 40 : ℝ) * (n : ℝ) < (∫ t in collarG n, Z n t).re := by
  have hnorm : (∫ t in collarG n, ‖Z n t‖) = ∫ t in collarG n, ‖S n t‖ ^ 2 := by
    apply setIntegral_congr_fun (measurable_collarG n)
    intro t ht
    exact norm_Z n t
  have hle := re_ge_neg_normG (Z n) (collarG n)
  rw [hnorm] at hle
  linarith

lemma transferG (n : ℕ)
    (h2 : -(9 / 40 : ℝ) * (n : ℝ) < (∫ t in collarG n, Z n t).re)
    (h140 : -(63 / 40 : ℝ) * (n : ℝ) ≤ off n 140) :
    -(9 / 5 : ℝ) * (n : ℝ) ≤ off n 105 := by
  have hsplit := off_splitG n
  have hoff : off n 105 = off n 140 + (∫ t in collarG n, Z n t).re := by
    unfold off
    rw [hsplit, Complex.add_re]
  have hlt : -(9 / 5 : ℝ) * (n : ℝ) < off n 105 := by
    rw [hoff]
    linarith
  linarith

end Conjectures.Goldbach.CollarSignedBudgetAux
open Conjectures.Goldbach.CollarSignedBudgetAux


theorem Conjectures.Goldbach.FiniteCollarSignedBudget :
    (∀ (q a m : ℕ), 3 ≤ q → q ≤ 105 → a < q → Nat.Coprime a q → 8000000000 ≤ m →
      |(∑ k ∈ (Finset.range (m+1)).filter (fun k => k % q=a % q), ArithmeticFunction.vonMangoldt k) -
         (m:ℝ)/q.totient| ≤ (m:ℝ)/(840*Real.log (m:ℝ))) →
let arcs := fun (n : ℕ) (w : ℝ) => {t : ℝ | ∃ (q a : ℕ) (z : ℤ),
  1≤q ∧ q≤105 ∧ a<q ∧ Nat.Coprime a q ∧ |t-((a:ℝ)/q+(z:ℝ))|≤w/((q:ℝ)*n)}
let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
let S := fun (n : ℕ) (t : ℝ) => ∑ k∈Finset.Icc 1 n, (ArithmeticFunction.vonMangoldt k:ℂ)*E ((k:ℝ)*t)
let Z := fun (n : ℕ) (t : ℝ) => (S n t)^2*E (-(n:ℝ)*t)
let off := fun (n : ℕ) (w : ℝ) => (∫ t in Set.Icc (0:ℝ) 1 \ arcs n w, Z n t).re
∀ n : ℕ, 4000000000000000000≤n →
  (∫ t in (Set.Icc (0:ℝ) 1 \ arcs n 105) ∩ arcs n 140, ‖S n t‖^2) < (9/40:ℝ)*n ∧
  -(9/40:ℝ)*n < (∫ t in (Set.Icc (0:ℝ) 1 \ arcs n 105) ∩ arcs n 140, Z n t).re ∧
  (-(63/40:ℝ)*n ≤ off n 140 → -(9/5:ℝ)*n ≤ off n 105) := by
  intro hBMOR
  dsimp only
  intro n hn
  have hEnergy :
      (∫ t in (Set.Icc (0 : ℝ) 1 \ arcsG n 105) ∩ arcsG n 140, ‖S n t‖ ^ 2)
        < (9 / 40 : ℝ) * (n : ℝ) := by
    change (∫ t in collarG n, ‖S n t‖ ^ 2) < (9 / 40 : ℝ) * (n : ℝ)
    exact collar_energy_lt hBMOR n hn
  refine ⟨hEnergy, ?_, ?_⟩
  · exact energy_gives_signedG n hEnergy
  · intro h140
    exact transferG n (energy_gives_signedG n hEnergy) h140
