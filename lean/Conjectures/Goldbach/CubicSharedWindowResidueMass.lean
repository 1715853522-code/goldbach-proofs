import Mathlib
import Main
import Conjectures.Goldbach.GrhWindowsWindow
import Conjectures.Goldbach.ExplicitPsiSubTheta

section

open Filter

namespace GoldbachCubicSharedWindow

private theorem geometry_eval_lower (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (hlc : 0 < P.leadingCoeff) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 5 * B + 1 ≤ (n : ℝ) →
      (4 / 5 : ℝ) * (n : ℝ) ^ 3 ≤ ((P.eval (n : ℤ) : ℤ) : ℝ) := by
  let b0 : ℝ := P.coeff 0
  let b1 : ℝ := P.coeff 1
  let b2 : ℝ := P.coeff 2
  let A : ℝ := P.leadingCoeff
  let B : ℝ := |b0| + |b1| + |b2|
  have hB : 0 ≤ B := by positivity
  have hA : 1 ≤ A := by
    dsimp [A]
    exact_mod_cast (show (1 : ℤ) ≤ P.leadingCoeff by omega)
  have hcoeff : P.coeff 3 = P.leadingCoeff := by
    rw [← hdeg, Polynomial.coeff_natDegree]
  refine ⟨B, hB, ?_⟩
  intro n hn
  let y : ℝ := n
  change 5 * B + 1 ≤ y at hn
  have hy : 1 ≤ y := by linarith
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have hy2 : y ≤ y ^ 2 := by nlinarith [mul_nonneg hy0 (sub_nonneg.mpr hy)]
  have heval : ((P.eval (n : ℤ) : ℤ) : ℝ) = b0 + b1 * y + b2 * y ^ 2 + A * y ^ 3 := by
    rw [Polynomial.eval_eq_sum_range, hdeg]
    norm_num [Finset.sum_range_succ, hcoeff, b0, b1, b2, A, y]
  have hb0 : -|b0| * y ^ 2 ≤ b0 := by
    calc
      _ ≤ -|b0| * 1 := mul_le_mul_of_nonpos_left (hy.trans hy2) (neg_nonpos.mpr (abs_nonneg _))
      _ ≤ b0 := by simpa only [mul_one] using neg_abs_le b0
  have hb1 : -|b1| * y ^ 2 ≤ b1 * y :=
    (mul_le_mul_of_nonpos_left hy2 (neg_nonpos.mpr (abs_nonneg _))).trans
      (mul_le_mul_of_nonneg_right (neg_abs_le b1) hy0)
  have hb2 : -|b2| * y ^ 2 ≤ b2 * y ^ 2 :=
    mul_le_mul_of_nonneg_right (neg_abs_le b2) (sq_nonneg y)
  have hlead : y ^ 3 ≤ A * y ^ 3 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hA (pow_nonneg hy0 3)
  have hmain : y ^ 3 - B * y ^ 2 ≤ ((P.eval (n : ℤ) : ℤ) : ℝ) := by
    rw [heval]
    dsimp only [B]
    linarith only [hb0, hb1, hb2, hlead]
  have hbudget : B * y ^ 2 ≤ (1 / 5 : ℝ) * y ^ 3 := by
    calc
      _ ≤ (y / 5) * y ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg y)
      _ = _ := by ring
  change (4 / 5 : ℝ) * y ^ 3 ≤ _
  linarith only [hmain, hbudget]

theorem eventually_cubic_shell (P : Polynomial ℤ) (hdeg : P.natDegree = 3)
    (hlc : 0 < P.leadingCoeff) :
    ∀ᶠ x : ℝ in atTop,
      let H : ℕ := Nat.floor ((2 * x) ^ (2 / 3 : ℝ))
      let c : ℕ → ℕ := fun n => (P.eval (n : ℤ)).toNat
      (x ^ (2 / 3 : ℝ) / 2 ≤ (H : ℝ) ∧ (H : ℝ) ≤ 2 * x ^ (2 / 3 : ℝ)) ∧
      (∀ n : ℕ, x ≤ (c n : ℝ) → (c n : ℝ) ≤ 3 * x / 2 →
        n ^ 2 ≤ H ∧ (H : ℤ) ^ 3 ≤ (2 * P.eval (n : ℤ)) ^ 2) := by
  obtain ⟨B, _, hlead⟩ := geometry_eval_lower P hdeg hlc
  have hpowLarge : ∀ᶠ x : ℝ in atTop, 2 ≤ x ^ (2 / 3 : ℝ) :=
    (tendsto_atTop.1 (tendsto_rpow_atTop (by norm_num : 0 < (2 / 3 : ℝ)))) 2
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop ((5 * B + 1) ^ 3),
    hpowLarge] with x hx hxB hxpow
  dsimp only
  let H : ℕ := Nat.floor ((2 * x) ^ (2 / 3 : ℝ))
  have hx0 : 0 ≤ x := by linarith
  have hx20 : 0 ≤ 2 * x := by positivity
  have hfloor : (H : ℝ) ≤ (2 * x) ^ (2 / 3 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hx20 _)
  have hhalf : x ^ (2 / 3 : ℝ) / 2 ≤ (H : ℝ) := by
    have hstep : x ^ (2 / 3 : ℝ) ≤ (2 * x) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow hx0 (by linarith) (by norm_num)
    have hbelow : (2 * x) ^ (2 / 3 : ℝ) < (H : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hstep, hbelow, hxpow]
  have hupper : (H : ℝ) ≤ 2 * x ^ (2 / 3 : ℝ) := by
    have htwo : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (2 / 3 : ℝ) ≤ 1)
    calc
      _ ≤ (2 * x) ^ (2 / 3 : ℝ) := hfloor
      _ = (2 : ℝ) ^ (2 / 3 : ℝ) * x ^ (2 / 3 : ℝ) := Real.mul_rpow (by norm_num) hx0
      _ ≤ 2 * x ^ (2 / 3 : ℝ) := mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hx0 _)
  refine ⟨⟨hhalf, hupper⟩, ?_⟩
  intro n hnL hnU
  have hp0 : 0 ≤ P.eval (n : ℤ) := by
    by_contra! hneg
    rw [Int.toNat_of_nonpos hneg.le, Nat.cast_zero] at hnL
    linarith
  have hc : ((P.eval (n : ℤ)).toNat : ℝ) = ((P.eval (n : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hp0)
  rw [hc] at hnL hnU
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hn3 : (n : ℝ) ^ 3 ≤ 2 * x := by
    by_cases hn : 5 * B + 1 ≤ (n : ℝ)
    · linarith only [hlead n hn, hnU, hx0]
    · have hsmall := pow_le_pow_left₀ hn0 (lt_of_not_ge hn).le 3
      linarith only [hsmall, hxB, hx0]
  constructor
  · apply Nat.le_floor
    have hnPow : (((n : ℝ) ^ 3) ^ (2 / 3 : ℝ)) = (n : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast_mul hn0 3 (2 / 3 : ℝ),
        show ((3 : ℕ) : ℝ) * (2 / 3 : ℝ) = 2 by norm_num]
      exact Real.rpow_natCast _ 2
    push_cast
    rw [← hnPow]
    exact Real.rpow_le_rpow (pow_nonneg hn0 _) hn3 (by norm_num)
  · have hpow : ((2 * x) ^ (2 / 3 : ℝ)) ^ 3 = (2 * x) ^ 2 := by
      rw [← Real.rpow_mul_natCast hx20 (2 / 3 : ℝ) 3,
        show (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 2 by norm_num]
      exact Real.rpow_natCast _ 2
    have hreal : (H : ℝ) ^ 3 ≤ (2 * ((P.eval (n : ℤ) : ℤ) : ℝ)) ^ 2 := by
      calc
        _ ≤ ((2 * x) ^ (2 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hfloor 3
        _ = (2 * x) ^ 2 := hpow
        _ ≤ _ := pow_le_pow_left₀ hx20 (by linarith only [hnL]) 2
    exact_mod_cast hreal

end GoldbachCubicSharedWindow

end

section

namespace GoldbachCubicSharedWindow

theorem prime_window_lower :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) (u v : ℕ),
      2 ≤ u → u ≤ v →
      ((v : ℝ) - (u : ℝ)) / (q.totient : ℝ) -
          C * Real.sqrt (v : ℝ) * (1 + Real.log (2 * (q : ℝ) * (v : ℝ))) ^ 2 ≤
        ((Finset.Icc u v).filter (fun n : ℕ => (n : ZMod q) = (a : ZMod q))).sum
          (fun n => if n.Prime then Real.log (n : ℝ) else 0) := by
  obtain ⟨B, hB, hPsi⟩ := Conjectures.Goldbach.GrhWindowsWindow LFunction_eq_zero_re
  refine ⟨B + Real.log 4 + 2, by positivity, ?_⟩
  intro q _ a u v hu huv
  let r := (a : ZMod q).val
  let A (X : ℕ) : Finset ℕ :=
    (Finset.range (X + 1)).filter (fun k => k % q = r % q)
  let W := (Finset.Ioc u v).filter (fun k : ℕ => (k : ZMod q) = (a : ZMod q))
  let w : ℕ → ℝ := fun k => if k.Prime then Real.log (k : ℝ) else 0
  let Λ : ℕ → ℝ := fun k => ArithmeticFunction.vonMangoldt k
  let L := Real.log (2 * (q : ℝ) * (v : ℝ))
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hr : (r : ZMod q) = (a : ZMod q) := ZMod.natCast_zmod_val _
  have hcop : Nat.Coprime r q := (ZMod.isUnit_iff_coprime r q).mp (hr ▸ a.isUnit)
  have hclass (k : ℕ) : k % q = r % q ↔ (k : ZMod q) = (a : ZMod q) := by
    rw [← ZMod.natCast_eq_natCast_iff', hr]
  have hA : A u ⊆ A v := by
    intro k hk
    simp only [A, Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨by omega, hk.2⟩
  have hW : W = A v \ A u := by
    ext k
    simp only [W, A, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff,
      Finset.mem_range, Nat.lt_succ_iff, hclass, not_and]
    constructor
    · rintro ⟨⟨hku, hkv⟩, hkr⟩
      exact ⟨⟨hkv, hkr⟩, fun hle _ => (not_lt_of_ge hle) hku⟩
    · rintro ⟨⟨hkv, hkr⟩, hnot⟩
      exact ⟨⟨lt_of_not_ge (fun hle => hnot hle hkr), hkv⟩, hkr⟩
  have hPsiLower := (abs_le.mp (hPsi q r u v hq hcop hu huv)).1
  change -(B * Real.sqrt (v : ℝ) * L ^ 2) ≤
    ((A v).sum Λ - (A u).sum Λ) - ((v : ℝ) - (u : ℝ)) / (q.totient : ℝ) at hPsiLower
  rw [← Finset.sum_sdiff_eq_sub (f := Λ) hA, ← hW] at hPsiLower
  have hv : 2 ≤ v := hu.trans huv
  have hvR : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  have hTotal := (Conjectures.Goldbach.ExplicitPsiSubTheta (v : ℝ) hvR).2
  simp only [Nat.floor_natCast, Finset.sum_filter] at hTotal
  change (Finset.Icc 1 v).sum Λ - (Finset.Icc 1 v).sum w ≤ _ at hTotal
  have hDefect : W.sum Λ - W.sum w ≤
      Real.log 4 * Real.sqrt (v : ℝ) + 2 * (v : ℝ) ^ (1 / 3 : ℝ) * Real.log (v : ℝ) := by
    have hWV : W ⊆ Finset.Icc 1 v := by
      intro k hk
      have hk' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1
      exact Finset.mem_Icc.mpr ⟨by omega, hk'.2⟩
    calc
      _ = W.sum (fun k => Λ k - w k) := (Finset.sum_sub_distrib Λ w).symm
      _ ≤ (Finset.Icc 1 v).sum (fun k => Λ k - w k) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hWV
        intro k _ _
        by_cases hp : k.Prime
        · simp [Λ, w, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
        · have hw : w k = 0 := by simp [w, hp]
          rw [hw, sub_zero]
          exact ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ _ := by simpa only [Finset.sum_sub_distrib] using hTotal
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hq)
  have hv0 : 0 ≤ (v : ℝ) := Nat.cast_nonneg _
  have hLogv0 : 0 ≤ Real.log (v : ℝ) := Real.log_nonneg (by linarith only [hvR])
  have hLog : Real.log (v : ℝ) ≤ L := by
    apply Real.log_le_log (by linarith only [hvR])
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * q by
      linarith only [hqR]) hv0
  have hL0 : 0 ≤ L := hLogv0.trans hLog
  have hLsq : L ^ 2 ≤ (1 + L) ^ 2 := pow_le_pow_left₀ hL0 (by linarith) 2
  have hOne : 1 ≤ (1 + L) ^ 2 := by nlinarith only [sq_nonneg L, hL0]
  have hLogSq : Real.log (v : ℝ) ≤ (1 + L) ^ 2 :=
    hLog.trans (by nlinarith only [sq_nonneg L, hL0])
  have hPow : (v : ℝ) ^ (1 / 3 : ℝ) ≤ Real.sqrt (v : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hvR]) (by norm_num)
  have hError : B * Real.sqrt (v : ℝ) * L ^ 2 +
        (Real.log 4 * Real.sqrt (v : ℝ) + 2 * (v : ℝ) ^ (1 / 3 : ℝ) * Real.log (v : ℝ)) ≤
      (B + Real.log 4 + 2) * Real.sqrt (v : ℝ) * (1 + L) ^ 2 := by
    have hFirst := mul_le_mul_of_nonneg_left hLsq (mul_nonneg hB.le (Real.sqrt_nonneg (v : ℝ)))
    have hSecond : Real.log 4 * Real.sqrt (v : ℝ) ≤
        Real.log 4 * Real.sqrt (v : ℝ) * (1 + L) ^ 2 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hOne
        (show 0 ≤ Real.log 4 * Real.sqrt (v : ℝ) by positivity)
    have hThird : 2 * (v : ℝ) ^ (1 / 3 : ℝ) * Real.log (v : ℝ) ≤
        2 * Real.sqrt (v : ℝ) * (1 + L) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hPow (by norm_num)) hLogSq hLogv0
        (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    calc
      _ ≤ B * Real.sqrt (v : ℝ) * (1 + L) ^ 2 +
          (Real.log 4 * Real.sqrt (v : ℝ) * (1 + L) ^ 2 +
            2 * Real.sqrt (v : ℝ) * (1 + L) ^ 2) := by
        exact add_le_add hFirst (add_le_add hSecond hThird)
      _ = _ := by ring
  have hMass : ((v : ℝ) - (u : ℝ)) / (q.totient : ℝ) -
      (B + Real.log 4 + 2) * Real.sqrt (v : ℝ) * (1 + L) ^ 2 ≤ W.sum w := by
    linarith only [hPsiLower, hDefect, hError]
  refine hMass.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro k hk
    obtain ⟨hk, hcast⟩ := Finset.mem_filter.mp hk
    obtain ⟨hku, hkv⟩ := Finset.mem_Ioc.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hku.le, hkv⟩, hcast⟩
  · intro k _ _
    change 0 ≤ if k.Prime then Real.log (k : ℝ) else 0
    split_ifs with hp
    · exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    · exact le_rfl

end GoldbachCubicSharedWindow

end

section

open Asymptotics Filter

namespace GoldbachCubicSharedWindow

private theorem cubic_log_error_eventually (C : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      (32 * C * Real.log x ^ 2) * x ^ (5 / 8 : ℝ) ≤
        (1 / 16 : ℝ) * x ^ (2 / 3 : ℝ) := by
  have hLog : (fun x : ℝ => Real.log x ^ 2) =o[atTop]
      (fun x : ℝ => x ^ (1 / 24 : ℝ)) := by
    simpa only [Real.rpow_two] using
      (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : 0 < (1 / 24 : ℝ)))
  have hPowers : (fun x : ℝ => x ^ (1 / 24 : ℝ) * x ^ (5 / 8 : ℝ)) =ᶠ[atTop]
      (fun x : ℝ => x ^ (2 / 3 : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_add hx]
    norm_num
  have hComparison := ((hLog.const_mul_left (32 * C)).mul_isBigO
    (isBigO_refl (fun x : ℝ => x ^ (5 / 8 : ℝ)) atTop)).congr' EventuallyEq.rfl hPowers
  filter_upwards [hComparison.bound (by norm_num : (0 : ℝ) < 1 / 16),
    eventually_ge_atTop (0 : ℝ)] with x hx hx0
  exact (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 _)] using hx)

theorem eventually_cubic_mass_budget (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, ∀ q h v : ℕ,
      0 < q → (q : ℝ) ^ 2 ≤ x ^ (1 / 4 : ℝ) → 2 ≤ v → (v : ℝ) ≤ 3 * x →
      x ^ (2 / 3 : ℝ) / 8 ≤ (h : ℝ) →
      x ^ (2 / 3 : ℝ) / (16 * (q.totient : ℝ)) ≤ (h : ℝ) / (q.totient : ℝ) -
        C * Real.sqrt (v : ℝ) * (1 + Real.log (2 * (q : ℝ) * (v : ℝ))) ^ 2 := by
  filter_upwards [cubic_log_error_eventually C, eventually_ge_atTop (6 : ℝ),
    (tendsto_atTop.1 Real.tendsto_log_atTop 1)] with x hErrorEventually hx hxLog
  intro q h v hq hqSq hv hvx hh
  have hx1 : 1 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hqOne : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q from hq)
  have hqPow : (q : ℝ) ≤ x ^ (1 / 8 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (Real.rpow_nonneg hxpos.le _) ?_
    have hpow : (x ^ (1 / 8 : ℝ)) ^ (2 : ℕ) = x ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_mul_natCast hxpos.le]
      norm_num
    rwa [hpow]
  have hqX : (q : ℝ) ≤ x := hqPow.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 8 : ℝ) ≤ 1))
  have hvSqrt : Real.sqrt (v : ℝ) ≤ 2 * x ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    apply (Real.sqrt_le_left (by positivity)).2
    rw [mul_pow, Real.sq_sqrt hxpos.le]
    linarith
  have hvTwo : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  have hArgOne : 1 ≤ 2 * (q : ℝ) * (v : ℝ) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hArgBound : 2 * (q : ℝ) * (v : ℝ) ≤ x ^ 3 := by
    calc
      _ ≤ (2 * x) * (3 * x) := mul_le_mul (by linarith) hvx (by positivity) (by positivity)
      _ = 6 * x ^ 2 := by ring
      _ ≤ x * x ^ 2 := mul_le_mul_of_nonneg_right hx (sq_nonneg _)
      _ = _ := by ring
  have hLogBound : 1 + Real.log (2 * (q : ℝ) * (v : ℝ)) ≤ 4 * Real.log x := by
    have hlog := Real.log_le_log (zero_lt_one.trans_le hArgOne) hArgBound
    rw [Real.log_pow] at hlog
    norm_num at hlog
    linarith
  have hLogSq := pow_le_pow_left₀ (show 0 ≤ 1 + Real.log (2 * (q : ℝ) * (v : ℝ)) from
    by linarith [Real.log_nonneg hArgOne]) hLogBound 2
  have hTotient : 0 < (q.totient : ℝ) := by exact_mod_cast (Nat.totient_pos.2 hq)
  have hTotientPow : (q.totient : ℝ) ≤ x ^ (1 / 8 : ℝ) :=
    (show (q.totient : ℝ) ≤ (q : ℝ) by exact_mod_cast Nat.totient_le q).trans hqPow
  have hError : C * Real.sqrt (v : ℝ) * (1 + Real.log (2 * (q : ℝ) * (v : ℝ))) ^ 2 *
      (q.totient : ℝ) ≤ (1 / 16 : ℝ) * x ^ (2 / 3 : ℝ) := by
    calc
      _ ≤ C * (2 * x ^ (1 / 2 : ℝ)) * (4 * Real.log x) ^ 2 * x ^ (1 / 8 : ℝ) := by
        have hSqrt := mul_le_mul_of_nonneg_left hvSqrt hC
        have hProduct := mul_le_mul hSqrt hLogSq (sq_nonneg _) (by positivity)
        exact mul_le_mul hProduct hTotientPow hTotient.le (by positivity)
      _ = (32 * C * Real.log x ^ 2) * x ^ (5 / 8 : ℝ) := by
        have hpow : x ^ (1 / 2 : ℝ) * x ^ (1 / 8 : ℝ) = x ^ (5 / 8 : ℝ) := by
          rw [← Real.rpow_add hxpos]
          norm_num
        rw [← hpow]
        ring
      _ ≤ _ := hErrorEventually
  apply le_of_mul_le_mul_right _ hTotient
  rw [sub_mul, div_mul_cancel₀ _ hTotient.ne', ← div_div, div_mul_cancel₀ _ hTotient.ne']
  linarith only [hh, hError]

end GoldbachCubicSharedWindow

end

open Filter GoldbachCubicSharedWindow

theorem Conjectures.Goldbach.CubicSharedWindowResidueMass : (∀ (P : Polynomial ℤ), P.natDegree = 3 → 0 < P.leadingCoeff →
  let c : ℕ → ℕ := fun n => (P.eval (n : ℤ)).toNat
  let w : ℕ → ℝ := fun p => if p.Prime then Real.log (p : ℝ) else 0
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in Filter.atTop,
    let H : ℕ := Nat.floor ((2 * x) ^ (2 / 3 : ℝ))
    (x ^ (2 / 3 : ℝ) / 2 ≤ (H : ℝ) ∧ (H : ℝ) ≤ 2 * x ^ (2 / 3 : ℝ)) ∧
    (∀ n : ℕ, x ≤ (c n : ℝ) → (c n : ℝ) ≤ 3 * x / 2 →
      n ^ 2 ≤ H ∧ (H : ℤ) ^ 3 ≤ (2 * P.eval (n : ℤ)) ^ 2) ∧
    ∀ (q : ℕ) [NeZero q], (q : ℝ) ^ 2 ≤ x ^ (1 / 4 : ℝ) →
      ∃ E : Finset ℕ,
        (∀ n ∈ E, x ≤ (c n : ℝ) ∧ (c n : ℝ) ≤ 3 * x / 2) ∧
        (E.card : ℝ) ≤ (q.totient : ℝ) * K * x ^ (1 / 3 : ℝ) / (Real.log x) ^ 18 ∧
        ∀ n : ℕ, x ≤ (c n : ℝ) → (c n : ℝ) ≤ 3 * x / 2 → n ∉ E →
          ∀ a : (ZMod q)ˣ,
            (1 / (128 * (P.leadingCoeff : ℝ))) * x ^ (2 / 3 : ℝ) / (q.totient : ℝ) ≤
              ((Finset.Icc (c n) (c n + H / 2)).filter
                (fun p : ℕ => (p : ZMod q) = (a : ZMod q))).sum w) := by
  intro P hdeg hlc
  dsimp only
  obtain ⟨C, hC, hprime⟩ := prime_window_lower
  have hgeometry := eventually_cubic_shell P hdeg hlc
  have hbudget := eventually_cubic_mass_budget C hC.le
  have hxLarge : ∀ᶠ x : ℝ in atTop, 2 ≤ x := eventually_ge_atTop 2
  have hpowLarge : ∀ᶠ x : ℝ in atTop, 8 ≤ x ^ (2 / 3 : ℝ) :=
    (tendsto_atTop.1 (tendsto_rpow_atTop (by norm_num : 0 < (2 / 3 : ℝ)))) 8
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [hgeometry, hbudget, hxLarge, hpowLarge] with x hgeom hbudget hx hxpow
  dsimp only at hgeom ⊢
  let H : ℕ := Nat.floor ((2 * x) ^ (2 / 3 : ℝ))
  let h : ℕ := H / 2
  have hx0 : 0 ≤ x := by linarith
  have hL : x ^ (2 / 3 : ℝ) / 8 ≤ (h : ℝ) := by
    have hn : H ≤ 2 * h + 1 := by dsimp [h]; omega
    have hnR : (H : ℝ) ≤ 2 * (h : ℝ) + 1 := by exact_mod_cast hn
    have hfloor : x ^ (2 / 3 : ℝ) / 2 ≤ (H : ℝ) := hgeom.1.1
    linarith
  have hU : (h : ℝ) ≤ x := by
    have hn : 2 * h ≤ H := by dsimp [h]; omega
    have hnR : 2 * (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast hn
    have hfloor : (H : ℝ) ≤ 2 * x ^ (2 / 3 : ℝ) := hgeom.1.2
    have hpow : x ^ (2 / 3 : ℝ) ≤ x := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x)
          (by norm_num : (2 / 3 : ℝ) ≤ 1)
    linarith
  refine ⟨hgeom.1, hgeom.2, ?_⟩
  intro q _ hq
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  refine ⟨∅, by simp, ?_, ?_⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  intro n hlo hhi _ a
  let u : ℕ := (P.eval (n : ℤ)).toNat
  let v : ℕ := u + h
  change x ≤ (u : ℝ) at hlo
  change (u : ℝ) ≤ 3 * x / 2 at hhi
  have hu : 2 ≤ u := by exact_mod_cast (hx.trans hlo)
  have huv : u ≤ v := Nat.le_add_right u h
  have hvU : (v : ℝ) ≤ 3 * x := by
    simp only [v, Nat.cast_add]
    linarith
  have hlength : (v : ℝ) - (u : ℝ) = (h : ℝ) := by simp [v]
  have hmass := hprime q a u v hu huv
  rw [hlength] at hmass
  have hlead : (1 : ℝ) ≤ (P.leadingCoeff : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ P.leadingCoeff by omega)
  have hconst : (1 : ℝ) / (128 * (P.leadingCoeff : ℝ)) ≤ 1 / 16 :=
    (div_le_div_iff₀ (by linarith) (by norm_num)).2 (by linarith)
  calc
    _ ≤ (1 / 16 : ℝ) * x ^ (2 / 3 : ℝ) / (q.totient : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hx0 _))
        (Nat.cast_nonneg _)
    _ = x ^ (2 / 3 : ℝ) / (16 * (q.totient : ℝ)) := by rw [← div_div]; ring
    _ ≤ _ := (hbudget q h v hq0 hq (hu.trans huv) hvU hL).trans hmass
