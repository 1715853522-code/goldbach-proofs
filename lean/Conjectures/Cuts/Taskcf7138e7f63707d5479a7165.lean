import Mathlib
import Conjectures.Goldbach.GmUnsmoothPsiAp
import Main

open Conjectures.Goldbach.GmUnsmoothPsiApAux

noncomputable section

private theorem logTenPowBounds :
    27.63 ≤ Real.log ((10 : ℝ) ^ (12 : ℕ)) ∧
      Real.log ((10 : ℝ) ^ (12 : ℕ)) ≤ 27.632 := by
  rw [Real.log_pow, Real.log_ten_eq]
  constructor <;>
    linarith only [Real.log_two_gt_d9, Real.log_two_lt_d9,
      Real.log_five_gt_d9, Real.log_five_lt_d9]

private theorem logSevenUpper : Real.log (7 : ℝ) ≤ 1.955 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7 / 8)
  have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [Real.log_div (by norm_num) (by norm_num), h8] at h
  linarith only [h, Real.log_two_lt_d9]

-- The coefficients majorize both smoothed errors after all tiny scale factors are bounded.
private def coefficientPolynomial (p U V z : ℝ) : ℝ :=
  let W := U + z / 2
  let L := 27.63 + z
  let P := (W ^ 2 / 2 + V * W) / 3.14 - 0.416 * (12.7 + z / 2) + 1.922 * V + 11.232
  (p - 1) / p * (1.0001 * P + (30 + 8 * (L + 1)) / 1000000) +
    1.0001 * (L + 0.00002) ^ 2 / (8 * 3.14 * p) + 3 * L / 1000000 + 1.0001

private theorem smallModulusPolynomial {p U V z : ℝ} (hz : 0 ≤ z)
    (hp : (p = 2 ∧ U = 13.815 ∧ V = 1.099) ∨
      (p = 4 ∧ U = 13.122 ∧ V = 1.61) ∨
      (p = 6 ∧ U = 12.717 ∧ V = 1.955)) :
    coefficientPolynomial p U V z ≤ 42.3 + 2.2 * z + 0.04 * z ^ 2 := by
  rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    norm_num [coefficientPolynomial] <;> nlinarith only [hz, sq_nonneg z]

private theorem expSmall {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 0.000006) :
    Real.exp d ≤ 1.00001 := by
  have hp : 0 < 1 - d := by linarith
  refine (Real.exp_bound_div_one_sub_of_interval hd (by linarith)).trans ?_
  apply (div_le_iff₀ hp).2
  linarith

-- The square root eventually dominates the cubic growth of the logarithmic factors.
private theorem tailBudget {x : ℝ} (hx : (10 : ℝ) ^ (12 : ℕ) ≤ x) :
    let z := Real.log x - 27.63
    42.3 + 2.2 * z + 0.04 * z ^ 2 ≤ Real.sqrt x / (840 * Real.log x) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  let L0 := Real.log ((10 : ℝ) ^ (12 : ℕ))
  let D := Real.log x - L0
  have hD : 0 ≤ D := sub_nonneg.mpr (Real.log_le_log (by norm_num) hx)
  have hL : 0 < Real.log x := Real.log_pos (lt_of_lt_of_le (by norm_num) hx)
  have hL0lo : 27.63 ≤ L0 := logTenPowBounds.1
  have hL0hi : L0 ≤ 27.632 := logTenPowBounds.2
  let K : ℝ := 1 + D / 27.64
  have hK : 0 < K := by dsimp [K]; positivity
  have hlogK : Real.log x ≤ 27.64 * K := by
    calc
      _ ≤ 27.64 + D := by dsimp only [D]; linarith only [hL0hi]
      _ = _ := by dsimp [K]; ring
  have hKexp : K ≤ Real.exp (D / 6) := by
    dsimp [K]
    have hddiv : D / 27.64 ≤ D / 6 := div_le_div_of_nonneg_left hD (by norm_num) (by norm_num)
    linarith only [Real.add_one_le_exp (D / 6), hddiv]
  have hSbase : Real.exp (L0 / 2) = 1000000 := by
    rw [← Real.log_sqrt (by positivity : 0 ≤ (10 : ℝ) ^ (12 : ℕ)), Real.exp_log (by positivity)]
    exact (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2 (by norm_num)
  have hsform : Real.sqrt x = 1000000 * Real.exp (D / 2) := by
    rw [← hSbase, ← Real.exp_add]
    have harg : L0 / 2 + D / 2 = Real.log x / 2 := by dsimp [D]; ring
    rw [harg, ← Real.log_sqrt hx0.le, Real.exp_log (Real.sqrt_pos.2 hx0)]
  have hS : 1000000 * K ^ 3 ≤ Real.sqrt x := by
    rw [hsform, show D / 2 = ((3 : ℕ) : ℝ) * (D / 6) by norm_num; ring, Real.exp_nat_mul]
    gcongr
  have hScale : 43 * K ^ 2 ≤ Real.sqrt x / (840 * Real.log x) := by
    apply (le_div_iff₀ (by positivity : 0 < 840 * Real.log x)).2
    calc
      43 * K ^ 2 * (840 * Real.log x) ≤ 43 * K ^ 2 * (840 * (27.64 * K)) := by gcongr
      _ ≤ 1000000 * K ^ 3 := by
        have hK3 : 0 ≤ K ^ 3 := by positivity
        nlinarith only [hK3]
      _ ≤ Real.sqrt x := hS
  have hz : 0 ≤ Real.log x - 27.63 := by dsimp [D] at hD; linarith
  have hzD : Real.log x - 27.63 ≤ D + 0.002 := by dsimp [D]; linarith
  have hsq : (Real.log x - 27.63) ^ 2 ≤ (D + 0.002) ^ 2 := by gcongr
  refine le_trans ?_ hScale
  calc
    _ ≤ 42.3 + 2.2 * (D + 0.002) + 0.04 * (D + 0.002) ^ 2 := by
      gcongr
    _ ≤ 43 * K ^ 2 := by
      dsimp [K]
      ring_nf
      nlinarith only [hD, sq_nonneg D]

private theorem normalizedCoefficients {x p U V u v : ℝ}
    (hx : (10 : ℝ) ^ (12 : ℕ) ≤ x) (hp : 0 < p) (hp1 : 1 ≤ p)
    (hp6 : p ≤ 6) (hU : 12.7 ≤ U) (hv : 0 ≤ v) (hvV : v ≤ V) (hV : V ≤ 2)
    (huLo : 12.7 + (Real.log x - 27.63) / 2 ≤ u)
    (huHi : u ≤ U + (Real.log x - 27.63) / 2) :
    let s := Real.sqrt x
    let L := Real.log x
    let d := p / s
    let P := (1 / Real.pi) * (u ^ 2 / 2 + v * u) - 0.416 * u + 1.922 * v + 11.232
    let R := (3 / 2) * (2.62 * v + 11.78) + 0.012 + 5 * (L + 2 * d) +
      (v / Real.log 2) * (L + 2 * d)
    let B := coefficientPolynomial p U V (L - 27.63)
    ((p - 1) / p * ((1 + d ^ 2 / 8) * P + R / s) +
        (1 / p) * L ^ 2 / (8 * Real.pi) + (1 / p) * (v / Real.log 2) * L / s + 1 ≤ B) ∧
    ((p - 1) / p * (Real.exp (d / 2) * (1 + d ^ 2 / 8) * P + R / s) +
        (1 / p) * Real.exp d * (L + 2 * d) ^ 2 / (8 * Real.pi) + (1 + 1.2 * d) ≤ B) := by
  intro s L d P R B
  have hs : 1000000 ≤ s := Real.le_sqrt_of_sq_le (by norm_num at hx ⊢; exact hx)
  have hs0 : 0 < s := by linarith
  have hL0 : 27.63 ≤ L := logTenPowBounds.1.trans (Real.log_le_log (by norm_num) hx)
  have hL : 0 ≤ L := by linarith
  let z := L - 27.63
  let W := U + z / 2
  have hz : 0 ≤ z := sub_nonneg.mpr hL0
  have hW : 12.7 ≤ W := by dsimp [W]; linarith
  have hW0 : 0 ≤ W := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hV0 : 0 ≤ V := hv.trans hvV
  have hd0 : 0 ≤ d := div_nonneg hp.le hs0.le
  have hd6 : d ≤ 0.000006 := by
    dsimp [d]
    apply (div_le_iff₀ hs0).2
    linarith
  have hlog2 : 0.69 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog20 : 0 < Real.log 2 := by linarith
  have hvlog : v / Real.log 2 ≤ 3 := by
    apply (div_le_iff₀ hlog20).2
    linarith [hvV.trans hV]
  have hvlog0 : 0 ≤ v / Real.log 2 := div_nonneg hv hlog20.le
  let PB := (W ^ 2 / 2 + V * W) / 3.14 - 0.416 * (12.7 + z / 2) + 1.922 * V + 11.232
  have hPB : 0 ≤ PB := by
    have hWloc : 12.7 + z / 2 ≤ W := by dsimp [W]; linarith
    have hquad : 0 ≤ W * (W - 2 * 3.14 * 0.416) :=
      mul_nonneg hW0 (by linarith)
    have hprod : 0 ≤ V * W := mul_nonneg hV0 hW0
    have hWsq : 0.416 * W ≤ W ^ 2 / (2 * 3.14) := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2 * 3.14)).2
      nlinarith only [hquad]
    have hquad' : W ^ 2 / (2 * 3.14) ≤ (W ^ 2 / 2 + V * W) / 3.14 := by
      rw [div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hprod) (by norm_num)
    have hsub := sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hWloc (by norm_num : (0 : ℝ) ≤ 0.416)).trans
      (hWsq.trans hquad'))
    dsimp only [PB]
    exact add_nonneg (add_nonneg hsub (by positivity)) (by norm_num)
  have hP : P ≤ PB := by
    have hq : (u ^ 2 / 2 + v * u) / Real.pi ≤ (W ^ 2 / 2 + V * W) / 3.14 := by
      gcongr
      exact Real.pi_gt_d2.le
    dsimp [P, PB]
    rw [one_div_mul_eq_div]
    change 12.7 + z / 2 ≤ u at huLo
    nlinarith only [hq, huLo, hvV]
  have hR : R ≤ 30 + 8 * (L + 1) := by
    have hterm : (v / Real.log 2) * (L + 2 * d) ≤ 3 * (L + 2 * d) :=
      mul_le_mul_of_nonneg_right hvlog (by positivity)
    dsimp [R]
    linarith only [hterm, hd6, hvV.trans hV]
  have hRs : R / s ≤ (30 + 8 * (L + 1)) / 1000000 :=
    (div_le_div_of_nonneg_right hR hs0.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hs)
  have hE : Real.exp d ≤ 1.00001 := expSmall hd0 hd6
  have hEhalf : Real.exp (d / 2) ≤ 1.00001 :=
    (Real.exp_le_exp.mpr (by linarith)).trans hE
  have hfactor0 : 0 ≤ 1 + d ^ 2 / 8 := by positivity
  have hfactor : 1 + d ^ 2 / 8 ≤ 1 + (0.000006 : ℝ) ^ 2 / 8 := by gcongr
  have hPlow : (1 + d ^ 2 / 8) * P ≤ 1.0001 * PB := by
    refine (mul_le_mul_of_nonneg_left hP hfactor0).trans
      (mul_le_mul_of_nonneg_right (hfactor.trans (by norm_num)) hPB)
  have hPhigh : Real.exp (d / 2) * (1 + d ^ 2 / 8) * P ≤ 1.0001 * PB := by
    refine (mul_le_mul_of_nonneg_left hP (by positivity)).trans
      (mul_le_mul_of_nonneg_right ?_ hPB)
    calc
      _ ≤ 1.00001 * (1 + (0.000006 : ℝ) ^ 2 / 8) := by gcongr
      _ ≤ _ := by norm_num
  have hprinc : Real.exp d * (L + 2 * d) ^ 2 / (8 * Real.pi) ≤
      1.0001 * (L + 0.00002) ^ 2 / (8 * 3.14) := by
    have h1 : L + 2 * d ≤ L + 0.00002 := by linarith
    have h2 : Real.exp d ≤ 1.0001 := hE.trans (by norm_num)
    gcongr
    exact Real.pi_gt_d2.le
  have hprincLo : L ^ 2 / (8 * Real.pi) ≤
      1.0001 * (L + 0.00002) ^ 2 / (8 * 3.14) := by
    have h1 : L ≤ L + 0.00002 := by linarith
    calc
      _ ≤ (L + 0.00002) ^ 2 / (8 * 3.14) := by
        gcongr
        exact Real.pi_gt_d2.le
      _ ≤ _ := by
        gcongr
        exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have hlowDefect : (1 / p) * (v / Real.log 2) * L / s ≤ 3 * L / 1000000 := by
    have hpinv : 1 / p ≤ 1 := (div_le_iff₀ hp).2 (by simpa)
    have hprod : (1 / p) * (v / Real.log 2) * L ≤ 3 * L := by
      calc
        _ ≤ 1 * 3 * L := by gcongr
        _ = _ := by ring
    exact (div_le_div_of_nonneg_right hprod hs0.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hs)
  have hf : 0 ≤ (p - 1) / p := div_nonneg (sub_nonneg.mpr hp1) hp.le
  have hlow := mul_le_mul_of_nonneg_left (add_le_add hPlow hRs) hf
  have hhigh := mul_le_mul_of_nonneg_left (add_le_add hPhigh hRs) hf
  have hpcLo := mul_le_mul_of_nonneg_left hprincLo (by positivity : 0 ≤ 1 / p)
  have hpcHi := mul_le_mul_of_nonneg_left hprinc (by positivity : 0 ≤ 1 / p)
  have htail : 1 + 1.2 * d ≤ 1.0001 := by linarith
  have hdef0 : 0 ≤ 3 * L / 1000000 := by positivity
  have hPrincEq : (1 / p) * (1.0001 * (L + 0.00002) ^ 2 / (8 * 3.14)) =
      1.0001 * (L + 0.00002) ^ 2 / (8 * 3.14 * p) := by ring
  rw [hPrincEq] at hpcLo hpcHi
  have hB : B = (p - 1) / p * (1.0001 * PB + (30 + 8 * (L + 1)) / 1000000) +
      1.0001 * (L + 0.00002) ^ 2 / (8 * 3.14 * p) + 3 * L / 1000000 + 1.0001 := by
    have hLz : 27.63 + z = L := by dsimp [z]; ring
    unfold B coefficientPolynomial
    change (p - 1) / p * (1.0001 * PB + (30 + 8 * (27.63 + z + 1)) / 1000000) +
      1.0001 * (27.63 + z + 0.00002) ^ 2 / (8 * 3.14 * p) + 3 * (27.63 + z) / 1000000 + 1.0001 = _
    rw [hLz]
  rw [hB]
  have hpcLo' : (1 / p) * L ^ 2 / (8 * Real.pi) ≤
      1.0001 * (L + 0.00002) ^ 2 / (8 * 3.14 * p) := by
    conv_lhs => rw [mul_div_assoc]
    exact hpcLo
  have hpcHi' : (1 / p) * Real.exp d * (L + 2 * d) ^ 2 / (8 * Real.pi) ≤
      1.0001 * (L + 0.00002) ^ 2 / (8 * 3.14 * p) := by
    conv_lhs => rw [mul_div_assoc, mul_assoc, ← mul_div_assoc]
    exact hpcHi
  constructor
  · exact add_le_add (add_le_add (add_le_add hlow hpcLo') hlowDefect) (by norm_num)
  · exact add_le_add ((add_le_add hhigh hpcHi').trans (le_add_of_nonneg_right hdef0)) htail

private theorem smallPrimeCases {q : ℕ} (h₁ : 3 ≤ q) (h₂ : q ≤ 10) (hp : q.Prime) :
    q = 3 ∨ q = 5 ∨ q = 7 := by
  interval_cases q <;> first | decide | (revert hp; decide)

private theorem modulusData {q : ℕ} (hq : q = 3 ∨ q = 5 ∨ q = 7) :
    let p := (q.totient : ℝ)
    ∃ U V : ℝ,
      ((p = 2 ∧ U = 13.815 ∧ V = 1.099) ∨
       (p = 4 ∧ U = 13.122 ∧ V = 1.61) ∨
       (p = 6 ∧ U = 12.717 ∧ V = 1.955)) ∧
      Real.log (q : ℝ) ≤ V ∧
      12.7 ≤ 27.63 / 2 + Real.log (2 / p) ∧
      27.63 / 2 + Real.log (2 / p) ≤ U := by
  rcases hq with rfl | rfl | rfl
  · refine ⟨13.815, 1.099, Or.inl ⟨by norm_num [show Nat.totient 3 = 2 by decide], rfl, rfl⟩,
      ?_, ?_, ?_⟩
    · norm_num
      linarith only [Real.log_three_lt_d9]
    all_goals norm_num [show Nat.totient 3 = 2 by decide]
  · refine ⟨13.122, 1.61, Or.inr (Or.inl ⟨by norm_num [show Nat.totient 5 = 4 by decide], rfl, rfl⟩),
      ?_, ?_, ?_⟩
    · norm_num
      linarith only [Real.log_five_lt_d9]
    · norm_num [show Nat.totient 5 = 4 by decide]
      rw [one_div, Real.log_inv]
      linarith only [Real.log_two_lt_d9]
    · norm_num [show Nat.totient 5 = 4 by decide]
      rw [one_div, Real.log_inv]
      linarith only [Real.log_two_gt_d9]
  · refine ⟨12.717, 1.955, Or.inr (Or.inr ⟨by norm_num [show Nat.totient 7 = 6 by decide], rfl, rfl⟩),
      ?_, ?_, ?_⟩
    · exact_mod_cast logSevenUpper
    · norm_num [show Nat.totient 7 = 6 by decide]
      rw [one_div, Real.log_inv]
      linarith only [Real.log_three_lt_d9]
    · norm_num [show Nat.totient 7 = 6 by decide]
      rw [one_div, Real.log_inv]
      linarith only [Real.log_three_gt_d9]

private theorem mangoldtRangeEqIcc (q a n : ℕ) :
    (∑ k ∈ (Finset.range (n + 1)).filter (fun m => m % q = a % q),
      ArithmeticFunction.vonMangoldt k) =
    (∑ k ∈ (Finset.Icc 1 n).filter (fun m => Nat.ModEq q m a),
      ArithmeticFunction.vonMangoldt k) := by
  symm
  apply Finset.sum_subset
  · intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hk, hmod⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2), hmod⟩
  · intro k hk hnot
    rcases Finset.mem_filter.mp hk with ⟨hk, hmod⟩
    have hk0 : k = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.one_le_iff_ne_zero.mpr hne, Nat.le_of_lt_succ (Finset.mem_range.mp hk)⟩, hmod⟩)
    simp [hk0]

private theorem fromGRH (hGRH : GRHHyp) : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) → Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → ¬x3 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro q a n hq3 hq10 hprime _ hcop _ hn
  let x : ℝ := n
  let p : ℝ := q.totient
  have hxNat : (10 : ℕ) ^ (12 : ℕ) ≤ n := le_of_lt (lt_of_not_ge hn)
  have hx : (10 : ℝ) ^ (12 : ℕ) ≤ x := by
    dsimp [x]
    exact_mod_cast hxNat
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hs : 1000000 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num at hx ⊢; exact hx)
  have hqr : (q : ℝ) ≤ 10 := by exact_mod_cast hq10
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hqS : (q : ℝ) < Real.sqrt x := by linarith
  have hsmall : (340000 : ℝ) ≤ x := le_trans (by norm_num) hx
  have hcases := smallPrimeCases hq3 hq10 hprime
  obtain ⟨U, V, hpUV, hvV, hlogLo, hlogHi⟩ := modulusData hcases
  have hp : 0 < p ∧ 1 ≤ p ∧ p ≤ 6 ∧ 12.7 ≤ U ∧ V ≤ 2 := by
    rcases hpUV with ⟨hp, rfl, rfl⟩ | ⟨hp, rfl, rfl⟩ | ⟨hp, rfl, rfl⟩ <;>
      change p = _ at hp <;> norm_num [hp]
  let u := Real.log (2 / (p / Real.sqrt x))
  have hu : u = Real.log x / 2 + Real.log (2 / p) := by
    have harg : 2 / (p / Real.sqrt x) = (2 / p) * Real.sqrt x := by
      field_simp [hp.1.ne', hs0.ne']
    dsimp only [u]
    rw [harg, Real.log_mul (by positivity : (2 : ℝ) / p ≠ 0) hs0.ne', Real.log_sqrt hx0.le]
    ring
  have huLo : 12.7 + (Real.log x - 27.63) / 2 ≤ u := by
    rw [hu]
    change 12.7 ≤ 27.63 / 2 + Real.log (2 / p) at hlogLo
    linarith only [hlogLo]
  have huHi : u ≤ U + (Real.log x - 27.63) / 2 := by
    rw [hu]
    change 27.63 / 2 + Real.log (2 / p) ≤ U at hlogHi
    linarith only [hlogHi]
  have hqmax : qmaxNat q = q := by
    rcases hcases with rfl | rfl | rfl <;> rfl
  have hmin : min (q.totient : ℝ) 32 = p := min_eq_left (by
    change p ≤ 32
    linarith only [hp.2.2.1])
  have hself : p / p = 1 := div_self hp.1.ne'
  have hco := normalizedCoefficients hx hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1
    (Real.log_nonneg hq1) hvV hp.2.2.2.2 huLo huHi
  have hz : 0 ≤ Real.log x - 27.63 := sub_nonneg.mpr
    (logTenPowBounds.1.trans (Real.log_le_log (by norm_num) hx))
  have hbudget := (smallModulusPolynomial hz hpUV).trans (tailBudget hx)
  have he := part2_norm_error_bound hGRH hq3 hcop hsmall hqS
  dsimp only at he hco
  rw [hmin, hqmax, hself] at he
  simp only [one_mul] at he
  have hlo := mul_le_mul_of_nonneg_left (hco.1.trans hbudget) hs0.le
  have hhi := mul_le_mul_of_nonneg_left (hco.2.trans hbudget) hs0.le
  have hsBudget : Real.sqrt x * (Real.sqrt x / (840 * Real.log x)) =
      x / (840 * Real.log x) := by
    rw [← mul_div_assoc, Real.mul_self_sqrt hx0.le]
  rw [hsBudget] at hlo hhi
  have hleft := (sub_le_sub_left hlo (x / p)).trans he.1
  have hright := he.2.trans (add_le_add_right hhi (x / p))
  have hpsi := abs_le.mpr (show
      -(x / (840 * Real.log x)) ≤ psiAP x q a - x / p ∧
      psiAP x q a - x / p ≤ x / (840 * Real.log x) from
    ⟨by linarith only [hleft], by linarith only [hright]⟩)
  rw [mangoldtRangeEqIcc]
  simpa only [psiAP, x, p, Nat.floor_natCast] using hpsi

theorem Conjectures.Cuts.Taskcf7138e7f63707d5479a7165 : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) → Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → ¬x3 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) :=
  fromGRH LFunction_ne_zero_of_half_lt_re
