import Mathlib
import Conjectures.Goldbach.LinnikElevenHighRangeGrh

namespace LinnikElevenWeight

open Finset

theorem positive_of_witness {N L p q : ℕ} (hL : 3 ≤ L)
    (hp : p.Prime) (hq : q.Prime) (a : Fin 11 → ℕ) (ha : ∀ i, a i < L)
    (hN : N = p + q + ∑ i : Fin 11, 2^(a i + 1)) :
    ∃ c : ℕ → ℝ,
      let Le : ℝ := ((L - 2 : ℕ) : ℝ)
      let wf : ℕ → ℝ := fun m => if m = 1 ∨ m = L then 1 / 3 else if m = 2 ∨ m + 1 = L then 2 / 3 else 1
      let th : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0
      let w : ℕ → ℝ := fun n => Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2
      let cnt : ℕ → ℝ := fun M => ∑ n ∈ Finset.Ico 1 M, th n * th (M - n) * w n * w (M - n)
      let W : ℝ := ∑ j ∈ Finset.Icc 2 11, c j * ∑ m : (Fin j → Fin L),
        (∏ i, wf ((m i : ℕ) + 1) / Le) *
          (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0)
      let bad : ℕ → ℕ := fun j => ((Finset.univ : Finset (Fin j → Fin 4)).filter
        (fun f => ∑ i, 2 ^ (f i : ℕ) < 11)).card
      let U : ℝ := ∑ j ∈ Finset.Ico 2 11, |c j| * (bad j : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ j
      U < W := by
  classical
  let c (j : ℕ) : ℝ := if j = 11 then 1 else 0
  refine ⟨c,?_⟩
  let Le : ℝ := (L-2 : ℕ)
  let wf (m : ℕ) : ℝ := if m=1 ∨ m=L then 1/3 else if m=2 ∨ m+1=L then 2/3 else 1
  let th (n : ℕ) : ℝ := if n.Prime then Real.log n else 0
  let w (n : ℕ) := Real.sin (Real.pi * n / N)^2
  let cnt (M : ℕ) : ℝ := ∑ n ∈ Ico 1 M, th n * th (M-n) * w n * w (M-n)
  let value (j : ℕ) (m : Fin j → Fin L) : ℝ :=
    (∏ i, wf ((m i : ℕ)+1)/Le) *
      (if ∑ i, 2^((m i : ℕ)+1) < N then cnt (N-∑ i, 2^((m i : ℕ)+1)) else 0)
  let bad (j : ℕ) := ((univ : Finset (Fin j → Fin 4)).filter (fun f => ∑ i, 2^(f i : ℕ)<11)).card
  change (∑ j ∈ Ico 2 11, |c j| * (bad j:ℝ) * N * Real.log N ^ 2 / Le ^ j) <
    ∑ j ∈ Icc 2 11, c j * ∑ m, value j m
  have hzero : (∑ j ∈ Ico 2 11, |c j| * (bad j:ℝ) * N * Real.log N ^ 2 / Le ^ j) = 0 := by
    apply sum_eq_zero
    intro j hj
    simp only [c, ite_eq_right (mem_Ico.mp hj).2.ne, abs_zero, zero_mul, zero_div]
  rw [hzero, sum_eq_single 11 (fun j _ hj ↦ by simp only [c,ite_eq_right hj,zero_mul])
    (fun hn ↦ (hn (mem_Icc.mpr ⟨by decide,le_rfl⟩)).elim)]
  rw [show c 11 = 1 from ite_eq_left rfl,one_mul]
  have hden : 0 < Le := Nat.cast_pos.mpr (by omega)
  have hwf (m : ℕ) : 0 < wf m := by
    dsimp only [wf]
    split_ifs <;> norm_num
  have hproduct (m : Fin 11 → Fin L) : 0 < ∏ i, wf ((m i : ℕ)+1)/Le :=
    prod_pos (fun i _ ↦ div_pos (hwf _) hden)
  have hthpos (r : ℕ) (hr : r.Prime) : 0 < th r := by
    change 0 < (if r.Prime then Real.log r else 0)
    rw [ite_eq_left hr]
    exact Real.log_pos (by exact_mod_cast hr.one_lt)
  have hthnn (r : ℕ) : 0 ≤ th r := by
    by_cases h : r.Prime
    · exact (hthpos r h).le
    · exact (ite_eq_right h : th r = 0).ge
  have hwnn (r : ℕ) : 0 ≤ w r := sq_nonneg _
  have hcnt_term (M n : ℕ) : 0 ≤ th n * th (M-n) * w n * w (M-n) :=
    mul_nonneg (mul_nonneg (mul_nonneg (hthnn _) (hthnn _)) (hwnn _)) (hwnn _)
  have hcnt (M : ℕ) : 0 ≤ cnt M := sum_nonneg (fun n _ ↦ hcnt_term M n)
  have hvalue (m : Fin 11 → Fin L) : 0 ≤ value 11 m := by
    apply mul_nonneg (hproduct m).le
    exact ite_nonneg (hcnt _) le_rfl
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hNpos : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hwpos (r : ℕ) (hr : 0 < r) (hrN : r < N) : 0 < w r := by
    have hang : Real.pi * r / N < Real.pi :=
      (div_lt_iff₀ hNpos).mpr (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hrN) Real.pi_pos)
    exact sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi
      (div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr hr)) hNpos) hang)
  have hprime_pair : 0 < cnt (p+q) := by
    apply sum_pos' (fun n _ ↦ hcnt_term (p+q) n)
    refine ⟨p,mem_Ico.mpr ⟨hp0,by omega⟩,?_⟩
    rw [show p+q-p=q by omega]
    exact mul_pos (mul_pos (mul_pos (hthpos p hp) (hthpos q hq)) (hwpos p hp0 (by omega)))
      (hwpos q hq0 (by omega))
  let m₀ (i : Fin 11) : Fin L := ⟨a i,ha i⟩
  apply sum_pos' (fun m _ ↦ hvalue m)
  refine ⟨m₀,mem_univ _,?_⟩
  apply mul_pos (hproduct m₀)
  change 0 < (if ∑ i, 2^(a i+1) < N then cnt (N-∑ i, 2^(a i+1)) else 0)
  rw [ite_eq_left (by omega : (∑ i, 2^(a i+1)) < N),show N-(∑ i, 2^(a i+1))=p+q by omega]
  exact hprime_pair

end LinnikElevenWeight

/-! The low-range argument below is adapted from the cleanroom proof by
puiching-memory in goldbach-proofs, LinnikElevenHighRangeGrh,
commit 9a27df5688ef7eec48117d4caeb1fd7f8eb5923c (Apache-2.0).
We retain the upper bound on the power sum in its final witness. -/

namespace LinnikElevenLowRange
open MeasureTheory Set Filter Complex Chebyshev Finset GoldbachShortInterval
open scoped BigOperators Topology Interval Pointwise

theorem low_bounded_witness
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0)
    (N : ℕ) (hN : (2 ^ 12 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N) (hNeven : Even N)
    (hL139 : Nat.log 2 (101 * N / 800) ≤ 139) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
      ∃ a : Fin 11 → ℕ, (∀ i, a i < Nat.log 2 (101*N/800)) ∧
        N = p + q + ∑ i : Fin 11, 2 ^ (a i + 1) := by
  have hRH : RiemannHypothesis := riemannHypothesis_of_grh hGRH
  have hN_lt_pow : N < 2 ^ 143 := by
    have hlog_lt : 101 * N / 800 < 2 ^ 140 := by
      by_cases h0 : 101 * N / 800 = 0
      · omega
      · have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (101 * N / 800)
        have hpow : 2 ^ (Nat.log 2 (101 * N / 800) + 1) ≤ 2 ^ 140 :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
    have h800 : 101 * N < 800 * 2 ^ 140 := by omega
    have h2143 : 2 ^ 143 = 8 * 2 ^ 140 := by ring
    omega
  have hN_lo_nat : 944 * 10 ^ 19 + 55296 ≤ N := by
    have h1 : 944 * 10 ^ 19 + 55296 ≤ (2 ^ 12 - 2) * 2 ^ 61 + 4 * 10 ^ 18 := by decide
    omega
  let x : ℝ := (N : ℝ) - 55296
  have hxlo : (944 : ℝ) * 10 ^ 19 ≤ x := by
    dsimp [x]
    have hcast : ((944 * 10 ^ 19 + 55296 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_lo_nat
    push_cast at hcast; linarith
  have hxhi : x ≤ (2 : ℝ) ^ 143 := by
    dsimp [x]
    have hcast : (N : ℝ) ≤ ((2 ^ 143 : ℕ) : ℝ) := by exact_mod_cast hN_lt_pow.le
    push_cast at hcast; linarith
  have hxpos : 0 < x := by linarith
  let δ : ℝ := 55274 / x
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hdx : δ * x = 55274 := by dsimp [δ]; exact div_mul_cancel₀ _ hxpos.ne'
  have hex : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧
      ∃ m : ℕ, 11 ≤ m ∧ m < 27648 ∧ popCount m ≤ 11 ∧ N = p + q + 2 * m := by
    by_contra hno
    have hupper := weighted_psi_moment_upper_one hRH hxlo hxhi
    dsimp only at hupper
    let B := primePowerCover (properPrimePowersLE ((1 + δ) * x)) x δ
    have hKcont : ContinuousOn (Kweight1 x) (Icc (x / 100) x) :=
      (continuousOn_Kweight1 hxpos).mono (fun y (hy : y ∈ Icc (x / 100) x) => show (1 : ℝ) ≤ y by linarith [hy.1])
    have hint : IntervalIntegrable
        (fun y => Kweight1 x y * (psi ((1 + δ) * y) - psi y - δ * y) ^ 2) volume (x / 100) x := by
      have htx : x / 100 ≤ x := by linarith
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htx]
      have hpsi_int : IntegrableOn (fun y => (psi ((1 + δ) * y) - psi y - δ * y) ^ 2)
          (Ioc (x / 100) x) volume :=
        (psi_increment_sq_intervalIntegrable δ (x / 100) x).1
      have hKmeas : AEStronglyMeasurable (Kweight1 x) (volume.restrict (Ioc (x / 100) x)) :=
        (hKcont.aestronglyMeasurable measurableSet_Icc).mono_measure
          (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
      refine (hpsi_int.const_mul 50).mono' (hKmeas.mul hpsi_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
      rw [Real.norm_of_nonneg (mul_nonneg (Kweight1_nonneg hxpos.le) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (Kweight1_le_50 hxpos hy.1.le) (sq_nonneg _)
    have hc : IsCompact B := primePowerCover_isCompact _ _ _
    have hlow := weighted_reflected_lower_off_set_one
      (fun y => psi ((1 + δ) * y) - psi y - δ * y) x δ hxpos B
      hc.measurableSet hc.measure_lt_top.ne hint
      (weighted_pointwise_lower_one hNeven rfl hxlo hxhi hno)
    have hvol : volume.real B ≤ (1 / 10000 : ℝ) * x := by
      have h1 : volume.real B ≤ 2 * δ * x * ((properPrimePowersLE ((1 + δ) * x)).card : ℝ) :=
        proper_power_cover_volume_le hxpos.le hd.le
      have hd1 : δ ≤ 1 := by dsimp [δ]; rw [div_le_one hxpos]; linarith
      have hsub : properPrimePowersLE ((1 + δ) * x) ⊆ properPrimePowersLE (2 * x) := by
        intro n hn
        obtain ⟨h, hnp, hnpr⟩ := (mem_properPrimePowersLE (by positivity)).1 hn
        exact (mem_properPrimePowersLE (by linarith only [hxpos])).2
          ⟨h.trans (by nlinarith only [hd1, hxpos]), hnp, hnpr⟩
      have hcard : ((properPrimePowersLE ((1 + δ) * x)).card : ℝ) ≤ 6 * Real.sqrt x :=
        (show ((properPrimePowersLE ((1 + δ) * x)).card : ℝ) ≤
            ((properPrimePowersLE (2 * x)).card : ℝ) by
          exact_mod_cast Finset.card_le_card hsub).trans (card_properPrimePowersLE_two_mul hxpos.le)
      have hrt : (9 : ℝ) * 10 ^ 10 ≤ Real.sqrt x :=
        (Real.le_sqrt (by positivity) hxpos.le).2 (by
          have h1 : ((9 : ℝ) * 10 ^ 10) ^ 2 = 81 * (10 : ℝ) ^ 20 := by ring
          have h2 : (944 : ℝ) * 10 ^ 19 = 944 / 10 * (10 : ℝ) ^ 20 := by ring
          have hpow : (0 : ℝ) < (10 : ℝ) ^ 20 := by positivity
          nlinarith only [h1, h2, hpow, hxlo])
      have hrt2 : 12 * 55274 * Real.sqrt x ≤ (1 / 10000 : ℝ) * x := by
        have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
        have hcoeff : (12 : ℝ) * 55274 ≤ (1 / 10000 : ℝ) * ((9 : ℝ) * 10 ^ 10) := by norm_num
        have hmul : (12 : ℝ) * 55274 * Real.sqrt x ≤
            ((1 / 10000 : ℝ) * ((9 : ℝ) * 10 ^ 10)) * Real.sqrt x :=
          mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg x)
        have hmul2 : ((1 / 10000 : ℝ) * ((9 : ℝ) * 10 ^ 10)) * Real.sqrt x ≤
            (1 / 10000 : ℝ) * (Real.sqrt x * Real.sqrt x) := by
          have := mul_le_mul_of_nonneg_right hrt (Real.sqrt_nonneg x); linarith
        linarith
      calc volume.real B ≤ 2 * δ * x * (6 * Real.sqrt x) :=
            h1.trans (mul_le_mul_of_nonneg_left hcard (by positivity))
        _ = 12 * (δ * x) * Real.sqrt x := by ring
        _ = 12 * 55274 * Real.sqrt x := by rw [hdx]
        _ ≤ (1 / 10000 : ℝ) * x := hrt2
    have hlow2 : 3160 * (δ * x ^ 2) ≤
        (57315 / 1000000 : ℝ) * (δ ^ 2 * x ^ 3) - (1 / 4 : ℝ) * (δ * x) ^ 2 * volume.real B := by
      have hdx_scale : δ ^ 2 * x ^ 3 = 55274 * (δ * x ^ 2) := by linear_combination δ * x ^ 2 * hdx
      have hsub := mul_le_mul_of_nonneg_left hvol (show 0 ≤ (1 / 4 : ℝ) * (δ * x) ^ 2 by positivity)
      have hsub_eq : (1 / 4 : ℝ) * (δ * x) ^ 2 * ((1 / 10000 : ℝ) * x) =
          (1 / 40000 : ℝ) * (δ ^ 2 * x ^ 3) := by ring
      have hdx2 : 0 ≤ δ * x ^ 2 := by positivity
      have hnum : (3160 : ℝ) ≤ (57315 / 1000000 - 1 / 40000 : ℝ) * 55274 := by norm_num
      have hmul := mul_le_mul_of_nonneg_right hnum hdx2
      linarith [hdx_scale, hsub, hsub_eq, hmul]
    have hdx2pos : 0 < δ * x ^ 2 := by positivity
    linarith [hlow, hupper, hlow2, hdx2pos]
  obtain ⟨p, q, hp, hq, _, _, m, hm11, hmhi, hmpop, hNeq⟩ := hex
  obtain ⟨a, ha⟩ := two_mul_eq_sum_eleven_pow2 hm11 hmpop
  refine ⟨p,q,hp,hq,a,?_,by omega⟩
  intro i
  have hi : 2^(a i+1) ≤ ∑ j : Fin 11, 2^(a j+1) :=
    Finset.single_le_sum (f:=fun j : Fin 11 => 2^(a j+1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h16 : 2^(a i+1) < 2^16 := by omega
  have hsmall := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp h16
  have hL : 16 ≤ Nat.log 2 (101*N/800) := Nat.le_log_of_pow_le (by decide) (by omega)
  omega

end LinnikElevenLowRange

namespace LinnikElevenWeightedTail

open private LinnikModA.c11 LinnikTailBridge.linnik_tail_U8_lt_Wth8 from Conjectures.Goldbach.LinnikElevenHighRangeGrh

/-- The high-range certificate is the signed weighted inequality with the
coefficients of LinnikModA (the verified LinnikElevenHighRangeGrh module). -/
theorem weighted_tail (hGRH : (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0)) (N : ℕ)
    (hEven : Even N) (hL : 140 ≤ Nat.log 2 (101 * N / 800)) :
    ∃ c : ℕ → ℝ, (let L : ℕ := Nat.log 2 (101 * N / 800); let Le : ℝ := ((L - 2 : ℕ) : ℝ); let wf : ℕ → ℝ := fun m => if m = 1 ∨ m = L then 1 / 3 else if m = 2 ∨ m + 1 = L then 2 / 3 else 1; let th : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0; let w : ℕ → ℝ := fun n => Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2; let cnt : ℕ → ℝ := fun M => ∑ n ∈ Finset.Ico 1 M, th n * th (M - n) * w n * w (M - n); let W : ℝ := ∑ j ∈ Finset.Icc 2 11, c j * ∑ m : (Fin j → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) * (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0); let bad : ℕ → ℕ := fun j => ((Finset.univ : Finset (Fin j → Fin 4)).filter (fun f => ∑ i, 2 ^ (f i : ℕ) < 11)).card; let U : ℝ := ∑ j ∈ Finset.Ico 2 11, |c j| * (bad j : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ j; U < W) := by
  exact ⟨LinnikModA.c11, LinnikTailBridge.linnik_tail_U8_lt_Wth8 hGRH N hEven hL⟩

end LinnikElevenWeightedTail

theorem Conjectures.Goldbach.LinnikElevenWeightedLowerGrh :
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ N : ℕ, (2 ^ 12 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N → ∃ c : ℕ → ℝ, (let L : ℕ := Nat.log 2 (101 * N / 800); let Le : ℝ := ((L - 2 : ℕ) : ℝ); let wf : ℕ → ℝ := fun m => if m = 1 ∨ m = L then 1 / 3 else if m = 2 ∨ m + 1 = L then 2 / 3 else 1; let th : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0; let w : ℕ → ℝ := fun n => Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2; let cnt : ℕ → ℝ := fun M => ∑ n ∈ Finset.Ico 1 M, th n * th (M - n) * w n * w (M - n); let W : ℝ := ∑ j ∈ Finset.Icc 2 11, c j * ∑ m : (Fin j → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) * (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0); let bad : ℕ → ℕ := fun j => ((Finset.univ : Finset (Fin j → Fin 4)).filter (fun f => ∑ i, 2 ^ (f i : ℕ) < 11)).card; let U : ℝ := ∑ j ∈ Finset.Ico 2 11, |c j| * (bad j : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ j; U < W) := by
  intro hGRH N hN hEven
  by_cases hL : 140 ≤ Nat.log 2 (101*N/800)
  · exact LinnikElevenWeightedTail.weighted_tail hGRH N hEven hL
  · obtain ⟨p,q,hp,hq,a,ha,hsum⟩ :=
      LinnikElevenLowRange.low_bounded_witness hGRH N hN hEven (by omega)
    have h3 : 3 ≤ Nat.log 2 (101*N/800) :=
      Nat.le_log_of_pow_le (by decide) (by omega)
    exact LinnikElevenWeight.positive_of_witness h3 hp hq a ha hsum
