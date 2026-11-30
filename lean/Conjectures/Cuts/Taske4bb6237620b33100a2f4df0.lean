import Mathlib
import Main
import Conjectures.Goldbach.FrontierSqrtModulusArcBand
import Conjectures.Goldbach.PacketAllRationalModelMass
import Conjectures.Goldbach.PacketEnergyFromRationalRegions
import Conjectures.Cuts.Task72a4b2158744eb246df08717

namespace Packet34

noncomputable section

/-- Prime logarithm weight. -/
def w (k : ℕ) : ℝ := if Nat.Prime k then Real.log (k : ℝ) else (0 : ℝ)

/-- The additive character. -/
def ph (x : ℝ) : ℂ := Complex.exp ((((2 : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I)

/-- Exponential sum with real coefficients. -/
def spec (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n + (1 : ℕ)), ((f k : ℝ) : ℂ) * ph ((k : ℝ) * t)

def Q (n : ℕ) : ℕ := Nat.log (2 : ℕ) (n + (2 : ℕ)) ^ (2 : ℕ)

def arcs (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ (q : ℕ) (a : ℕ), (1 : ℕ) ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ ((Q n : ℕ) : ℝ) / ((q : ℝ) * (n : ℝ))}

def low (n k : ℕ) : ℝ := if k ^ (3 : ℕ) ≤ n then w k else (0 : ℝ)

def high (n k : ℕ) : ℝ := w k - low n k

/-- Packet length. -/
def L (n : ℕ) : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) n / (2 : ℕ))

/-- The unnormalised packet of `m` cosines with frequencies `2, 4, ..., 2 ^ m`. -/
def P (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (j + (1 : ℕ)) * t)

def K (n : ℕ) (t : ℝ) : ℝ := P (L n) t / ((L n : ℕ) : ℝ)

def B (n : ℕ) : Set ℝ := {t : ℝ | t ∉ arcs n ∧ (1 / 2 : ℝ) < K n t}

/-- The mask of the statement: the resonant set where the kernel exceeds three quarters. -/
def mask34 (n : ℕ) : Set ℝ := B n ∩ {t : ℝ | (3 / 4 : ℝ) < K n t}

/-- The integrand of the statement. -/
def F (n : ℕ) (t : ℝ) : ℝ := ‖spec n (high n) t‖ ^ (2 : ℕ)

/-- Fourth root of `n` as a natural number. -/
def R (n : ℕ) : ℕ := Nat.sqrt (Nat.sqrt n)

/-- Closed dyadic cell number `k` of level `m`. -/
def J (m k : ℕ) : Set ℝ := Set.Icc ((k : ℝ) / (2 : ℝ) ^ m) (((k : ℝ) + 1) / (2 : ℝ) ^ m)

open Classical in
/-- Cells of level `m` on which the packet exceeds `c` somewhere. -/
def hit (m : ℕ) (c : ℝ) : Finset ℕ :=
  (Finset.range (2 ^ m)).filter (fun k => ∃ t ∈ J m k, c < P m t)

/-- The Dirichlet kernel of length `n + 1`. -/
def kern (n : ℕ) (β : ℝ) : ℂ := ∑ k ∈ Finset.range (n + 1), ph ((k : ℝ) * β)

/-- The local model of the prime sum at the fraction `a / q`. -/
def mdl (n q a : ℕ) (t : ℝ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * kern n (t - (a : ℝ) / (q : ℝ))

/-- The verified model majorant for denominators up to `Q ^ 2`. -/
def G (n : ℕ) (t : ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 ((Q n) ^ 2), ∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
    4 * (n : ℝ) ^ 2 / ((Nat.totient q : ℝ) ^ 2 * (1 + ((n : ℝ) * (t - (a : ℝ) / (q : ℝ))) ^ 2))

open Classical in
/-- Number of reduced numerators of `q` whose fraction lies in the slightly enlarged mask. -/
def cnt (n q : ℕ) : ℕ :=
  ((Finset.range (q + 1)).filter (fun a : ℕ => a.Coprime q ∧
    (3 / 4 : ℝ) * (L n : ℝ) - 14 < P (L n) ((a : ℝ) / (q : ℝ)))).card

/-- The cells of level `L n` that meet the mask. -/
def hitset (n : ℕ) : Finset ℕ := hit (L n) ((3 / 4 : ℝ) * (L n : ℝ))

/-! ### Basic regularity -/

theorem ph_continuous : Continuous ph := by
  unfold ph
  fun_prop

theorem spec_continuous (n : ℕ) (f : ℕ → ℝ) : Continuous (spec n f) := by
  unfold spec ph
  fun_prop

theorem kern_continuous (n : ℕ) : Continuous (kern n) := by
  unfold kern ph
  fun_prop

theorem mdl_continuous (n q a : ℕ) : Continuous (mdl n q a) := by
  unfold mdl
  exact continuous_const.mul ((kern_continuous n).comp (continuous_id.sub continuous_const))

theorem P_continuous (m : ℕ) : Continuous (P m) := by
  unfold P
  fun_prop

theorem F_continuous (n : ℕ) : Continuous (F n) := by
  unfold F
  exact ((spec_continuous n (high n)).norm).pow 2

theorem F_nonneg (n : ℕ) (t : ℝ) : 0 ≤ F n t := by
  unfold F
  positivity

theorem G_nonneg (n : ℕ) (t : ℝ) : 0 ≤ G n t := by
  unfold G
  apply Finset.sum_nonneg
  intro q _
  apply Finset.sum_nonneg
  intro a _
  positivity

theorem G_continuous (n : ℕ) : Continuous (G n) := by
  unfold G
  apply continuous_finsetSum
  intro q hq
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  have hφ : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
  apply continuous_finsetSum
  intro a _
  have hden : Continuous (fun t : ℝ =>
      (Nat.totient q : ℝ) ^ 2 * (1 + ((n : ℝ) * (t - (a : ℝ) / (q : ℝ))) ^ 2)) :=
    continuous_const.mul (continuous_const.add
      ((continuous_const.mul (continuous_id.sub continuous_const)).pow 2))
  apply Continuous.div continuous_const hden
  intro t
  have h2 : 0 < 1 + ((n : ℝ) * (t - (a : ℝ) / (q : ℝ))) ^ 2 := by positivity
  exact (mul_pos (pow_pos hφ 2) h2).ne'

theorem L_pos (n : ℕ) : 0 < L n := by
  unfold L
  exact lt_of_lt_of_le Nat.one_pos (le_max_left _ _)

theorem measurable_arcs (n : ℕ) : MeasurableSet (arcs n) := by
  let Index := {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ Q n ∧ p.2 ≤ p.1 ∧ p.2.Coprime p.1}
  have cover : arcs n = ⋃ i : Index,
      {t : ℝ | |t - (i.val.2 : ℝ) / (i.val.1 : ℝ)| ≤ ((Q n : ℕ) : ℝ) / ((i.val.1 : ℝ) * (n : ℝ))} := by
    ext t
    constructor
    · rintro ⟨q, a, hq, hQ, ha, hc, ht⟩
      exact Set.mem_iUnion.mpr ⟨⟨(q, a), hq, hQ, ha, hc⟩, ht⟩
    · intro ht
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
      exact ⟨i.val.1, i.val.2, i.property.1, i.property.2.1, i.property.2.2.1,
        i.property.2.2.2, hi⟩
  rw [cover]
  exact MeasurableSet.iUnion fun _ =>
    (isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet

theorem K_continuous (n : ℕ) : Continuous (K n) := by
  unfold K
  exact (P_continuous _).div_const _

theorem measurable_B (n : ℕ) : MeasurableSet (B n) :=
  (measurable_arcs n).compl.inter
    (isOpen_lt (continuous_const : Continuous (fun _ : ℝ => (1 / 2 : ℝ))) (K_continuous n)).measurableSet

theorem measurable_mask34 (n : ℕ) : MeasurableSet (mask34 n) :=
  (measurable_B n).inter
    (isOpen_lt (continuous_const : Continuous (fun _ : ℝ => (3 / 4 : ℝ))) (K_continuous n)).measurableSet

/-- An indicator of a measurable set times a continuous function is interval integrable. -/
theorem ind_integrable {s : Set ℝ} (hs : MeasurableSet s) {f : ℝ → ℝ} (hf : Continuous f)
    (x y : ℝ) : IntervalIntegrable (s.indicator f) MeasureTheory.volume x y :=
  ⟨(hf.intervalIntegrable (μ := MeasureTheory.volume) x y).1.indicator hs,
    (hf.intervalIntegrable (μ := MeasureTheory.volume) x y).2.indicator hs⟩

theorem hitset_subset (n : ℕ) : hitset n ⊆ Finset.range (2 ^ L n) := by
  classical
  unfold hitset hit
  exact Finset.filter_subset _ _

theorem mem_hit {m k : ℕ} {c : ℝ} :
    k ∈ hit m c ↔ k < 2 ^ m ∧ ∃ t ∈ J m k, c < P m t := by
  classical
  unfold hit
  rw [Finset.mem_filter, Finset.mem_range]

theorem mem_J {m k : ℕ} {t : ℝ} :
    t ∈ J m k ↔ (k : ℝ) / (2 : ℝ) ^ m ≤ t ∧ t ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ m := Iff.rfl

end

end Packet34

namespace Packet34
noncomputable section

/-- The unit interval is the union of the `2 ^ m` dyadic cells. -/
theorem split_dyadic (m : ℕ) (f : ℝ → ℝ) (hf : IntervalIntegrable f MeasureTheory.volume 0 1) :
    (∫ t in (0 : ℝ)..1, f t) =
      ∑ k ∈ Finset.range (2 ^ m),
        ∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), f t := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hint : ∀ k < 2 ^ m, IntervalIntegrable f MeasureTheory.volume
      ((fun i : ℕ => (i : ℝ) / (2 : ℝ) ^ m) k) ((fun i : ℕ => (i : ℝ) / (2 : ℝ) ^ m) (k + 1)) := by
    intro k hk
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast Nat.succ_le_of_lt hk
    have h0 : (0 : ℝ) ≤ (k : ℝ) / (2 : ℝ) ^ m := div_nonneg (Nat.cast_nonneg k) hpow.le
    have h1 : ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m ≤ 1 := (div_le_one hpow).mpr hk1
    have h01 : (k : ℝ) / (2 : ℝ) ^ m ≤ ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
      apply div_le_div_of_nonneg_right _ hpow.le
      exact_mod_cast Nat.le_succ k
    apply hf.mono_set
    show Set.uIcc ((k : ℝ) / (2 : ℝ) ^ m) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) ⊆ Set.uIcc (0 : ℝ) 1
    rw [Set.uIcc_of_le h01, Set.uIcc_of_le (zero_le_one' ℝ)]
    exact Set.Icc_subset_Icc h0 h1
  have key := intervalIntegral.sum_integral_adjacent_intervals (f := f)
    (μ := MeasureTheory.volume) (a := fun i : ℕ => (i : ℝ) / (2 : ℝ) ^ m) (n := 2 ^ m) hint
  have e0 : ((0 : ℕ) : ℝ) / (2 : ℝ) ^ m = 0 := by
    rw [Nat.cast_zero, zero_div]
  have e1 : ((2 ^ m : ℕ) : ℝ) / (2 : ℝ) ^ m = 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, div_self hpow.ne']
  rw [e0, e1] at key
  rw [← key]
  apply Finset.sum_congr rfl
  intro k _
  show (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m), f t) = _
  rw [Nat.cast_add, Nat.cast_one]

end
end Packet34

namespace Packet34
noncomputable section

/-- A cell that is not hit carries no mass of the masked integrand. -/
theorem off_hit (n k : ℕ) (hk : k ∉ hitset n) (hk2 : k < 2 ^ L n) :
    (∫ t in ((k : ℝ) / (2 : ℝ) ^ L n)..(((k : ℝ) + 1) / (2 : ℝ) ^ L n),
      (mask34 n).indicator (F n) t) = 0 := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ L n := by positivity
  have hle : (k : ℝ) / (2 : ℝ) ^ L n ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ L n :=
    div_le_div_of_nonneg_right (by linarith) hpow.le
  have hLpos : (0 : ℝ) < ((L n : ℕ) : ℝ) := by exact_mod_cast L_pos n
  have hzero : Set.EqOn ((mask34 n).indicator (F n)) (fun _ : ℝ => (0 : ℝ))
      (Set.uIcc ((k : ℝ) / (2 : ℝ) ^ L n) (((k : ℝ) + 1) / (2 : ℝ) ^ L n)) := by
    intro t ht
    rw [Set.uIcc_of_le hle] at ht
    show (mask34 n).indicator (F n) t = 0
    apply Set.indicator_of_notMem
    intro hmem
    apply hk
    have h34 : (3 / 4 : ℝ) < P (L n) t / ((L n : ℕ) : ℝ) := hmem.2
    rw [lt_div_iff₀ hLpos] at h34
    show k ∈ hit (L n) ((3 / 4 : ℝ) * (L n : ℝ))
    rw [mem_hit]
    exact ⟨hk2, t, ht, h34⟩
  rw [intervalIntegral.integral_congr hzero]
  exact intervalIntegral.integral_zero

end
end Packet34

namespace Packet34
noncomputable section

/-- The high part of the prime sum is the full prime sum minus the low part. -/
theorem pi_spec_high (n : ℕ) (t : ℝ) : spec n (high n) t = spec n w t - spec n (low n) t := by
  unfold spec high
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  push_cast
  ring

/-- The square of a sum of three terms is at most three times the sum of the squares. -/
theorem pi_three (u v z : ℂ) :
    ‖u + v - z‖ ^ 2 ≤ 3 * ‖u‖ ^ 2 + 3 * ‖v‖ ^ 2 + 3 * ‖z‖ ^ 2 := by
  have h1 : ‖u + v - z‖ ≤ ‖u‖ + ‖v‖ + ‖z‖ :=
    le_trans (norm_sub_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
  have h0 : 0 ≤ ‖u + v - z‖ := norm_nonneg _
  have h2 : ‖u + v - z‖ ^ 2 ≤ (‖u‖ + ‖v‖ + ‖z‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖v‖ - ‖z‖), sq_nonneg (‖u‖ - ‖z‖)]

/-- The pointwise form of `per_interval`. -/
theorem pi_pointwise (n q a : ℕ) (t : ℝ) :
    (mask34 n).indicator (F n) t ≤
      3 * ‖spec n w t - mdl n q a t‖ ^ 2 +
      3 * (mask34 n).indicator (fun t => ‖mdl n q a t‖ ^ 2) t +
      3 * ‖spec n (low n) t‖ ^ 2 := by
  by_cases hmem : t ∈ mask34 n
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
    unfold F
    rw [pi_spec_high]
    have h := pi_three (spec n w t - mdl n q a t) (mdl n q a t) (spec n (low n) t)
    rw [sub_add_cancel] at h
    exact h
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
    positivity

/-- On any interval the masked energy of the high prime sum is at most three times the sum of:
the energy of the full prime sum minus a model, the masked energy of the model, the low primes. -/
theorem per_interval (n q a : ℕ) (x y : ℝ) (hxy : x ≤ y) :
    (∫ t in x..y, (mask34 n).indicator (F n) t) ≤
      3 * (∫ t in x..y, ‖spec n w t - mdl n q a t‖ ^ 2) +
      3 * (∫ t in x..y, (mask34 n).indicator (fun t => ‖mdl n q a t‖ ^ 2) t) +
      3 * (∫ t in x..y, ‖spec n (low n) t‖ ^ 2) := by
  have hc1 : Continuous (fun t : ℝ => ‖spec n w t - mdl n q a t‖ ^ 2) :=
    (((spec_continuous n w).sub (mdl_continuous n q a)).norm).pow 2
  have hc2 : Continuous (fun t : ℝ => ‖mdl n q a t‖ ^ 2) :=
    ((mdl_continuous n q a).norm).pow 2
  have hc3 : Continuous (fun t : ℝ => ‖spec n (low n) t‖ ^ 2) :=
    ((spec_continuous n (low n)).norm).pow 2
  have hi1 : IntervalIntegrable (fun t : ℝ => 3 * ‖spec n w t - mdl n q a t‖ ^ 2)
      MeasureTheory.volume x y :=
    (continuous_const.mul hc1).intervalIntegrable x y
  have hi2 : IntervalIntegrable
      (fun t : ℝ => 3 * (mask34 n).indicator (fun t => ‖mdl n q a t‖ ^ 2) t)
      MeasureTheory.volume x y :=
    (ind_integrable (measurable_mask34 n) hc2 x y).const_mul 3
  have hi3 : IntervalIntegrable (fun t : ℝ => 3 * ‖spec n (low n) t‖ ^ 2)
      MeasureTheory.volume x y :=
    (continuous_const.mul hc3).intervalIntegrable x y
  have hi12 : IntervalIntegrable (fun t : ℝ => 3 * ‖spec n w t - mdl n q a t‖ ^ 2 +
      3 * (mask34 n).indicator (fun t => ‖mdl n q a t‖ ^ 2) t) MeasureTheory.volume x y :=
    hi1.add hi2
  have hi123 : IntervalIntegrable (fun t : ℝ => 3 * ‖spec n w t - mdl n q a t‖ ^ 2 +
      3 * (mask34 n).indicator (fun t => ‖mdl n q a t‖ ^ 2) t +
      3 * ‖spec n (low n) t‖ ^ 2) MeasureTheory.volume x y :=
    hi12.add hi3
  have hmono : (∫ t in x..y, (mask34 n).indicator (F n) t) ≤
      ∫ t in x..y, (3 * ‖spec n w t - mdl n q a t‖ ^ 2 +
        3 * (mask34 n).indicator (fun t => ‖mdl n q a t‖ ^ 2) t +
        3 * ‖spec n (low n) t‖ ^ 2) := by
    apply intervalIntegral.integral_mono_on hxy
      (ind_integrable (measurable_mask34 n) (F_continuous n) x y) hi123
    intro t _
    exact pi_pointwise n q a t
  have hsplit : (∫ t in x..y, (3 * ‖spec n w t - mdl n q a t‖ ^ 2 +
        3 * (mask34 n).indicator (fun t => ‖mdl n q a t‖ ^ 2) t +
        3 * ‖spec n (low n) t‖ ^ 2)) =
      3 * (∫ t in x..y, ‖spec n w t - mdl n q a t‖ ^ 2) +
      3 * (∫ t in x..y, (mask34 n).indicator (fun t => ‖mdl n q a t‖ ^ 2) t) +
      3 * (∫ t in x..y, ‖spec n (low n) t‖ ^ 2) := by
    rw [intervalIntegral.integral_add hi12 hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [← hsplit]
  exact hmono

end
end Packet34

namespace Packet34
noncomputable section

-- Certificate copied with new constants from Conjectures.Cuts.Taske09c851025b79efb44eed763 (author zsc907).

open Conjectures.Goldbach.PacketEnergyFromRationalRegions_aux.GoldbachPacket
  (pairHalves scaleHalf doublePeriod periodSeries seriesSucc series)

/-- The first cosine of the series. -/
def tl_wave (t : ℝ) : ℝ := Real.cos (2*Real.pi*t)
/-- The exponent of the moment. -/
def tl_par : ℝ := 9 / 10
/-- First harmonic of the weight. -/
def tl_d : ℝ := 2689 / 10000
/-- Second harmonic of the weight. -/
def tl_c : ℝ := 4 / 625
/-- Growth rate of the weighted moment. -/
def tl_rate : ℝ := 687 / 500
/-- Ratio of the geometric majorant of the Taylor tails. -/
def tl_ratio : ℝ := 9 / 800
/-- Taylor coefficient of the exponential at the exponent `tl_par`. -/
def tl_coef (k : ℕ) : ℝ := tl_par ^ k / (k.factorial : ℝ)

theorem tl_coef_nonneg (k : ℕ) : 0 ≤ tl_coef k := by
  unfold tl_coef tl_par
  positivity

theorem tl_coef_step (k : ℕ) (hk : 7 ≤ k) :
    tl_coef (k + 2) ≤ tl_coef k * tl_ratio := by
  let f : ℝ := ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)
  have hf : 0 < f := by dsimp [f]; positivity
  have hfac : (k + 2).factorial = (k + 2) * ((k + 1) * k.factorial) := by
    show (k + 1 + 1).factorial = (k + 2) * ((k + 1) * k.factorial)
    rw [Nat.factorial_succ (k+1), Nat.factorial_succ k]
  have heq : tl_coef (k + 2) = tl_coef k * (tl_par ^ 2 / f) := by
    unfold tl_coef
    rw [hfac, Nat.cast_mul, Nat.cast_mul, pow_add]
    have hkpos : 0 < (k.factorial : ℝ) := by positivity
    have h1 : 0 < ((k+1 : ℕ):ℝ) := by positivity
    have h2 : 0 < ((k+2 : ℕ):ℝ) := by positivity
    dsimp only [f]
    field_simp [hkpos.ne', h1.ne', h2.ne']
  have h1 : (8 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 8 ≤ k + 1 by omega)
  have h2 : (9 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 9 ≤ k + 2 by omega)
  have hf72 : (72 : ℝ) ≤ f := by
    change (72 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)
    calc
      (72 : ℝ) = 9 * 8 := by norm_num
      _ ≤ _ := mul_le_mul h2 h1 (by norm_num) (by positivity)
  rw [heq]
  apply mul_le_mul_of_nonneg_left _ (tl_coef_nonneg k)
  apply (div_le_iff₀ hf).2
  calc
    tl_par ^ 2 ≤ tl_ratio * 72 := by norm_num [tl_par, tl_ratio]
    _ ≤ tl_ratio * f := mul_le_mul_of_nonneg_left hf72 (by norm_num [tl_ratio])

theorem tl_coef_geometric (k : ℕ) (hk : 7 ≤ k) (n : ℕ) :
    tl_coef (k + 2*n) ≤ tl_coef k * tl_ratio^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show k+2*(n+1) = (k+2*n)+2 by omega, pow_succ, ← mul_assoc]
    exact (tl_coef_step (k+2*n) (by omega)).trans
      (mul_le_mul_of_nonneg_right ih (by norm_num [tl_ratio]))

theorem tl_tail_geometric (k j : ℕ) (hk : 7 ≤ k) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hs : Summable (fun n : ℕ => tl_coef (k+2*n) * u^(j+n))) :
    (∑' n : ℕ, tl_coef (k+2*n) * u^(j+n)) ≤
      u^j * (tl_coef k * (1-tl_ratio)⁻¹) := by
  have hsum : HasSum (fun n : ℕ => (u^j * tl_coef k) * tl_ratio^n)
      ((u^j * tl_coef k) * (1-tl_ratio)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num [tl_ratio]) (by norm_num [tl_ratio])).mul_left _
  have hbound (n : ℕ) : tl_coef (k+2*n) * u^(j+n) ≤ (u^j*tl_coef k)*tl_ratio^n := by
    have hup : u^(j+n) ≤ u^j := by
      rw [pow_add]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (pow_le_one₀ hu0 hu1) (pow_nonneg hu0 j)
    calc
      _ ≤ (tl_coef k*tl_ratio^n)*u^j :=
        mul_le_mul (tl_coef_geometric k hk n) hup (pow_nonneg hu0 _) (by
          exact mul_nonneg (tl_coef_nonneg k) (pow_nonneg (by norm_num [tl_ratio]) _))
      _ = _ := by ring
  rw [← mul_assoc]
  exact (hs.tsum_le_tsum hbound hsum.summable).trans_eq hsum.tsum_eq

theorem tl_sq_le_one {z : ℝ} (hz : |z| ≤ 1) : z^2 ≤ 1 := by
  rw [← sq_abs]
  simpa only [one_pow] using (pow_le_pow_left₀ (abs_nonneg z) hz 2)

theorem tl_cosh_poly {z : ℝ} (hz : |z| ≤ 1) :
    Real.cosh (tl_par*z) ≤
      1 + tl_par^2/2*z^2 + tl_par^4/24*(z^2)^2 + tl_par^6/720*(z^2)^3 + (z^2)^4/92000 := by
  let u := z^2
  let f (n : ℕ) := tl_coef (2*n) * u^n
  have hf (n : ℕ) : (tl_par*z)^(2*n) / ((2*n).factorial:ℝ) = f n := by
    dsimp only [f, tl_coef, u]
    rw [mul_pow, pow_mul]
    ring
  have hsum : HasSum f (Real.cosh (tl_par*z)) := by
    simpa only [hf] using Real.hasSum_cosh (tl_par*z)
  have heq (n : ℕ) : f (n+4) = tl_coef (8+2*n)*u^(4+n) := by
    dsimp only [f]
    rw [show 2*(n+4)=8+2*n by omega, add_comm n 4]
  have ha : Summable (fun n : ℕ => tl_coef (8+2*n)*u^(4+n)) := by
    simpa only [heq] using (summable_nat_add_iff 4).mpr hsum.summable
  have htail := tl_tail_geometric 8 4 (by decide) (sq_nonneg z) (tl_sq_le_one hz) ha
  have hcoef : tl_coef 8 * (1-tl_ratio)⁻¹ ≤ 1/92000 := by
    norm_num [tl_coef, tl_par, tl_ratio, Nat.factorial]
  have hsum' := (hsum.summable.sum_add_tsum_nat_add 4).trans hsum.tsum_eq
  have hinit : (∑ n ∈ Finset.range 4, f n) =
      1 + tl_par^2/2*u + tl_par^4/24*u^2 + tl_par^6/720*u^3 := by
    norm_num [f, tl_coef, Finset.sum_range_succ, Nat.factorial]
  rw [hinit] at hsum'
  simp only [heq] at hsum'
  rw [← hsum']
  change _ ≤ 1 + tl_par^2/2*u + tl_par^4/24*u^2 + tl_par^6/720*u^3 + u^4/92000
  have hfin := htail.trans (mul_le_mul_of_nonneg_left hcoef (by positivity))
  linarith only [hfin]

theorem tl_z_sinh_poly {z : ℝ} (hz : |z| ≤ 1) :
    z*Real.sinh (tl_par*z) ≤ tl_par*z^2 +
      tl_par^3/6*(z^2)^2 + tl_par^5/120*(z^2)^3 + (z^2)^4/10400 := by
  let u := z^2
  let f (n : ℕ) := tl_coef (2*n+1)*u^(n+1)
  have hf (n : ℕ) : z*((tl_par*z)^(2*n+1) / ((2*n+1).factorial:ℝ)) = f n := by
    have hzpower : z^(2*n+1)*z = (z^2)^(n+1) := by
      rw [← pow_succ, ← pow_mul]
      congr 1
    dsimp only [f, tl_coef, u]
    rw [mul_pow, ← hzpower]
    ring
  have hsum : HasSum f (z*Real.sinh (tl_par*z)) := by
    have h := (Real.hasSum_sinh (tl_par*z)).mul_left z
    change HasSum (fun n : ℕ => z*((tl_par*z)^(2*n+1) / ((2*n+1).factorial:ℝ))) _ at h
    simpa only [hf] using h
  have heq (n : ℕ) : f (n+3) = tl_coef (7+2*n)*u^(4+n) := by
    dsimp only [f]
    rw [show 2*(n+3)+1=7+2*n by omega, show n+3+1=4+n by omega]
  have ha : Summable (fun n : ℕ => tl_coef (7+2*n)*u^(4+n)) := by
    simpa only [heq] using (summable_nat_add_iff 3).mpr hsum.summable
  have htail := tl_tail_geometric 7 4 (by decide) (sq_nonneg z) (tl_sq_le_one hz) ha
  have hcoef : tl_coef 7 * (1-tl_ratio)⁻¹ ≤ 1/10400 := by
    norm_num [tl_coef, tl_par, tl_ratio, Nat.factorial]
  have hsum' := (hsum.summable.sum_add_tsum_nat_add 3).trans hsum.tsum_eq
  have hinit : (∑ n ∈ Finset.range 3, f n) =
      tl_par*u + tl_par^3/6*u^2 + tl_par^5/120*u^3 := by
    norm_num [f, tl_coef, Finset.sum_range_succ, Nat.factorial]
  rw [hinit] at hsum'
  simp only [heq] at hsum'
  rw [← hsum']
  change _ ≤ tl_par*u + tl_par^3/6*u^2 + tl_par^5/120*u^3 + u^4/10400
  have hfin := htail.trans (mul_le_mul_of_nonneg_left hcoef (by positivity))
  linarith only [hfin]

/-- Even part of the weight as a function of the squared cosine. -/
def tl_even (u : ℝ) : ℝ := 1 + tl_c*(2*u-1)
/-- The weight at the doubled angle as a function of the squared cosine. -/
def tl_doubled (u : ℝ) : ℝ := 1 + tl_d*(2*u-1) + tl_c*(8*u^2-8*u+1)

/-- The comparison of the two polynomials: the difference has positive Bernstein coefficients. -/
theorem tl_poly_cmp {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    tl_even u * (1 + tl_par^2/2*u + tl_par^4/24*u^2 + tl_par^6/720*u^3 + u^4/92000)
      + tl_d * (tl_par*u + tl_par^3/6*u^2 + tl_par^5/120*u^3 + u^4/10400)
      ≤ tl_rate * tl_doubled u := by
  have hu1' : 0 ≤ 1-u := sub_nonneg.mpr hu1
  let bernstein : ℝ := (789/40000:ℝ)*(1-u)^5
    + (549977/5000000:ℝ)*u*(1-u)^4
    + (24806251/100000000:ℝ)*u^2*(1-u)^3
    + (55811726349/200000000000:ℝ)*u^3*(1-u)^2
    + (40362459769/260000000000:ℝ)*u^4*(1-u)
    + (2031619426519/59800000000000:ℝ)*u^5
  have hpos : 0 ≤ bernstein := by dsimp [bernstein]; positivity
  have hid :
      tl_rate * tl_doubled u
      - (tl_even u * (1 + tl_par^2/2*u + tl_par^4/24*u^2 + tl_par^6/720*u^3 + u^4/92000)
        + tl_d * (tl_par*u + tl_par^3/6*u^2 + tl_par^5/120*u^3 + u^4/10400))
      = bernstein := by
    unfold bernstein tl_even tl_doubled tl_rate tl_d tl_c tl_par
    ring
  linarith only [hid, hpos]

theorem tl_hyp_cmp {z : ℝ} (hz : |z| ≤ 1) :
    tl_even (z^2)*Real.cosh (tl_par*z) + tl_d*(z*Real.sinh (tl_par*z))
      ≤ tl_rate*tl_doubled (z^2) := by
  have hEven : 0 ≤ tl_even (z^2) := by
    unfold tl_even tl_c
    nlinarith only [sq_nonneg z]
  have hOdd : (0:ℝ) ≤ tl_d := by norm_num [tl_d]
  exact (add_le_add (mul_le_mul_of_nonneg_left (tl_cosh_poly hz) hEven)
    (mul_le_mul_of_nonneg_left (tl_z_sinh_poly hz) hOdd)).trans
      (tl_poly_cmp (sq_nonneg z) (tl_sq_le_one hz))

/-- The weight: a positive trigonometric polynomial with two harmonics. -/
def tl_balance (t : ℝ) : ℝ := 1 + tl_d*tl_wave t + tl_c*tl_wave (2*t)

theorem tl_wave_double (t : ℝ) : tl_wave (2*t) = 2*(tl_wave t)^2-1 := by
  unfold tl_wave
  rw [show 2*Real.pi*(2*t)=2*(2*Real.pi*t) by ring, Real.cos_two_mul]

theorem tl_wave_half_shift (t : ℝ) : tl_wave (t+1/2) = -tl_wave t := by
  unfold tl_wave
  rw [show 2*Real.pi*(t+1/2)=2*Real.pi*t+Real.pi by ring, Real.cos_add_pi]

theorem tl_balance_bound (t : ℝ) : 7/10 ≤ tl_balance t ∧ tl_balance t ≤ 13/10 := by
  have h1 : -1 ≤ tl_wave t := Real.neg_one_le_cos _
  have h2 : tl_wave t ≤ 1 := Real.cos_le_one _
  have h3 : -1 ≤ tl_wave (2*t) := Real.neg_one_le_cos _
  have h4 : tl_wave (2*t) ≤ 1 := Real.cos_le_one _
  dsimp [tl_balance, tl_d, tl_c]
  constructor <;> linarith only [h1, h2, h3, h4]

/-- One step of the doubling map: the weighted moment grows by at most `tl_rate`. -/
theorem tl_transfer (g : ℝ → ℝ) (hg : Continuous g) (hp : Function.Periodic g 1)
    (hn : ∀ t, 0 ≤ g t) :
    (∫ t in (0:ℝ)..1, Real.exp (tl_par*tl_wave t)*tl_balance t*g (2*t)) ≤
      tl_rate*(∫ t in (0:ℝ)..1, tl_balance t*g t) := by
  let f := fun t : ℝ => Real.exp (tl_par*tl_wave t)*tl_balance t*g (2*t)
  have hf : Continuous f := by dsimp [f, tl_balance, tl_wave]; fun_prop
  have hs : Continuous (fun t : ℝ => f (t+1/2)) := hf.comp (continuous_id.add continuous_const)
  have hb : Continuous tl_balance := by unfold tl_balance tl_wave; fun_prop
  have hr : Continuous (fun t : ℝ => 2*tl_rate*(tl_balance (2*t)*g (2*t))) := by fun_prop
  change (∫ t in (0:ℝ)..1, f t) ≤ _
  rw [pairHalves f hf]
  calc
    _ ≤ ∫ t in (0:ℝ)..(1/2), 2*tl_rate*(tl_balance (2*t)*g (2*t)) := by
      apply intervalIntegral.integral_mono_on (by norm_num) ((hf.add hs).intervalIntegrable ..)
        (hr.intervalIntegrable ..)
      intro t _
      have hkernel : Real.exp (tl_par*tl_wave t)*tl_balance t +
          Real.exp (tl_par*tl_wave (t+1/2))*tl_balance (t+1/2)
          ≤ 2*(tl_rate*tl_balance (2*t)) := by
        have hw : |tl_wave t| ≤ 1 := Real.abs_cos_le_one _
        have hbal : tl_balance (2*t) = tl_doubled ((tl_wave t)^2) := by
          unfold tl_balance tl_doubled
          rw [tl_wave_double (2*t), tl_wave_double t]
          ring
        have hleft : Real.exp (tl_par*tl_wave t)*tl_balance t +
            Real.exp (tl_par*tl_wave (t+1/2))*tl_balance (t+1/2) =
              2*(tl_even ((tl_wave t)^2)*Real.cosh (tl_par*tl_wave t)
                +tl_d*(tl_wave t*Real.sinh (tl_par*tl_wave t))) := by
          unfold tl_balance tl_even
          rw [tl_wave_double t, tl_wave_double (t+1/2),
            tl_wave_half_shift t, Real.cosh_eq, Real.sinh_eq, mul_neg]
          ring
        rw [hleft, hbal]
        exact mul_le_mul_of_nonneg_left (tl_hyp_cmp hw) (by norm_num)
      change Real.exp (tl_par*tl_wave t)*tl_balance t*g (2*t) +
          Real.exp (tl_par*tl_wave (t+1/2))*tl_balance (t+1/2)*g (2*(t+1/2)) ≤ _
      rw [show 2*(t+1/2)=2*t+1 by ring, hp (2*t), ←add_mul]
      exact (mul_le_mul_of_nonneg_right hkernel (hn _)).trans_eq (by ring)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, scaleHalf (fun t => tl_balance t*g t)]; ring

/-- The exponential moment of the packet at the exponent `tl_par`. -/
theorem tl_moment (m : ℕ) :
    (∫ t in (0:ℝ)..1, Real.exp (tl_par*P m t)) ≤ (13/7:ℝ)*tl_rate^m := by
  have hc (k : ℕ) : Continuous (fun t => Real.exp (tl_par*series k t)) := by
    unfold series; fun_prop
  have hb : Continuous tl_balance := by unfold tl_balance tl_wave; fun_prop
  have hp (k : ℕ) : Function.Periodic (fun t => Real.exp (tl_par*series k t)) 1 :=
    fun t => congrArg (fun u : ℝ => Real.exp (tl_par*u)) (periodSeries k t)
  have h (k : ℕ) :
      (∫ t in (0:ℝ)..1, tl_balance t * Real.exp (tl_par*series k t)) ≤ tl_rate^k*(13/10:ℝ) := by
    induction k with
    | zero =>
      simp only [series,Finset.range_zero,Finset.sum_empty,mul_zero,Real.exp_zero,mul_one,
        pow_zero,one_mul]
      calc
        _ ≤ ∫ _t in (0:ℝ)..1, (13/10:ℝ) := intervalIntegral.integral_mono_on (by norm_num)
          (hb.intervalIntegrable ..) intervalIntegrable_const (fun t _ => (tl_balance_bound t).2)
        _ = _ := by simp
    | succ k ih =>
      simp only [seriesSucc,mul_add,Real.exp_add]
      have z := tl_transfer _ (hc k) (hp k) (fun t => (Real.exp_pos _).le)
      change (∫ t in (0:ℝ)..1, Real.exp (tl_par*Real.cos (2*Real.pi*t))*tl_balance t*
        Real.exp (tl_par*series k (2*t))) ≤ _ at z
      simp_rw [show ∀ x y z : ℝ, x*(y*z)=y*x*z by intros; ring]
      exact z.trans ((mul_le_mul_of_nonneg_left ih (by norm_num [tl_rate])).trans_eq
        (by rw [pow_succ]; ring))
  have sh (t : ℝ) : P m t = series m (2*t) := by
    unfold P series
    apply Finset.sum_congr rfl
    intro j _
    rw [show (2 : ℝ) * Real.pi * (2 : ℝ) ^ (j + (1 : ℕ)) * t = 2*Real.pi*(2:ℝ)^j*(2*t) by ring]
  simp only [sh]
  rw [doublePeriod _ (hc m) (hp m)]
  have hl (t : ℝ) : 1 ≤ (10/7:ℝ)*tl_balance t := by
    linarith only [(tl_balance_bound t).1]
  calc
    _ ≤ ∫ t in (0:ℝ)..1, (10/7:ℝ)*(tl_balance t*Real.exp (tl_par*series m t)) := by
      apply intervalIntegral.integral_mono_on (by norm_num) ((hc m).intervalIntegrable ..)
        ((continuous_const.mul (hb.mul (hc m))).intervalIntegrable ..)
      intro t _
      change Real.exp (tl_par*series m t) ≤ (10/7:ℝ)*(tl_balance t*Real.exp (tl_par*series m t))
      simpa only [one_mul,mul_assoc] using mul_le_mul_of_nonneg_right (hl t) (Real.exp_pos _).le
    _ ≤ (10/7:ℝ)*(tl_rate^m*(13/10:ℝ)) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h m) (by norm_num)
    _ = _ := by ring

/-- The rate against the tilt of the threshold three quarters. -/
theorem tl_rate_tilt : Real.exp (-(27/40:ℝ))*tl_rate ≤ (7/10:ℝ) := by
  have hex : tl_rate / (7/10:ℝ) ≤ Real.exp (27/40) := by
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 27/40) 10)
    norm_num [Finset.sum_range_succ, Nat.factorial, tl_rate]
  rw [Real.exp_neg, ← div_eq_inv_mul]
  exact (div_le_iff₀ (Real.exp_pos _)).2
    (by simpa only [mul_comm] using (div_le_iff₀ (by norm_num : (0:ℝ)<7/10)).mp hex)

/-- Upper tail of the packet at three quarters, with base `7 / 10 < 2 ^ (-1 / 2)`. -/
theorem tail34 : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
    (∫ t in (0 : ℝ)..1, if (3 / 4 : ℝ) * (m : ℝ) - 13 < P m t then (1 : ℝ) else 0) ≤
      C * (7 / 10 : ℝ) ^ m := by
  refine ⟨(13/7:ℝ)*Real.exp (117/10), by positivity, fun m => ?_⟩
  let A := {t : ℝ | (3 / 4 : ℝ) * (m : ℝ) - 13 < P m t}
  have hc : Continuous (P m) := P_continuous m
  have hA : MeasurableSet A :=
    (isOpen_lt (continuous_const : Continuous (fun _ : ℝ => (3 / 4 : ℝ) * (m : ℝ) - 13))
      hc).measurableSet
  have hi : IntervalIntegrable (A.indicator (fun _ => (1:ℝ))) MeasureTheory.volume (0:ℝ) 1 :=
    ⟨intervalIntegrable_const.1.indicator hA, intervalIntegrable_const.2.indicator hA⟩
  have hpar : (0:ℝ) < tl_par := by norm_num [tl_par]
  have he : Continuous (fun t =>
      Real.exp (-(tl_par*((3 / 4 : ℝ) * (m : ℝ) - 13))) * Real.exp (tl_par*P m t)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hc))
  have hexp : Real.exp (-(tl_par*((3 / 4 : ℝ) * (m : ℝ) - 13))) =
      Real.exp (117/10) * Real.exp (-(27/40:ℝ))^m := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    unfold tl_par
    ring_nf
  change (∫ t in (0:ℝ)..1, A.indicator (fun _ => (1:ℝ)) t) ≤ _
  calc
    _ ≤ ∫ t in (0:ℝ)..1,
        Real.exp (-(tl_par*((3 / 4 : ℝ) * (m : ℝ) - 13))) * Real.exp (tl_par*P m t) := by
      apply intervalIntegral.integral_mono_on (by norm_num) hi (he.intervalIntegrable ..)
      intro t _
      by_cases h : t ∈ A
      · rw [Set.indicator_of_mem h, ← Real.exp_add]
        apply Real.one_le_exp_iff.mpr
        change (3 / 4 : ℝ) * (m : ℝ) - 13 < P m t at h
        nlinarith only [mul_pos hpar (sub_pos.mpr h)]
      · rw [Set.indicator_of_notMem h]
        positivity
    _ ≤ Real.exp (-(tl_par*((3 / 4 : ℝ) * (m : ℝ) - 13))) * ((13/7:ℝ)*tl_rate^m) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (tl_moment m) (Real.exp_pos _).le
    _ = (13/7:ℝ)*Real.exp (117/10) * (Real.exp (-(27/40:ℝ))*tl_rate)^m := by
      rw [hexp, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by unfold tl_rate; positivity) tl_rate_tilt m) (by positivity)

end
end Packet34

namespace Packet34
noncomputable section

/-- The packet of length `m` is Lipschitz with constant `2 pi 2 ^ (m + 1)`. -/
theorem hc_lip (m : ℕ) (t s : ℝ) :
    |P m t - P m s| ≤ 2 * Real.pi * (2 : ℝ) ^ (m + 1) * |t - s| := by
  induction m with
  | zero =>
    have h0 : ∀ x : ℝ, P 0 x = 0 := fun x => by
      unfold P
      rw [Finset.range_zero, Finset.sum_empty]
    rw [h0 t, h0 s, sub_zero, abs_zero]
    positivity
  | succ m ih =>
    have hs : ∀ x : ℝ, P (m + 1) x =
        P m x + Real.cos (2 * Real.pi * (2 : ℝ) ^ (m + 1) * x) := fun x => by
      unfold P
      rw [Finset.sum_range_succ]
    have hc0 : (0 : ℝ) ≤ 2 * Real.pi * (2 : ℝ) ^ (m + 1) := by positivity
    have h1 : |Real.cos (2 * Real.pi * (2 : ℝ) ^ (m + 1) * t) -
        Real.cos (2 * Real.pi * (2 : ℝ) ^ (m + 1) * s)| ≤
          2 * Real.pi * (2 : ℝ) ^ (m + 1) * |t - s| := by
      refine le_trans (Real.abs_cos_sub_cos_le _ _) ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg hc0]
    have h2 : P (m + 1) t - P (m + 1) s = (P m t - P m s) +
        (Real.cos (2 * Real.pi * (2 : ℝ) ^ (m + 1) * t) -
          Real.cos (2 * Real.pi * (2 : ℝ) ^ (m + 1) * s)) := by
      rw [hs t, hs s]
      ring
    rw [h2]
    calc |(P m t - P m s) + (Real.cos (2 * Real.pi * (2 : ℝ) ^ (m + 1) * t) -
          Real.cos (2 * Real.pi * (2 : ℝ) ^ (m + 1) * s))|
        ≤ |P m t - P m s| + |Real.cos (2 * Real.pi * (2 : ℝ) ^ (m + 1) * t) -
          Real.cos (2 * Real.pi * (2 : ℝ) ^ (m + 1) * s)| := abs_add_le _ _
      _ ≤ 2 * Real.pi * (2 : ℝ) ^ (m + 1) * |t - s| +
          2 * Real.pi * (2 : ℝ) ^ (m + 1) * |t - s| := add_le_add ih h1
      _ = 2 * Real.pi * (2 : ℝ) ^ (m + 1 + 1) * |t - s| := by
          rw [pow_succ (2 : ℝ) (m + 1)]
          ring

/-- On one cell of level `m` the packet of length `m` varies by less than `13`. -/
theorem hc_cell (m k : ℕ) (t s : ℝ) (ht : t ∈ J m k) (hs : s ∈ J m k) :
    |P m t - P m s| < 13 := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [mem_J] at ht hs
  have e : ((k : ℝ) + 1) / (2 : ℝ) ^ m = (k : ℝ) / (2 : ℝ) ^ m + 1 / (2 : ℝ) ^ m := by ring
  have hd : |t - s| ≤ 1 / (2 : ℝ) ^ m := by
    rw [abs_le]
    constructor
    · linarith [ht.1, hs.2]
    · linarith [ht.2, hs.1]
  have h1 := hc_lip m t s
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hc0 : (0 : ℝ) ≤ 2 * Real.pi * (2 : ℝ) ^ (m + 1) := by positivity
  have h2 : 2 * Real.pi * (2 : ℝ) ^ (m + 1) * |t - s| ≤
      2 * Real.pi * (2 : ℝ) ^ (m + 1) * (1 / (2 : ℝ) ^ m) :=
    mul_le_mul_of_nonneg_left hd hc0
  have h3 : (2 : ℝ) ^ m * (1 / (2 : ℝ) ^ m) = 1 := by
    rw [mul_one_div, div_self hpow.ne']
  have h4 : 2 * Real.pi * (2 : ℝ) ^ (m + 1) * (1 / (2 : ℝ) ^ m) = 4 * Real.pi := by
    rw [pow_succ (2 : ℝ) m]
    calc 2 * Real.pi * ((2 : ℝ) ^ m * 2) * (1 / (2 : ℝ) ^ m)
        = 4 * Real.pi * ((2 : ℝ) ^ m * (1 / (2 : ℝ) ^ m)) := by ring
      _ = 4 * Real.pi := by rw [h3, mul_one]
  have h5 : 4 * Real.pi < 13 := by
    have h6 : (4 : ℝ) * 3.15 < 13 := by norm_num
    linarith
  linarith

/-- The counting step for a general nonnegative function that is one where the packet is
above `c - 13`. -/
theorem hc_core (m : ℕ) (c : ℝ) (g : ℝ → ℝ)
    (hint : IntervalIntegrable g MeasureTheory.volume 0 1) (h0 : ∀ t, 0 ≤ g t)
    (h1 : ∀ t, c - 13 < P m t → g t = 1) :
    ((hit m c).card : ℝ) ≤ (2 : ℝ) ^ m * ∫ t in (0 : ℝ)..1, g t := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hlohi : ∀ k : ℕ, (k : ℝ) / (2 : ℝ) ^ m ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ m := fun k =>
    div_le_div_of_nonneg_right (by linarith) hpow.le
  have hnonneg : ∀ k : ℕ,
      0 ≤ ∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), g t := fun k =>
    intervalIntegral.integral_nonneg (hlohi k) (fun t _ => h0 t)
  have hhit : ∀ k ∈ hit m c,
      (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), g t) =
        1 / (2 : ℝ) ^ m := by
    intro k hk
    obtain ⟨_, s, hs, hcs⟩ := mem_hit.mp hk
    have hone : Set.EqOn g (fun _ : ℝ => (1 : ℝ))
        (Set.uIcc ((k : ℝ) / (2 : ℝ) ^ m) (((k : ℝ) + 1) / (2 : ℝ) ^ m)) := by
      intro t ht
      rw [Set.uIcc_of_le (hlohi k)] at ht
      have h2 := (abs_lt.mp (hc_cell m k t s ht hs)).1
      show g t = 1
      exact h1 t (by linarith)
    rw [intervalIntegral.integral_congr hone, intervalIntegral.integral_const, smul_eq_mul,
      mul_one]
    ring
  have hsub : hit m c ⊆ Finset.range (2 ^ m) := fun k hk =>
    Finset.mem_range.mpr (mem_hit.mp hk).1
  have hsum : ((hit m c).card : ℝ) * (1 / (2 : ℝ) ^ m) ≤
      ∑ k ∈ Finset.range (2 ^ m),
        ∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), g t := by
    calc ((hit m c).card : ℝ) * (1 / (2 : ℝ) ^ m)
        = ∑ k ∈ hit m c, (1 / (2 : ℝ) ^ m) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ k ∈ hit m c,
            ∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), g t :=
          (Finset.sum_congr rfl hhit).symm
      _ ≤ ∑ k ∈ Finset.range (2 ^ m),
            ∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), g t :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hnonneg k)
  rw [split_dyadic m g hint]
  have hcard : ((hit m c).card : ℝ) =
      (2 : ℝ) ^ m * (((hit m c).card : ℝ) * (1 / (2 : ℝ) ^ m)) := by
    rw [mul_one_div, mul_div_cancel₀ _ hpow.ne']
  rw [hcard]
  exact mul_le_mul_of_nonneg_left hsum hpow.le

/-- The number of hit cells is at most `2 ^ m` times the measure of a slightly larger level set. -/
theorem hit_card_le (m : ℕ) (c : ℝ) :
    ((hit m c).card : ℝ) ≤
      (2 : ℝ) ^ m * ∫ t in (0 : ℝ)..1, if c - 13 < P m t then (1 : ℝ) else 0 := by
  have hA : MeasurableSet {t : ℝ | c - 13 < P m t} :=
    (isOpen_lt (continuous_const : Continuous (fun _ : ℝ => c - 13))
      (P_continuous m)).measurableSet
  have hg : (fun t : ℝ => if c - 13 < P m t then (1 : ℝ) else 0) =
      Set.indicator {t : ℝ | c - 13 < P m t} (fun _ : ℝ => (1 : ℝ)) := by
    funext t
    by_cases h : c - 13 < P m t
    · rw [ite_eq_left h, Set.indicator_of_mem (show t ∈ {t : ℝ | c - 13 < P m t} from h)]
    · rw [ite_eq_right h, Set.indicator_of_notMem (show t ∉ {t : ℝ | c - 13 < P m t} from h)]
  have hint : IntervalIntegrable (fun t : ℝ => if c - 13 < P m t then (1 : ℝ) else 0)
      MeasureTheory.volume 0 1 := by
    rw [hg]
    exact ind_integrable hA continuous_const 0 1
  apply hc_core m c (fun t : ℝ => if c - 13 < P m t then (1 : ℝ) else 0) hint
  · intro t
    show (0 : ℝ) ≤ if c - 13 < P m t then (1 : ℝ) else 0
    by_cases h : c - 13 < P m t
    · rw [ite_eq_left h]
      exact zero_le_one
    · rw [ite_eq_right h]
  · intro t h
    show (if c - 13 < P m t then (1 : ℝ) else 0) = 1
    rw [ite_eq_left h]

end
end Packet34

namespace Packet34
noncomputable section

/-- The mask at three quarters meets at most `C (7 / 5) ^ m` cells of level `m`. -/
theorem hit34_card : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
    ((hit m ((3 / 4 : ℝ) * (m : ℝ))).card : ℝ) ≤ C * (7 / 5 : ℝ) ^ m := by
  obtain ⟨C, hC, h⟩ := tail34
  refine ⟨C, hC, fun m => ?_⟩
  have h1 := hit_card_le m ((3 / 4 : ℝ) * (m : ℝ))
  have h2 := h m
  have h3 : (2 : ℝ) ^ m * (C * (7 / 10 : ℝ) ^ m) = C * (7 / 5 : ℝ) ^ m := by
    rw [show (7 / 5 : ℝ) = 2 * (7 / 10) by norm_num, mul_pow]
    ring
  calc ((hit m ((3 / 4 : ℝ) * (m : ℝ))).card : ℝ)
      ≤ (2 : ℝ) ^ m * ∫ t in (0 : ℝ)..1,
          if (3 / 4 : ℝ) * (m : ℝ) - 13 < P m t then (1 : ℝ) else 0 := h1
    _ ≤ (2 : ℝ) ^ m * (C * (7 / 10 : ℝ) ^ m) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := h3

end
end Packet34

namespace Packet34
noncomputable section

/-- The numerical inequality behind the base `8 / 5`. -/
theorem hk_num : 2 * Real.cosh 1 * Real.exp (-(7 / 10 : ℝ)) ≤ 8 / 5 := by
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he2 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hinv : Real.exp (-1) ≤ 37 / 100 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    have h100 : ((37 / 100 : ℝ))⁻¹ ≤ 2.7182818283 := by norm_num
    linarith
  have hcosh : 2 * Real.cosh 1 = Real.exp 1 + Real.exp (-1) := by
    rw [Real.cosh_eq]
    ring
  have h7 : (2 : ℝ) ≤ Real.exp (7 / 10) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 4
    have hsum : (∑ i ∈ Finset.range 4, (7 / 10 : ℝ) ^ i / (i.factorial : ℝ)) =
        1 + 7 / 10 + (7 / 10) ^ 2 / 2 + (7 / 10) ^ 3 / 6 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      norm_num [Nat.factorial]
    rw [hsum] at h
    have hval : (2 : ℝ) ≤ 1 + 7 / 10 + (7 / 10) ^ 2 / 2 + (7 / 10) ^ 3 / 6 := by norm_num
    linarith
  have hpos : 0 < Real.exp (7 / 10 : ℝ) := Real.exp_pos _
  rw [Real.exp_neg, hcosh, ← div_eq_mul_inv, div_le_iff₀ hpos]
  have he3 : (2.7182818286 : ℝ) + 37 / 100 ≤ 8 / 5 * 2 := by norm_num
  linarith

/-- The exponential majorant of the level set. -/
theorem hk_markov (m : ℕ) (t : ℝ) :
    (if (7 / 10 : ℝ) * (m : ℝ) - 13 < P m t then (1 : ℝ) else 0) ≤
      Real.exp 13 * Real.exp (-(7 / 10 : ℝ)) ^ m * Real.exp (1 * P m t) := by
  have hE : Real.exp 13 * Real.exp (-(7 / 10 : ℝ)) ^ m * Real.exp (1 * P m t) =
      Real.exp (13 + (m : ℝ) * (-(7 / 10 : ℝ)) + 1 * P m t) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  rw [hE]
  by_cases h : (7 / 10 : ℝ) * (m : ℝ) - 13 < P m t
  · rw [ite_eq_left h]
    exact Real.one_le_exp_iff.mpr (by linarith)
  · rw [ite_eq_right h]
    exact (Real.exp_pos _).le

/-- The level set function is interval integrable. -/
theorem hk_integrable (m : ℕ) (θ : ℝ) :
    IntervalIntegrable (fun t : ℝ => if θ < P m t then (1 : ℝ) else 0)
      MeasureTheory.volume 0 1 := by
  have hA : MeasurableSet {t : ℝ | θ < P m t} :=
    (isOpen_lt (continuous_const : Continuous (fun _ : ℝ => θ)) (P_continuous m)).measurableSet
  have hg : (fun t : ℝ => if θ < P m t then (1 : ℝ) else 0) =
      Set.indicator {t : ℝ | θ < P m t} (fun _ : ℝ => (1 : ℝ)) := by
    funext t
    by_cases h : θ < P m t
    · rw [ite_eq_left h, Set.indicator_of_mem (show t ∈ {t : ℝ | θ < P m t} from h)]
    · rw [ite_eq_right h, Set.indicator_of_notMem (show t ∉ {t : ℝ | θ < P m t} from h)]
  rw [hg]
  exact ind_integrable hA continuous_const 0 1

/-- The exponential moment of the packet with parameter one. -/
theorem hk_moment (m : ℕ) :
    (∫ t in (0 : ℝ)..1, Real.exp (1 * P m t)) ≤ Real.cosh 1 ^ m :=
  Conjectures.Goldbach.PacketEnergyFromRationalRegions_aux.GoldbachPacket.exponentialMoment m 1

/-- At threshold seven tenths the hit cells number at most `C (8 / 5) ^ m`. -/
theorem hit_cosh : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
    ((hit m ((7 / 10 : ℝ) * (m : ℝ))).card : ℝ) ≤ C * (8 / 5 : ℝ) ^ m := by
  refine ⟨Real.exp 13, Real.exp_pos 13, fun m => ?_⟩
  have h1 := hit_card_le m ((7 / 10 : ℝ) * (m : ℝ))
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
  have hc0 : (0 : ℝ) ≤ Real.exp 13 * Real.exp (-(7 / 10 : ℝ)) ^ m :=
    mul_nonneg (Real.exp_pos 13).le (pow_nonneg (Real.exp_pos _).le m)
  have hcont : Continuous (fun t : ℝ =>
      Real.exp 13 * Real.exp (-(7 / 10 : ℝ)) ^ m * Real.exp (1 * P m t)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (P_continuous m)))
  have hmark : (∫ t in (0 : ℝ)..1,
      if (7 / 10 : ℝ) * (m : ℝ) - 13 < P m t then (1 : ℝ) else 0) ≤
        ∫ t in (0 : ℝ)..1,
          Real.exp 13 * Real.exp (-(7 / 10 : ℝ)) ^ m * Real.exp (1 * P m t) :=
    intervalIntegral.integral_mono_on zero_le_one (hk_integrable m _)
      (hcont.intervalIntegrable 0 1) (fun t _ => hk_markov m t)
  have hint : (∫ t in (0 : ℝ)..1,
      if (7 / 10 : ℝ) * (m : ℝ) - 13 < P m t then (1 : ℝ) else 0) ≤
        Real.exp 13 * Real.exp (-(7 / 10 : ℝ)) ^ m * Real.cosh 1 ^ m := by
    refine le_trans hmark ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hk_moment m) hc0
  have hbase : (0 : ℝ) ≤ 2 * Real.cosh 1 * Real.exp (-(7 / 10 : ℝ)) :=
    mul_nonneg (mul_nonneg zero_le_two (Real.cosh_pos 1).le) (Real.exp_pos _).le
  calc ((hit m ((7 / 10 : ℝ) * (m : ℝ))).card : ℝ)
      ≤ (2 : ℝ) ^ m * ∫ t in (0 : ℝ)..1,
          if (7 / 10 : ℝ) * (m : ℝ) - 13 < P m t then (1 : ℝ) else 0 := h1
    _ ≤ (2 : ℝ) ^ m * (Real.exp 13 * Real.exp (-(7 / 10 : ℝ)) ^ m * Real.cosh 1 ^ m) :=
        mul_le_mul_of_nonneg_left hint hpow
    _ = Real.exp 13 * (2 * Real.cosh 1 * Real.exp (-(7 / 10 : ℝ))) ^ m := by
        rw [mul_pow, mul_pow]
        ring
    _ ≤ Real.exp 13 * (8 / 5 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase hk_num m) (Real.exp_pos 13).le

end
end Packet34

namespace Packet34
noncomputable section

theorem gl_L_eq (n : ℕ) (hn : 4 ≤ n) : L n = Nat.log 2 n / 2 := by
  unfold L
  have h1 : Nat.log 2 4 ≤ Nat.log 2 n := Nat.log_mono_right hn
  have h4 : Nat.log 2 4 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.log_pow (by norm_num)]
  have h2 : 1 ≤ Nat.log 2 n / 2 := by omega
  exact max_eq_right h2

theorem gl_pow_le (n : ℕ) (hn : 4 ≤ n) : 4 ^ L n ≤ n := by
  rw [gl_L_eq n hn]
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2 : (4 : ℕ) ^ (Nat.log 2 n / 2) = 2 ^ (2 * (Nat.log 2 n / 2)) := by
    rw [pow_mul]
    norm_num
  rw [h2]
  exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) h1

theorem gl_lt_pow (n : ℕ) (hn : 4 ≤ n) : n < 2 ^ (2 * L n + 2) := by
  rw [gl_L_eq n hn]
  have h1 : n < 2 ^ (Nat.log 2 n).succ := Nat.lt_pow_succ_log_self (by norm_num) n
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem gl_L_ge (n L0 : ℕ) (hn : 4 ^ L0 ≤ n) : L0 ≤ L n := by
  unfold L
  have h1 : Nat.log 2 (4 ^ L0) ≤ Nat.log 2 n := Nat.log_mono_right hn
  have h2 : Nat.log 2 (4 ^ L0) = 2 * L0 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, Nat.log_pow (by norm_num)]
  have h3 : L0 ≤ Nat.log 2 n / 2 := by omega
  exact le_trans h3 (le_max_right _ _)

theorem gl_R_lt (n : ℕ) : n < (R n + 1) ^ 4 := by
  unfold R
  have h1 : n < (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' n
  have h2 : Nat.sqrt n + 1 ≤ (Nat.sqrt (Nat.sqrt n) + 1) ^ 2 := Nat.lt_succ_sqrt' (Nat.sqrt n)
  calc n < (Nat.sqrt n + 1) ^ 2 := h1
    _ ≤ ((Nat.sqrt (Nat.sqrt n) + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h2 2
    _ = (Nat.sqrt (Nat.sqrt n) + 1) ^ 4 := by ring

theorem gl_R_le (n : ℕ) : (R n) ^ 4 ≤ n := by
  unfold R
  have h1 : Nat.sqrt n ^ 2 ≤ n := Nat.sqrt_le' n
  have h2 : Nat.sqrt (Nat.sqrt n) ^ 2 ≤ Nat.sqrt n := Nat.sqrt_le' (Nat.sqrt n)
  calc Nat.sqrt (Nat.sqrt n) ^ 4 = (Nat.sqrt (Nat.sqrt n) ^ 2) ^ 2 := by ring
    _ ≤ Nat.sqrt n ^ 2 := Nat.pow_le_pow_left h2 2
    _ ≤ n := h1

theorem gl_R_pos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ R n := by
  unfold R
  have h1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  exact Nat.le_sqrt.mpr (by omega)

/-- `(R + 1) ^ 4 ≤ 16 n`. -/
theorem gl_R_four (n : ℕ) (hn : 1 ≤ n) : ((R n : ℝ) + 1) ^ 4 ≤ 16 * (n : ℝ) := by
  have h1 : (1 : ℝ) ≤ (R n : ℝ) := by exact_mod_cast gl_R_pos n hn
  have h2 : ((R n : ℝ)) ^ 4 ≤ (n : ℝ) := by exact_mod_cast gl_R_le n
  have h3 : ((R n : ℝ) + 1) ^ 4 ≤ (2 * (R n : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 4
  calc ((R n : ℝ) + 1) ^ 4 ≤ (2 * (R n : ℝ)) ^ 4 := h3
    _ = 16 * (R n : ℝ) ^ 4 := by ring
    _ ≤ 16 * (n : ℝ) := mul_le_mul_of_nonneg_left h2 (by norm_num)

/-- The growth `(7 / 5) ^ L` is absorbed by one factor `R + 1` with a geometric gain. -/
theorem gl_key (n : ℕ) (hn : 4 ≤ n) :
    (7 / 5 : ℝ) ^ (L n) ≤ ((R n : ℝ) + 1) * (99 / 100 : ℝ) ^ (L n) := by
  have h1 : (4 : ℝ) ^ (L n) ≤ (n : ℝ) := by exact_mod_cast gl_pow_le n hn
  have h2 : (n : ℝ) < ((R n : ℝ) + 1) ^ 4 := by exact_mod_cast gl_R_lt n
  have hx : (0 : ℝ) ≤ (R n : ℝ) + 1 := by positivity
  have h3 : ((140 / 99 : ℝ) ^ (L n)) ^ 4 ≤ (4 : ℝ) ^ (L n) := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h4 : (140 / 99 : ℝ) ^ (L n) < (R n : ℝ) + 1 :=
    lt_of_pow_lt_pow_left₀ 4 hx (lt_of_le_of_lt (le_trans h3 h1) h2)
  have h5 : (7 / 5 : ℝ) ^ (L n) = (140 / 99 : ℝ) ^ (L n) * (99 / 100 : ℝ) ^ (L n) := by
    rw [← mul_pow]
    norm_num
  rw [h5]
  exact mul_le_mul_of_nonneg_right h4.le (by positivity)

theorem gl_log_le (n : ℕ) (hn : 4 ≤ n) : Real.log (n : ℝ) ≤ 2 * (L n : ℝ) + 2 := by
  have h1 : (n : ℝ) ≤ (2 : ℝ) ^ (2 * L n + 2) := by exact_mod_cast (gl_lt_pow n hn).le
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2 : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (2 * L n + 2)) := Real.log_le_log hn0 h1
  rw [Real.log_pow] at h2
  have h3 : Real.log 2 ≤ 1 := by
    have h := Real.log_two_lt_d9
    linarith
  have h4 : (0 : ℝ) ≤ ((2 * L n + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc Real.log (n : ℝ) ≤ ((2 * L n + 2 : ℕ) : ℝ) * Real.log 2 := h2
    _ ≤ ((2 * L n + 2 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left h3 h4
    _ = 2 * (L n : ℝ) + 2 := by
        push_cast
        ring

/-- The count of cells times the mean square bound of one cell is `o(n)`. -/
theorem grh_limit (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N,
    C * (7 / 5 : ℝ) ^ (L n) * (((R n : ℝ) + 1) ^ 3 * Real.log (n : ℝ) ^ 4) ≤ ε * (n : ℝ) := by
  have habs : |(99 / 100 : ℝ)| < 1 := by
    rw [abs_of_pos (by norm_num)]
    norm_num
  have hlim := tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 habs
  have hδ : (0 : ℝ) < ε / (4096 * C) := by positivity
  have hev := hlim.eventually (gt_mem_nhds hδ)
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max 4 (4 ^ L0), fun n hn => ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hnL : 4 ^ L0 ≤ n := le_trans (le_max_right _ _) hn
  have hLge : L0 ≤ L n := gl_L_ge n L0 hnL
  have hsmall : ((L n : ℕ) : ℝ) ^ 4 * (99 / 100 : ℝ) ^ (L n) < ε / (4096 * C) := hL0 (L n) hLge
  have hsmall' : ((L n : ℕ) : ℝ) ^ 4 * (99 / 100 : ℝ) ^ (L n) * (4096 * C) < ε :=
    (lt_div_iff₀ (by positivity)).mp hsmall
  have hl1 : (1 : ℝ) ≤ ((L n : ℕ) : ℝ) := by exact_mod_cast L_pos n
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hlog : Real.log (n : ℝ) ≤ 2 * (L n : ℝ) + 2 := gl_log_le n hn4
  have hlog4 : Real.log (n : ℝ) ^ 4 ≤ 256 * ((L n : ℕ) : ℝ) ^ 4 := by
    calc Real.log (n : ℝ) ^ 4 ≤ (4 * ((L n : ℕ) : ℝ)) ^ 4 :=
          pow_le_pow_left₀ hlog0 (by linarith) 4
      _ = 256 * ((L n : ℕ) : ℝ) ^ 4 := by ring
  have hkey := gl_key n hn4
  have hR4 := gl_R_four n (by omega)
  have hx0 : (0 : ℝ) ≤ (R n : ℝ) + 1 := by positivity
  have hp0 : (0 : ℝ) ≤ (99 / 100 : ℝ) ^ (L n) := by positivity
  have hstep1 : C * (7 / 5 : ℝ) ^ (L n) * (((R n : ℝ) + 1) ^ 3 * Real.log (n : ℝ) ^ 4) ≤
      C * (((R n : ℝ) + 1) * (99 / 100 : ℝ) ^ (L n)) *
        (((R n : ℝ) + 1) ^ 3 * (256 * ((L n : ℕ) : ℝ) ^ 4)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hkey hC.le)
      (mul_le_mul_of_nonneg_left hlog4 (by positivity)) (by positivity)
      (mul_nonneg hC.le (mul_nonneg hx0 hp0))
  have hstep2 : C * (((R n : ℝ) + 1) * (99 / 100 : ℝ) ^ (L n)) *
        (((R n : ℝ) + 1) ^ 3 * (256 * ((L n : ℕ) : ℝ) ^ 4)) =
      (256 * C * (((L n : ℕ) : ℝ) ^ 4 * (99 / 100 : ℝ) ^ (L n))) * ((R n : ℝ) + 1) ^ 4 := by
    ring
  have hstep3 : (256 * C * (((L n : ℕ) : ℝ) ^ 4 * (99 / 100 : ℝ) ^ (L n))) *
        ((R n : ℝ) + 1) ^ 4 ≤
      (256 * C * (((L n : ℕ) : ℝ) ^ 4 * (99 / 100 : ℝ) ^ (L n))) * (16 * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hR4 (by positivity)
  have hstep4 : (256 * C * (((L n : ℕ) : ℝ) ^ 4 * (99 / 100 : ℝ) ^ (L n))) * (16 * (n : ℝ)) =
      (((L n : ℕ) : ℝ) ^ 4 * (99 / 100 : ℝ) ^ (L n) * (4096 * C)) * (n : ℝ) := by
    ring
  have hstep5 : (((L n : ℕ) : ℝ) ^ 4 * (99 / 100 : ℝ) ^ (L n) * (4096 * C)) * (n : ℝ) ≤
      ε * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hsmall'.le hn0
  calc C * (7 / 5 : ℝ) ^ (L n) * (((R n : ℝ) + 1) ^ 3 * Real.log (n : ℝ) ^ 4)
      ≤ C * (((R n : ℝ) + 1) * (99 / 100 : ℝ) ^ (L n)) *
        (((R n : ℝ) + 1) ^ 3 * (256 * ((L n : ℕ) : ℝ) ^ 4)) := hstep1
    _ = (256 * C * (((L n : ℕ) : ℝ) ^ 4 * (99 / 100 : ℝ) ^ (L n))) * ((R n : ℝ) + 1) ^ 4 := hstep2
    _ ≤ (256 * C * (((L n : ℕ) : ℝ) ^ 4 * (99 / 100 : ℝ) ^ (L n))) * (16 * (n : ℝ)) := hstep3
    _ = (((L n : ℕ) : ℝ) ^ 4 * (99 / 100 : ℝ) ^ (L n) * (4096 * C)) * (n : ℝ) := hstep4
    _ ≤ ε * (n : ℝ) := hstep5

end
end Packet34

namespace Packet34
noncomputable section

/-- The fourth power of the fourth root is at most `n`. -/
theorem il_R_pow_le (n : ℕ) : R n ^ 4 ≤ n := by
  unfold R
  have h1 : Nat.sqrt (Nat.sqrt n) * Nat.sqrt (Nat.sqrt n) ≤ Nat.sqrt n := Nat.sqrt_le (Nat.sqrt n)
  have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  calc Nat.sqrt (Nat.sqrt n) ^ 4
      = (Nat.sqrt (Nat.sqrt n) * Nat.sqrt (Nat.sqrt n)) *
          (Nat.sqrt (Nat.sqrt n) * Nat.sqrt (Nat.sqrt n)) := by ring
    _ ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul h1 h1
    _ ≤ n := h2

/-- `n` is below the fourth power of the fourth root plus one. -/
theorem il_lt_succ_pow (n : ℕ) : n < (R n + 1) ^ 4 := by
  unfold R
  have h1 : Nat.sqrt (Nat.sqrt n) < Nat.sqrt (Nat.sqrt n) + 1 := Nat.lt_succ_self _
  have h2 := Nat.sqrt_lt.mp (Nat.sqrt_lt.mp h1)
  calc n < (Nat.sqrt (Nat.sqrt n) + 1) * (Nat.sqrt (Nat.sqrt n) + 1) *
        ((Nat.sqrt (Nat.sqrt n) + 1) * (Nat.sqrt (Nat.sqrt n) + 1)) := h2
    _ = (Nat.sqrt (Nat.sqrt n) + 1) ^ 4 := by ring

/-- The prime sum minus the local model at a reduced fraction is the shifted error polynomial of
the verified mean square bound: `spec n w` is the verified prime sum, `kern n` the verified
kernel, and the additive model of a unit class is the Moebius value over the totient. -/
theorem il_pointwise (n q a : ℕ) [NeZero q] (hcop : a.Coprime q) (t : ℝ) :
    ‖spec n w t - mdl n q a t‖ ^ 2 =
      ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff ((a : ℕ) : ZMod q))
        (t - (a : ℝ) / (q : ℝ))‖ ^ 2 := by
  have hunit : IsUnit ((a : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime a q).2 hcop
  have ha' : (a : ℝ) / (q : ℝ) + (t - (a : ℝ) / (q : ℝ)) = t := by ring
  rw [GoldbachGRHAnalytic.shifted_error_eq, GoldbachGRHWindow.additiveModel_eq_moebius _ hunit,
    GoldbachGRHKernel.kernel_eq_sum, ha']
  rfl

/-- The squared modulus of a finite Fourier series is continuous. -/
theorem il_poly_continuous (M : ℕ) (b : ℕ → ℂ) :
    Continuous (fun β : ℝ => ‖GoldbachWindow.poly M b β‖ ^ 2) := by
  unfold GoldbachWindow.poly GoldbachFourthMoment.phase
  fun_prop

/-- One reduced numerator and one interval inside the arc of radius `H / (q n)`: the mean square
is at most the sum over all residue classes of the arc integrals. -/
theorem il_core (B : ℝ) (n q a H : ℕ) [NeZero q] (x y : ℝ) (hcop : a.Coprime q) (hxy : x ≤ y)
    (hx : -(GoldbachGRHArcs.radius n H q) ≤ x - (a : ℝ) / (q : ℝ))
    (hy : y - (a : ℝ) / (q : ℝ) ≤ GoldbachGRHArcs.radius n H q)
    (hsum : (∑ b : ZMod q,
        ∫ β in (-(GoldbachGRHArcs.radius n H q))..(GoldbachGRHArcs.radius n H q),
          ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff b) β‖ ^ 2) ≤ B) :
    (∫ t in x..y, ‖spec n w t - mdl n q a t‖ ^ 2) ≤ B := by
  have hr : -(GoldbachGRHArcs.radius n H q) ≤ GoldbachGRHArcs.radius n H q := by linarith
  have h1 : (∫ t in x..y, ‖spec n w t - mdl n q a t‖ ^ 2) =
      ∫ t in x..y, ‖GoldbachWindow.poly (n + 1)
        (GoldbachGRHAnalytic.errorCoeff ((a : ℕ) : ZMod q)) (t - (a : ℝ) / (q : ℝ))‖ ^ 2 :=
    intervalIntegral.integral_congr (fun t _ => il_pointwise n q a hcop t)
  have h2 : (∫ t in x..y, ‖GoldbachWindow.poly (n + 1)
        (GoldbachGRHAnalytic.errorCoeff ((a : ℕ) : ZMod q)) (t - (a : ℝ) / (q : ℝ))‖ ^ 2) =
      ∫ β in (x - (a : ℝ) / (q : ℝ))..(y - (a : ℝ) / (q : ℝ)),
        ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff ((a : ℕ) : ZMod q)) β‖ ^ 2 :=
    intervalIntegral.integral_comp_sub_right
      (fun β : ℝ => ‖GoldbachWindow.poly (n + 1)
        (GoldbachGRHAnalytic.errorCoeff ((a : ℕ) : ZMod q)) β‖ ^ 2) ((a : ℝ) / (q : ℝ))
  have h3 : (∫ β in (x - (a : ℝ) / (q : ℝ))..(y - (a : ℝ) / (q : ℝ)),
        ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff ((a : ℕ) : ZMod q)) β‖ ^ 2) ≤
      ∫ β in (-(GoldbachGRHArcs.radius n H q))..(GoldbachGRHArcs.radius n H q),
        ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff ((a : ℕ) : ZMod q)) β‖ ^ 2 :=
    intervalIntegral.integral_mono_interval hx (by linarith) hy
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      ((il_poly_continuous _ _).intervalIntegrable _ _)
  have h4 : (∫ β in (-(GoldbachGRHArcs.radius n H q))..(GoldbachGRHArcs.radius n H q),
        ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff ((a : ℕ) : ZMod q)) β‖ ^ 2) ≤
      ∑ b : ZMod q,
        ∫ β in (-(GoldbachGRHArcs.radius n H q))..(GoldbachGRHArcs.radius n H q),
          ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff b) β‖ ^ 2 :=
    Finset.single_le_sum
      (f := fun b : ZMod q =>
        ∫ β in (-(GoldbachGRHArcs.radius n H q))..(GoldbachGRHArcs.radius n H q),
          ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff b) β‖ ^ 2)
      (fun b _ => intervalIntegral.integral_nonneg hr (fun _ _ => sq_nonneg _))
      (Finset.mem_univ ((a : ℕ) : ZMod q))
  linarith

/-- The radius `4 (R n + 1) ^ 3 / (q n)` lies in the range of the verified bound and covers the
window of radius `4 / (q (R n + 1))`. -/
theorem il_radius (n q : ℕ) (hn : 347892350976 ≤ n) (hq1 : 1 ≤ q) (hqR : q ≤ R n) :
    0 < GoldbachGRHArcs.radius n (4 * (R n + 1) ^ 3) q ∧
    GoldbachGRHArcs.radius n (4 * (R n + 1) ^ 3) q ≤ 1 / 24 ∧
    1 ≤ ((n + 1 : ℕ) : ℝ) * GoldbachGRHArcs.radius n (4 * (R n + 1) ^ 3) q ∧
    4 / ((q : ℝ) * ((R n : ℝ) + 1)) ≤ GoldbachGRHArcs.radius n (4 * (R n + 1) ^ 3) q := by
  have hR : 768 ≤ R n := by
    unfold R
    rw [Nat.le_sqrt, Nat.le_sqrt]
    omega
  have hρ : (768 : ℝ) ≤ (R n : ℝ) := by exact_mod_cast hR
  have hρ4 : (R n : ℝ) ^ 4 ≤ (n : ℝ) := by exact_mod_cast il_R_pow_le n
  have hν4 : (n : ℝ) ≤ ((R n : ℝ) + 1) ^ 4 := by exact_mod_cast (il_lt_succ_pow n).le
  have hκ1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hκρ : (q : ℝ) ≤ (R n : ℝ) := by exact_mod_cast hqR
  have hρ0 : (0 : ℝ) < (R n : ℝ) := by linarith
  have hρ1 : (0 : ℝ) < (R n : ℝ) + 1 := by linarith
  have hν0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (pow_pos hρ0 4) hρ4
  have hκ0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hκν : 0 < (q : ℝ) * (n : ℝ) := mul_pos hκ0 hν0
  have hcube0 : (0 : ℝ) < ((R n : ℝ) + 1) ^ 3 := pow_pos hρ1 3
  have hH : ((4 * (R n + 1) ^ 3 : ℕ) : ℝ) = 4 * ((R n : ℝ) + 1) ^ 3 := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hrad : GoldbachGRHArcs.radius n (4 * (R n + 1) ^ 3) q =
      4 * ((R n : ℝ) + 1) ^ 3 / ((q : ℝ) * (n : ℝ)) := by
    unfold GoldbachGRHArcs.radius
    rw [hH]
  have hcube : ((R n : ℝ) + 1) ^ 3 ≤ 8 * (R n : ℝ) ^ 3 := by
    have h1 : (R n : ℝ) + 1 ≤ 2 * (R n : ℝ) := by linarith
    calc ((R n : ℝ) + 1) ^ 3 ≤ (2 * (R n : ℝ)) ^ 3 := pow_le_pow_left₀ hρ1.le h1 3
      _ = 8 * (R n : ℝ) ^ 3 := by ring
  have h96 : 96 * ((R n : ℝ) + 1) ^ 3 ≤ (q : ℝ) * (n : ℝ) := by
    have h1 : 768 * (R n : ℝ) ^ 3 ≤ (R n : ℝ) * (R n : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hρ (pow_pos hρ0 3).le
    have h2 : (R n : ℝ) * (R n : ℝ) ^ 3 = (R n : ℝ) ^ 4 := by ring
    have h3 : 1 * (n : ℝ) ≤ (q : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hκ1 hν0.le
    linarith
  have hqH : (q : ℝ) ≤ 4 * ((R n : ℝ) + 1) ^ 3 := by
    have h1 : (R n : ℝ) + 1 ≤ ((R n : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  rw [hrad]
  refine ⟨div_pos (mul_pos (by norm_num) hcube0) hκν, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ hκν (by norm_num)]
    linarith
  · rw [Nat.cast_add_one, ← mul_div_assoc, le_div_iff₀ hκν]
    have h3 : (q : ℝ) * (n : ℝ) ≤ (4 * ((R n : ℝ) + 1) ^ 3) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hqH hν0.le
    have h4 : (4 * ((R n : ℝ) + 1) ^ 3) * (n : ℝ) ≤ ((n : ℝ) + 1) * (4 * ((R n : ℝ) + 1) ^ 3) := by
      have h5 : (0 : ℝ) ≤ 4 * ((R n : ℝ) + 1) ^ 3 := by linarith
      calc (4 * ((R n : ℝ) + 1) ^ 3) * (n : ℝ)
          ≤ (4 * ((R n : ℝ) + 1) ^ 3) * ((n : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) h5
        _ = ((n : ℝ) + 1) * (4 * ((R n : ℝ) + 1) ^ 3) := mul_comm _ _
    linarith
  · rw [div_le_div_iff₀ (mul_pos hκ0 hρ1) hκν]
    have h3 : (q : ℝ) * (n : ℝ) ≤ (q : ℝ) * ((R n : ℝ) + 1) ^ 4 :=
      mul_le_mul_of_nonneg_left hν4 hκ0.le
    have h4 : 4 * ((R n : ℝ) + 1) ^ 3 * ((q : ℝ) * ((R n : ℝ) + 1)) =
        4 * ((q : ℝ) * ((R n : ℝ) + 1) ^ 4) := by ring
    rw [h4]
    linarith

/-- Mean square of the prime sum minus its local model on an interval close to `a / q`. -/
theorem interval_l2 : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ (q a : ℕ) (x y : ℝ),
    1 ≤ q → q ≤ R n → a.Coprime q → x ≤ y →
    (∀ t ∈ Set.Icc x y, |t - (a : ℝ) / (q : ℝ)| ≤ 4 / ((q : ℝ) * ((R n : ℝ) + 1))) →
    (∫ t in x..y, ‖spec n w t - mdl n q a t‖ ^ 2) ≤
      C * ((R n : ℝ) + 1) ^ 3 * Real.log (n : ℝ) ^ 4 := by
  obtain ⟨C, hC, hfreq⟩ := SqrtBandGRH.per_denominator_energy_l2
  refine ⟨4 * C, by positivity, 347892350976, fun n hn q a x y hq1 hqR hcop hxy hclose => ?_⟩
  have hne : NeZero q := ⟨by omega⟩
  obtain ⟨hr0, hr24, hrn, hrad⟩ := il_radius n q hn hq1 hqR
  have hn2 : 2 ≤ n := by omega
  have hqn : q ≤ n := by
    have h1 := il_R_pow_le n
    have h2 : R n ≤ R n ^ 4 := Nat.le_self_pow (by norm_num) _
    omega
  have hsum := hfreq n q (4 * (R n + 1) ^ 3) hn2 hqn hr0 hr24 hrn
  have hxa := abs_le.mp ((hclose x ⟨le_refl x, hxy⟩).trans hrad)
  have hya := abs_le.mp ((hclose y ⟨hxy, le_refl y⟩).trans hrad)
  have hmain := il_core _ n q a (4 * (R n + 1) ^ 3) x y hcop hxy hxa.1 hya.2 hsum
  have hH : ((4 * (R n + 1) ^ 3 : ℕ) : ℝ) = 4 * ((R n : ℝ) + 1) ^ 3 := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rw [hH] at hmain
  calc (∫ t in x..y, ‖spec n w t - mdl n q a t‖ ^ 2)
      ≤ C * (4 * ((R n : ℝ) + 1) ^ 3) * Real.log (n : ℝ) ^ 4 := hmain
    _ = 4 * C * ((R n : ℝ) + 1) ^ 3 * Real.log (n : ℝ) ^ 4 := by ring

end
end Packet34

namespace Packet34
noncomputable section

/-- The fourth power of the fourth root is at most `n`. -/
theorem ctr_R_pow_le (n : ℕ) : R n ^ 4 ≤ n := by
  unfold R
  have h1 : Nat.sqrt (Nat.sqrt n) * Nat.sqrt (Nat.sqrt n) ≤ Nat.sqrt n := Nat.sqrt_le (Nat.sqrt n)
  have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  calc Nat.sqrt (Nat.sqrt n) ^ 4
      = (Nat.sqrt (Nat.sqrt n) * Nat.sqrt (Nat.sqrt n)) *
          (Nat.sqrt (Nat.sqrt n) * Nat.sqrt (Nat.sqrt n)) := by ring
    _ ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul h1 h1
    _ ≤ n := h2

/-- The fourth root is positive for positive `n`. -/
theorem ctr_R_pos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ R n := by
  unfold R
  rw [Nat.le_sqrt, Nat.le_sqrt]
  omega

/-- `n` is below `4 ^ (L n + 1)`. -/
theorem ctr_lt_four_pow (n : ℕ) : n < 4 ^ (L n + 1) := by
  have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : Nat.log 2 n + 1 ≤ 2 * (L n + 1) := by
    have h3 : Nat.log 2 n / 2 ≤ L n := le_max_right _ _
    omega
  calc n < 2 ^ (Nat.log 2 n + 1) := h1
    _ ≤ 2 ^ (2 * (L n + 1)) := Nat.pow_le_pow_right (by norm_num) h2
    _ = 4 ^ (L n + 1) := by
        rw [pow_mul]
        norm_num

/-- The square of the fourth root is below `2 ^ (L n + 1)`. -/
theorem ctr_R_sq_lt (n : ℕ) : R n ^ 2 < 2 ^ (L n + 1) := by
  have h1 := ctr_R_pow_le n
  have h2 := ctr_lt_four_pow n
  have h3 : (R n ^ 2) ^ 2 < (2 ^ (L n + 1)) ^ 2 := by
    calc (R n ^ 2) ^ 2 = R n ^ 4 := by ring
      _ ≤ n := h1
      _ < 4 ^ (L n + 1) := h2
      _ = (2 ^ (L n + 1)) ^ 2 := by
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h3

/-- The scale comparison: `q (R n + 1)` is at most four cell lengths inverted. -/
theorem ctr_scale (n q : ℕ) (hn : 1 ≤ n) (hq : q ≤ R n) :
    (q : ℝ) * ((R n : ℝ) + 1) ≤ (2 : ℝ) ^ (L n + 2) := by
  have h1 := ctr_R_sq_lt n
  have hR1 := ctr_R_pos n hn
  have h2 : q * (R n + 1) ≤ 2 ^ (L n + 2) := by
    have h3 : q * (R n + 1) ≤ R n * (R n + 1) := Nat.mul_le_mul_right _ hq
    have h4 : R n * (R n + 1) = R n ^ 2 + R n := by ring
    have h5 : R n ≤ R n ^ 2 := by
      calc R n = R n * 1 := (Nat.mul_one _).symm
        _ ≤ R n * R n := Nat.mul_le_mul_left _ hR1
        _ = R n ^ 2 := by ring
    have h6 : 2 ^ (L n + 2) = 2 * 2 ^ (L n + 1) := by ring
    omega
  exact_mod_cast h2

/-- Dirichlet approximation of a point of the open unit interval by a reduced fraction with
numerator between zero and the denominator. -/
theorem ctr_rat (ξ : ℝ) (h0 : 0 < ξ) (h1 : ξ < 1) (M : ℕ) (hM : 1 ≤ M) :
    ∃ q a : ℕ, 1 ≤ q ∧ q ≤ M ∧ a ≤ q ∧ a.Coprime q ∧
      |ξ - (a : ℝ) / (q : ℝ)| ≤ 1 / (((M : ℝ) + 1) * (q : ℝ)) := by
  obtain ⟨r, hr1, hr2⟩ := Real.exists_rat_abs_sub_le_and_den_le ξ (show 0 < M from hM)
  have hden : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hM' : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hcast : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
  rw [hcast] at hr1
  have hb : 1 / (((M : ℝ) + 1) * (r.den : ℝ)) ≤ 1 / (2 * (r.den : ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) hden.le
  have habs := abs_le.mp (hr1.trans hb)
  have e1 : (r.num : ℝ) / (r.den : ℝ) * (r.den : ℝ) = (r.num : ℝ) := div_mul_cancel₀ _ hden.ne'
  have e2 : 1 / (2 * (r.den : ℝ)) * (r.den : ℝ) = 1 / 2 := by
    field_simp
  have hnum_lo : (-1 : ℝ) < (r.num : ℝ) := by
    have h3 : ξ - 1 / (2 * (r.den : ℝ)) ≤ (r.num : ℝ) / (r.den : ℝ) := by linarith [habs.2]
    have h4 := mul_le_mul_of_nonneg_right h3 hden.le
    rw [e1, sub_mul, e2] at h4
    have h5 : 0 < ξ * (r.den : ℝ) := mul_pos h0 hden
    linarith
  have hnum_hi : (r.num : ℝ) < (r.den : ℝ) + 1 := by
    have h3 : (r.num : ℝ) / (r.den : ℝ) ≤ ξ + 1 / (2 * (r.den : ℝ)) := by linarith [habs.1]
    have h4 := mul_le_mul_of_nonneg_right h3 hden.le
    rw [e1, add_mul, e2] at h4
    have h5 : ξ * (r.den : ℝ) < 1 * (r.den : ℝ) := mul_lt_mul_of_pos_right h1 hden
    linarith
  have hnum0 : 0 ≤ r.num := by
    have h3 : (-1 : ℤ) < r.num := by exact_mod_cast hnum_lo
    omega
  have hnumd : r.num ≤ (r.den : ℤ) := by
    have h3 : r.num < (r.den : ℤ) + 1 := by exact_mod_cast hnum_hi
    omega
  have hto : ((r.num.toNat : ℕ) : ℤ) = r.num := Int.toNat_of_nonneg hnum0
  refine ⟨r.den, r.num.toNat, r.den_pos, hr2, ?_, ?_, ?_⟩
  · omega
  · have h := r.reduced
    have h3 : r.num.natAbs = r.num.toNat := by omega
    rw [h3] at h
    exact h
  · have hc : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
      have h3 : (((r.num.toNat : ℕ) : ℤ) : ℝ) = (r.num : ℝ) := by rw [hto]
      exact_mod_cast h3
    rw [hc]
    exact hr1

/-- Every cell of level `L n` lies close to a reduced fraction of height at most `R n`. -/
theorem centres : ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, k < 2 ^ L n → ∃ q a : ℕ,
    1 ≤ q ∧ q ≤ R n ∧ a ≤ q ∧ a.Coprime q ∧
      ∀ t ∈ J (L n) k, |t - (a : ℝ) / (q : ℝ)| ≤ 3 / ((q : ℝ) * ((R n : ℝ) + 1)) := by
  refine ⟨1, fun n hn k hk => ?_⟩
  have hR1 : 1 ≤ R n := ctr_R_pos n hn
  have hpow : (0 : ℝ) < (2 : ℝ) ^ L n := by positivity
  have hk' : (k : ℝ) + 1 ≤ (2 : ℝ) ^ L n := by exact_mod_cast hk
  have hξ0 : 0 < ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ L n := by positivity
  have hξ1 : ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ L n < 1 := by
    rw [div_lt_one hpow]
    linarith
  obtain ⟨q, a, hq1, hqR, haq, hcop, happ⟩ := ctr_rat _ hξ0 hξ1 (R n) hR1
  refine ⟨q, a, hq1, hqR, haq, hcop, fun t ht => ?_⟩
  rw [mem_J] at ht
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hR0 : (0 : ℝ) ≤ (R n : ℝ) := Nat.cast_nonneg _
  have hden : 0 < (q : ℝ) * ((R n : ℝ) + 1) := by positivity
  have hsc := ctr_scale n q hn hqR
  have e : 1 / (2 : ℝ) ^ (L n + 1) = (1 / 2) / (2 : ℝ) ^ L n := by
    rw [pow_succ]
    field_simp
  have hhalf : |t - ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ L n| ≤ 1 / (2 : ℝ) ^ (L n + 1) := by
    rw [abs_le, e]
    constructor
    · have h3 : ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ L n - (1 / 2) / (2 : ℝ) ^ L n =
          (k : ℝ) / (2 : ℝ) ^ L n := by ring
      linarith [ht.1]
    · have h3 : ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ L n + (1 / 2) / (2 : ℝ) ^ L n =
          ((k : ℝ) + 1) / (2 : ℝ) ^ L n := by ring
      linarith [ht.2]
  have h2 : 1 / (2 : ℝ) ^ (L n + 1) ≤ 2 / ((q : ℝ) * ((R n : ℝ) + 1)) := by
    rw [div_le_div_iff₀ (by positivity) hden]
    have h3 : (2 : ℝ) ^ (L n + 2) = 2 * (2 : ℝ) ^ (L n + 1) := by ring
    linarith
  have h3 : 1 / (((R n : ℝ) + 1) * (q : ℝ)) = 1 / ((q : ℝ) * ((R n : ℝ) + 1)) := by
    rw [mul_comm]
  have h4 : t - (a : ℝ) / (q : ℝ) = (t - ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ L n) +
      (((k : ℝ) + 1 / 2) / (2 : ℝ) ^ L n - (a : ℝ) / (q : ℝ)) := by ring
  calc |t - (a : ℝ) / (q : ℝ)|
      = |(t - ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ L n) +
          (((k : ℝ) + 1 / 2) / (2 : ℝ) ^ L n - (a : ℝ) / (q : ℝ))| := congrArg abs h4
    _ ≤ |t - ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ L n| +
          |((k : ℝ) + 1 / 2) / (2 : ℝ) ^ L n - (a : ℝ) / (q : ℝ)| := abs_add_le _ _
    _ ≤ 1 / (2 : ℝ) ^ (L n + 1) + 1 / (((R n : ℝ) + 1) * (q : ℝ)) := add_le_add hhalf happ
    _ ≤ 2 / ((q : ℝ) * ((R n : ℝ) + 1)) + 1 / ((q : ℝ) * ((R n : ℝ) + 1)) := by
        rw [h3]
        linarith
    _ = 3 / ((q : ℝ) * ((R n : ℝ) + 1)) := by ring

end
end Packet34

namespace Packet34
noncomputable section

/-- The trivial bound for the Dirichlet kernel. -/
theorem mg_kern_le (n : ℕ) (b : ℝ) : ‖kern n b‖ ≤ (n : ℝ) + 1 := by
  unfold kern
  calc ‖∑ k ∈ Finset.range (n + 1), ph ((k : ℝ) * b)‖
      ≤ ∑ k ∈ Finset.range (n + 1), ‖ph ((k : ℝ) * b)‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (n + 1), (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro k _
        unfold ph
        exact Complex.norm_exp_ofReal_mul_I _
    _ = (n : ℝ) + 1 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        push_cast
        ring

/-- For `|b| ≤ 1 / 2` the distance from `b` to the nearest integer is at least `|b|`. -/
theorem mg_round (b : ℝ) (hb : |b| ≤ 1 / 2) : |b| ≤ |b - (round b : ℝ)| := by
  by_cases h : round b = 0
  · rw [h, Int.cast_zero, sub_zero]
  · have h1 : (1 : ℝ) ≤ |(round b : ℝ)| := by
      have h0 : (1 : ℤ) ≤ |round b| := Int.one_le_abs h
      exact_mod_cast h0
    have h2 : |(round b : ℝ)| - |b| ≤ |(round b : ℝ) - b| :=
      abs_sub_abs_le_abs_sub (round b : ℝ) b
    rw [abs_sub_comm (round b : ℝ) b] at h2
    linarith

/-- The geometric sum bound for the Dirichlet kernel. -/
theorem mg_kern_inv (n : ℕ) (b : ℝ) (hb0 : 0 < |b|) (hb : |b| ≤ 1 / 2) :
    ‖kern n b‖ ≤ 1 / (2 * |b|) := by
  have hr : |b| ≤ |b - (round b : ℝ)| := mg_round b hb
  have hpos : 0 < |b - (round b : ℝ)| := lt_of_lt_of_le hb0 hr
  have h := goldbach_geometric_sum_le_inv_twice_round_distance b (n + 1) hpos
  have heq : kern n b = ∑ j ∈ Finset.range (n + 1),
      Complex.exp (((2 * Real.pi * (j : ℝ) * b : ℝ) : ℂ) * Complex.I) := by
    unfold kern ph
    apply Finset.sum_congr rfl
    intro k _
    have hk : (2 : ℝ) * Real.pi * ((k : ℝ) * b) = 2 * Real.pi * (k : ℝ) * b := by ring
    rw [hk]
  rw [heq]
  refine le_trans h ?_
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- The square of the Dirichlet kernel is below the Lorentzian majorant. -/
theorem mg_kern_sq (n : ℕ) (hn : 3 ≤ n) (b : ℝ) (hb : |b| ≤ 1 / 2) :
    ‖kern n b‖ ^ 2 ≤ 4 * (n : ℝ) ^ 2 / (1 + ((n : ℝ) * b) ^ 2) := by
  have hN : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk0 : 0 ≤ ‖kern n b‖ := norm_nonneg _
  have hk1 : ‖kern n b‖ ≤ (n : ℝ) + 1 := mg_kern_le n b
  have hden : (0 : ℝ) < 1 + ((n : ℝ) * b) ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  have hsq : ((n : ℝ) * b) ^ 2 = ((n : ℝ) * |b|) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs]
  rw [hsq]
  by_cases hcase : (n : ℝ) * |b| ≤ 1
  · have h0 : 0 ≤ (n : ℝ) * |b| := by positivity
    have h1 : ((n : ℝ) * |b|) ^ 2 ≤ 1 := by
      calc ((n : ℝ) * |b|) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ h0 hcase 2
        _ = 1 := by norm_num
    have h2 : ‖kern n b‖ ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hk0 hk1 2
    have h3 : ((n : ℝ) + 1) ^ 2 * (1 + 1) ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
    calc ‖kern n b‖ ^ 2 * (1 + ((n : ℝ) * |b|) ^ 2) ≤ ((n : ℝ) + 1) ^ 2 * (1 + 1) :=
          mul_le_mul h2 (by linarith) (by positivity) (by positivity)
      _ ≤ 4 * (n : ℝ) ^ 2 := h3
  · have hcase' : 1 < (n : ℝ) * |b| := not_le.mp hcase
    have hb0 : 0 < |b| := by
      by_contra hneg
      have hz : |b| = 0 := le_antisymm (not_lt.mp hneg) (abs_nonneg b)
      rw [hz, mul_zero] at hcase'
      linarith
    have hk2 : ‖kern n b‖ ≤ 1 / (2 * |b|) := mg_kern_inv n b hb0 hb
    have hk3 : ‖kern n b‖ * (2 * |b|) ≤ 1 := (le_div_iff₀ (by positivity)).mp hk2
    have hk4 : ‖kern n b‖ * |b| ≤ 1 / 2 := by linarith
    have hk5 : ‖kern n b‖ ≤ (n : ℝ) / 2 := by
      by_contra hneg
      have hlt : (n : ℝ) / 2 < ‖kern n b‖ := not_le.mp hneg
      have h5 : (n : ℝ) / 2 * (2 * |b|) < ‖kern n b‖ * (2 * |b|) :=
        mul_lt_mul_of_pos_right hlt (by positivity)
      have h6 : (n : ℝ) / 2 * (2 * |b|) = (n : ℝ) * |b| := by ring
      rw [h6] at h5
      linarith
    have h6 : ‖kern n b‖ ^ 2 ≤ ((n : ℝ) / 2) ^ 2 := pow_le_pow_left₀ hk0 hk5 2
    have h7 : (‖kern n b‖ * |b|) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hk4 2
    have h8 : ‖kern n b‖ ^ 2 * (1 + ((n : ℝ) * |b|) ^ 2) =
        ‖kern n b‖ ^ 2 + (n : ℝ) ^ 2 * (‖kern n b‖ * |b|) ^ 2 := by ring
    have h9 : (n : ℝ) ^ 2 * (‖kern n b‖ * |b|) ^ 2 ≤ (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left h7 (by positivity)
    have h10 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
    have h11 : ((n : ℝ) / 2) ^ 2 + (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
      have h12 : ((n : ℝ) / 2) ^ 2 + (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 = (n : ℝ) ^ 2 / 2 := by ring
      rw [h12]
      linarith
    rw [h8]
    linarith

/-- For denominators up to `Q ^ 2` the squared local model is below the verified majorant. -/
theorem model_le_G : ∃ N : ℕ, ∀ n ≥ N, ∀ q a : ℕ, 1 ≤ q → q ≤ (Q n) ^ 2 → a ≤ q →
    a.Coprime q → ∀ t : ℝ, |t - (a : ℝ) / (q : ℝ)| ≤ 1 / 2 → ‖mdl n q a t‖ ^ 2 ≤ G n t := by
  refine ⟨3, fun n hn q a hq1 hqQ haq hcop t ht => ?_⟩
  have hφ : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
  have hkern := mg_kern_sq n hn (t - (a : ℝ) / (q : ℝ)) ht
  have hden : (0 : ℝ) < 1 + ((n : ℝ) * (t - (a : ℝ) / (q : ℝ))) ^ 2 := by positivity
  have hmu : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ^ 2 ≤ 1 := by
    have h1 : |(ArithmeticFunction.moebius q : ℤ)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
    have h2 : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast h1
    calc |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ^ 2 ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h2 2
      _ = 1 := by norm_num
  have hterm : ‖mdl n q a t‖ ^ 2 ≤
      4 * (n : ℝ) ^ 2 /
        ((Nat.totient q : ℝ) ^ 2 * (1 + ((n : ℝ) * (t - (a : ℝ) / (q : ℝ))) ^ 2)) := by
    unfold mdl
    rw [norm_mul, norm_div, Complex.norm_intCast, Complex.norm_natCast, mul_pow, div_pow]
    calc |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ^ 2 / (Nat.totient q : ℝ) ^ 2 *
          ‖kern n (t - (a : ℝ) / (q : ℝ))‖ ^ 2
        ≤ 1 / (Nat.totient q : ℝ) ^ 2 *
          (4 * (n : ℝ) ^ 2 / (1 + ((n : ℝ) * (t - (a : ℝ) / (q : ℝ))) ^ 2)) :=
          mul_le_mul (div_le_div_of_nonneg_right hmu (by positivity)) hkern (by positivity)
            (by positivity)
      _ = 4 * (n : ℝ) ^ 2 /
          ((Nat.totient q : ℝ) ^ 2 * (1 + ((n : ℝ) * (t - (a : ℝ) / (q : ℝ))) ^ 2)) := by
          field_simp
  refine le_trans hterm ?_
  unfold G
  have hqmem : q ∈ Finset.Icc 1 ((Q n) ^ 2) := Finset.mem_Icc.mpr ⟨hq1, hqQ⟩
  have hamem : a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcop⟩
  have hinner := Finset.single_le_sum (f := fun a : ℕ => 4 * (n : ℝ) ^ 2 /
      ((Nat.totient q : ℝ) ^ 2 * (1 + ((n : ℝ) * (t - (a : ℝ) / (q : ℝ))) ^ 2)))
    (fun a _ => by positivity) hamem
  have houter := Finset.single_le_sum (f := fun q : ℕ =>
      ∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q), 4 * (n : ℝ) ^ 2 /
        ((Nat.totient q : ℝ) ^ 2 * (1 + ((n : ℝ) * (t - (a : ℝ) / (q : ℝ))) ^ 2)))
    (fun q _ => Finset.sum_nonneg (fun a _ => by positivity)) hqmem
  exact le_trans hinner houter

end
end Packet34

namespace Packet34
noncomputable section

/-- A packet of `w` blocks of length `l` is the sum of the dilated packets of its blocks. -/
theorem wp_block (w l : ℕ) (t : ℝ) :
    P (w * l) t = ∑ i ∈ Finset.range w, P l ((2 : ℝ) ^ (i * l) * t) := by
  induction w with
  | zero =>
    rw [Nat.zero_mul, Finset.range_zero, Finset.sum_empty]
    unfold P
    rw [Finset.range_zero, Finset.sum_empty]
  | succ w ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h : (w + 1) * l = w * l + l := by ring
    rw [h]
    have h2 : P (w * l + l) t = P (w * l) t + ∑ j ∈ Finset.range l,
        Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (w * l + j + (1 : ℕ)) * t) := by
      unfold P
      exact Finset.sum_range_add _ _ _
    rw [h2]
    have h3 : (∑ j ∈ Finset.range l,
        Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (w * l + j + (1 : ℕ)) * t)) =
        P l ((2 : ℝ) ^ (w * l) * t) := by
      unfold P
      apply Finset.sum_congr rfl
      intro j _
      have h4 : (2 : ℝ) * Real.pi * (2 : ℝ) ^ (w * l + j + (1 : ℕ)) * t =
          (2 : ℝ) * Real.pi * (2 : ℝ) ^ (j + (1 : ℕ)) * ((2 : ℝ) ^ (w * l) * t) := by
        rw [show w * l + j + 1 = (j + 1) + w * l by ring, pow_add]
        ring
      rw [h4]
    rw [h3]

/-- Each further cosine adds at most one. -/
theorem wp_tail (a r : ℕ) (t : ℝ) : P (a + r) t ≤ P a t + (r : ℝ) := by
  unfold P
  rw [Finset.sum_range_add]
  have h1 := Finset.sum_le_card_nsmul (Finset.range r)
    (fun x => Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (a + x + (1 : ℕ)) * t)) 1
    (fun x _ => Real.cos_le_one _)
  rw [Finset.card_range, nsmul_eq_mul, mul_one] at h1
  linarith

/-- If a long packet is large, one of its windows of length `l` is large. -/
theorem window_pigeon (M l : ℕ) (θ t : ℝ) (hl : 1 ≤ l) (h8 : 8 * l ≤ M) (hM : 1200 ≤ M)
    (hθ : (3 / 4 : ℝ) * (M : ℝ) - 15 ≤ θ) (ht : θ < P M t) :
    ∃ i : ℕ, i < M / l ∧ (7 / 10 : ℝ) * (l : ℝ) < P l ((2 : ℝ) ^ (i * l) * t) := by
  by_contra hcon
  have hall : ∀ i ∈ Finset.range (M / l),
      P l ((2 : ℝ) ^ (i * l) * t) ≤ (7 / 10 : ℝ) * (l : ℝ) := by
    intro i hi
    by_contra hlt
    exact hcon ⟨i, Finset.mem_range.mp hi, not_le.mp hlt⟩
  have hdm : (M / l) * l + M % l = M := by
    rw [mul_comm]
    exact Nat.div_add_mod M l
  have hr : M % l < l := Nat.mod_lt _ (by omega)
  have h1 : P M t ≤ P ((M / l) * l) t + ((M % l : ℕ) : ℝ) := by
    have h := wp_tail ((M / l) * l) (M % l) t
    rwa [hdm] at h
  have h2 : P ((M / l) * l) t ≤ ((M / l : ℕ) : ℝ) * ((7 / 10 : ℝ) * (l : ℝ)) := by
    rw [wp_block]
    have h := Finset.sum_le_card_nsmul _ _ _ hall
    rwa [Finset.card_range, nsmul_eq_mul] at h
  have hdmR : ((M / l : ℕ) : ℝ) * (l : ℝ) + ((M % l : ℕ) : ℝ) = (M : ℝ) := by
    exact_mod_cast hdm
  have hrR : ((M % l : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast hr.le
  have h8R : 8 * (l : ℝ) ≤ (M : ℝ) := by exact_mod_cast h8
  have hMR : (1200 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  nlinarith

end
end Packet34

namespace Packet34
noncomputable section

/-- Naturals `b` with the same value of `b * 2 ^ m / q` number at most `(q - 1) / 2 ^ m + 1`. -/
theorem gc_fibre (q m k : ℕ) (hq : 1 ≤ q) (T : Finset ℕ)
    (hT : ∀ b ∈ T, b * 2 ^ m / q = k) : T.card ≤ (q - 1) / 2 ^ m + 1 := by
  rcases T.eq_empty_or_nonempty with h0 | hne
  · rw [h0, Finset.card_empty]
    exact Nat.zero_le _
  · obtain ⟨b0, hb0def⟩ : ∃ b0 : ℕ, b0 = T.min' hne := ⟨_, rfl⟩
    have hb0 : b0 ∈ T := by
      rw [hb0def]
      exact T.min'_mem hne
    have hpow : 0 < 2 ^ m := Nat.two_pow_pos m
    have l0 : k * q ≤ b0 * 2 ^ m := by
      rw [← hT b0 hb0]
      exact Nat.div_mul_le_self _ _
    have hsub : T ⊆ Finset.Icc b0 (b0 + (q - 1) / 2 ^ m) := by
      intro b hb
      have hle : b0 ≤ b := by
        rw [hb0def]
        exact T.min'_le b hb
      have u1 : b * 2 ^ m < k * q + q := by
        have h := Nat.lt_div_mul_add (a := b * 2 ^ m) (b := q) hq
        rw [hT b hb] at h
        exact h
      have hd : (b - b0) * 2 ^ m ≤ q - 1 := by
        rw [Nat.sub_mul]
        omega
      have hd2 : b - b0 ≤ (q - 1) / 2 ^ m := (Nat.le_div_iff_mul_le hpow).mpr hd
      rw [Finset.mem_Icc]
      omega
    calc T.card ≤ (Finset.Icc b0 (b0 + (q - 1) / 2 ^ m)).card := Finset.card_le_card hsub
      _ = (q - 1) / 2 ^ m + 1 := by
          rw [Nat.card_Icc, Nat.add_assoc, Nat.add_sub_cancel_left]

/-- A grid point on which the packet exceeds `c` lies in a hit cell. -/
theorem gc_maps (q m : ℕ) (c : ℝ) (hq : 1 ≤ q) (b : ℕ) (hbq : b < q)
    (hcb : c < P m ((b : ℝ) / (q : ℝ))) : b * 2 ^ m / q ∈ hit m c := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [mem_hit]
  refine ⟨?_, (b : ℝ) / (q : ℝ), ?_, hcb⟩
  · rw [Nat.div_lt_iff_lt_mul hq]
    calc b * 2 ^ m < q * 2 ^ m := Nat.mul_lt_mul_of_pos_right hbq (Nat.two_pow_pos m)
      _ = 2 ^ m * q := Nat.mul_comm _ _
  · rw [mem_J]
    have hlow : ((b * 2 ^ m / q * q : ℕ) : ℝ) ≤ ((b * 2 ^ m : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (b * 2 ^ m) q
    have hupp : ((b * 2 ^ m : ℕ) : ℝ) ≤ ((b * 2 ^ m / q * q + q : ℕ) : ℝ) := by
      exact_mod_cast (Nat.lt_div_mul_add (a := b * 2 ^ m) (b := q) hq).le
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hlow
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hupp
    constructor
    · rw [div_le_div_iff₀ hpow hqpos]
      exact hlow
    · rw [div_le_div_iff₀ hqpos hpow]
      linarith

/-- Points of the grid of mesh `1 / q` on which the packet exceeds `c`. -/
theorem grid_count (q m : ℕ) (c : ℝ) (hq : 1 ≤ q) (S : Finset ℕ)
    (hS : ∀ b ∈ S, b < q ∧ c < P m ((b : ℝ) / (q : ℝ))) :
    (S.card : ℝ) ≤ ((q : ℝ) / (2 : ℝ) ^ m + 1) * ((hit m c).card : ℝ) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h1 : S.card ≤ ((q - 1) / 2 ^ m + 1) *
      (Finset.image (fun b : ℕ => b * 2 ^ m / q) S).card :=
    Finset.card_le_mul_card_image (f := fun b : ℕ => b * 2 ^ m / q) S ((q - 1) / 2 ^ m + 1)
      (fun k _ => gc_fibre q m k hq _ (fun b hb => (Finset.mem_filter.mp hb).2))
  have h2 : (Finset.image (fun b : ℕ => b * 2 ^ m / q) S).card ≤ (hit m c).card := by
    apply Finset.card_le_card
    intro k hk
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
    exact gc_maps q m c hq b (hS b hb).1 (hS b hb).2
  have h3 : S.card ≤ ((q - 1) / 2 ^ m + 1) * (hit m c).card :=
    le_trans h1 (Nat.mul_le_mul_left _ h2)
  have h4 : (((q - 1) / 2 ^ m + 1 : ℕ) : ℝ) ≤ (q : ℝ) / (2 : ℝ) ^ m + 1 := by
    have h5 : (((q - 1) / 2 ^ m : ℕ) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) / ((2 ^ m : ℕ) : ℝ) :=
      Nat.cast_div_le
    have h6 : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
    have h7 : ((q - 1 : ℕ) : ℝ) / ((2 ^ m : ℕ) : ℝ) ≤ (q : ℝ) / (2 : ℝ) ^ m := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact div_le_div_of_nonneg_right h6 hpow.le
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have h8 : (S.card : ℝ) ≤ (((q - 1) / 2 ^ m + 1 : ℕ) : ℝ) * ((hit m c).card : ℝ) := by
    exact_mod_cast h3
  exact le_trans h8 (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _))

end
end Packet34

namespace Packet34
noncomputable section

/-- The harmonic sum over one fibre of the binary logarithm is at most one. -/
theorem dh_fibre (A B j : ℕ) (hA : 1 ≤ A) (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) :
    (∑ q ∈ (Finset.Ioc A B).filter (fun q => Nat.log 2 q = j), g (Nat.log 2 q) / (q : ℝ)) ≤
      g j := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have h1 : (∑ q ∈ (Finset.Ioc A B).filter (fun q => Nat.log 2 q = j),
      g (Nat.log 2 q) / (q : ℝ)) ≤
      ∑ q ∈ (Finset.Ioc A B).filter (fun q => Nat.log 2 q = j), g j / (2 : ℝ) ^ j := by
    apply Finset.sum_le_sum
    intro q hq
    rw [Finset.mem_filter, Finset.mem_Ioc] at hq
    obtain ⟨⟨hqA, _⟩, hlog⟩ := hq
    have hq0 : q ≠ 0 := by omega
    have h2 : 2 ^ j ≤ q := by
      rw [← hlog]
      exact Nat.pow_log_le_self 2 hq0
    have h2' : (2 : ℝ) ^ j ≤ (q : ℝ) := by exact_mod_cast h2
    rw [hlog]
    exact div_le_div_of_nonneg_left (hg j) hpow h2'
  have h3 : (Finset.Ioc A B).filter (fun q => Nat.log 2 q = j) ⊆
      Finset.Ico (2 ^ j) (2 ^ (j + 1)) := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_Ioc] at hq
    obtain ⟨⟨hqA, _⟩, hlog⟩ := hq
    have hq0 : q ≠ 0 := by omega
    rw [Finset.mem_Ico]
    constructor
    · rw [← hlog]
      exact Nat.pow_log_le_self 2 hq0
    · rw [← hlog]
      exact Nat.lt_pow_succ_log_self (by norm_num) q
  have h4 : (∑ q ∈ (Finset.Ioc A B).filter (fun q => Nat.log 2 q = j), g j / (2 : ℝ) ^ j) ≤
      ∑ q ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), g j / (2 : ℝ) ^ j :=
    Finset.sum_le_sum_of_subset_of_nonneg h3 (fun _ _ _ => div_nonneg (hg j) hpow.le)
  have h5 : (∑ q ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), g j / (2 : ℝ) ^ j) = g j := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have h6 : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by
      rw [pow_succ]
      omega
    rw [h6]
    push_cast
    field_simp
  linarith

/-- A harmonic sum of a function of the binary logarithm, summed over dyadic blocks. -/
theorem dyadic_harmonic (A B : ℕ) (hA : 1 ≤ A) (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) :
    (∑ q ∈ Finset.Ioc A B, g (Nat.log 2 q) / (q : ℝ)) ≤
      ∑ j ∈ Finset.Icc (Nat.log 2 A) (Nat.log 2 B), g j := by
  have hmaps : ∀ q ∈ Finset.Ioc A B,
      Nat.log 2 q ∈ Finset.Icc (Nat.log 2 A) (Nat.log 2 B) := by
    intro q hq
    rw [Finset.mem_Ioc] at hq
    rw [Finset.mem_Icc]
    exact ⟨Nat.log_mono_right hq.1.le, Nat.log_mono_right hq.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun q => g (Nat.log 2 q) / (q : ℝ))]
  apply Finset.sum_le_sum
  intro j _
  exact dh_fibre A B j hA g hg

end
end Packet34

namespace Packet34
noncomputable section

/-- A square times a geometric factor is dominated by a slightly slower geometric sequence. -/
theorem cl_poly_geo : ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ,
    ((j : ℝ) + 1) ^ 2 * (4 / 5 : ℝ) ^ j ≤ K * (41 / 50 : ℝ) ^ j := by
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := (40 / 41 : ℝ))
    (by rw [abs_of_pos (by norm_num)]; norm_num)
  obtain ⟨K0, hK0⟩ := ht.bddAbove_range
  have hK : ∀ j : ℕ, (j : ℝ) ^ 2 * (40 / 41 : ℝ) ^ j ≤ K0 := fun j => hK0 ⟨j, rfl⟩
  have hK00 : 0 ≤ K0 := by
    have h := hK 0
    simpa using h
  refine ⟨4 * K0 + 1, by linarith, fun j => ?_⟩
  have hsplit : (4 / 5 : ℝ) ^ j = (40 / 41 : ℝ) ^ j * (41 / 50 : ℝ) ^ j := by
    rw [← mul_pow]
    norm_num
  rw [hsplit, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rcases Nat.eq_zero_or_pos j with hj | hj
  · rw [hj]
    norm_num
    linarith
  · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have h1 : ((j : ℝ) + 1) ^ 2 ≤ 4 * (j : ℝ) ^ 2 := by nlinarith
    have h2 : (0 : ℝ) ≤ (40 / 41 : ℝ) ^ j := by positivity
    calc ((j : ℝ) + 1) ^ 2 * (40 / 41 : ℝ) ^ j
        ≤ 4 * (j : ℝ) ^ 2 * (40 / 41 : ℝ) ^ j := mul_le_mul_of_nonneg_right h1 h2
      _ = 4 * ((j : ℝ) ^ 2 * (40 / 41 : ℝ) ^ j) := by ring
      _ ≤ 4 * K0 + 1 := by linarith [hK j]

theorem cl_geo (m : ℕ) :
    (∑ i ∈ Finset.range m, (41 / 50 : ℝ) ^ i) = (50 / 9) * (1 - (41 / 50 : ℝ) ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem cl_geo_Icc (a b : ℕ) :
    (∑ j ∈ Finset.Icc a b, (41 / 50 : ℝ) ^ j) ≤ (50 / 9) * (41 / 50 : ℝ) ^ a := by
  have hsub : Finset.Icc a b ⊆ Finset.Ico a (a + (b + 1)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_Ico]
    omega
  have h1 : (∑ j ∈ Finset.Icc a b, (41 / 50 : ℝ) ^ j) ≤
      ∑ j ∈ Finset.Ico a (a + (b + 1)), (41 / 50 : ℝ) ^ j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h2 : (∑ j ∈ Finset.Ico a (a + (b + 1)), (41 / 50 : ℝ) ^ j) =
      (41 / 50 : ℝ) ^ a * ∑ k ∈ Finset.range (b + 1), (41 / 50 : ℝ) ^ k := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_add]
  rw [h2, cl_geo] at h1
  have h3 : (0 : ℝ) ≤ (41 / 50 : ℝ) ^ (b + 1) := by positivity
  have h4 : (0 : ℝ) ≤ (41 / 50 : ℝ) ^ a := by positivity
  nlinarith

theorem cl_logR (n : ℕ) : Nat.log 2 (R n) ≤ L n := by
  have hR4 : (R n) ^ 4 ≤ n := by
    unfold R
    have h1 := Nat.sqrt_le' (Nat.sqrt n)
    have h2 := Nat.sqrt_le' n
    calc (Nat.sqrt (Nat.sqrt n)) ^ 4 = ((Nat.sqrt (Nat.sqrt n)) ^ 2) ^ 2 := by ring
      _ ≤ (Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ n := h2
  by_cases hR0 : R n = 0
  · rw [hR0]
    simp
  · have hp : 2 ^ (Nat.log 2 (R n)) ≤ R n := Nat.pow_log_le_self 2 hR0
    have h4 : 2 ^ (4 * Nat.log 2 (R n)) ≤ n := by
      calc 2 ^ (4 * Nat.log 2 (R n)) = (2 ^ (Nat.log 2 (R n))) ^ 4 := by
            rw [← pow_mul, mul_comm]
        _ ≤ (R n) ^ 4 := Nat.pow_le_pow_left hp 4
        _ ≤ n := hR4
    have h5 : 4 * Nat.log 2 (R n) ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) h4
    have h6 : Nat.log 2 (R n) ≤ Nat.log 2 n / 2 := by omega
    unfold L
    exact le_trans h6 (le_max_right _ _)

theorem cl_logQ (n : ℕ) (hn : 16 ≤ n) :
    4 * Nat.log 2 (L n) + 4 ≤ Nat.log 2 ((Q n) ^ 2) := by
  have ha : 4 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hL : L n = Nat.log 2 n / 2 := by
    unfold L
    exact max_eq_right (by omega)
  have hL0 : L n ≠ 0 := by
    rw [hL]
    omega
  have h1 : 2 ^ (Nat.log 2 (L n)) ≤ L n := Nat.pow_log_le_self 2 hL0
  have h2 : 2 * L n ≤ Nat.log 2 (n + 2) := by
    have h : Nat.log 2 n ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by omega)
    rw [hL]
    omega
  have h3 : 2 ^ (Nat.log 2 (L n) + 1) ≤ Nat.log 2 (n + 2) := by
    rw [pow_succ]
    omega
  have h4 : 2 ^ (4 * Nat.log 2 (L n) + 4) ≤ (Q n) ^ 2 := by
    unfold Q
    calc 2 ^ (4 * Nat.log 2 (L n) + 4) = ((2 ^ (Nat.log 2 (L n) + 1)) ^ 2) ^ 2 := by
          rw [← pow_mul, ← pow_mul]
          congr 1
          ring
      _ ≤ ((Nat.log 2 (n + 2)) ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left h3 2) 2
  exact Nat.le_log_of_pow_le (by norm_num) h4

theorem cl_L_ge (X n : ℕ) (hn : 2 ^ (2 * X) ≤ n) : X ≤ L n := by
  have h := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hn
  unfold L
  exact le_trans (by omega) (le_max_right _ _)

/-- The dyadic majorant of the centre count tends to zero. -/
theorem cc_limit (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N,
    (∑ j ∈ Finset.Icc (Nat.log 2 ((Q n) ^ 2)) (Nat.log 2 (R n)),
      C * (L n : ℝ) * (((4 / 5 : ℝ) ^ j + (4 / 5 : ℝ) ^ (L n / 8)) * ((j : ℝ) + 1) ^ 2)) ≤ ε := by
  obtain ⟨K, hK0, hK⟩ := cl_poly_geo
  have hu : Filter.Tendsto (fun lam : ℕ => (2 * (41 / 50 : ℝ) ^ 4) ^ lam) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hv : Filter.Tendsto (fun M : ℕ => (M : ℝ) ^ 4 * (4 / 5 : ℝ) ^ M) Filter.atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 (by rw [abs_of_pos (by norm_num)]; norm_num)
  have he1 : 0 < ε / (2 * (C * K * (100 / 9))) := by positivity
  have he2 : 0 < ε / (2 * (C * 65536)) := by positivity
  obtain ⟨lam0, hlam0⟩ := Filter.eventually_atTop.mp (hu.eventually_lt_const he1)
  obtain ⟨M0, hM0⟩ := Filter.eventually_atTop.mp (hv.eventually_lt_const he2)
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = 2 ^ lam0 := ⟨_, rfl⟩
  refine ⟨2 ^ (2 * (X + 8 * M0 + 16)), fun n hn => ?_⟩
  have hLbig : X + 8 * M0 + 16 ≤ L n := cl_L_ge _ n hn
  have hn16 : 16 ≤ n := by
    have h : 2 ^ 4 ≤ 2 ^ (2 * (X + 8 * M0 + 16)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans (by norm_num) (le_trans h hn)
  have hj0 : 4 * Nat.log 2 (L n) + 4 ≤ Nat.log 2 ((Q n) ^ 2) := cl_logQ n hn16
  have hj1 : Nat.log 2 (R n) ≤ L n := cl_logR n
  have hlam : lam0 ≤ Nat.log 2 (L n) :=
    Nat.le_log_of_pow_le (by norm_num) (by rw [← hX]; omega)
  have hM : M0 ≤ L n / 8 := by omega
  have hLlt : L n < 2 ^ (Nat.log 2 (L n) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hu' := hlam0 (Nat.log 2 (L n)) hlam
  have hv' := hM0 (L n / 8) hM
  have hLn0 : (0 : ℝ) ≤ (L n : ℝ) := Nat.cast_nonneg _
  have hsplit : (∑ j ∈ Finset.Icc (Nat.log 2 ((Q n) ^ 2)) (Nat.log 2 (R n)),
      C * (L n : ℝ) * (((4 / 5 : ℝ) ^ j + (4 / 5 : ℝ) ^ (L n / 8)) * ((j : ℝ) + 1) ^ 2)) =
      C * (L n : ℝ) * (∑ j ∈ Finset.Icc (Nat.log 2 ((Q n) ^ 2)) (Nat.log 2 (R n)),
        ((j : ℝ) + 1) ^ 2 * (4 / 5 : ℝ) ^ j) +
      C * (L n : ℝ) * (4 / 5 : ℝ) ^ (L n / 8) *
        (∑ j ∈ Finset.Icc (Nat.log 2 ((Q n) ^ 2)) (Nat.log 2 (R n)), ((j : ℝ) + 1) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  -- first sum
  have hp1 : (∑ j ∈ Finset.Icc (Nat.log 2 ((Q n) ^ 2)) (Nat.log 2 (R n)),
      ((j : ℝ) + 1) ^ 2 * (4 / 5 : ℝ) ^ j) ≤
      K * ((50 / 9) * ((41 / 50 : ℝ) ^ 4) ^ (Nat.log 2 (L n))) := by
    have hpow1 : (41 / 50 : ℝ) ^ (Nat.log 2 ((Q n) ^ 2)) ≤
        ((41 / 50 : ℝ) ^ 4) ^ (Nat.log 2 (L n)) := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc (∑ j ∈ Finset.Icc (Nat.log 2 ((Q n) ^ 2)) (Nat.log 2 (R n)),
          ((j : ℝ) + 1) ^ 2 * (4 / 5 : ℝ) ^ j)
        ≤ ∑ j ∈ Finset.Icc (Nat.log 2 ((Q n) ^ 2)) (Nat.log 2 (R n)), K * (41 / 50 : ℝ) ^ j :=
          Finset.sum_le_sum (fun j _ => hK j)
      _ = K * ∑ j ∈ Finset.Icc (Nat.log 2 ((Q n) ^ 2)) (Nat.log 2 (R n)), (41 / 50 : ℝ) ^ j := by
          rw [Finset.mul_sum]
      _ ≤ K * ((50 / 9) * (41 / 50 : ℝ) ^ (Nat.log 2 ((Q n) ^ 2))) :=
          mul_le_mul_of_nonneg_left (cl_geo_Icc _ _) hK0.le
      _ ≤ K * ((50 / 9) * ((41 / 50 : ℝ) ^ 4) ^ (Nat.log 2 (L n))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow1 (by norm_num)) hK0.le
  have hLr : (L n : ℝ) ≤ 2 * (2 : ℝ) ^ (Nat.log 2 (L n)) := by
    have h : (L n : ℝ) < ((2 ^ (Nat.log 2 (L n) + 1) : ℕ) : ℝ) := by exact_mod_cast hLlt
    push_cast at h
    rw [pow_succ] at h
    linarith
  have hs1 : (0 : ℝ) ≤ ∑ j ∈ Finset.Icc (Nat.log 2 ((Q n) ^ 2)) (Nat.log 2 (R n)),
      ((j : ℝ) + 1) ^ 2 * (4 / 5 : ℝ) ^ j := Finset.sum_nonneg (fun j _ => by positivity)
  have hfirst : C * (L n : ℝ) * (∑ j ∈ Finset.Icc (Nat.log 2 ((Q n) ^ 2)) (Nat.log 2 (R n)),
      ((j : ℝ) + 1) ^ 2 * (4 / 5 : ℝ) ^ j) ≤ ε / 2 := by
    calc C * (L n : ℝ) * (∑ j ∈ Finset.Icc (Nat.log 2 ((Q n) ^ 2)) (Nat.log 2 (R n)),
          ((j : ℝ) + 1) ^ 2 * (4 / 5 : ℝ) ^ j)
        ≤ C * (2 * (2 : ℝ) ^ (Nat.log 2 (L n))) *
            (K * ((50 / 9) * ((41 / 50 : ℝ) ^ 4) ^ (Nat.log 2 (L n)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hLr hC.le) hp1 hs1 (by positivity)
      _ = (C * K * (100 / 9)) * (2 * (41 / 50 : ℝ) ^ 4) ^ (Nat.log 2 (L n)) := by
          rw [mul_pow]
          ring
      _ ≤ (C * K * (100 / 9)) * (ε / (2 * (C * K * (100 / 9)))) :=
          mul_le_mul_of_nonneg_left hu'.le (by positivity)
      _ = ε / 2 := by
          field_simp
  -- second sum
  have hp2 : (∑ j ∈ Finset.Icc (Nat.log 2 ((Q n) ^ 2)) (Nat.log 2 (R n)), ((j : ℝ) + 1) ^ 2) ≤
      ((L n : ℝ) + 1) ^ 3 := by
    have h1 : ∀ j ∈ Finset.Icc (Nat.log 2 ((Q n) ^ 2)) (Nat.log 2 (R n)),
        ((j : ℝ) + 1) ^ 2 ≤ ((L n : ℝ) + 1) ^ 2 := by
      intro j hj
      have h : j ≤ L n := le_trans (Finset.mem_Icc.mp hj).2 hj1
      have h' : (j : ℝ) ≤ (L n : ℝ) := by exact_mod_cast h
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 := Finset.sum_le_card_nsmul _ _ _ h1
    rw [nsmul_eq_mul] at h2
    have hcard : ((Finset.Icc (Nat.log 2 ((Q n) ^ 2)) (Nat.log 2 (R n))).card : ℝ) ≤
        (L n : ℝ) + 1 := by
      rw [Nat.card_Icc]
      have h : Nat.log 2 (R n) + 1 - Nat.log 2 ((Q n) ^ 2) ≤ L n + 1 := by omega
      exact_mod_cast h
    calc (∑ j ∈ Finset.Icc (Nat.log 2 ((Q n) ^ 2)) (Nat.log 2 (R n)), ((j : ℝ) + 1) ^ 2)
        ≤ ((Finset.Icc (Nat.log 2 ((Q n) ^ 2)) (Nat.log 2 (R n))).card : ℝ) *
            ((L n : ℝ) + 1) ^ 2 := h2
      _ ≤ ((L n : ℝ) + 1) * ((L n : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((L n : ℝ) + 1) ^ 3 := by ring
  have hL8 : (L n : ℝ) + 1 ≤ 16 * ((L n / 8 : ℕ) : ℝ) := by
    have h : L n + 1 ≤ 16 * (L n / 8) := by omega
    exact_mod_cast h
  have hsecond : C * (L n : ℝ) * (4 / 5 : ℝ) ^ (L n / 8) *
      (∑ j ∈ Finset.Icc (Nat.log 2 ((Q n) ^ 2)) (Nat.log 2 (R n)), ((j : ℝ) + 1) ^ 2) ≤ ε / 2 := by
    have hA : C * (L n : ℝ) * (4 / 5 : ℝ) ^ (L n / 8) ≤
        C * (16 * ((L n / 8 : ℕ) : ℝ)) * (4 / 5 : ℝ) ^ (L n / 8) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC.le) (by positivity)
    have hB : (∑ j ∈ Finset.Icc (Nat.log 2 ((Q n) ^ 2)) (Nat.log 2 (R n)), ((j : ℝ) + 1) ^ 2) ≤
        (16 * ((L n / 8 : ℕ) : ℝ)) ^ 3 :=
      le_trans hp2 (pow_le_pow_left₀ (by positivity) hL8 3)
    calc C * (L n : ℝ) * (4 / 5 : ℝ) ^ (L n / 8) *
          (∑ j ∈ Finset.Icc (Nat.log 2 ((Q n) ^ 2)) (Nat.log 2 (R n)), ((j : ℝ) + 1) ^ 2)
        ≤ C * (16 * ((L n / 8 : ℕ) : ℝ)) * (4 / 5 : ℝ) ^ (L n / 8) *
            (16 * ((L n / 8 : ℕ) : ℝ)) ^ 3 :=
          mul_le_mul hA hB (Finset.sum_nonneg (fun j _ => by positivity)) (by positivity)
      _ = (C * 65536) * (((L n / 8 : ℕ) : ℝ) ^ 4 * (4 / 5 : ℝ) ^ (L n / 8)) := by ring
      _ ≤ (C * 65536) * (ε / (2 * (C * 65536))) :=
          mul_le_mul_of_nonneg_left hv'.le (by positivity)
      _ = ε / 2 := by
          field_simp
  rw [hsplit]
  linarith

end
end Packet34

namespace Packet34
noncomputable section

/-- The packet has period one. -/
theorem cn_P_add_nat (m : ℕ) (t : ℝ) (d : ℕ) : P m (t + (d : ℝ)) = P m t := by
  unfold P
  apply Finset.sum_congr rfl
  intro j _
  have h : (2 : ℝ) * Real.pi * (2 : ℝ) ^ (j + (1 : ℕ)) * (t + (d : ℝ)) =
      (2 : ℝ) * Real.pi * (2 : ℝ) ^ (j + (1 : ℕ)) * t + ((2 ^ (j + 1) * d : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [h, Real.cos_add_nat_mul_two_pi]

/-- A dilated fraction may be reduced modulo its denominator. -/
theorem cn_P_mod (l q k a : ℕ) (hq : 0 < q) :
    P l ((2 : ℝ) ^ k * ((a : ℝ) / (q : ℝ))) = P l ((((2 ^ k * a) % q : ℕ) : ℝ) / (q : ℝ)) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h := Nat.div_add_mod (2 ^ k * a) q
  have h' : (q : ℝ) * (((2 ^ k * a) / q : ℕ) : ℝ) + (((2 ^ k * a) % q : ℕ) : ℝ) =
      (2 : ℝ) ^ k * (a : ℝ) := by exact_mod_cast h
  have h2 : (2 : ℝ) ^ k * ((a : ℝ) / (q : ℝ)) =
      (((2 ^ k * a) % q : ℕ) : ℝ) / (q : ℝ) + (((2 ^ k * a) / q : ℕ) : ℝ) := by
    field_simp
    linarith
  rw [h2, cn_P_add_nat]

/-- Multiplication by a power of two is injective on reduced residues when four does not divide
the modulus. -/
theorem cn_inj (q k a b : ℕ) (_hq : 2 ≤ q) (h4 : ¬ (4 ∣ q)) (ha : a < q) (hb : b < q)
    (hca : a.Coprime q) (hcb : b.Coprime q) (h : (2 ^ k * a) % q = (2 ^ k * b) % q) : a = b := by
  have hmod : 2 ^ k * a ≡ 2 ^ k * b [MOD q] := h
  by_cases hodd : Nat.Coprime q 2
  · have hcop : Nat.gcd q (2 ^ k) = 1 := Nat.Coprime.pow_right k hodd
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_left_of_coprime hcop hmod) ha hb
  · have h2 : 2 ∣ q := by
      by_contra hnd
      exact hodd ((Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd))
    obtain ⟨r, hr⟩ := h2
    have hrodd : Nat.Coprime r 2 := by
      by_contra hne
      have h2r : 2 ∣ r := by
        by_contra hnd
        exact hne ((Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd))
      obtain ⟨s, hs⟩ := h2r
      exact h4 ⟨s, by rw [hr, hs]; ring⟩
    have hodd_of : ∀ c : ℕ, c.Coprime q → c % 2 = 1 := by
      intro c hc
      by_contra hne
      have h0 : c % 2 = 0 := by omega
      have hd : 2 ∣ Nat.gcd c q := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) ⟨r, hr⟩
      rw [hc] at hd
      omega
    have hmodr : 2 ^ k * a ≡ 2 ^ k * b [MOD r] := by
      rw [hr] at hmod
      exact Nat.ModEq.of_mul_left 2 hmod
    have hcop : Nat.gcd r (2 ^ k) = 1 := Nat.Coprime.pow_right k hrodd
    have h1 : a ≡ b [MOD r] := Nat.ModEq.cancel_left_of_coprime hcop hmodr
    have h3 : a ≡ b [MOD 2] := (hodd_of a hca).trans (hodd_of b hcb).symm
    have h5 : a ≡ b [MOD 2 * r] :=
      (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_comm).mp hrodd)).mp ⟨h3, h1⟩
    rw [← hr] at h5
    exact Nat.ModEq.eq_of_lt_of_lt h5 ha hb

theorem cn_L_large (n : ℕ) (hn : 2 ^ 2400 ≤ n) : 1200 ≤ L n := by
  have h := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hn
  unfold L
  exact le_trans (by omega) (le_max_right _ _)

/-- Few reduced numerators of one denominator lie in the enlarged mask. -/
theorem cnt_le : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ q : ℕ, 2 ≤ q → ¬ (4 ∣ q) →
    (cnt n q : ℝ) ≤
      C * (L n : ℝ) * (q : ℝ) * (4 / 5 : ℝ) ^ (min (Nat.log 2 q) (L n / 8)) := by
  classical
  obtain ⟨Ch, hCh, hh⟩ := hit_cosh
  refine ⟨2 * Ch, by positivity, 2 ^ 2400, fun n hn q hq h4 => ?_⟩
  have hL : 1200 ≤ L n := cn_L_large n hn
  obtain ⟨l, hl⟩ : ∃ l : ℕ, l = min (Nat.log 2 q) (L n / 8) := ⟨_, rfl⟩
  rw [← hl]
  have hlog1 : 1 ≤ Nat.log 2 q := Nat.le_log_of_pow_le (by norm_num) (by simpa using hq)
  have hl1 : 1 ≤ l := by
    rw [hl]
    exact le_min hlog1 (by omega)
  have hl8 : 8 * l ≤ L n := by
    have h1 : l ≤ L n / 8 := by rw [hl]; exact min_le_right _ _
    have h2 := Nat.mul_div_le (L n) 8
    omega
  have h2l : 2 ^ l ≤ q := by
    have h1 : l ≤ Nat.log 2 q := by rw [hl]; exact min_le_left _ _
    exact le_trans (Nat.pow_le_pow_right (by norm_num) h1) (Nat.pow_log_le_self 2 (by omega))
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  unfold cnt
  obtain ⟨A, hAdef⟩ : ∃ A : Finset ℕ, A = (Finset.range (q + 1)).filter (fun a : ℕ => a.Coprime q ∧
      (3 / 4 : ℝ) * (L n : ℝ) - 14 < P (L n) ((a : ℝ) / (q : ℝ))) := ⟨_, rfl⟩
  rw [← hAdef]
  have hA : ∀ a ∈ A, a < q ∧ a.Coprime q ∧
      (3 / 4 : ℝ) * (L n : ℝ) - 14 < P (L n) ((a : ℝ) / (q : ℝ)) := by
    intro a ha
    rw [hAdef, Finset.mem_filter, Finset.mem_range] at ha
    obtain ⟨hlt, hc, hP⟩ := ha
    refine ⟨?_, hc, hP⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
    · exact h
    · rw [h, Nat.coprime_self] at hc
      omega
  obtain ⟨Ai, hAi⟩ : ∃ Ai : ℕ → Finset ℕ, ∀ i, Ai i = A.filter (fun a : ℕ =>
      (7 / 10 : ℝ) * (l : ℝ) < P l ((((2 ^ (i * l) * a) % q : ℕ) : ℝ) / (q : ℝ))) :=
    ⟨_, fun _ => rfl⟩
  have hcover : A ⊆ (Finset.range (L n / l)).biUnion Ai := by
    intro a ha
    obtain ⟨_, _, hP⟩ := hA a ha
    obtain ⟨i, hi, hPi⟩ := window_pigeon (L n) l _ ((a : ℝ) / (q : ℝ)) hl1 hl8 hL
      (by linarith) hP
    rw [cn_P_mod l q (i * l) a hq0] at hPi
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
    rw [hAi i]
    exact Finset.mem_filter.mpr ⟨ha, hPi⟩
  have hcardAi : ∀ i, ((Ai i).card : ℝ) ≤
      ((q : ℝ) / (2 : ℝ) ^ l + 1) * (Ch * (8 / 5 : ℝ) ^ l) := by
    intro i
    have hsub : ∀ a ∈ Ai i, a ∈ A ∧
        (7 / 10 : ℝ) * (l : ℝ) < P l ((((2 ^ (i * l) * a) % q : ℕ) : ℝ) / (q : ℝ)) := by
      intro a ha
      rw [hAi i] at ha
      exact Finset.mem_filter.mp ha
    have hinj : Set.InjOn (fun a : ℕ => (2 ^ (i * l) * a) % q) (Ai i : Set ℕ) := by
      intro a ha b hb hab
      have ha1 := hA a (hsub a (Finset.mem_coe.mp ha)).1
      have hb1 := hA b (hsub b (Finset.mem_coe.mp hb)).1
      exact cn_inj q (i * l) a b hq h4 ha1.1 hb1.1 ha1.2.1 hb1.2.1 hab
    have hcard : ((Ai i).image (fun a : ℕ => (2 ^ (i * l) * a) % q)).card = (Ai i).card :=
      Finset.card_image_of_injOn hinj
    have hg := grid_count q l ((7 / 10 : ℝ) * (l : ℝ)) (by omega)
      ((Ai i).image (fun a : ℕ => (2 ^ (i * l) * a) % q)) (by
        intro b hb
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        exact ⟨Nat.mod_lt _ hq0, (hsub a ha).2⟩)
    rw [hcard] at hg
    exact le_trans hg (mul_le_mul_of_nonneg_left (hh l) (by positivity))
  have h1 : (A.card : ℝ) ≤ ∑ i ∈ Finset.range (L n / l), ((Ai i).card : ℝ) := by
    have h := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    exact_mod_cast h
  have h2 : (∑ i ∈ Finset.range (L n / l), ((Ai i).card : ℝ)) ≤
      ((L n / l : ℕ) : ℝ) * (((q : ℝ) / (2 : ℝ) ^ l + 1) * (Ch * (8 / 5 : ℝ) ^ l)) := by
    have h := Finset.sum_le_card_nsmul (Finset.range (L n / l)) (fun i => ((Ai i).card : ℝ)) _
      (fun i _ => hcardAi i)
    rwa [Finset.card_range, nsmul_eq_mul] at h
  have hw : ((L n / l : ℕ) : ℝ) ≤ (L n : ℝ) := by exact_mod_cast Nat.div_le_self _ _
  have hpow : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  have h2lR : (2 : ℝ) ^ l ≤ (q : ℝ) := by exact_mod_cast h2l
  have h85 : (8 / 5 : ℝ) ^ l = (2 : ℝ) ^ l * (4 / 5 : ℝ) ^ l := by
    rw [← mul_pow]
    norm_num
  have h45 : (0 : ℝ) < (4 / 5 : ℝ) ^ l := by positivity
  have h3 : ((q : ℝ) / (2 : ℝ) ^ l + 1) * (Ch * (8 / 5 : ℝ) ^ l) ≤
      2 * Ch * (q : ℝ) * (4 / 5 : ℝ) ^ l := by
    rw [h85]
    have h4' : ((q : ℝ) / (2 : ℝ) ^ l + 1) * (Ch * ((2 : ℝ) ^ l * (4 / 5 : ℝ) ^ l)) =
        Ch * (4 / 5 : ℝ) ^ l * ((q : ℝ) + (2 : ℝ) ^ l) := by
      field_simp
    rw [h4']
    have h5 : Ch * (4 / 5 : ℝ) ^ l * ((q : ℝ) + (2 : ℝ) ^ l) ≤
        Ch * (4 / 5 : ℝ) ^ l * ((q : ℝ) + (q : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have h3nn : 0 ≤ ((q : ℝ) / (2 : ℝ) ^ l + 1) * (Ch * (8 / 5 : ℝ) ^ l) := by positivity
  calc (A.card : ℝ)
      ≤ ((L n / l : ℕ) : ℝ) * (((q : ℝ) / (2 : ℝ) ^ l + 1) * (Ch * (8 / 5 : ℝ) ^ l)) :=
        h1.trans h2
    _ ≤ (L n : ℝ) * (((q : ℝ) / (2 : ℝ) ^ l + 1) * (Ch * (8 / 5 : ℝ) ^ l)) :=
        mul_le_mul_of_nonneg_right hw h3nn
    _ ≤ (L n : ℝ) * (2 * Ch * (q : ℝ) * (4 / 5 : ℝ) ^ l) :=
        mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    _ = 2 * Ch * (L n : ℝ) * (q : ℝ) * (4 / 5 : ℝ) ^ l := by ring

end
end Packet34

namespace Packet34
noncomputable section

/-- The weighted number of rational centres of height between `Q ^ 2` and `R` in the enlarged
mask tends to zero. -/
theorem centre_count (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N,
    (∑ q ∈ Finset.Ioc ((Q n) ^ 2) (R n),
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cnt n q : ℝ) /
        ((q.totient : ℕ) : ℝ) ^ 2) ≤ ε := by
  obtain ⟨C, hC, N1, hcnt⟩ := cnt_le
  obtain ⟨N2, hlim⟩ := cc_limit C ε hC hε
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N2 ≤ n := le_trans (le_max_right _ _) hn
  have hQ1 : 1 ≤ (Q n) ^ 2 := by
    have h1 : 1 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have h : 1 ≤ Q n := by
      unfold Q
      exact Nat.one_le_pow _ _ (by omega)
    exact Nat.one_le_pow _ _ (by omega)
  have hLn : (0 : ℝ) ≤ (L n : ℝ) := Nat.cast_nonneg _
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ j, g j = C * (L n : ℝ) *
      (((4 / 5 : ℝ) ^ j + (4 / 5 : ℝ) ^ (L n / 8)) * ((j : ℝ) + 1) ^ 2) := ⟨_, fun _ => rfl⟩
  have hg0 : ∀ j, 0 ≤ g j := by
    intro j
    rw [hg j]
    exact mul_nonneg (mul_nonneg hC.le hLn) (by positivity)
  have hterm : ∀ q ∈ Finset.Ioc ((Q n) ^ 2) (R n),
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cnt n q : ℝ) / ((q.totient : ℕ) : ℝ) ^ 2 ≤
        g (Nat.log 2 q) / (q : ℝ) := by
    intro q hq
    obtain ⟨hq1, _⟩ := Finset.mem_Ioc.mp hq
    have hq0 : 0 < q := by omega
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
    have hφ : (0 : ℝ) < ((q.totient : ℕ) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
    by_cases hμ : ArithmeticFunction.moebius q = 0
    · have h0 : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cnt n q : ℝ) /
          ((q.totient : ℕ) : ℝ) ^ 2 = 0 := by
        rw [hμ]
        simp
      rw [h0]
      exact div_nonneg (hg0 _) hqR.le
    · have hsq : Squarefree q := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hμ
      have h4 : ¬ (4 ∣ q) := by
        intro h
        have h2 : IsUnit (2 : ℕ) := hsq 2 (by simpa using h)
        exact absurd (Nat.isUnit_iff.mp h2) (by norm_num)
      have hμ1 : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 ≤ 1 := by
        have h := ArithmeticFunction.abs_moebius_le_one (n := q)
        have h' : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast h
        exact (sq_le_one_iff_abs_le_one _).mpr h'
      have hc := hcnt n hn1 q (by omega) h4
      have ht := PacketAllMassRemainingSupport.GB4Bad.totientLogLower q hq0
      have hmin : (4 / 5 : ℝ) ^ (min (Nat.log 2 q) (L n / 8)) ≤
          (4 / 5 : ℝ) ^ (Nat.log 2 q) + (4 / 5 : ℝ) ^ (L n / 8) := by
        have ha : (0 : ℝ) ≤ (4 / 5 : ℝ) ^ (Nat.log 2 q) := by positivity
        have hb : (0 : ℝ) ≤ (4 / 5 : ℝ) ^ (L n / 8) := by positivity
        rcases min_cases (Nat.log 2 q) (L n / 8) with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h]
          linarith
        · rw [h]
          linarith
      have hinv : (q : ℝ) / ((q.totient : ℕ) : ℝ) ^ 2 ≤
          ((Nat.log 2 q : ℝ) + 1) ^ 2 / (q : ℝ) := by
        have h1 : (q : ℝ) / ((q.totient : ℕ) : ℝ) ^ 2 =
            ((q : ℝ) / ((q.totient : ℕ) : ℝ)) ^ 2 / (q : ℝ) := by
          field_simp
        rw [h1]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 2) hqR.le
      have hCL : 0 ≤ C * (L n : ℝ) * (q : ℝ) := mul_nonneg (mul_nonneg hC.le hLn) hqR.le
      have hsum0 : (0 : ℝ) ≤ (4 / 5 : ℝ) ^ (Nat.log 2 q) + (4 / 5 : ℝ) ^ (L n / 8) := by positivity
      have hc2 : (cnt n q : ℝ) ≤ C * (L n : ℝ) * (q : ℝ) *
          ((4 / 5 : ℝ) ^ (Nat.log 2 q) + (4 / 5 : ℝ) ^ (L n / 8)) :=
        le_trans hc (mul_le_mul_of_nonneg_left hmin hCL)
      have hnum : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cnt n q : ℝ) ≤
          1 * (C * (L n : ℝ) * (q : ℝ) *
            ((4 / 5 : ℝ) ^ (Nat.log 2 q) + (4 / 5 : ℝ) ^ (L n / 8))) :=
        mul_le_mul hμ1 hc2 (Nat.cast_nonneg _) (by norm_num)
      have hCL2 : 0 ≤ C * (L n : ℝ) *
          ((4 / 5 : ℝ) ^ (Nat.log 2 q) + (4 / 5 : ℝ) ^ (L n / 8)) :=
        mul_nonneg (mul_nonneg hC.le hLn) hsum0
      calc ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cnt n q : ℝ) /
            ((q.totient : ℕ) : ℝ) ^ 2
          ≤ 1 * (C * (L n : ℝ) * (q : ℝ) *
              ((4 / 5 : ℝ) ^ (Nat.log 2 q) + (4 / 5 : ℝ) ^ (L n / 8))) /
              ((q.totient : ℕ) : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = C * (L n : ℝ) * ((4 / 5 : ℝ) ^ (Nat.log 2 q) + (4 / 5 : ℝ) ^ (L n / 8)) *
              ((q : ℝ) / ((q.totient : ℕ) : ℝ) ^ 2) := by ring
        _ ≤ C * (L n : ℝ) * ((4 / 5 : ℝ) ^ (Nat.log 2 q) + (4 / 5 : ℝ) ^ (L n / 8)) *
              (((Nat.log 2 q : ℝ) + 1) ^ 2 / (q : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv hCL2
        _ = g (Nat.log 2 q) / (q : ℝ) := by
            rw [hg]
            ring
  calc (∑ q ∈ Finset.Ioc ((Q n) ^ 2) (R n),
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cnt n q : ℝ) /
          ((q.totient : ℕ) : ℝ) ^ 2)
      ≤ ∑ q ∈ Finset.Ioc ((Q n) ^ 2) (R n), g (Nat.log 2 q) / (q : ℝ) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ j ∈ Finset.Icc (Nat.log 2 ((Q n) ^ 2)) (Nat.log 2 (R n)), g j :=
        dyadic_harmonic _ _ hQ1 g hg0
    _ ≤ ε := by
        rw [Finset.sum_congr rfl (fun j _ => hg j)]
        exact hlim n hn2

end
end Packet34

namespace Packet34
noncomputable section

/-- The kernel of this file is the kernel of the verified module. -/
theorem ml_kern_eq (n : ℕ) (t : ℝ) : kern n t = GoldbachGRHKernel.kernel n t := by
  rw [GoldbachGRHKernel.kernel_eq_sum]
  rfl

/-- Over an interval of length at most one the squared kernel has mass at most `n + 1`. -/
theorem ml_kern_sq_integral (n : ℕ) (x y c : ℝ) (hxy : x ≤ y) (h1 : y ≤ x + 1) :
    (∫ t in x..y, ‖kern n (t - c)‖ ^ 2) ≤ (n : ℝ) + 1 := by
  have hF : Continuous (fun t : ℝ => ‖GoldbachGRHKernel.kernel n t‖ ^ 2) :=
    ((GoldbachGRHKernel.kernel_continuous n).norm).pow 2
  have hp : Function.Periodic (fun t : ℝ => ‖GoldbachGRHKernel.kernel n t‖ ^ 2) 1 := by
    intro t
    simp only [GoldbachGRHKernel.kernel_periodic n t]
  have e1 : (∫ t in x..y, ‖kern n (t - c)‖ ^ 2) =
      ∫ t in (x - c)..(y - c), ‖GoldbachGRHKernel.kernel n t‖ ^ 2 := by
    rw [← intervalIntegral.integral_comp_sub_right
      (fun t => ‖GoldbachGRHKernel.kernel n t‖ ^ 2) c]
    apply intervalIntegral.integral_congr
    intro t _
    show ‖kern n (t - c)‖ ^ 2 = ‖GoldbachGRHKernel.kernel n (t - c)‖ ^ 2
    rw [ml_kern_eq]
  rw [e1]
  have e2 : (∫ t in (x - c)..(x - c + 1), ‖GoldbachGRHKernel.kernel n t‖ ^ 2) = (n : ℝ) + 1 := by
    have h := hp.intervalIntegral_add_eq (x - c) 0
    rw [zero_add] at h
    rw [h]
    exact GoldbachGRHKernel.full_parseval n
  rw [← e2]
  apply intervalIntegral.integral_mono_interval (le_refl _) (by linarith) (by linarith)
  · exact Filter.Eventually.of_forall (fun t => by positivity)
  · exact hF.intervalIntegrable _ _

/-- The kernel is at most the reciprocal of twice the distance to zero. -/
theorem ml_kern_bound (n : ℕ) (β : ℝ) (h0 : β ≠ 0) (h1 : |β| < 1 / 2) :
    ‖kern n β‖ ≤ 1 / (2 * |β|) := by
  have hr : round β = 0 := by
    rw [round_eq_zero_iff]
    rw [abs_lt] at h1
    exact ⟨by linarith [h1.1], h1.2⟩
  have hpos : 0 < |β - (round β : ℝ)| := by
    rw [hr, Int.cast_zero, sub_zero]
    exact abs_pos.mpr h0
  have h := goldbach_geometric_sum_le_inv_twice_round_distance β (n + 1) hpos
  rw [hr, Int.cast_zero, sub_zero] at h
  have e : kern n β = ∑ j ∈ Finset.range (n + 1),
      Complex.exp (((2 * Real.pi * (j : ℝ) * β : ℝ) : ℂ) * Complex.I) := by
    unfold kern ph
    apply Finset.sum_congr rfl
    intro j _
    rw [show (2 : ℝ) * Real.pi * ((j : ℝ) * β) = 2 * Real.pi * (j : ℝ) * β by ring]
  rw [e]
  exact h

/-- The squared model is the squared coefficient times the squared kernel. -/
theorem ml_mdl_sq (n q a : ℕ) (t : ℝ) :
    ‖mdl n q a t‖ ^ 2 = ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 *
      ‖kern n (t - (a : ℝ) / (q : ℝ))‖ ^ 2 := by
  unfold mdl
  rw [norm_mul, mul_pow, norm_div, div_pow, Complex.norm_intCast, Complex.norm_natCast, sq_abs]

theorem ml_coef_le (q : ℕ) (hq : 1 ≤ q) :
    ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 ≤ 1 := by
  have hφ : (1 : ℝ) ≤ ((q.totient : ℕ) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hq
  have hμ : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 ≤ 1 := by
    have h := ArithmeticFunction.abs_moebius_le_one (n := q)
    have h' : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast h
    exact (sq_le_one_iff_abs_le_one _).mpr h'
  rw [div_le_one (by positivity)]
  nlinarith

/-- A cell whose centre is not within a sixteenth of its length carries little model mass. -/
theorem ml_far (n q a k : ℕ) (hR : 6 ≤ R n) (hq : 1 ≤ q)
    (h5 : ∀ t ∈ J (L n) k, |t - (a : ℝ) / (q : ℝ)| ≤ 3 / ((q : ℝ) * ((R n : ℝ) + 1)))
    (hfar : ∀ t ∈ J (L n) k, 1 / (16 * (2 : ℝ) ^ L n) ≤ |t - (a : ℝ) / (q : ℝ)|) :
    (∫ t in ((k : ℝ) / (2 : ℝ) ^ L n)..(((k : ℝ) + 1) / (2 : ℝ) ^ L n), ‖mdl n q a t‖ ^ 2) ≤
      64 * (2 : ℝ) ^ L n := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ L n := by positivity
  have hlohi : (k : ℝ) / (2 : ℝ) ^ L n ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ L n :=
    div_le_div_of_nonneg_right (by linarith) hpow.le
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hRR : (6 : ℝ) ≤ (R n : ℝ) := by exact_mod_cast hR
  have hhalf : 3 / ((q : ℝ) * ((R n : ℝ) + 1)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hb : ∀ t ∈ Set.Icc ((k : ℝ) / (2 : ℝ) ^ L n) (((k : ℝ) + 1) / (2 : ℝ) ^ L n),
      ‖mdl n q a t‖ ^ 2 ≤ 64 * ((2 : ℝ) ^ L n) ^ 2 := by
    intro t ht
    have hd := hfar t ht
    have hd0 : (0 : ℝ) < 1 / (16 * (2 : ℝ) ^ L n) := by positivity
    have hβ0 : t - (a : ℝ) / (q : ℝ) ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hd
      linarith
    have hβ1 : |t - (a : ℝ) / (q : ℝ)| < 1 / 2 := lt_of_le_of_lt (h5 t ht) hhalf
    have hk1 := ml_kern_bound n _ hβ0 hβ1
    have hk2 : ‖kern n (t - (a : ℝ) / (q : ℝ))‖ ≤ 8 * (2 : ℝ) ^ L n := by
      refine le_trans hk1 ?_
      rw [div_le_iff₀ (by positivity)]
      have h16 : 1 / (16 * (2 : ℝ) ^ L n) * (16 * (2 : ℝ) ^ L n) = 1 := by
        field_simp
      nlinarith
    have hk3 : ‖kern n (t - (a : ℝ) / (q : ℝ))‖ ^ 2 ≤ (8 * (2 : ℝ) ^ L n) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hk2 2
    rw [ml_mdl_sq]
    calc ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 *
          ‖kern n (t - (a : ℝ) / (q : ℝ))‖ ^ 2
        ≤ 1 * (8 * (2 : ℝ) ^ L n) ^ 2 :=
          mul_le_mul (ml_coef_le q hq) hk3 (by positivity) (by norm_num)
      _ = 64 * ((2 : ℝ) ^ L n) ^ 2 := by ring
  have hc : Continuous (fun t : ℝ => ‖mdl n q a t‖ ^ 2) := ((mdl_continuous n q a).norm).pow 2
  calc (∫ t in ((k : ℝ) / (2 : ℝ) ^ L n)..(((k : ℝ) + 1) / (2 : ℝ) ^ L n), ‖mdl n q a t‖ ^ 2)
      ≤ ∫ _t in ((k : ℝ) / (2 : ℝ) ^ L n)..(((k : ℝ) + 1) / (2 : ℝ) ^ L n),
          64 * ((2 : ℝ) ^ L n) ^ 2 :=
        intervalIntegral.integral_mono_on hlohi (hc.intervalIntegrable _ _)
          intervalIntegrable_const hb
    _ = (((k : ℝ) + 1) / (2 : ℝ) ^ L n - (k : ℝ) / (2 : ℝ) ^ L n) *
          (64 * ((2 : ℝ) ^ L n) ^ 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
    _ = 64 * (2 : ℝ) ^ L n := by
        field_simp
        ring

/-- A cell carries at most the full mass of the peak of its model. -/
theorem ml_near (n q a k : ℕ) :
    (∫ t in ((k : ℝ) / (2 : ℝ) ^ L n)..(((k : ℝ) + 1) / (2 : ℝ) ^ L n), ‖mdl n q a t‖ ^ 2) ≤
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 *
        ((n : ℝ) + 1) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ L n := by positivity
  have hlohi : (k : ℝ) / (2 : ℝ) ^ L n ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ L n :=
    div_le_div_of_nonneg_right (by linarith) hpow.le
  have hone : ((k : ℝ) + 1) / (2 : ℝ) ^ L n ≤ (k : ℝ) / (2 : ℝ) ^ L n + 1 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ L n := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) / (2 : ℝ) ^ L n ≤ 1 := by
      rw [div_le_one hpow]
      exact h1
    have h3 : ((k : ℝ) + 1) / (2 : ℝ) ^ L n = (k : ℝ) / (2 : ℝ) ^ L n + 1 / (2 : ℝ) ^ L n := by
      ring
    linarith
  have e : (∫ t in ((k : ℝ) / (2 : ℝ) ^ L n)..(((k : ℝ) + 1) / (2 : ℝ) ^ L n),
      ‖mdl n q a t‖ ^ 2) =
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 *
        ∫ t in ((k : ℝ) / (2 : ℝ) ^ L n)..(((k : ℝ) + 1) / (2 : ℝ) ^ L n),
          ‖kern n (t - (a : ℝ) / (q : ℝ))‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    exact ml_mdl_sq n q a t
  rw [e]
  exact mul_le_mul_of_nonneg_left (ml_kern_sq_integral n _ _ _ hlohi hone) (by positivity)

/-- The position of a cell that comes within a sixteenth of its length of a point `c`. -/
theorem ml_range (m k : ℕ) (c : ℝ)
    (hnear : ∃ t ∈ J m k, |t - c| < 1 / (16 * (2 : ℝ) ^ m)) :
    (k : ℝ) < (2 : ℝ) ^ m * c + 1 / 16 ∧ (2 : ℝ) ^ m * c - 1 / 16 - 1 < (k : ℝ) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  obtain ⟨t, ht, hd⟩ := hnear
  rw [mem_J] at ht
  rw [abs_lt] at hd
  have h1 : (k : ℝ) ≤ t * (2 : ℝ) ^ m := (div_le_iff₀ hpow).mp ht.1
  have h2 : t * (2 : ℝ) ^ m ≤ (k : ℝ) + 1 := (le_div_iff₀ hpow).mp ht.2
  have h3 : 1 / (16 * (2 : ℝ) ^ m) * (2 : ℝ) ^ m = 1 / 16 := by
    field_simp
  have h4 : t * (2 : ℝ) ^ m < (c + 1 / (16 * (2 : ℝ) ^ m)) * (2 : ℝ) ^ m :=
    mul_lt_mul_of_pos_right (by linarith [hd.2]) hpow
  have h5 : (c - 1 / (16 * (2 : ℝ) ^ m)) * (2 : ℝ) ^ m < t * (2 : ℝ) ^ m :=
    mul_lt_mul_of_pos_right (by linarith [hd.1]) hpow
  constructor
  · nlinarith
  · nlinarith

/-- The centre of a hit cell that comes close to the cell lies in the enlarged mask. -/
theorem ml_centre (n k : ℕ) (c : ℝ) (hk : k ∈ hitset n)
    (hnear : ∃ t ∈ J (L n) k, |t - c| < 1 / (16 * (2 : ℝ) ^ L n)) :
    (3 / 4 : ℝ) * (L n : ℝ) - 14 < P (L n) c := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ L n := by positivity
  have hk' : k ∈ hit (L n) ((3 / 4 : ℝ) * (L n : ℝ)) := hk
  rw [mem_hit] at hk'
  obtain ⟨_, s, hs, hPs⟩ := hk'
  obtain ⟨t, ht, hd⟩ := hnear
  rw [mem_J] at hs ht
  have e : ((k : ℝ) + 1) / (2 : ℝ) ^ L n = (k : ℝ) / (2 : ℝ) ^ L n + 1 / (2 : ℝ) ^ L n := by ring
  have hts : |t - s| ≤ 1 / (2 : ℝ) ^ L n := by
    rw [abs_le]
    constructor
    · linarith [ht.1, hs.2]
    · linarith [ht.2, hs.1]
  have hcs : |c - s| ≤ 1 / (16 * (2 : ℝ) ^ L n) + 1 / (2 : ℝ) ^ L n := by
    have h1 : c - s = (c - t) + (t - s) := by ring
    rw [h1]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_sub_comm c t]
    linarith
  have hlip := hc_lip (L n) c s
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hc0 : (0 : ℝ) ≤ 2 * Real.pi * (2 : ℝ) ^ (L n + 1) := by positivity
  have h2 : 2 * Real.pi * (2 : ℝ) ^ (L n + 1) * |c - s| ≤
      2 * Real.pi * (2 : ℝ) ^ (L n + 1) *
        (1 / (16 * (2 : ℝ) ^ L n) + 1 / (2 : ℝ) ^ L n) :=
    mul_le_mul_of_nonneg_left hcs hc0
  have h3 : 2 * Real.pi * (2 : ℝ) ^ (L n + 1) *
      (1 / (16 * (2 : ℝ) ^ L n) + 1 / (2 : ℝ) ^ L n) = 17 / 4 * Real.pi := by
    rw [pow_succ]
    field_simp
    ring
  have h4 : |P (L n) c - P (L n) s| < 14 := by
    have h5 : 17 / 4 * Real.pi < 14 := by linarith
    linarith
  rw [abs_lt] at h4
  linarith [h4.1]

/-- The local models with denominators above `Q ^ 2` carry `o(n)` on the hit cells. -/
theorem model_large (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∀ qf af : ℕ → ℕ,
    (∀ k ∈ hitset n, 1 ≤ qf k ∧ qf k ≤ R n ∧ af k ≤ qf k ∧ (af k).Coprime (qf k) ∧
      ∀ t ∈ J (L n) k,
        |t - (af k : ℝ) / (qf k : ℝ)| ≤ 3 / ((qf k : ℝ) * ((R n : ℝ) + 1))) →
    (∑ k ∈ (hitset n).filter (fun k => (Q n) ^ 2 < qf k),
      ∫ t in ((k : ℝ) / (2 : ℝ) ^ L n)..(((k : ℝ) + 1) / (2 : ℝ) ^ L n),
        ‖mdl n (qf k) (af k) t‖ ^ 2) ≤ ε * (n : ℝ) := by
  classical
  obtain ⟨Ch, hCh, hcard⟩ := hit34_card
  obtain ⟨N1, hcc⟩ := centre_count (ε / 12) (by positivity)
  have hu : Filter.Tendsto (fun m : ℕ => (7 / 10 : ℝ) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨m0, hm0⟩ := Filter.eventually_atTop.mp
    (hu.eventually_lt_const (show (0 : ℝ) < ε / (2 * (64 * Ch)) by positivity))
  refine ⟨max (max N1 (4 ^ m0)) 1296, fun n hn qf af hqa => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨⟨hN1, hNm⟩, hn1296⟩ := hn
  have hn4 : 4 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hR6 : 6 ≤ R n := by
    unfold R
    rw [Nat.le_sqrt, Nat.le_sqrt]
    omega
  have hLm : m0 ≤ L n := gl_L_ge n m0 hNm
  have h4L : (4 : ℝ) ^ L n ≤ (n : ℝ) := by exact_mod_cast gl_pow_le n hn4
  have hpow : (0 : ℝ) < (2 : ℝ) ^ L n := by positivity
  -- names
  obtain ⟨Ik, hIk⟩ : ∃ Ik : ℕ → ℝ, ∀ k, Ik k =
      ∫ t in ((k : ℝ) / (2 : ℝ) ^ L n)..(((k : ℝ) + 1) / (2 : ℝ) ^ L n),
        ‖mdl n (qf k) (af k) t‖ ^ 2 := ⟨_, fun _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℝ, ∀ q, W q =
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 :=
    ⟨_, fun _ => rfl⟩
  have hW0 : ∀ q, 0 ≤ W q := by
    intro q
    rw [hW q]
    positivity
  obtain ⟨H, hH⟩ : ∃ H : Finset ℕ, H = (hitset n).filter (fun k => (Q n) ^ 2 < qf k) :=
    ⟨_, rfl⟩
  rw [Finset.sum_congr rfl (fun k _ => (hIk k).symm), ← hH]
  have hHsub : ∀ k ∈ H, k ∈ hitset n ∧ (Q n) ^ 2 < qf k := by
    intro k hk
    rw [hH] at hk
    exact Finset.mem_filter.mp hk
  obtain ⟨near, hnear⟩ : ∃ near : ℕ → Prop, ∀ k, near k ↔
      ∃ t ∈ J (L n) k, |t - (af k : ℝ) / (qf k : ℝ)| < 1 / (16 * (2 : ℝ) ^ L n) :=
    ⟨_, fun _ => Iff.rfl⟩
  -- far cells
  have hfar : ∀ k ∈ H.filter (fun k => ¬ near k), Ik k ≤ 64 * (2 : ℝ) ^ L n := by
    intro k hk
    obtain ⟨hkH, hnn⟩ := Finset.mem_filter.mp hk
    obtain ⟨h1, _, _, _, h5⟩ := hqa k (hHsub k hkH).1
    rw [hIk k]
    apply ml_far n (qf k) (af k) k hR6 h1 h5
    intro t ht
    by_contra hlt
    exact hnn ((hnear k).mpr ⟨t, ht, not_le.mp hlt⟩)
  have hfarsum : (∑ k ∈ H.filter (fun k => ¬ near k), Ik k) ≤ ε / 2 * (n : ℝ) := by
    have h1 := Finset.sum_le_card_nsmul _ _ _ hfar
    rw [nsmul_eq_mul] at h1
    have h2 : ((H.filter (fun k => ¬ near k)).card : ℝ) ≤ Ch * (7 / 5 : ℝ) ^ (L n) := by
      have h3 : (H.filter (fun k => ¬ near k)).card ≤ (hitset n).card := by
        apply Finset.card_le_card
        intro k hk
        exact (hHsub k (Finset.mem_filter.mp hk).1).1
      have h4 : ((hitset n).card : ℝ) ≤ Ch * (7 / 5 : ℝ) ^ (L n) := hcard (L n)
      exact le_trans (by exact_mod_cast h3) h4
    have h5 := hm0 (L n) hLm
    have h6 : (7 / 5 : ℝ) ^ (L n) * (2 : ℝ) ^ L n = (7 / 10 : ℝ) ^ (L n) * (4 : ℝ) ^ L n := by
      rw [← mul_pow, ← mul_pow]
      norm_num
    calc (∑ k ∈ H.filter (fun k => ¬ near k), Ik k)
        ≤ ((H.filter (fun k => ¬ near k)).card : ℝ) * (64 * (2 : ℝ) ^ L n) := h1
      _ ≤ (Ch * (7 / 5 : ℝ) ^ (L n)) * (64 * (2 : ℝ) ^ L n) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 64 * Ch * ((7 / 5 : ℝ) ^ (L n) * (2 : ℝ) ^ L n) := by ring
      _ = 64 * Ch * ((7 / 10 : ℝ) ^ (L n) * (4 : ℝ) ^ L n) := by rw [h6]
      _ ≤ 64 * Ch * (ε / (2 * (64 * Ch)) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h5.le h4L (by positivity) (by positivity)) (by positivity)
      _ = ε / 2 * (n : ℝ) := by
          field_simp
  -- near cells
  have hnearI : ∀ k ∈ H.filter (fun k => near k), Ik k ≤ W (qf k) * ((n : ℝ) + 1) := by
    intro k _
    rw [hIk k, hW (qf k)]
    exact ml_near n (qf k) (af k) k
  obtain ⟨Cset, hCset⟩ : ∃ Cset : ℕ → Finset ℕ, ∀ q, Cset q =
      (Finset.range (q + 1)).filter (fun a : ℕ => a.Coprime q ∧
        (3 / 4 : ℝ) * (L n : ℝ) - 14 < P (L n) ((a : ℝ) / (q : ℝ))) := ⟨_, fun _ => rfl⟩
  have hcntdef : ∀ q, cnt n q = (Cset q).card := by
    intro q
    rw [hCset q]
    rfl
  obtain ⟨T, hT⟩ : ∃ T : Finset (Σ _ : ℕ, ℕ),
      T = (Finset.Ioc ((Q n) ^ 2) (R n)).sigma Cset := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → (Σ _ : ℕ, ℕ), ∀ k, g k = ⟨qf k, af k⟩ := ⟨_, fun _ => rfl⟩
  have hmaps : ∀ k ∈ H.filter (fun k => near k), g k ∈ T := by
    intro k hk
    obtain ⟨hkH, hnk⟩ := Finset.mem_filter.mp hk
    obtain ⟨hkhit, hlarge⟩ := hHsub k hkH
    obtain ⟨_, h2, h3, h4, _⟩ := hqa k hkhit
    rw [hT, hg k, Finset.mem_sigma]
    refine ⟨Finset.mem_Ioc.mpr ⟨hlarge, h2⟩, ?_⟩
    show af k ∈ Cset (qf k)
    rw [hCset (qf k), Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, h4, ml_centre n k _ hkhit ((hnear k).mp hnk)⟩
  have hfib : ∀ j ∈ T, ((H.filter (fun k => near k)).filter (fun k => g k = j)).card ≤ 3 := by
    intro j _
    rcases Finset.eq_empty_or_nonempty
      ((H.filter (fun k => near k)).filter (fun k => g k = j)) with hemp | ⟨k1, hk1⟩
    · rw [hemp, Finset.card_empty]
      omega
    · have hprop : ∀ k ∈ (H.filter (fun k => near k)).filter (fun k => g k = j),
          (k : ℝ) < (2 : ℝ) ^ L n * ((j.2 : ℝ) / (j.1 : ℝ)) + 1 / 16 ∧
            (2 : ℝ) ^ L n * ((j.2 : ℝ) / (j.1 : ℝ)) - 1 / 16 - 1 < (k : ℝ) := by
        intro k hk
        obtain ⟨hk', hgk⟩ := Finset.mem_filter.mp hk
        obtain ⟨_, hnk⟩ := Finset.mem_filter.mp hk'
        have hn' := (hnear k).mp hnk
        have hq : qf k = j.1 := by rw [← hgk, hg k]
        have ha : af k = j.2 := by rw [← hgk, hg k]
        rw [hq, ha] at hn'
        exact ml_range (L n) k _ hn'
      have h1 := hprop k1 hk1
      have hsub : (H.filter (fun k => near k)).filter (fun k => g k = j) ⊆
          Finset.Icc (k1 - 1) (k1 + 1) := by
        intro k hk
        have h2 := hprop k hk
        have h3 : (k : ℝ) < (k1 : ℝ) + 2 := by linarith [h2.1, h1.2]
        have h4 : (k1 : ℝ) < (k : ℝ) + 2 := by linarith [h1.1, h2.2]
        have h5 : k < k1 + 2 := by exact_mod_cast h3
        have h6 : k1 < k + 2 := by exact_mod_cast h4
        rw [Finset.mem_Icc]
        omega
      have h7 := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h7
      omega
  have hnearsum : (∑ k ∈ H.filter (fun k => near k), W (qf k)) ≤ ε / 4 := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun k => W (qf k))]
    have h1 : ∀ j ∈ T, (∑ k ∈ (H.filter (fun k => near k)).filter (fun k => g k = j),
        W (qf k)) ≤ 3 * W j.1 := by
      intro j hj
      have h2 : (∑ k ∈ (H.filter (fun k => near k)).filter (fun k => g k = j), W (qf k)) =
          ∑ _k ∈ (H.filter (fun k => near k)).filter (fun k => g k = j), W j.1 := by
        apply Finset.sum_congr rfl
        intro k hk
        have hgk := (Finset.mem_filter.mp hk).2
        have hq : qf k = j.1 := by rw [← hgk, hg k]
        rw [hq]
      rw [h2, Finset.sum_const, nsmul_eq_mul]
      have h3 : (((H.filter (fun k => near k)).filter (fun k => g k = j)).card : ℝ) ≤ 3 := by
        exact_mod_cast hfib j hj
      exact mul_le_mul_of_nonneg_right h3 (hW0 _)
    have h4 : (∑ j ∈ T, 3 * W j.1) =
        3 * ∑ q ∈ Finset.Ioc ((Q n) ^ 2) (R n),
          ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cnt n q : ℝ) /
            ((q.totient : ℕ) : ℝ) ^ 2 := by
      rw [hT, Finset.sum_sigma, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      show (∑ _s ∈ Cset q, 3 * W q) =
        3 * (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cnt n q : ℝ) /
          ((q.totient : ℕ) : ℝ) ^ 2)
      rw [Finset.sum_const, nsmul_eq_mul, hcntdef q, hW q]
      ring
    calc (∑ j ∈ T, ∑ k ∈ (H.filter (fun k => near k)).filter (fun k => g k = j), W (qf k))
        ≤ ∑ j ∈ T, 3 * W j.1 := Finset.sum_le_sum h1
      _ = 3 * ∑ q ∈ Finset.Ioc ((Q n) ^ 2) (R n),
          ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cnt n q : ℝ) /
            ((q.totient : ℕ) : ℝ) ^ 2 := h4
      _ ≤ 3 * (ε / 12) := mul_le_mul_of_nonneg_left (hcc n hN1) (by norm_num)
      _ = ε / 4 := by ring
  have hnearsum2 : (∑ k ∈ H.filter (fun k => near k), Ik k) ≤ ε / 2 * (n : ℝ) := by
    calc (∑ k ∈ H.filter (fun k => near k), Ik k)
        ≤ ∑ k ∈ H.filter (fun k => near k), W (qf k) * ((n : ℝ) + 1) :=
          Finset.sum_le_sum hnearI
      _ = (∑ k ∈ H.filter (fun k => near k), W (qf k)) * ((n : ℝ) + 1) := by
          rw [Finset.sum_mul]
      _ ≤ ε / 4 * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_right hnearsum (by positivity)
      _ ≤ ε / 2 * (n : ℝ) := by nlinarith
  rw [← Finset.sum_filter_add_sum_filter_not H (fun k => near k) Ik]
  linarith

end
end Packet34

namespace Packet34
noncomputable section

/-- The verified model mass on the mask at one half, for denominators up to `Q ^ 2`
(module `PacketAllRationalModelMass`). -/
theorem G_mass (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N,
    (∫ t in (0 : ℝ)..1, (B n).indicator (G n) t) ≤ ε * (n : ℝ) :=
  Conjectures.Goldbach.PacketAllRationalModelMass ε hε

/-- The verified full-circle energy of the low primes (module `Task72a4b2158744eb246df08717`). -/
theorem low_bound : ∃ N : ℕ, ∀ n ≥ N, Even n →
    (∫ t in (0 : ℝ)..1, ‖spec n (low n) t‖ ^ 2) ≤ (n : ℝ) / 5933952 :=
  Conjectures.Cuts.Task72a4b2158744eb246df08717

/-- The statement with the definitions of this file. -/
theorem main : ∃ N : ℕ, ∀ n ≥ N, Even n →
    (∫ t in (0 : ℝ)..(1 : ℝ), (mask34 n).indicator (F n) t) ≤ (n : ℝ) / (1152 : ℝ) := by
  obtain ⟨Ch, hCh, hcard⟩ := hit34_card
  obtain ⟨Cg, hCg, Ng, hgrh⟩ := interval_l2
  obtain ⟨Nc, hcen⟩ := centres
  obtain ⟨Nm, hmG⟩ := model_le_G
  obtain ⟨NG, hG⟩ := G_mass (1 / 40000) (by norm_num)
  obtain ⟨NL, hML⟩ := model_large (1 / 40000) (by norm_num)
  obtain ⟨Nl, hlim⟩ := grh_limit (Ch * Cg) (1 / 40000) (mul_pos hCh hCg) (by norm_num)
  obtain ⟨Nlow, hlow⟩ := low_bound
  refine ⟨max (max (max Ng Nc) (max Nm NG)) (max (max NL Nl) (max Nlow 625)), fun n hn he => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨⟨⟨hNg, hNc⟩, hNm, hNG⟩, ⟨hNL, hNl⟩, hNlow, hn625⟩ := hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hR5 : 5 ≤ R n := by
    unfold R
    rw [Nat.le_sqrt, Nat.le_sqrt]
    omega
  have hR5' : (5 : ℝ) ≤ (R n : ℝ) := by exact_mod_cast hR5
  -- the centres of the cells
  obtain ⟨qf, af, hqa⟩ : ∃ qf af : ℕ → ℕ, ∀ k : ℕ, k < 2 ^ L n →
      1 ≤ qf k ∧ qf k ≤ R n ∧ af k ≤ qf k ∧ (af k).Coprime (qf k) ∧
        ∀ t ∈ J (L n) k,
          |t - (af k : ℝ) / (qf k : ℝ)| ≤ 3 / ((qf k : ℝ) * ((R n : ℝ) + 1)) := by
    have h := hcen n hNc
    choose! qf af hqa using h
    exact ⟨qf, af, hqa⟩
  have hpow : (0 : ℝ) < (2 : ℝ) ^ L n := by positivity
  have hlohi : ∀ k : ℕ, (k : ℝ) / (2 : ℝ) ^ L n ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ L n := fun k =>
    div_le_div_of_nonneg_right (by linarith) hpow.le
  have hkH : ∀ k ∈ hitset n, k < 2 ^ L n := fun k hk =>
    Finset.mem_range.mp (hitset_subset n hk)
  -- names for the cell integrals
  obtain ⟨Ik, hIk⟩ : ∃ Ik : ℕ → ℝ, ∀ k, Ik k =
      ∫ t in ((k : ℝ) / (2 : ℝ) ^ L n)..(((k : ℝ) + 1) / (2 : ℝ) ^ L n),
        (mask34 n).indicator (F n) t := ⟨_, fun _ => rfl⟩
  obtain ⟨Ek, hEk⟩ : ∃ Ek : ℕ → ℝ, ∀ k, Ek k =
      ∫ t in ((k : ℝ) / (2 : ℝ) ^ L n)..(((k : ℝ) + 1) / (2 : ℝ) ^ L n),
        ‖spec n w t - mdl n (qf k) (af k) t‖ ^ 2 := ⟨_, fun _ => rfl⟩
  obtain ⟨Mk, hMk⟩ : ∃ Mk : ℕ → ℝ, ∀ k, Mk k =
      ∫ t in ((k : ℝ) / (2 : ℝ) ^ L n)..(((k : ℝ) + 1) / (2 : ℝ) ^ L n),
        (mask34 n).indicator (fun t => ‖mdl n (qf k) (af k) t‖ ^ 2) t := ⟨_, fun _ => rfl⟩
  obtain ⟨Dk, hDk⟩ : ∃ Dk : ℕ → ℝ, ∀ k, Dk k =
      ∫ t in ((k : ℝ) / (2 : ℝ) ^ L n)..(((k : ℝ) + 1) / (2 : ℝ) ^ L n),
        ‖mdl n (qf k) (af k) t‖ ^ 2 := ⟨_, fun _ => rfl⟩
  obtain ⟨Gk, hGk⟩ : ∃ Gk : ℕ → ℝ, ∀ k, Gk k =
      ∫ t in ((k : ℝ) / (2 : ℝ) ^ L n)..(((k : ℝ) + 1) / (2 : ℝ) ^ L n),
        (B n).indicator (G n) t := ⟨_, fun _ => rfl⟩
  obtain ⟨Lk, hLk⟩ : ∃ Lk : ℕ → ℝ, ∀ k, Lk k =
      ∫ t in ((k : ℝ) / (2 : ℝ) ^ L n)..(((k : ℝ) + 1) / (2 : ℝ) ^ L n),
        ‖spec n (low n) t‖ ^ 2 := ⟨_, fun _ => rfl⟩
  have hmdlc : ∀ q a : ℕ, Continuous (fun t : ℝ => ‖mdl n q a t‖ ^ 2) := fun q a =>
    ((mdl_continuous n q a).norm).pow 2
  have hlowc : Continuous (fun t : ℝ => ‖spec n (low n) t‖ ^ 2) :=
    ((spec_continuous n (low n)).norm).pow 2
  -- step 1: split into cells and drop the cells that are not hit
  have hI : (∫ t in (0 : ℝ)..(1 : ℝ), (mask34 n).indicator (F n) t) = ∑ k ∈ hitset n, Ik k := by
    rw [split_dyadic (L n) ((mask34 n).indicator (F n))
      (ind_integrable (measurable_mask34 n) (F_continuous n) 0 1)]
    symm
    rw [Finset.sum_congr rfl (fun k _ => hIk k)]
    apply Finset.sum_subset (hitset_subset n)
    intro k hk hkn
    exact off_hit n k hkn (Finset.mem_range.mp hk)
  -- step 2: three pieces on every hit cell
  have hper : ∀ k ∈ hitset n, Ik k ≤ 3 * Ek k + 3 * Mk k + 3 * Lk k := by
    intro k _
    rw [hIk k, hEk k, hMk k, hLk k]
    exact per_interval n (qf k) (af k) _ _ (hlohi k)
  -- step 3: the mean square piece
  have hbound0 : 0 ≤ Cg * ((R n : ℝ) + 1) ^ 3 * Real.log (n : ℝ) ^ 4 :=
    mul_nonneg (mul_nonneg hCg.le (by positivity)) (by positivity)
  have hE : ∀ k ∈ hitset n, Ek k ≤ Cg * ((R n : ℝ) + 1) ^ 3 * Real.log (n : ℝ) ^ 4 := by
    intro k hk
    obtain ⟨h1, h2, _, h4, h5⟩ := hqa k (hkH k hk)
    rw [hEk k]
    apply hgrh n hNg (qf k) (af k) _ _ h1 h2 h4 (hlohi k)
    intro t ht
    exact le_trans (h5 t ht) (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have hEsum : (∑ k ∈ hitset n, Ek k) ≤ 1 / 40000 * (n : ℝ) := by
    have h1 := Finset.sum_le_card_nsmul (hitset n) Ek _ hE
    rw [nsmul_eq_mul] at h1
    have h2 : ((hitset n).card : ℝ) ≤ Ch * (7 / 5 : ℝ) ^ (L n) := hcard (L n)
    calc (∑ k ∈ hitset n, Ek k)
        ≤ ((hitset n).card : ℝ) * (Cg * ((R n : ℝ) + 1) ^ 3 * Real.log (n : ℝ) ^ 4) := h1
      _ ≤ (Ch * (7 / 5 : ℝ) ^ (L n)) * (Cg * ((R n : ℝ) + 1) ^ 3 * Real.log (n : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right h2 hbound0
      _ = Ch * Cg * (7 / 5 : ℝ) ^ (L n) * (((R n : ℝ) + 1) ^ 3 * Real.log (n : ℝ) ^ 4) := by ring
      _ ≤ 1 / 40000 * (n : ℝ) := hlim n hNl
  -- step 4: the model piece
  have hGk0 : ∀ k, 0 ≤ Gk k := by
    intro k
    rw [hGk k]
    exact intervalIntegral.integral_nonneg (hlohi k)
      (fun t _ => Set.indicator_nonneg (fun t _ => G_nonneg n t) t)
  have hLk0 : ∀ k, 0 ≤ Lk k := by
    intro k
    rw [hLk k]
    exact intervalIntegral.integral_nonneg (hlohi k) (fun t _ => by positivity)
  have hMs : ∀ k ∈ hitset n, ¬ (Q n) ^ 2 < qf k → Mk k ≤ Gk k := by
    intro k hk hsmall
    obtain ⟨h1, _, h3, h4, h5⟩ := hqa k (hkH k hk)
    rw [hMk k, hGk k]
    apply intervalIntegral.integral_mono_on (hlohi k)
      (ind_integrable (measurable_mask34 n) (hmdlc (qf k) (af k)) _ _)
      (ind_integrable (measurable_B n) (G_continuous n) _ _)
    intro t ht
    by_cases hmem : t ∈ mask34 n
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem.1]
      have hq1 : (1 : ℝ) ≤ (qf k : ℝ) := by exact_mod_cast h1
      have hhalf : 3 / ((qf k : ℝ) * ((R n : ℝ) + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      exact hmG n hNm (qf k) (af k) h1 (not_lt.mp hsmall) h3 h4 t (le_trans (h5 t ht) hhalf)
    · rw [Set.indicator_of_notMem hmem]
      exact Set.indicator_nonneg (fun t _ => G_nonneg n t) t
  have hMl : ∀ k, Mk k ≤ Dk k := by
    intro k
    rw [hMk k, hDk k]
    apply intervalIntegral.integral_mono_on (hlohi k)
      (ind_integrable (measurable_mask34 n) (hmdlc (qf k) (af k)) _ _)
      ((hmdlc (qf k) (af k)).intervalIntegrable _ _)
    intro t _
    exact Set.indicator_le_self' (fun _ _ => by positivity) t
  have hGsum : (∑ k ∈ Finset.range (2 ^ L n), Gk k) ≤ 1 / 40000 * (n : ℝ) := by
    have h1 := split_dyadic (L n) ((B n).indicator (G n))
      (ind_integrable (measurable_B n) (G_continuous n) 0 1)
    rw [Finset.sum_congr rfl (fun k _ => hGk k), ← h1]
    exact hG n hNG
  have hLsum : (∑ k ∈ Finset.range (2 ^ L n), Lk k) ≤ (n : ℝ) / 5933952 := by
    have h1 := split_dyadic (L n) (fun t => ‖spec n (low n) t‖ ^ 2)
      (hlowc.intervalIntegrable _ _)
    rw [Finset.sum_congr rfl (fun k _ => hLk k), ← h1]
    exact hlow n hNlow he
  have hDsum : (∑ k ∈ (hitset n).filter (fun k => (Q n) ^ 2 < qf k), Dk k) ≤
      1 / 40000 * (n : ℝ) := by
    rw [Finset.sum_congr rfl (fun k _ => hDk k)]
    exact hML n hNL qf af (fun k hk => hqa k (hkH k hk))
  have hMsum : (∑ k ∈ hitset n, Mk k) ≤ 1 / 40000 * (n : ℝ) + 1 / 40000 * (n : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (hitset n) (fun k => (Q n) ^ 2 < qf k) Mk]
    have h1 : (∑ k ∈ (hitset n).filter (fun k => (Q n) ^ 2 < qf k), Mk k) ≤
        ∑ k ∈ (hitset n).filter (fun k => (Q n) ^ 2 < qf k), Dk k :=
      Finset.sum_le_sum (fun k _ => hMl k)
    have h2 : (∑ k ∈ (hitset n).filter (fun k => ¬ (Q n) ^ 2 < qf k), Mk k) ≤
        ∑ k ∈ (hitset n).filter (fun k => ¬ (Q n) ^ 2 < qf k), Gk k :=
      Finset.sum_le_sum (fun k hk =>
        hMs k (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2)
    have h3 : (∑ k ∈ (hitset n).filter (fun k => ¬ (Q n) ^ 2 < qf k), Gk k) ≤
        ∑ k ∈ Finset.range (2 ^ L n), Gk k :=
      Finset.sum_le_sum_of_subset_of_nonneg
        ((Finset.filter_subset _ _).trans (hitset_subset n)) (fun k _ _ => hGk0 k)
    linarith
  have hLsum' : (∑ k ∈ hitset n, Lk k) ≤ (n : ℝ) / 5933952 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (hitset_subset n) (fun k _ _ => hLk0 k)) hLsum
  -- conclusion
  rw [hI]
  have hsum : (∑ k ∈ hitset n, Ik k) ≤
      3 * (∑ k ∈ hitset n, Ek k) + 3 * (∑ k ∈ hitset n, Mk k) + 3 * (∑ k ∈ hitset n, Lk k) := by
    have h1 := Finset.sum_le_sum hper
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum] at h1
    exact h1
  linarith

end
end Packet34

theorem Conjectures.Cuts.Taske4bb6237620b33100a2f4df0 : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x2) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), ↑(x4 x6) * x2 (↑x6 * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - ↑x8 / ↑x7| ≤ ↑(x4 x5) / (↑x7 * ↑x5)}; have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) => if x7 ^ (3 : ℕ) ≤ x6 then x1 x7 else (0 : ℝ); have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) => x1 x8 - x6 x7 x8; have x8 : ℕ → ℕ := fun (x8 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x8 / (2 : ℕ)); have x9 : ℕ → ℝ → ℝ := fun (x9 : ℕ) (x10 : ℝ) => (∑ x11 ∈ Finset.range (x8 x9), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x11 + (1 : ℕ)) * x10)) / ↑(x8 x9); have x10 : ℕ → Set ℝ := fun (x10 : ℕ) => {x11 : ℝ | x11 ∉ x5 x10 ∧ (1 / 2 : ℝ) < x9 x10 x11}; ∃ (x11 : ℕ), ∀ x12 ≥ x11, Even x12 → intervalIntegral ((x10 x12 ∩ {x15 : ℝ | (3 / 4 : ℝ) < x9 x12 x15}).indicator fun (x15 : ℝ) => ‖x3 x12 (x7 x12) x15‖ ^ (2 : ℕ)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume ≤ ↑x12 / (1152 : ℝ)) := by
  exact Packet34.main
