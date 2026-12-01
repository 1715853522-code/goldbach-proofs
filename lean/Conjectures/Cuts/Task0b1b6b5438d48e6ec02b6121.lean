import Mathlib
import Main
import Conjectures.Goldbach.FrontierSqrtModulusArcBand
import Conjectures.Goldbach.PacketAllRationalModelMass
import Conjectures.Goldbach.PacketEnergyFromRationalRegions
import Conjectures.Cuts.Task72a4b2158744eb246df08717
import Conjectures.Cuts.Task97f2f73c3f4d394af1f5c84a

namespace LongLag0b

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

end LongLag0b

namespace LongLag0b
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
end LongLag0b

namespace LongLag0b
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
end LongLag0b

namespace LongLag0b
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
end LongLag0b

namespace LongLag0b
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
end LongLag0b

namespace LongLag0b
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
end LongLag0b

namespace LongLag0b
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
end LongLag0b

namespace LongLag0b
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
end LongLag0b

namespace LongLag0b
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
end LongLag0b

namespace LongLag0b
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
end LongLag0b

namespace LongLag0b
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
end LongLag0b

namespace LongLag0b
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
end LongLag0b

namespace LongLag0b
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
end LongLag0b

namespace LongLag0b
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
end LongLag0b

namespace LongLag0b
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
end LongLag0b

namespace LongLag0b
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
end LongLag0b

namespace LongLag0b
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
end LongLag0b

namespace LongLag0b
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
end LongLag0b

namespace LongLag0b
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
end LongLag0b

namespace LongLag0b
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
end LongLag0b

namespace LongLag0b

noncomputable section

/-! ### Definitions for the long lags -/

/-- Lag autocorrelation of the statement. -/
def A (n h : ℕ) (f : ℕ → ℝ) : ℝ := ∑ k ∈ Finset.range (n + (1 : ℕ) - h), f k * f (k + h)

/-- Wheel density of the statement. -/
def c30 (h : ℕ) : ℝ :=
  if (2 : ℕ) ∣ h then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ h then (2 : ℝ) else (1 : ℝ)) *
    if (5 : ℕ) ∣ h then (4 : ℝ) else (3 : ℝ) else (0 : ℝ)

/-- Wheel weight (second statement). -/
def wheel (k : ℕ) : ℝ := if k.Coprime (30 : ℕ) then (30 / 8 : ℝ) else (0 : ℝ)

/-- Mask coefficient of the statement. -/
def V (n h : ℕ) : ℝ :=
  intervalIntegral ((B n).indicator fun t : ℝ => Real.cos ((2 : ℝ) * Real.pi * (h : ℝ) * t))
    (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume

/-- Signed excess of the prime pair correlation at lag `h`. -/
def D (n h : ℕ) : ℝ := A n h (high n) - ((n + (1 : ℕ) - h : ℕ) : ℝ) * c30 h

/-- The sine wave of lag `h`, divided by its frequency: a primitive of `cos (2 pi h t)`. -/
def sw (h : ℕ) (x : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * (h : ℝ) * x) / (2 * Real.pi * (h : ℝ))

/-- The sine kernel of the lag window `(H1, H2]`. -/
def kap (H1 H2 : ℕ) (x : ℝ) : ℝ := ∑ h ∈ Finset.Ioc H1 H2, sw h x

/-- The model kernel of the lag window: the lag sum of the Dirichlet kernel. -/
def Fs (n H1 H2 : ℕ) (x : ℝ) : ℝ :=
  ∑ h ∈ Finset.Ioc H1 H2, ((n + 1 - h : ℕ) : ℝ) * sw h x

/-- The wheel part of the primitive. -/
def Mod (n H1 H2 : ℕ) (z : ℝ) : ℝ :=
  ∑ h ∈ Finset.Ioc H1 H2, ((n + 1 - h : ℕ) : ℝ) * c30 h * sw h z

/-- The prime part of the primitive. -/
def Gp (n H1 H2 : ℕ) (z : ℝ) : ℝ := ∑ h ∈ Finset.Ioc H1 H2, A n h (high n) * sw h z

/-- The primitive of the lag polynomial of the window. -/
def Gf (n H1 H2 : ℕ) (z : ℝ) : ℝ := ∑ h ∈ Finset.Ioc H1 H2, D n h * sw h z

/-- The lag polynomial of the window: the derivative of `Gf`. -/
def Gd (n H1 H2 : ℕ) (t : ℝ) : ℝ :=
  ∑ h ∈ Finset.Ioc H1 H2, D n h * Real.cos ((2 : ℝ) * Real.pi * (h : ℝ) * t)

/-- An active point: the packet is at least one half there and the point is inside no open arc. -/
def act (n : ℕ) (z : ℝ) : Prop :=
  (L n : ℝ) / 2 ≤ P (L n) z ∧ ∀ q a : ℕ, 1 ≤ q → q ≤ Q n → a ≤ q → a.Coprime q →
    ((Q n : ℕ) : ℝ) / ((q : ℝ) * (n : ℝ)) ≤ |z - (a : ℝ) / (q : ℝ)|

open Classical in
/-- The resonance weight of a point at signed distance `β` from a fraction with denominator `q`. -/
def resw (n q : ℕ) (β : ℝ) : ℝ :=
  if q ∣ 30 ∨ ¬ Squarefree q then 0
  else min ((n : ℝ) + 1) (1 / |β|) / ((q.totient : ℕ) : ℝ) ^ 2

open Classical in
/-- Number of reduced numerators of `q` whose fraction is close to the mask at one half. -/
def cnt2 (n q : ℕ) : ℕ :=
  ((Finset.range (q + 1)).filter (fun a : ℕ => a.Coprime q ∧
    (L n : ℝ) / 2 - 13 < P (L n) ((a : ℝ) / (q : ℝ)))).card

open Classical in
/-- The points of a finite set in a window of the length of one cell. -/
def win (n : ℕ) (T : Finset ℝ) (x : ℝ) : Finset ℝ :=
  T.filter (fun z => x ≤ z ∧ z ≤ x + 1 / (2 : ℝ) ^ L n)

/-- The properties of the finite set of active boundary points. -/
def good (n : ℕ) (T : Finset ℝ) : Prop :=
  (∀ z ∈ T, 0 < z ∧ z < 1 ∧ act n z) ∧ ∀ x : ℝ, (win n T x).card ≤ 17

/-- A choice of fractions for the points of `T`: denominators up to the square root, distance at most
`1 / (q sqrt n)`. -/
def approx (n : ℕ) (T : Finset ℝ) (qf af : ℝ → ℕ) : Prop :=
  ∀ z ∈ T, 1 ≤ qf z ∧ ((qf z : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) ∧ af z ≤ qf z ∧ (af z).Coprime (qf z) ∧
    |z - (af z : ℝ) / (qf z : ℝ)| ≤ 1 / ((qf z : ℝ) * Real.sqrt (n : ℝ))

theorem sw_continuous (h : ℕ) : Continuous (sw h) := by
  unfold sw
  fun_prop

theorem kap_continuous (H1 H2 : ℕ) : Continuous (kap H1 H2) := by
  unfold kap
  exact continuous_finsetSum _ (fun h _ => sw_continuous h)

theorem mem_win {n : ℕ} {T : Finset ℝ} {x z : ℝ} :
    z ∈ win n T x ↔ z ∈ T ∧ x ≤ z ∧ z ≤ x + 1 / (2 : ℝ) ^ L n := by
  classical
  unfold win
  rw [Finset.mem_filter]

end

end LongLag0b

namespace LongLag0b
noncomputable section

/-- The sine wave of lag `h >= 1` is a primitive of `cos (2 pi h t)`. -/
theorem sw_hasDerivAt (h : ℕ) (hh : 1 ≤ h) (t : ℝ) :
    HasDerivAt (sw h) (Real.cos ((2 : ℝ) * Real.pi * (h : ℝ) * t)) t := by
  have hh0 : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hc : (2 : ℝ) * Real.pi * (h : ℝ) ≠ 0 :=
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) hh0).ne'
  have h1 : HasDerivAt (fun x : ℝ => (2 : ℝ) * Real.pi * (h : ℝ) * x)
      ((2 : ℝ) * Real.pi * (h : ℝ) * 1) t :=
    (hasDerivAt_id t).const_mul ((2 : ℝ) * Real.pi * (h : ℝ))
  have h2 := (h1.sin).div_const ((2 : ℝ) * Real.pi * (h : ℝ))
  have e : Real.cos ((2 : ℝ) * Real.pi * (h : ℝ) * t) * ((2 : ℝ) * Real.pi * (h : ℝ) * 1) /
      ((2 : ℝ) * Real.pi * (h : ℝ)) = Real.cos ((2 : ℝ) * Real.pi * (h : ℝ) * t) := by
    rw [mul_one, mul_div_assoc, div_self hc, mul_one]
  rw [e] at h2
  have e0 : sw h = fun x : ℝ =>
      Real.sin ((2 : ℝ) * Real.pi * (h : ℝ) * x) / ((2 : ℝ) * Real.pi * (h : ℝ)) := by
    funext x
    rfl
  rw [e0]
  exact h2

/-- `Gf` is a primitive of the lag polynomial `Gd`. -/
theorem Gf_hasDerivAt (n H1 H2 : ℕ) (t : ℝ) : HasDerivAt (Gf n H1 H2) (Gd n H1 H2 t) t := by
  have e0 : Gf n H1 H2 = fun z : ℝ => ∑ h ∈ Finset.Ioc H1 H2, D n h * sw h z := by
    funext z
    rfl
  rw [e0]
  unfold Gd
  apply HasDerivAt.fun_sum
  intro h hh
  have h1 : 1 ≤ h := by
    have h2 := (Finset.mem_Ioc.mp hh).1
    omega
  exact (sw_hasDerivAt h h1 t).const_mul (D n h)

theorem Gd_continuous (n H1 H2 : ℕ) : Continuous (Gd n H1 H2) := by
  unfold Gd
  apply continuous_finsetSum
  intro h _
  exact continuous_const.mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))

/-- The lag sum of the statement is the integral of the lag polynomial over the mask. -/
theorem lag_sum_integral (n H1 H2 : ℕ) :
    (∑ h ∈ Finset.Ioc H1 H2, D n h * V n h) =
      ∫ t in (0 : ℝ)..1, (B n).indicator (Gd n H1 H2) t := by
  have hcont : ∀ h : ℕ,
      Continuous (fun t : ℝ => Real.cos ((2 : ℝ) * Real.pi * (h : ℝ) * t)) := by
    intro h
    exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hint : ∀ h ∈ Finset.Ioc H1 H2, IntervalIntegrable
      (fun t : ℝ => D n h *
        (B n).indicator (fun s : ℝ => Real.cos ((2 : ℝ) * Real.pi * (h : ℝ) * s)) t)
      MeasureTheory.volume 0 1 := by
    intro h _
    exact (ind_integrable (measurable_B n) (hcont h) 0 1).const_mul (D n h)
  have e1 : ∀ t : ℝ, (B n).indicator (Gd n H1 H2) t =
      ∑ h ∈ Finset.Ioc H1 H2, D n h *
        (B n).indicator (fun s : ℝ => Real.cos ((2 : ℝ) * Real.pi * (h : ℝ) * s)) t := by
    intro t
    by_cases ht : t ∈ B n
    · rw [Set.indicator_of_mem ht]
      unfold Gd
      apply Finset.sum_congr rfl
      intro h _
      rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      symm
      apply Finset.sum_eq_zero
      intro h _
      rw [Set.indicator_of_notMem ht, mul_zero]
  have e2 : (∫ t in (0 : ℝ)..1, (B n).indicator (Gd n H1 H2) t) =
      ∫ t in (0 : ℝ)..1, ∑ h ∈ Finset.Ioc H1 H2, D n h *
        (B n).indicator (fun s : ℝ => Real.cos ((2 : ℝ) * Real.pi * (h : ℝ) * s)) t := by
    apply intervalIntegral.integral_congr
    intro t _
    exact e1 t
  rw [e2, intervalIntegral.integral_finsetSum hint]
  apply Finset.sum_congr rfl
  intro h _
  rw [intervalIntegral.integral_const_mul]
  rfl

/-- The primitive is the prime part minus the wheel part. -/
theorem Gf_split (n H1 H2 : ℕ) (z : ℝ) : Gf n H1 H2 z = Gp n H1 H2 z - Mod n H1 H2 z := by
  unfold Gf Gp Mod
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro h _
  unfold D
  ring

end
end LongLag0b

namespace LongLag0b
noncomputable section

theorem li_ph_add (x y : ℝ) : ph (x + y) = ph x * ph y := by
  unfold ph
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem li_ph_conj (x : ℝ) : (starRingEnd ℂ) (ph x) = ph (-x) := by
  unfold ph
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem li_ph_im (x : ℝ) : (ph x).im = Real.sin (2 * Real.pi * x) := by
  unfold ph
  exact Complex.exp_ofReal_mul_I_im _

/-- Orthogonality: the integral over a period of a character with an integer frequency. -/
theorem li_mode (j : ℤ) :
    (∫ t in (0 : ℝ)..1, ph ((j : ℝ) * t)) = if j = 0 then (1 : ℂ) else 0 := by
  by_cases hj : j = 0
  · rw [ite_eq_left hj]
    subst hj
    have e : ∀ t : ℝ, ph (((0 : ℤ) : ℝ) * t) = 1 := by
      intro t
      unfold ph
      rw [Int.cast_zero, zero_mul, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    have e2 : (∫ t in (0 : ℝ)..1, ph (((0 : ℤ) : ℝ) * t)) = ∫ _t in (0 : ℝ)..1, (1 : ℂ) := by
      apply intervalIntegral.integral_congr
      intro t _
      exact e t
    rw [e2, intervalIntegral.integral_const, sub_zero, one_smul]
  · rw [ite_eq_right hj]
    have hc : (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hj)
        (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
          Complex.I_ne_zero)
    have he : ∀ t : ℝ, ph ((j : ℝ) * t) =
        Complex.exp ((j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ)) := by
      intro t
      unfold ph
      congr 1
      push_cast
      ring
    have e2 : (∫ t in (0 : ℝ)..1, ph ((j : ℝ) * t)) =
        ∫ t in (0 : ℝ)..1, Complex.exp ((j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ)) := by
      apply intervalIntegral.integral_congr
      intro t _
      exact he t
    rw [e2, integral_exp_mul_complex hc, Complex.ofReal_one, mul_one, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]

/-- One mode with a constant coefficient. -/
theorem li_cell (c : ℂ) (j : ℤ) :
    (∫ t in (0 : ℝ)..1, c * ph ((j : ℝ) * t)) = if j = 0 then c else 0 := by
  rw [intervalIntegral.integral_const_mul, li_mode]
  by_cases hj : j = 0
  · rw [ite_eq_left hj, ite_eq_left hj, mul_one]
  · rw [ite_eq_right hj, ite_eq_right hj, mul_zero]

/-- A double sum of modes: only the modes of frequency zero survive the integral. -/
theorem li_double (s : Finset ℕ) (c : ℕ → ℕ → ℂ) (j : ℕ → ℕ → ℤ) :
    (∫ t in (0 : ℝ)..1, ∑ k ∈ s, ∑ m ∈ s, c k m * ph ((j k m : ℝ) * t)) =
      ∑ k ∈ s, ∑ m ∈ s, if j k m = 0 then c k m else 0 := by
  have hcont : ∀ k m : ℕ, Continuous (fun t : ℝ => c k m * ph ((j k m : ℝ) * t)) := by
    intro k m
    exact continuous_const.mul (ph_continuous.comp (continuous_const.mul continuous_id))
  have hk : ∀ k ∈ s, IntervalIntegrable
      (fun t : ℝ => ∑ m ∈ s, c k m * ph ((j k m : ℝ) * t)) MeasureTheory.volume 0 1 := by
    intro k _
    exact (continuous_finsetSum s (fun m _ => hcont k m)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_finsetSum hk]
  apply Finset.sum_congr rfl
  intro k _
  have hm : ∀ m ∈ s, IntervalIntegrable
      (fun t : ℝ => c k m * ph ((j k m : ℝ) * t)) MeasureTheory.volume 0 1 := by
    intro m _
    exact (hcont k m).intervalIntegrable 0 1
  rw [intervalIntegral.integral_finsetSum hm]
  apply Finset.sum_congr rfl
  intro m _
  exact li_cell (c k m) (j k m)

/-- The pairs of indices up to `n` with difference `h`. -/
theorem li_comb (n h : ℕ) (g : ℕ → ℕ → ℂ) :
    (∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
      if (k : ℤ) - (m : ℤ) - (h : ℤ) = 0 then g k m else 0) =
      ∑ m ∈ Finset.range (n + 1 - h), g (m + h) m := by
  rw [Finset.sum_comm]
  have inner : ∀ m ∈ Finset.range (n + 1),
      (∑ k ∈ Finset.range (n + 1), if (k : ℤ) - (m : ℤ) - (h : ℤ) = 0 then g k m else 0) =
        if m + h ∈ Finset.range (n + 1) then g (m + h) m else 0 := by
    intro m _
    rw [← Finset.sum_ite_eq' (Finset.range (n + 1)) (m + h) (fun k => g k m)]
    apply Finset.sum_congr rfl
    intro k _
    have hiff : ((k : ℤ) - (m : ℤ) - (h : ℤ) = 0) ↔ k = m + h := by omega
    by_cases hc : k = m + h
    · rw [ite_eq_left hc, ite_eq_left (hiff.mpr hc)]
    · rw [ite_eq_right hc, ite_eq_right (fun h' => hc (hiff.mp h'))]
  rw [Finset.sum_congr rfl inner]
  have hsub : Finset.range (n + 1 - h) ⊆ Finset.range (n + 1) := by
    intro m hm
    rw [Finset.mem_range] at hm ⊢
    omega
  have h3 : (∑ m ∈ Finset.range (n + 1 - h), g (m + h) m) =
      ∑ m ∈ Finset.range (n + 1 - h),
        if m + h ∈ Finset.range (n + 1) then g (m + h) m else 0 := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mem_range] at hm
    rw [ite_eq_left (Finset.mem_range.mpr (by omega))]
  rw [h3]
  symm
  apply Finset.sum_subset hsub
  intro m hm hm'
  rw [Finset.mem_range] at hm hm'
  have hnot : ¬ (m + h ∈ Finset.range (n + 1)) := by
    rw [Finset.mem_range]
    omega
  rw [ite_eq_right hnot]

/-- One term of the expansion of the squared modulus times the shifted character. -/
theorem li_term (a b : ℝ) (k m h : ℕ) (z t : ℝ) :
    ((a : ℂ) * ph ((k : ℝ) * t)) * ((b : ℂ) * ph (-((m : ℝ) * t))) * ph ((h : ℝ) * (z - t)) =
      (((a * b : ℝ) : ℂ) * ph ((h : ℝ) * z)) *
        ph ((((k : ℤ) - (m : ℤ) - (h : ℤ) : ℤ) : ℝ) * t) := by
  have e1 : ph ((h : ℝ) * (z - t)) = ph ((h : ℝ) * z) * ph (-((h : ℝ) * t)) := by
    rw [← li_ph_add]
    congr 1
    ring
  have e2 : ph ((((k : ℤ) - (m : ℤ) - (h : ℤ) : ℤ) : ℝ) * t) =
      ph ((k : ℝ) * t) * ph (-((m : ℝ) * t)) * ph (-((h : ℝ) * t)) := by
    rw [← li_ph_add, ← li_ph_add]
    congr 1
    push_cast
    ring
  rw [e1, e2]
  push_cast
  ring

/-- The integrand is the imaginary part of a double sum of modes. -/
theorem li_pointwise (n h : ℕ) (f : ℕ → ℝ) (z t : ℝ) :
    ‖spec n f t‖ ^ 2 * Real.sin (2 * Real.pi * (h : ℝ) * (z - t)) =
      (∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
        (((f k * f m : ℝ) : ℂ) * ph ((h : ℝ) * z)) *
          ph ((((k : ℤ) - (m : ℤ) - (h : ℤ) : ℤ) : ℝ) * t)).im := by
  have hsq : (((‖spec n f t‖ ^ 2 : ℝ)) : ℂ) = spec n f t * (starRingEnd ℂ) (spec n f t) := by
    rw [Complex.mul_conj', Complex.ofReal_pow]
  have hconj : (starRingEnd ℂ) (spec n f t) =
      ∑ m ∈ Finset.range (n + 1), ((f m : ℝ) : ℂ) * ph (-((m : ℝ) * t)) := by
    unfold spec
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [map_mul, Complex.conj_ofReal, li_ph_conj]
  have hexp : (((‖spec n f t‖ ^ 2 : ℝ)) : ℂ) * ph ((h : ℝ) * (z - t)) =
      ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
        (((f k * f m : ℝ) : ℂ) * ph ((h : ℝ) * z)) *
          ph ((((k : ℤ) - (m : ℤ) - (h : ℤ) : ℤ) : ℝ) * t) := by
    rw [hsq, hconj]
    unfold spec
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    exact li_term (f k) (f m) k m h z t
  rw [← hexp, Complex.im_ofReal_mul, li_ph_im]
  congr 2
  ring

/-- The lag `h >= 1` of the squared modulus of an exponential sum with real coefficients,
tested against a shifted sine. -/
theorem lag_identity (n h : ℕ) (hh : 1 ≤ h) (f : ℕ → ℝ) (z : ℝ) :
    (∫ t in (0 : ℝ)..1, ‖spec n f t‖ ^ 2 * Real.sin (2 * Real.pi * (h : ℝ) * (z - t))) =
      A n h f * Real.sin (2 * Real.pi * (h : ℝ) * z) := by
  have _h1 : 1 ≤ h := hh
  have e1 : (∫ t in (0 : ℝ)..1,
        ‖spec n f t‖ ^ 2 * Real.sin (2 * Real.pi * (h : ℝ) * (z - t))) =
      ∫ t in (0 : ℝ)..1, Complex.imCLM (∑ k ∈ Finset.range (n + 1),
        ∑ m ∈ Finset.range (n + 1), (((f k * f m : ℝ) : ℂ) * ph ((h : ℝ) * z)) *
          ph ((((k : ℤ) - (m : ℤ) - (h : ℤ) : ℤ) : ℝ) * t)) := by
    apply intervalIntegral.integral_congr
    intro t _
    exact li_pointwise n h f z t
  have hint : IntervalIntegrable (fun t : ℝ => ∑ k ∈ Finset.range (n + 1),
      ∑ m ∈ Finset.range (n + 1), (((f k * f m : ℝ) : ℂ) * ph ((h : ℝ) * z)) *
        ph ((((k : ℤ) - (m : ℤ) - (h : ℤ) : ℤ) : ℝ) * t)) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ (fun k _ => continuous_finsetSum _ (fun m _ =>
      continuous_const.mul (ph_continuous.comp (continuous_const.mul continuous_id))))
  have e2 : (∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range (n + 1),
      ∑ m ∈ Finset.range (n + 1), (((f k * f m : ℝ) : ℂ) * ph ((h : ℝ) * z)) *
        ph ((((k : ℤ) - (m : ℤ) - (h : ℤ) : ℤ) : ℝ) * t)) =
      ((A n h f : ℝ) : ℂ) * ph ((h : ℝ) * z) := by
    rw [li_double (Finset.range (n + 1))
      (fun k m : ℕ => ((f k * f m : ℝ) : ℂ) * ph ((h : ℝ) * z))
      (fun k m : ℕ => (k : ℤ) - (m : ℤ) - (h : ℤ))]
    rw [li_comb n h (fun k m : ℕ => ((f k * f m : ℝ) : ℂ) * ph ((h : ℝ) * z))]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum]
    congr 2
    unfold A
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [e1, Complex.imCLM.intervalIntegral_comp_comm hint, e2, Complex.imCLM_apply,
    Complex.im_ofReal_mul, li_ph_im]
  congr 2
  ring

end
end LongLag0b

namespace LongLag0b
noncomputable section

/-- Parseval for the exponential sum. -/
theorem parseval_spec (n : ℕ) (f : ℕ → ℝ) :
    (∫ t in (0 : ℝ)..1, ‖spec n f t‖ ^ 2) = ∑ k ∈ Finset.range (n + 1), f k ^ 2 := by
  have h := GoldbachWindow.parseval (n + 1) (fun k : ℕ => ((f k : ℝ) : ℂ))
  have e1 : (∫ t in (0 : ℝ)..1, ‖spec n f t‖ ^ 2) =
      ∫ t in (0 : ℝ)..1,
        ‖GoldbachWindow.poly (n + 1) (fun k : ℕ => ((f k : ℝ) : ℂ)) t‖ ^ 2 := rfl
  rw [e1, h]
  apply Finset.sum_congr rfl
  intro k _
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

end
end LongLag0b

namespace LongLag0b
noncomputable section

/-- The lag sum of a window against the sine waves is the energy tested against the sine kernel. -/
theorem gp_integral (n H1 H2 : ℕ) (f : ℕ → ℝ) (z : ℝ) :
    (∑ h ∈ Finset.Ioc H1 H2, A n h f * sw h z) =
      ∫ t in (0 : ℝ)..1, ‖spec n f t‖ ^ 2 * kap H1 H2 (z - t) := by
  have hcont : ∀ h : ℕ, Continuous (fun t : ℝ => ‖spec n f t‖ ^ 2 * sw h (z - t)) := by
    intro h
    exact (((spec_continuous n f).norm).pow 2).mul
      ((sw_continuous h).comp (continuous_const.sub continuous_id))
  have e1 : (∫ t in (0 : ℝ)..1, ‖spec n f t‖ ^ 2 * kap H1 H2 (z - t)) =
      ∫ t in (0 : ℝ)..1, ∑ h ∈ Finset.Ioc H1 H2, ‖spec n f t‖ ^ 2 * sw h (z - t) := by
    apply intervalIntegral.integral_congr
    intro t _
    show ‖spec n f t‖ ^ 2 * kap H1 H2 (z - t) =
      ∑ h ∈ Finset.Ioc H1 H2, ‖spec n f t‖ ^ 2 * sw h (z - t)
    unfold kap
    rw [Finset.mul_sum]
  have hint : ∀ h ∈ Finset.Ioc H1 H2, IntervalIntegrable
      (fun t : ℝ => ‖spec n f t‖ ^ 2 * sw h (z - t)) MeasureTheory.volume 0 1 := by
    intro h _
    exact (hcont h).intervalIntegrable 0 1
  rw [e1, intervalIntegral.integral_finsetSum hint]
  apply Finset.sum_congr rfl
  intro h hh
  have h1 : 1 ≤ h := by
    have h2 := (Finset.mem_Ioc.mp hh).1
    omega
  have e2 : (∫ t in (0 : ℝ)..1, ‖spec n f t‖ ^ 2 * sw h (z - t)) =
      (∫ t in (0 : ℝ)..1, ‖spec n f t‖ ^ 2 * Real.sin (2 * Real.pi * (h : ℝ) * (z - t))) /
        (2 * Real.pi * (h : ℝ)) := by
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro t _
    show ‖spec n f t‖ ^ 2 * sw h (z - t) =
      ‖spec n f t‖ ^ 2 * Real.sin (2 * Real.pi * (h : ℝ) * (z - t)) / (2 * Real.pi * (h : ℝ))
    unfold sw
    rw [mul_div_assoc]
  rw [e2, lag_identity n h h1 f z]
  unfold sw
  rw [mul_div_assoc]

end
end LongLag0b

namespace LongLag0b
noncomputable section

theorem mt_kern_periodic (n : ℕ) (u : ℝ) : kern n (u + 1) = kern n u := by
  rw [ml_kern_eq, ml_kern_eq]
  exact GoldbachGRHKernel.kernel_periodic n u

theorem mt_sw_periodic (h : ℕ) (y : ℝ) : sw h (y - 1) = sw h y := by
  unfold sw
  have e : 2 * Real.pi * (h : ℝ) * (y - 1) =
      2 * Real.pi * (h : ℝ) * y - (h : ℝ) * (2 * Real.pi) := by ring
  rw [e, Real.sin_sub_nat_mul_two_pi]

theorem mt_kap_periodic (H1 H2 : ℕ) (y : ℝ) : kap H1 H2 (y - 1) = kap H1 H2 y := by
  unfold kap
  exact Finset.sum_congr rfl (fun h _ => mt_sw_periodic h y)

/-- The Dirichlet kernel is the exponential sum with all coefficients one. -/
theorem mt_kern_spec (n : ℕ) (u : ℝ) : kern n u = spec n (fun _ => (1 : ℝ)) u := by
  unfold kern spec
  apply Finset.sum_congr rfl
  intro k _
  rw [Complex.ofReal_one, one_mul]

/-- The lag correlation of the constant one. -/
theorem mt_A_one (n h : ℕ) : A n h (fun _ => (1 : ℝ)) = ((n + 1 - h : ℕ) : ℝ) := by
  unfold A
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, mul_one]

/-- The energy of the Dirichlet kernel tested against the sine kernel centred at `y`. -/
theorem mt_centre (n H1 H2 : ℕ) (y : ℝ) :
    (∫ u in (0 : ℝ)..1, ‖kern n u‖ ^ 2 * kap H1 H2 (y - u)) = Fs n H1 H2 y := by
  have e1 : (∫ u in (0 : ℝ)..1, ‖kern n u‖ ^ 2 * kap H1 H2 (y - u)) =
      ∫ u in (0 : ℝ)..1, ‖spec n (fun _ => (1 : ℝ)) u‖ ^ 2 * kap H1 H2 (y - u) := by
    apply intervalIntegral.integral_congr
    intro u _
    show ‖kern n u‖ ^ 2 * kap H1 H2 (y - u) =
      ‖spec n (fun _ => (1 : ℝ)) u‖ ^ 2 * kap H1 H2 (y - u)
    rw [mt_kern_spec]
  rw [e1, ← gp_integral n H1 H2 (fun _ => (1 : ℝ)) y]
  unfold Fs
  apply Finset.sum_congr rfl
  intro h _
  rw [mt_A_one]

/-- The energy of the local model tested against the sine kernel is the model kernel exactly. -/
theorem main_term (n H1 H2 q a : ℕ) (z : ℝ) :
    (∫ t in (0 : ℝ)..1, ‖mdl n q a t‖ ^ 2 * kap H1 H2 (z - t)) =
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 *
        Fs n H1 H2 (z - (a : ℝ) / (q : ℝ)) := by
  have hp : Function.Periodic
      (fun u : ℝ => ‖kern n u‖ ^ 2 * kap H1 H2 (z - (a : ℝ) / (q : ℝ) - u)) 1 := by
    intro u
    show ‖kern n (u + 1)‖ ^ 2 * kap H1 H2 (z - (a : ℝ) / (q : ℝ) - (u + 1)) =
      ‖kern n u‖ ^ 2 * kap H1 H2 (z - (a : ℝ) / (q : ℝ) - u)
    have e : z - (a : ℝ) / (q : ℝ) - (u + 1) = (z - (a : ℝ) / (q : ℝ) - u) - 1 := by ring
    rw [mt_kern_periodic, e, mt_kap_periodic]
  have e1 : (∫ t in (0 : ℝ)..1, ‖mdl n q a t‖ ^ 2 * kap H1 H2 (z - t)) =
      ∫ t in (0 : ℝ)..1,
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 *
          ((fun u : ℝ => ‖kern n u‖ ^ 2 * kap H1 H2 (z - (a : ℝ) / (q : ℝ) - u))
            (t - (a : ℝ) / (q : ℝ))) := by
    apply intervalIntegral.integral_congr
    intro t _
    show ‖mdl n q a t‖ ^ 2 * kap H1 H2 (z - t) =
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 *
        (‖kern n (t - (a : ℝ) / (q : ℝ))‖ ^ 2 *
          kap H1 H2 (z - (a : ℝ) / (q : ℝ) - (t - (a : ℝ) / (q : ℝ))))
    have e : z - (a : ℝ) / (q : ℝ) - (t - (a : ℝ) / (q : ℝ)) = z - t := by ring
    rw [ml_mdl_sq, mul_assoc, e]
  have e2 : (∫ t in (0 : ℝ)..1,
        (fun u : ℝ => ‖kern n u‖ ^ 2 * kap H1 H2 (z - (a : ℝ) / (q : ℝ) - u))
          (t - (a : ℝ) / (q : ℝ))) =
      ∫ u in (0 - (a : ℝ) / (q : ℝ))..(1 - (a : ℝ) / (q : ℝ)),
        (fun u : ℝ => ‖kern n u‖ ^ 2 * kap H1 H2 (z - (a : ℝ) / (q : ℝ) - u)) u :=
    intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => ‖kern n u‖ ^ 2 * kap H1 H2 (z - (a : ℝ) / (q : ℝ) - u)) ((a : ℝ) / (q : ℝ))
  have e3 := hp.intervalIntegral_add_eq (0 - (a : ℝ) / (q : ℝ)) 0
  have e4 : (0 : ℝ) - (a : ℝ) / (q : ℝ) + 1 = 1 - (a : ℝ) / (q : ℝ) := by ring
  rw [zero_add, e4] at e3
  have e5 : (∫ x in (0 : ℝ)..1,
        (fun u : ℝ => ‖kern n u‖ ^ 2 * kap H1 H2 (z - (a : ℝ) / (q : ℝ) - u)) x) =
      Fs n H1 H2 (z - (a : ℝ) / (q : ℝ)) := mt_centre n H1 H2 (z - (a : ℝ) / (q : ℝ))
  rw [e1, intervalIntegral.integral_const_mul, e2, e3, e5]

end
end LongLag0b

namespace LongLag0b
noncomputable section

/-- Abel inequality: nonnegative decreasing weights against terms whose initial sums are bounded. -/
theorem kb_abel (f g : ℕ → ℝ) (M : ℝ) (hf0 : ∀ i : ℕ, 0 ≤ f i) (hf : ∀ i : ℕ, f (i + 1) ≤ f i)
    (hg : ∀ m : ℕ, |∑ i ∈ Finset.range m, g i| ≤ M) (m : ℕ) :
    |∑ i ∈ Finset.range m, f i * g i| ≤ f 0 * M := by
  have key : ∀ k : ℕ, |∑ i ∈ Finset.range k, f i * g i - f k * ∑ i ∈ Finset.range k, g i| ≤
      (f 0 - f k) * M := by
    intro k
    induction k with
    | zero =>
      rw [Finset.sum_range_zero, Finset.sum_range_zero, mul_zero, sub_zero, abs_zero, sub_self,
        zero_mul]
    | succ k ih =>
      have e : ∑ i ∈ Finset.range (k + 1), f i * g i -
            f (k + 1) * ∑ i ∈ Finset.range (k + 1), g i =
          (∑ i ∈ Finset.range k, f i * g i - f k * ∑ i ∈ Finset.range k, g i) +
            (f k - f (k + 1)) * ∑ i ∈ Finset.range (k + 1), g i := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        ring
      rw [e]
      have h1 : |(f k - f (k + 1)) * ∑ i ∈ Finset.range (k + 1), g i| ≤
          (f k - f (k + 1)) * M := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hf k))]
        exact mul_le_mul_of_nonneg_left (hg (k + 1)) (sub_nonneg.mpr (hf k))
      have h2 := abs_add_le
        (∑ i ∈ Finset.range k, f i * g i - f k * ∑ i ∈ Finset.range k, g i)
        ((f k - f (k + 1)) * ∑ i ∈ Finset.range (k + 1), g i)
      have h3 : (f 0 - f k) * M + (f k - f (k + 1)) * M = (f 0 - f (k + 1)) * M := by ring
      linarith
  have h3 := key m
  have h4 : |∑ i ∈ Finset.range m, f i * g i| ≤
      |∑ i ∈ Finset.range m, f i * g i - f m * ∑ i ∈ Finset.range m, g i| +
        |f m * ∑ i ∈ Finset.range m, g i| := by
    have h := abs_add_le
      (∑ i ∈ Finset.range m, f i * g i - f m * ∑ i ∈ Finset.range m, g i)
      (f m * ∑ i ∈ Finset.range m, g i)
    rwa [sub_add_cancel] at h
  have h5 : |f m * ∑ i ∈ Finset.range m, g i| ≤ f m * M := by
    rw [abs_mul, abs_of_nonneg (hf0 m)]
    exact mul_le_mul_of_nonneg_left (hg m) (hf0 m)
  have h6 : (f 0 - f m) * M + f m * M = f 0 * M := by ring
  linarith

/-- Initial sums of sines with consecutive integer frequencies, away from the integers. -/
theorem kb_sin_sum (x : ℝ) (hx : 0 < |x - (round x : ℝ)|) (a m : ℕ) :
    |∑ i ∈ Finset.range m, Real.sin (2 * Real.pi * ((a + i : ℕ) : ℝ) * x)| ≤
      1 / (2 * |x - (round x : ℝ)|) := by
  have hgeo := goldbach_geometric_sum_le_inv_twice_round_distance x m hx
  have e : ∀ i : ℕ, Real.sin (2 * Real.pi * ((a + i : ℕ) : ℝ) * x) =
      (Complex.exp (((2 * Real.pi * (a : ℝ) * x : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((2 * Real.pi * (i : ℝ) * x : ℝ) : ℂ) * Complex.I)).im := by
    intro i
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.exp_ofReal_mul_I_im]
    congr 1
    push_cast
    ring
  have e2 : ∑ i ∈ Finset.range m, Real.sin (2 * Real.pi * ((a + i : ℕ) : ℝ) * x) =
      (Complex.exp (((2 * Real.pi * (a : ℝ) * x : ℝ) : ℂ) * Complex.I) *
        ∑ i ∈ Finset.range m,
          Complex.exp (((2 * Real.pi * (i : ℝ) * x : ℝ) : ℂ) * Complex.I)).im := by
    rw [Finset.mul_sum, Complex.im_sum]
    exact Finset.sum_congr rfl (fun i _ => e i)
  rw [e2]
  have hz1 : ‖Complex.exp (((2 * Real.pi * (a : ℝ) * x : ℝ) : ℂ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _
  refine le_trans (Complex.abs_im_le_norm _) ?_
  rw [norm_mul, hz1, one_mul]
  exact hgeo

/-- A sum over the lags of a window, indexed from zero. -/
theorem kb_reindex (H1 H2 : ℕ) (F : ℕ → ℝ) :
    ∑ h ∈ Finset.Ioc H1 H2, F h = ∑ i ∈ Finset.range (H2 - H1), F (H1 + 1 + i) := by
  rw [← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_add_right]

/-- The sine kernel of a window of lags above `n / 2` is bounded by 1 and by `1 / (n dist(x, Z))`. -/
theorem kap_bound (n H1 H2 : ℕ) (hn : 1 ≤ n) (hH1 : n / 2 ≤ H1) (hH2 : H2 ≤ n) (x : ℝ) :
    |kap H1 H2 x| ≤ 1 ∧ (n : ℝ) * |x - round x| * |kap H1 H2 x| ≤ 1 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsw : ∀ h ∈ Finset.Ioc H1 H2, |sw h x| ≤ 1 / ((n : ℝ) + 1) := by
    intro h hh
    have h1 : H1 < h := (Finset.mem_Ioc.mp hh).1
    have h2 : n + 1 ≤ 2 * h := by omega
    have h3 : (n : ℝ) + 1 ≤ 2 * (h : ℝ) := by exact_mod_cast h2
    have h4 : (0 : ℝ) < (h : ℝ) := by linarith
    have h5 : |Real.sin (2 * Real.pi * (h : ℝ) * x)| ≤ 1 := Real.abs_sin_le_one _
    have h6 : (0 : ℝ) < 2 * Real.pi * (h : ℝ) := by positivity
    have h7 : (n : ℝ) + 1 ≤ 2 * Real.pi * (h : ℝ) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.pi - 1) h4.le]
    unfold sw
    rw [abs_div, abs_of_pos h6]
    exact le_trans (div_le_div_of_nonneg_right h5 h6.le)
      (one_div_le_one_div_of_le (by linarith) h7)
  have hfirst : |kap H1 H2 x| ≤ 1 := by
    unfold kap
    have hcard : ((H2 - H1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
      have h1 : H2 - H1 ≤ n + 1 := by omega
      exact_mod_cast h1
    calc |∑ h ∈ Finset.Ioc H1 H2, sw h x|
        ≤ ∑ h ∈ Finset.Ioc H1 H2, |sw h x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h ∈ Finset.Ioc H1 H2, 1 / ((n : ℝ) + 1) := Finset.sum_le_sum hsw
      _ = ((H2 - H1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)) := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      _ ≤ 1 := by
          rw [mul_one_div, div_le_one (by positivity)]
          exact hcard
  refine ⟨hfirst, ?_⟩
  by_cases hx : |x - (round x : ℝ)| = 0
  · rw [hx, mul_zero, zero_mul]
    exact zero_le_one
  · have hpos : 0 < |x - (round x : ℝ)| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hx)
    have hc0 : (0 : ℝ) < ((H1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos H1
    have hnc : (n : ℝ) ≤ 2 * ((H1 + 1 : ℕ) : ℝ) := by
      have h1 : n ≤ 2 * (H1 + 1) := by omega
      exact_mod_cast h1
    have hk : |kap H1 H2 x| ≤ 1 / (2 * Real.pi * ((H1 + 1 : ℕ) : ℝ)) *
        (1 / (2 * |x - (round x : ℝ)|)) := by
      unfold kap
      rw [kb_reindex]
      have e : ∀ i ∈ Finset.range (H2 - H1), sw (H1 + 1 + i) x =
          (1 / (2 * Real.pi * ((H1 + 1 + i : ℕ) : ℝ))) *
            Real.sin (2 * Real.pi * ((H1 + 1 + i : ℕ) : ℝ) * x) := by
        intro i _
        unfold sw
        rw [div_eq_mul_one_div, mul_comm]
      rw [Finset.sum_congr rfl e]
      have hf0 : ∀ i : ℕ, 0 ≤ 1 / (2 * Real.pi * ((H1 + 1 + i : ℕ) : ℝ)) := by
        intro i
        positivity
      have hf : ∀ i : ℕ, 1 / (2 * Real.pi * ((H1 + 1 + (i + 1) : ℕ) : ℝ)) ≤
          1 / (2 * Real.pi * ((H1 + 1 + i : ℕ) : ℝ)) := by
        intro i
        have h1 : (0 : ℝ) < ((H1 + 1 + i : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < H1 + 1 + i)
        have h2 : ((H1 + 1 + i : ℕ) : ℝ) ≤ ((H1 + 1 + (i + 1) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : H1 + 1 + i ≤ H1 + 1 + (i + 1))
        exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left h2 (by positivity))
      have hg : ∀ m : ℕ,
          |∑ i ∈ Finset.range m, Real.sin (2 * Real.pi * ((H1 + 1 + i : ℕ) : ℝ) * x)| ≤
            1 / (2 * |x - (round x : ℝ)|) := fun m => kb_sin_sum x hpos (H1 + 1) m
      exact kb_abel (fun i : ℕ => 1 / (2 * Real.pi * ((H1 + 1 + i : ℕ) : ℝ)))
        (fun i : ℕ => Real.sin (2 * Real.pi * ((H1 + 1 + i : ℕ) : ℝ) * x))
        (1 / (2 * |x - (round x : ℝ)|)) hf0 hf hg (H2 - H1)
    have h1 : (n : ℝ) * |x - (round x : ℝ)| * |kap H1 H2 x| ≤
        (n : ℝ) * |x - (round x : ℝ)| * (1 / (2 * Real.pi * ((H1 + 1 : ℕ) : ℝ)) *
          (1 / (2 * |x - (round x : ℝ)|))) :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    have h2 : (n : ℝ) * |x - (round x : ℝ)| * (1 / (2 * Real.pi * ((H1 + 1 : ℕ) : ℝ)) *
          (1 / (2 * |x - (round x : ℝ)|))) = (n : ℝ) / (4 * Real.pi * ((H1 + 1 : ℕ) : ℝ)) := by
      have hd : |x - (round x : ℝ)| ≠ 0 := hx
      field_simp
      ring
    have h3 : (n : ℝ) / (4 * Real.pi * ((H1 + 1 : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [mul_pos hc0 (by linarith : (0 : ℝ) < Real.pi - 1)]
    linarith

end
end LongLag0b

namespace LongLag0b
noncomputable section

/-- Abel inequality: nonnegative decreasing weights against terms whose initial sums are bounded. -/
theorem fb_abel (f g : ℕ → ℝ) (M : ℝ) (hf0 : ∀ i : ℕ, 0 ≤ f i) (hf : ∀ i : ℕ, f (i + 1) ≤ f i)
    (hg : ∀ m : ℕ, |∑ i ∈ Finset.range m, g i| ≤ M) (m : ℕ) :
    |∑ i ∈ Finset.range m, f i * g i| ≤ f 0 * M := by
  have key : ∀ k : ℕ, |∑ i ∈ Finset.range k, f i * g i - f k * ∑ i ∈ Finset.range k, g i| ≤
      (f 0 - f k) * M := by
    intro k
    induction k with
    | zero =>
      rw [Finset.sum_range_zero, Finset.sum_range_zero, mul_zero, sub_zero, abs_zero, sub_self,
        zero_mul]
    | succ k ih =>
      have e : ∑ i ∈ Finset.range (k + 1), f i * g i -
            f (k + 1) * ∑ i ∈ Finset.range (k + 1), g i =
          (∑ i ∈ Finset.range k, f i * g i - f k * ∑ i ∈ Finset.range k, g i) +
            (f k - f (k + 1)) * ∑ i ∈ Finset.range (k + 1), g i := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        ring
      rw [e]
      have h1 : |(f k - f (k + 1)) * ∑ i ∈ Finset.range (k + 1), g i| ≤
          (f k - f (k + 1)) * M := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hf k))]
        exact mul_le_mul_of_nonneg_left (hg (k + 1)) (sub_nonneg.mpr (hf k))
      have h2 := abs_add_le
        (∑ i ∈ Finset.range k, f i * g i - f k * ∑ i ∈ Finset.range k, g i)
        ((f k - f (k + 1)) * ∑ i ∈ Finset.range (k + 1), g i)
      have h3 : (f 0 - f k) * M + (f k - f (k + 1)) * M = (f 0 - f (k + 1)) * M := by ring
      linarith
  have h3 := key m
  have h4 : |∑ i ∈ Finset.range m, f i * g i| ≤
      |∑ i ∈ Finset.range m, f i * g i - f m * ∑ i ∈ Finset.range m, g i| +
        |f m * ∑ i ∈ Finset.range m, g i| := by
    have h := abs_add_le
      (∑ i ∈ Finset.range m, f i * g i - f m * ∑ i ∈ Finset.range m, g i)
      (f m * ∑ i ∈ Finset.range m, g i)
    rwa [sub_add_cancel] at h
  have h5 : |f m * ∑ i ∈ Finset.range m, g i| ≤ f m * M := by
    rw [abs_mul, abs_of_nonneg (hf0 m)]
    exact mul_le_mul_of_nonneg_left (hg m) (hf0 m)
  have h6 : (f 0 - f m) * M + f m * M = f 0 * M := by ring
  linarith

/-- Initial sums of sines with consecutive integer frequencies, away from the integers. -/
theorem fb_sin_sum (x : ℝ) (hx : 0 < |x - (round x : ℝ)|) (a m : ℕ) :
    |∑ i ∈ Finset.range m, Real.sin (2 * Real.pi * ((a + i : ℕ) : ℝ) * x)| ≤
      1 / (2 * |x - (round x : ℝ)|) := by
  have hgeo := goldbach_geometric_sum_le_inv_twice_round_distance x m hx
  have e : ∀ i : ℕ, Real.sin (2 * Real.pi * ((a + i : ℕ) : ℝ) * x) =
      (Complex.exp (((2 * Real.pi * (a : ℝ) * x : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((2 * Real.pi * (i : ℝ) * x : ℝ) : ℂ) * Complex.I)).im := by
    intro i
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.exp_ofReal_mul_I_im]
    congr 1
    push_cast
    ring
  have e2 : ∑ i ∈ Finset.range m, Real.sin (2 * Real.pi * ((a + i : ℕ) : ℝ) * x) =
      (Complex.exp (((2 * Real.pi * (a : ℝ) * x : ℝ) : ℂ) * Complex.I) *
        ∑ i ∈ Finset.range m,
          Complex.exp (((2 * Real.pi * (i : ℝ) * x : ℝ) : ℂ) * Complex.I)).im := by
    rw [Finset.mul_sum, Complex.im_sum]
    exact Finset.sum_congr rfl (fun i _ => e i)
  rw [e2]
  have hz1 : ‖Complex.exp (((2 * Real.pi * (a : ℝ) * x : ℝ) : ℂ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _
  refine le_trans (Complex.abs_im_le_norm _) ?_
  rw [norm_mul, hz1, one_mul]
  exact hgeo

/-- A sum over the lags of a window, indexed from zero. -/
theorem fb_reindex (H1 H2 : ℕ) (F : ℕ → ℝ) :
    ∑ h ∈ Finset.Ioc H1 H2, F h = ∑ i ∈ Finset.range (H2 - H1), F (H1 + 1 + i) := by
  rw [← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_add_right]

/-- The model kernel of a window of lags above `n / 2` is bounded by `n + 1` and by `1 / dist(x, Z)`. -/
theorem Fs_bound (n H1 H2 : ℕ) (hn : 1 ≤ n) (hH1 : n / 2 ≤ H1) (hH2 : H2 ≤ n) (x : ℝ) :
    |Fs n H1 H2 x| ≤ (n : ℝ) + 1 ∧ |x - round x| * |Fs n H1 H2 x| ≤ 1 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hterm : ∀ h ∈ Finset.Ioc H1 H2, |((n + 1 - h : ℕ) : ℝ) * sw h x| ≤ 1 := by
    intro h hh
    have h1 : H1 < h := (Finset.mem_Ioc.mp hh).1
    have h2 : n + 1 ≤ 2 * h := by omega
    have h3 : (n : ℝ) + 1 ≤ 2 * (h : ℝ) := by exact_mod_cast h2
    have h4 : (0 : ℝ) < (h : ℝ) := by linarith
    have h5 : |Real.sin (2 * Real.pi * (h : ℝ) * x)| ≤ 1 := Real.abs_sin_le_one _
    have h6 : (0 : ℝ) < 2 * Real.pi * (h : ℝ) := by positivity
    have h8 : ((n + 1 - h : ℕ) : ℝ) ≤ (h : ℝ) := by
      exact_mod_cast (by omega : n + 1 - h ≤ h)
    have h9 : |sw h x| ≤ 1 / (2 * Real.pi * (h : ℝ)) := by
      unfold sw
      rw [abs_div, abs_of_pos h6]
      exact div_le_div_of_nonneg_right h5 h6.le
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    refine le_trans (mul_le_mul h8 h9 (abs_nonneg _) h4.le) ?_
    rw [mul_one_div, div_le_one h6]
    nlinarith [mul_pos h4 (by linarith : (0 : ℝ) < 2 * Real.pi - 1)]
  have hfirst : |Fs n H1 H2 x| ≤ (n : ℝ) + 1 := by
    unfold Fs
    have hcard : ((H2 - H1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
      have h1 : H2 - H1 ≤ n + 1 := by omega
      exact_mod_cast h1
    calc |∑ h ∈ Finset.Ioc H1 H2, ((n + 1 - h : ℕ) : ℝ) * sw h x|
        ≤ ∑ h ∈ Finset.Ioc H1 H2, |((n + 1 - h : ℕ) : ℝ) * sw h x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h ∈ Finset.Ioc H1 H2, (1 : ℝ) := Finset.sum_le_sum hterm
      _ = ((H2 - H1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
      _ ≤ (n : ℝ) + 1 := hcard
  refine ⟨hfirst, ?_⟩
  by_cases hx : |x - (round x : ℝ)| = 0
  · rw [hx, zero_mul]
    exact zero_le_one
  · have hpos : 0 < |x - (round x : ℝ)| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hx)
    have hc0 : (0 : ℝ) < ((H1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos H1
    have hnc : ((n + 1 - (H1 + 1) : ℕ) : ℝ) ≤ ((H1 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n + 1 - (H1 + 1) ≤ H1 + 1)
    have hk : |Fs n H1 H2 x| ≤ ((n + 1 - (H1 + 1) : ℕ) : ℝ) *
        (1 / (2 * Real.pi * ((H1 + 1 : ℕ) : ℝ))) * (1 / (2 * |x - (round x : ℝ)|)) := by
      unfold Fs
      rw [fb_reindex]
      have e : ∀ i ∈ Finset.range (H2 - H1),
          ((n + 1 - (H1 + 1 + i) : ℕ) : ℝ) * sw (H1 + 1 + i) x =
          (((n + 1 - (H1 + 1 + i) : ℕ) : ℝ) * (1 / (2 * Real.pi * ((H1 + 1 + i : ℕ) : ℝ)))) *
            Real.sin (2 * Real.pi * ((H1 + 1 + i : ℕ) : ℝ) * x) := by
        intro i _
        unfold sw
        rw [div_eq_mul_one_div]
        ring
      rw [Finset.sum_congr rfl e]
      have hd0 : ∀ i : ℕ, 0 ≤ 1 / (2 * Real.pi * ((H1 + 1 + i : ℕ) : ℝ)) := by
        intro i
        positivity
      have hf0 : ∀ i : ℕ, 0 ≤ ((n + 1 - (H1 + 1 + i) : ℕ) : ℝ) *
          (1 / (2 * Real.pi * ((H1 + 1 + i : ℕ) : ℝ))) := by
        intro i
        exact mul_nonneg (Nat.cast_nonneg _) (hd0 i)
      have hf : ∀ i : ℕ, ((n + 1 - (H1 + 1 + (i + 1)) : ℕ) : ℝ) *
            (1 / (2 * Real.pi * ((H1 + 1 + (i + 1) : ℕ) : ℝ))) ≤
          ((n + 1 - (H1 + 1 + i) : ℕ) : ℝ) *
            (1 / (2 * Real.pi * ((H1 + 1 + i : ℕ) : ℝ))) := by
        intro i
        have h1 : (0 : ℝ) < ((H1 + 1 + i : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < H1 + 1 + i)
        have h2 : ((H1 + 1 + i : ℕ) : ℝ) ≤ ((H1 + 1 + (i + 1) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : H1 + 1 + i ≤ H1 + 1 + (i + 1))
        have h3 : 1 / (2 * Real.pi * ((H1 + 1 + (i + 1) : ℕ) : ℝ)) ≤
            1 / (2 * Real.pi * ((H1 + 1 + i : ℕ) : ℝ)) :=
          one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_left h2 (by positivity))
        have h4 : ((n + 1 - (H1 + 1 + (i + 1)) : ℕ) : ℝ) ≤ ((n + 1 - (H1 + 1 + i) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n + 1 - (H1 + 1 + (i + 1)) ≤ n + 1 - (H1 + 1 + i))
        exact mul_le_mul h4 h3 (hd0 (i + 1)) (Nat.cast_nonneg _)
      have hg : ∀ m : ℕ,
          |∑ i ∈ Finset.range m, Real.sin (2 * Real.pi * ((H1 + 1 + i : ℕ) : ℝ) * x)| ≤
            1 / (2 * |x - (round x : ℝ)|) := fun m => fb_sin_sum x hpos (H1 + 1) m
      exact fb_abel (fun i : ℕ => ((n + 1 - (H1 + 1 + i) : ℕ) : ℝ) *
          (1 / (2 * Real.pi * ((H1 + 1 + i : ℕ) : ℝ))))
        (fun i : ℕ => Real.sin (2 * Real.pi * ((H1 + 1 + i : ℕ) : ℝ) * x))
        (1 / (2 * |x - (round x : ℝ)|)) hf0 hf hg (H2 - H1)
    have h1 : |x - (round x : ℝ)| * |Fs n H1 H2 x| ≤
        |x - (round x : ℝ)| * (((n + 1 - (H1 + 1) : ℕ) : ℝ) *
          (1 / (2 * Real.pi * ((H1 + 1 : ℕ) : ℝ))) * (1 / (2 * |x - (round x : ℝ)|))) :=
      mul_le_mul_of_nonneg_left hk (abs_nonneg _)
    have h2 : |x - (round x : ℝ)| * (((n + 1 - (H1 + 1) : ℕ) : ℝ) *
          (1 / (2 * Real.pi * ((H1 + 1 : ℕ) : ℝ))) * (1 / (2 * |x - (round x : ℝ)|))) =
        ((n + 1 - (H1 + 1) : ℕ) : ℝ) / (4 * Real.pi * ((H1 + 1 : ℕ) : ℝ)) := by
      have hd : |x - (round x : ℝ)| ≠ 0 := hx
      field_simp
      ring
    have h3 : ((n + 1 - (H1 + 1) : ℕ) : ℝ) / (4 * Real.pi * ((H1 + 1 : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [mul_pos hc0 (by linarith : (0 : ℝ) < Real.pi - 1)]
    linarith

end
end LongLag0b

namespace LongLag0b
noncomputable section

/-! ### Period one -/

/-- The additive character does not change under a shift by a natural number. -/
theorem le_ph_add_nat (x : ℝ) (k : ℕ) : ph (x + (k : ℝ)) = ph x := by
  unfold ph
  have h : ((((2 : ℝ) * Real.pi * (x + (k : ℝ)) : ℝ)) : ℂ) * Complex.I =
      (((2 : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I +
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem le_spec_periodic (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : spec n f (t + 1) = spec n f t := by
  unfold spec
  apply Finset.sum_congr rfl
  intro k _
  have h : (k : ℝ) * (t + 1) = (k : ℝ) * t + (k : ℝ) := by ring
  rw [h, le_ph_add_nat]

theorem le_kern_periodic (n : ℕ) (b : ℝ) : kern n (b + 1) = kern n b := by
  unfold kern
  apply Finset.sum_congr rfl
  intro k _
  have h : (k : ℝ) * (b + 1) = (k : ℝ) * b + (k : ℝ) := by ring
  rw [h, le_ph_add_nat]

theorem le_mdl_periodic (n q a : ℕ) (t : ℝ) : mdl n q a (t + 1) = mdl n q a t := by
  unfold mdl
  have h : t + 1 - (a : ℝ) / (q : ℝ) = t - (a : ℝ) / (q : ℝ) + 1 := by ring
  rw [h, le_kern_periodic]

theorem le_sw_periodic (h : ℕ) (x : ℝ) : sw h (x - 1) = sw h x := by
  unfold sw
  have e : 2 * Real.pi * (h : ℝ) * (x - 1) =
      2 * Real.pi * (h : ℝ) * x - (h : ℝ) * (2 * Real.pi) := by ring
  rw [e, Real.sin_sub_nat_mul_two_pi]

theorem le_kap_periodic (H1 H2 : ℕ) (x : ℝ) : kap H1 H2 (x - 1) = kap H1 H2 x := by
  unfold kap
  exact Finset.sum_congr rfl (fun h _ => le_sw_periodic h x)

/-! ### One step of the shell decomposition -/

/-- Enlarging the interval of integration: the weight is at most `M` on the two new pieces and the
density is nonnegative. -/
theorem le_step (k F : ℝ → ℝ) (hk : Continuous k) (hF : Continuous F) (hF0 : ∀ t, 0 ≤ F t)
    (x' x y y' M : ℝ) (h1 : x' ≤ x) (h2 : x ≤ y) (h3 : y ≤ y') (hM0 : 0 ≤ M)
    (hM : ∀ t, (x' ≤ t ∧ t ≤ x) ∨ (y ≤ t ∧ t ≤ y') → k t ≤ M) :
    (∫ t in x'..y', k t * F t) ≤ (∫ t in x..y, k t * F t) + M * ∫ t in x'..y', F t := by
  have hkF : Continuous (fun t => k t * F t) := hk.mul hF
  have hMF : Continuous (fun t => M * F t) := continuous_const.mul hF
  have s1 : (∫ t in x'..y', k t * F t) =
      (∫ t in x'..x, k t * F t) + (∫ t in x..y, k t * F t) + (∫ t in y..y', k t * F t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hkF.intervalIntegrable _ _)
        (hkF.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hkF.intervalIntegrable _ _)
        (hkF.intervalIntegrable _ _)]
  have s2 : (∫ t in x'..y', F t) =
      (∫ t in x'..x, F t) + (∫ t in x..y, F t) + (∫ t in y..y', F t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _)
        (hF.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _)
        (hF.intervalIntegrable _ _)]
  have b1 : (∫ t in x'..x, k t * F t) ≤ M * ∫ t in x'..x, F t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on h1 (hkF.intervalIntegrable _ _)
      (hMF.intervalIntegrable _ _)
    intro t ht
    exact mul_le_mul_of_nonneg_right (hM t (Or.inl ⟨ht.1, ht.2⟩)) (hF0 t)
  have b3 : (∫ t in y..y', k t * F t) ≤ M * ∫ t in y..y', F t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on h3 (hkF.intervalIntegrable _ _)
      (hMF.intervalIntegrable _ _)
    intro t ht
    exact mul_le_mul_of_nonneg_right (hM t (Or.inr ⟨ht.1, ht.2⟩)) (hF0 t)
  have b2 : 0 ≤ M * ∫ t in x..y, F t :=
    mul_nonneg hM0 (intervalIntegral.integral_nonneg h2 (fun t _ => hF0 t))
  have e : M * ((∫ t in x'..x, F t) + (∫ t in x..y, F t) + (∫ t in y..y', F t)) =
      M * (∫ t in x'..x, F t) + M * (∫ t in x..y, F t) + M * (∫ t in y..y', F t) := by ring
  rw [s1, s2, e]
  linarith

/-- The shell sum: the weight is at most 1 everywhere and at most `2 ^ (-j)` between the radii
`b + 2 ^ j / ν` and `b + 2 ^ (j + 1) / ν`; the density has mass at most `A + Bq 2 ^ j` inside
the radius `b + 2 ^ j / ν`. -/
theorem le_shells (k F : ℝ → ℝ) (hk : Continuous k) (hF : Continuous F) (hF0 : ∀ t, 0 ≤ F t)
    (c b ν A Bq : ℝ) (hb : 0 ≤ b) (hν : 0 < ν) (hA : 0 ≤ A) (hBq : 0 ≤ Bq) (J : ℕ)
    (hk1 : ∀ t, k t ≤ 1)
    (hkj : ∀ j : ℕ, j < J → ∀ t, b + (2 : ℝ) ^ j / ν ≤ |t - c| →
      |t - c| ≤ b + (2 : ℝ) ^ (j + 1) / ν → k t ≤ (1 / 2 : ℝ) ^ j)
    (hE : ∀ j : ℕ, j ≤ J →
      (∫ t in (c - (b + (2 : ℝ) ^ j / ν))..(c + (b + (2 : ℝ) ^ j / ν)), F t) ≤
        A + Bq * (2 : ℝ) ^ j) :
    ∀ j : ℕ, j ≤ J →
      (∫ t in (c - (b + (2 : ℝ) ^ j / ν))..(c + (b + (2 : ℝ) ^ j / ν)), k t * F t) ≤
        A * (4 - 2 * (1 / 2 : ℝ) ^ j) + 2 * Bq * ((j : ℝ) + 1) := by
  have hrad : ∀ j : ℕ, 0 ≤ b + (2 : ℝ) ^ j / ν := by
    intro j
    have h := div_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j) hν.le
    linarith
  intro j
  induction j with
  | zero =>
    intro h0
    have hr := hrad 0
    have h1 : (∫ t in (c - (b + (2 : ℝ) ^ 0 / ν))..(c + (b + (2 : ℝ) ^ 0 / ν)), k t * F t) ≤
        ∫ t in (c - (b + (2 : ℝ) ^ 0 / ν))..(c + (b + (2 : ℝ) ^ 0 / ν)), F t := by
      apply intervalIntegral.integral_mono_on (by linarith)
        ((hk.mul hF).intervalIntegrable _ _) (hF.intervalIntegrable _ _)
      intro t _
      exact le_trans (mul_le_mul_of_nonneg_right (hk1 t) (hF0 t)) (le_of_eq (one_mul _))
    have h2 := hE 0 h0
    have e1 : A * (4 - 2 * (1 / 2 : ℝ) ^ 0) + 2 * Bq * (((0 : ℕ) : ℝ) + 1) = 2 * A + 2 * Bq := by
      rw [pow_zero, Nat.cast_zero]
      ring
    have e2 : A + Bq * (2 : ℝ) ^ 0 = A + Bq := by
      rw [pow_zero, mul_one]
    rw [e1]
    rw [e2] at h2
    linarith
  | succ j ih =>
    intro hj
    have hjJ : j < J := by omega
    have ih' := ih (by omega)
    have hr0 := hrad j
    have hr1 : b + (2 : ℝ) ^ j / ν ≤ b + (2 : ℝ) ^ (j + 1) / ν := by
      have h := div_le_div_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_right j 1)) hν.le
      linarith
    have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
    have hstep := le_step k F hk hF hF0 (c - (b + (2 : ℝ) ^ (j + 1) / ν))
      (c - (b + (2 : ℝ) ^ j / ν)) (c + (b + (2 : ℝ) ^ j / ν)) (c + (b + (2 : ℝ) ^ (j + 1) / ν))
      ((1 / 2 : ℝ) ^ j) (by linarith) (by linarith) (by linarith) hp0
      (by
        intro t ht
        rcases ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
        · exact hkj j hjJ t (le_abs.mpr (Or.inr (by linarith)))
            (abs_le.mpr ⟨by linarith, by linarith⟩)
        · exact hkj j hjJ t (le_abs.mpr (Or.inl (by linarith)))
            (abs_le.mpr ⟨by linarith, by linarith⟩))
    have hE' := hE (j + 1) hj
    have h5 := mul_le_mul_of_nonneg_left hE' hp0
    have hp2 : (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ (j + 1) = 2 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      norm_num
    have h6 : (1 / 2 : ℝ) ^ j * (A + Bq * (2 : ℝ) ^ (j + 1)) = A * (1 / 2 : ℝ) ^ j + 2 * Bq := by
      linear_combination Bq * hp2
    have e1 : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2 : ℝ) ^ j * (1 / 2) := pow_succ _ _
    have e2 : (((j + 1 : ℕ) : ℝ)) = (j : ℝ) + 1 := Nat.cast_succ j
    rw [e1, e2]
    linarith

/-! ### The sine kernel away from the centre -/

/-- The distance between `z` and `t` against the distances to a third point. -/
theorem le_dist (z t c : ℝ) : |t - c| - |z - c| ≤ |z - t| ∧ |z - t| ≤ |z - c| + |t - c| := by
  constructor
  · have h := abs_sub_abs_le_abs_sub (t - c) (z - c)
    have e : t - c - (z - c) = -(z - t) := by ring
    rw [e, abs_neg] at h
    exact h
  · have h := abs_sub_le z c t
    rw [abs_sub_comm c t] at h
    exact h

/-- The sine kernel at a point of modulus at most one half and at least `m / n`. -/
theorem le_kap_far (n H1 H2 : ℕ) (hn : 1 ≤ n) (hH1 : n / 2 ≤ H1) (hH2 : H2 ≤ n) (x m : ℝ)
    (hx : |x| ≤ 1 / 2) (hm : 0 < m) (hmx : m ≤ (n : ℝ) * |x|) : |kap H1 H2 x| ≤ 1 / m := by
  have h1 := (kap_bound n H1 H2 hn hH1 hH2 x).2
  have h2 := mg_round x hx
  have hk0 := abs_nonneg (kap H1 H2 x)
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [le_div_iff₀ hm]
  calc |kap H1 H2 x| * m ≤ |kap H1 H2 x| * ((n : ℝ) * |x - (round x : ℝ)|) :=
        mul_le_mul_of_nonneg_left (le_trans hmx (mul_le_mul_of_nonneg_left h2 hn0)) hk0
    _ = (n : ℝ) * |x - (round x : ℝ)| * |kap H1 H2 x| := by ring
    _ ≤ 1 := h1

/-- The sine kernel centred at `z`, at a point `t` whose distance to `c` exceeds that of `z` by
`m / n`. -/
theorem le_kap_shell (n H1 H2 : ℕ) (hn : 1 ≤ n) (hH1 : n / 2 ≤ H1) (hH2 : H2 ≤ n)
    (z c t m : ℝ) (hx : |z - t| ≤ 1 / 2) (hm : 0 < m)
    (hmt : |z - c| + m / (n : ℝ) ≤ |t - c|) : |kap H1 H2 (z - t)| ≤ 1 / m := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hd := (le_dist z t c).1
  have h1 : m / (n : ℝ) ≤ |z - t| := by linarith
  have h2 : m ≤ (n : ℝ) * |z - t| := by
    rw [div_le_iff₀ hn0] at h1
    linarith
  exact le_kap_far n H1 H2 hn hH1 hH2 (z - t) m hx hm h2

/-! ### The energy on one shell (GRH) and on the whole period -/

/-- GRH: the energy of the prime sum minus its local model inside the radius `r` around `a / q`. -/
theorem le_shell_energy : ∃ C : ℝ, 0 < C ∧ ∀ (n q a : ℕ) (r : ℝ), 2 ≤ n → 1 ≤ q → q ≤ n →
    a.Coprime q → 1 / (n : ℝ) ≤ r → r + 1 / ((q : ℝ) * (n : ℝ)) ≤ 1 / 24 →
    (∫ t in ((a : ℝ) / (q : ℝ) - r)..((a : ℝ) / (q : ℝ) + r), ‖spec n w t - mdl n q a t‖ ^ 2) ≤
      C * ((q : ℝ) * (n : ℝ) * r + 1) * Real.log (n : ℝ) ^ 4 := by
  obtain ⟨C, hC, hfreq⟩ := SqrtBandGRH.per_denominator_energy_l2
  refine ⟨C, hC, fun n q a r hn hq1 hqn hcop hr1 hr2 => ?_⟩
  have hne : NeZero q := ⟨by omega⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have h : 0 < n := by omega
    exact_mod_cast h
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    have h : 0 < q := by omega
    exact_mod_cast h
  have hqn0 : 0 < (q : ℝ) * (n : ℝ) := mul_pos hqpos hnpos
  have hrpos : 0 < r := lt_of_lt_of_le (one_div_pos.mpr hnpos) hr1
  have hx0 : 0 ≤ (q : ℝ) * (n : ℝ) * r := mul_nonneg hqn0.le hrpos.le
  obtain ⟨H, hHdef⟩ : ∃ H : ℕ, H = ⌈(q : ℝ) * (n : ℝ) * r⌉₊ := ⟨_, rfl⟩
  have hH1 : (q : ℝ) * (n : ℝ) * r ≤ (H : ℝ) := by
    rw [hHdef]
    exact Nat.le_ceil _
  have hH2 : (H : ℝ) < (q : ℝ) * (n : ℝ) * r + 1 := by
    rw [hHdef]
    exact Nat.ceil_lt_add_one hx0
  have hrad : GoldbachGRHArcs.radius n H q = (H : ℝ) / ((q : ℝ) * (n : ℝ)) := rfl
  have hr_le : r ≤ GoldbachGRHArcs.radius n H q := by
    rw [hrad, le_div_iff₀ hqn0]
    linarith
  have hrad0 : 0 < GoldbachGRHArcs.radius n H q := lt_of_lt_of_le hrpos hr_le
  have hrad24 : GoldbachGRHArcs.radius n H q ≤ 1 / 24 := by
    have h1 : GoldbachGRHArcs.radius n H q ≤ r + 1 / ((q : ℝ) * (n : ℝ)) := by
      rw [hrad, div_le_iff₀ hqn0]
      have h2 : (r + 1 / ((q : ℝ) * (n : ℝ))) * ((q : ℝ) * (n : ℝ)) =
          (q : ℝ) * (n : ℝ) * r + 1 := by
        field_simp
      rw [h2]
      exact hH2.le
    linarith
  have hradn : 1 ≤ ((n + 1 : ℕ) : ℝ) * GoldbachGRHArcs.radius n H q := by
    have h1 : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
    have h2 : (n : ℝ) * (1 / (n : ℝ)) ≤ (n : ℝ) * r := mul_le_mul_of_nonneg_left hr1 hnpos.le
    have h3 : (n : ℝ) * r ≤ ((n + 1 : ℕ) : ℝ) * GoldbachGRHArcs.radius n H q := by
      apply mul_le_mul _ hr_le hrpos.le (Nat.cast_nonneg _)
      push_cast
      linarith
    linarith
  have hsum := hfreq n q H hn hqn hrad0 hrad24 hradn
  have hmain := il_core _ n q a H ((a : ℝ) / (q : ℝ) - r) ((a : ℝ) / (q : ℝ) + r) hcop
    (by linarith) (by linarith) (by linarith) hsum
  refine le_trans hmain ?_
  have hlog : 0 ≤ Real.log (n : ℝ) ^ 4 := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH2.le hC.le) hlog

/-- The prime weight is at most the logarithm of the length. -/
theorem le_w_sq (n k : ℕ) (hk : k ≤ n) : w k ^ 2 ≤ Real.log (n : ℝ) ^ 2 := by
  unfold w
  split_ifs with hp
  · have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hp.one_lt.le
    have h2 : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
    have h3 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg h1
    have h4 : Real.log (k : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log (by linarith) h2
    exact pow_le_pow_left₀ h3 h4 2
  · have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [h0]
    exact sq_nonneg _

/-- Parseval: the energy of the prime sum minus a local model over a whole period. -/
theorem le_full_energy (n q a : ℕ) (hq : 1 ≤ q) (c : ℝ) :
    (∫ t in c..(c + 1), ‖spec n w t - mdl n q a t‖ ^ 2) ≤
      2 * ((n : ℝ) + 1) * (Real.log (n : ℝ) ^ 2 + 1) := by
  have hper : Function.Periodic (fun t : ℝ => ‖spec n w t - mdl n q a t‖ ^ 2) 1 := by
    intro t
    show ‖spec n w (t + 1) - mdl n q a (t + 1)‖ ^ 2 = ‖spec n w t - mdl n q a t‖ ^ 2
    rw [le_spec_periodic, le_mdl_periodic]
  have h0 := hper.intervalIntegral_add_eq c 0
  rw [zero_add] at h0
  rw [h0]
  have hc1 : Continuous (fun t : ℝ => ‖spec n w t - mdl n q a t‖ ^ 2) :=
    (((spec_continuous n w).sub (mdl_continuous n q a)).norm).pow 2
  have hc2 : Continuous (fun t : ℝ => ‖spec n w t‖ ^ 2) := ((spec_continuous n w).norm).pow 2
  have hc3 : Continuous (fun t : ℝ => ‖mdl n q a t‖ ^ 2) := ((mdl_continuous n q a).norm).pow 2
  have hpt : ∀ t : ℝ, ‖spec n w t - mdl n q a t‖ ^ 2 ≤
      2 * ‖spec n w t‖ ^ 2 + 2 * ‖mdl n q a t‖ ^ 2 := by
    intro t
    have h1 : ‖spec n w t - mdl n q a t‖ ≤ ‖spec n w t‖ + ‖mdl n q a t‖ := norm_sub_le _ _
    have h2 : ‖spec n w t - mdl n q a t‖ ^ 2 ≤ (‖spec n w t‖ + ‖mdl n q a t‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖spec n w t‖ - ‖mdl n q a t‖)]
  have hi2 : IntervalIntegrable (fun t : ℝ => 2 * ‖spec n w t‖ ^ 2) MeasureTheory.volume 0 1 :=
    (continuous_const.mul hc2).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun t : ℝ => 2 * ‖mdl n q a t‖ ^ 2) MeasureTheory.volume 0 1 :=
    (continuous_const.mul hc3).intervalIntegrable 0 1
  have hmono : (∫ t in (0 : ℝ)..1, ‖spec n w t - mdl n q a t‖ ^ 2) ≤
      ∫ t in (0 : ℝ)..1, (2 * ‖spec n w t‖ ^ 2 + 2 * ‖mdl n q a t‖ ^ 2) := by
    apply intervalIntegral.integral_mono_on zero_le_one (hc1.intervalIntegrable 0 1)
      (hi2.add hi3)
    intro t _
    exact hpt t
  have hsplit : (∫ t in (0 : ℝ)..1, (2 * ‖spec n w t‖ ^ 2 + 2 * ‖mdl n q a t‖ ^ 2)) =
      2 * (∫ t in (0 : ℝ)..1, ‖spec n w t‖ ^ 2) +
        2 * (∫ t in (0 : ℝ)..1, ‖mdl n q a t‖ ^ 2) := by
    rw [intervalIntegral.integral_add hi2 hi3, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hspec : (∫ t in (0 : ℝ)..1, ‖spec n w t‖ ^ 2) ≤
      ((n : ℝ) + 1) * Real.log (n : ℝ) ^ 2 := by
    rw [parseval_spec]
    calc ∑ k ∈ Finset.range (n + 1), w k ^ 2
        ≤ ∑ k ∈ Finset.range (n + 1), Real.log (n : ℝ) ^ 2 :=
          Finset.sum_le_sum (fun k hk => le_w_sq n k (by
            have h := Finset.mem_range.mp hk
            omega))
      _ = ((n : ℝ) + 1) * Real.log (n : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  have hmdl : (∫ t in (0 : ℝ)..1, ‖mdl n q a t‖ ^ 2) ≤ (n : ℝ) + 1 := by
    have e : (∫ t in (0 : ℝ)..1, ‖mdl n q a t‖ ^ 2) =
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 *
          ∫ t in (0 : ℝ)..1, ‖kern n (t - (a : ℝ) / (q : ℝ))‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      exact ml_mdl_sq n q a t
    rw [e]
    have hk := ml_kern_sq_integral n 0 1 ((a : ℝ) / (q : ℝ)) zero_le_one (by norm_num)
    have hk0 : 0 ≤ ∫ t in (0 : ℝ)..1, ‖kern n (t - (a : ℝ) / (q : ℝ))‖ ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one (fun t _ => sq_nonneg _)
    have hc := mul_le_mul_of_nonneg_right (ml_coef_le q hq) hk0
    linarith
  rw [hsplit] at hmono
  have e : 2 * (((n : ℝ) + 1) * Real.log (n : ℝ) ^ 2) + 2 * ((n : ℝ) + 1) =
      2 * ((n : ℝ) + 1) * (Real.log (n : ℝ) ^ 2 + 1) := by ring
  linarith

/-! ### Numerical facts and the final arithmetic -/

/-- The size facts for `n` at least `10 ^ 8`; the last shell has index `Nat.log 2 (n / 25)`. -/
theorem le_numeric (n : ℕ) (hn : 100000000 ≤ n) :
    (10000 : ℝ) ≤ Real.sqrt (n : ℝ) ∧ 1 ≤ Real.log (n : ℝ) ∧
    (2 : ℝ) ^ Nat.log 2 (n / 25) * 25 ≤ (n : ℝ) ∧
    (n : ℝ) ≤ (2 : ℝ) ^ Nat.log 2 (n / 25) * 50 ∧
    ((Nat.log 2 (n / 25) : ℕ) : ℝ) + 1 ≤ 3 * Real.log (n : ℝ) := by
  have hnr : (100000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (10000 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt' (by norm_num)]
    have e : (10000 : ℝ) ^ 2 = 100000000 := by norm_num
    rw [e]
    exact hnr
  have h2 : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h := Real.exp_one_lt_d9
    linarith
  have hJ1 : 2 ^ Nat.log 2 (n / 25) ≤ n / 25 := Nat.pow_log_le_self 2 (by omega)
  have hJ2 : n / 25 < 2 ^ (Nat.log 2 (n / 25)).succ := Nat.lt_pow_succ_log_self (by norm_num) _
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = Nat.log 2 (n / 25) := ⟨_, rfl⟩
  rw [← hJ] at hJ1 hJ2 ⊢
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = 2 ^ J := ⟨_, rfl⟩
  have h3n : p * 25 ≤ n := by
    rw [← hp] at hJ1
    omega
  have h4n : n < p * 50 := by
    rw [pow_succ, ← hp] at hJ2
    omega
  have hpr : ((p : ℕ) : ℝ) = (2 : ℝ) ^ J := by
    rw [hp]
    push_cast
    ring
  have h3 : (2 : ℝ) ^ J * 25 ≤ (n : ℝ) := by
    rw [← hpr]
    exact_mod_cast h3n
  have h4 : (n : ℝ) ≤ (2 : ℝ) ^ J * 50 := by
    rw [← hpr]
    exact_mod_cast h4n.le
  have h5 : (J : ℝ) + 1 ≤ 3 * Real.log (n : ℝ) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ J := pow_pos (by norm_num) J
    have hle : (2 : ℝ) ^ J ≤ (n : ℝ) := by linarith
    have hl := Real.log_le_log hpos hle
    rw [Real.log_pow] at hl
    have hl2 := Real.log_two_gt_d9
    have hJ0 : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
    have hl3 : (J : ℝ) * (1 / 2) ≤ (J : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left (by linarith) hJ0
    linarith
  exact ⟨h1, h2, h3, h4, h5⟩

/-- The final arithmetic: shells, last shell index, Parseval tail. -/
theorem le_arith (C0 q ν b Λ Jr I A Bq p Ez : ℝ) (hC0 : 0 < C0) (hq : 1 ≤ q) (hν : 1 ≤ ν)
    (hb : 0 ≤ b) (hΛ : 1 ≤ Λ) (hJ : Jr + 1 ≤ 3 * Λ) (hp : 0 ≤ p)
    (hA : A = C0 * (q * ν * b + 1) * Λ ^ 4) (hBq : Bq = C0 * q * Λ ^ 4)
    (hE : Ez ≤ 2 * (ν + 1) * (Λ ^ 2 + 1))
    (hI : I ≤ A * (4 - 2 * p) + 2 * Bq * (Jr + 1) + 50 / ν * Ez) :
    I ≤ (10 * C0 + 400) * q * (ν * b + Λ) * Λ ^ 4 := by
  have hq0 : 0 ≤ q := by linarith
  have hν0 : 0 < ν := by linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  have hΛ4 : 0 ≤ Λ ^ 4 := pow_nonneg hΛ0 4
  have hΛ5 : 0 ≤ Λ ^ 5 := pow_nonneg hΛ0 5
  have h45 : Λ ^ 4 ≤ Λ ^ 5 := pow_le_pow_right₀ hΛ (by norm_num)
  have h25 : Λ ^ 2 ≤ Λ ^ 5 := pow_le_pow_right₀ hΛ (by norm_num)
  have h05 : 1 ≤ Λ ^ 5 := one_le_pow₀ hΛ
  have hY : Λ ^ 5 ≤ q * Λ ^ 5 := by
    have h := mul_le_mul_of_nonneg_right hq hΛ5
    linarith
  have hqνb : 0 ≤ q * ν * b := mul_nonneg (mul_nonneg hq0 hν0.le) hb
  have hX : 0 ≤ q * ν * b * Λ ^ 4 := mul_nonneg hqνb hΛ4
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact mul_nonneg (mul_nonneg hC0.le (by linarith)) hΛ4
  have hAp : 0 ≤ A * p := mul_nonneg hA0 hp
  have t1 : A * (4 - 2 * p) ≤ 4 * C0 * (q * ν * b * Λ ^ 4) + 4 * C0 * Λ ^ 4 := by
    have e : 4 * A = 4 * C0 * (q * ν * b * Λ ^ 4) + 4 * C0 * Λ ^ 4 := by
      rw [hA]
      ring
    linarith
  have t2 : 2 * Bq * (Jr + 1) ≤ 6 * C0 * (q * Λ ^ 5) := by
    have hB0 : 0 ≤ 2 * Bq := by
      rw [hBq]
      exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hC0.le hq0) hΛ4)
    calc 2 * Bq * (Jr + 1) ≤ 2 * Bq * (3 * Λ) := mul_le_mul_of_nonneg_left hJ hB0
      _ = 6 * C0 * (q * Λ ^ 5) := by
          rw [hBq]
          ring
  have t3 : 50 / ν * Ez ≤ 400 * (q * Λ ^ 5) := by
    have h50 : 0 ≤ 50 / ν := div_nonneg (by norm_num) hν0.le
    have ha : 50 / ν * Ez ≤ 50 / ν * (2 * (ν + 1) * (Λ ^ 2 + 1)) :=
      mul_le_mul_of_nonneg_left hE h50
    have hb' : 50 / ν * (2 * (ν + 1) * (Λ ^ 2 + 1)) = 100 * (1 + 1 / ν) * (Λ ^ 2 + 1) := by
      field_simp
      ring
    have hc : 1 / ν ≤ 1 := by
      rw [div_le_one hν0]
      exact hν
    have hd0 : 0 ≤ Λ ^ 2 + 1 := by positivity
    have hd : 100 * (1 + 1 / ν) * (Λ ^ 2 + 1) ≤ 200 * (Λ ^ 2 + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hd0
    linarith
  have t4 : C0 * Λ ^ 4 ≤ C0 * (q * Λ ^ 5) := mul_le_mul_of_nonneg_left (h45.trans hY) hC0.le
  have t5 : 0 ≤ C0 * (q * ν * b * Λ ^ 4) := mul_nonneg hC0.le hX
  have e : (10 * C0 + 400) * q * (ν * b + Λ) * Λ ^ 4 =
      10 * (C0 * (q * ν * b * Λ ^ 4)) + 10 * (C0 * (q * Λ ^ 5)) + 400 * (q * ν * b * Λ ^ 4) +
        400 * (q * Λ ^ 5) := by ring
  rw [e]
  linarith

/-! ### The local energy -/

/-- GRH: the energy of the prime sum minus its local model at `a / q`, weighted by the sine kernel
centred at a point `z` near `a / q`, is of Parseval order. -/
theorem local_energy : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ H1 H2 : ℕ, n / 2 ≤ H1 → H2 ≤ n →
    ∀ (q a : ℕ) (z : ℝ), 1 ≤ q → (q : ℝ) ≤ Real.sqrt (n : ℝ) → a ≤ q → a.Coprime q →
      |z - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * Real.sqrt (n : ℝ)) →
      (∫ t in (0 : ℝ)..1, |kap H1 H2 (z - t)| * ‖spec n w t - mdl n q a t‖ ^ 2) ≤
        C * (q : ℝ) * ((n : ℝ) * |z - (a : ℝ) / (q : ℝ)| + Real.log (n : ℝ)) *
          Real.log (n : ℝ) ^ 4 := by
  obtain ⟨C0, hC0, hsh⟩ := le_shell_energy
  refine ⟨10 * C0 + 400, by positivity, 100000000,
    fun n hn H1 H2 hH1 hH2 q a z hq1 hqs _ hcop hβ => ?_⟩
  obtain ⟨hsq, hlog, hJ25, hJ50, hJlog⟩ := le_numeric n hn
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hνr : (100000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hν : (0 : ℝ) < (n : ℝ) := by linarith
  have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hsn : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    have h := Real.mul_self_sqrt hν.le
    have h' : Real.sqrt (n : ℝ) * 1 ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hqn : q ≤ n := by
    have h : (q : ℝ) ≤ (n : ℝ) := le_trans hqs hsn
    exact_mod_cast h
  have hqν : (100000000 : ℝ) ≤ (q : ℝ) * (n : ℝ) := by
    have h := mul_le_mul hq1r hνr (by norm_num) hq0.le
    linarith
  have hqν' : 1 / ((q : ℝ) * (n : ℝ)) ≤ 1 / 100000000 :=
    one_div_le_one_div_of_le (by norm_num) hqν
  -- the distance `b` from `z` to the fraction, the centre `c`, the last shell index `J`
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (a : ℝ) / (q : ℝ) := ⟨_, rfl⟩
  rw [← hc] at hβ ⊢
  have hb0 : 0 ≤ |z - c| := abs_nonneg _
  have hb : |z - c| ≤ 1 / 10000 := by
    refine le_trans hβ ?_
    apply one_div_le_one_div_of_le (by norm_num)
    have h := mul_le_mul hq1r hsq (by norm_num) hq0.le
    linarith
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = |z - c| := ⟨_, rfl⟩
  rw [← hbdef] at hb0 hb ⊢
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = Nat.log 2 (n / 25) := ⟨_, rfl⟩
  rw [← hJ] at hJ25 hJ50 hJlog
  have hpowJ : ∀ j : ℕ, j ≤ J → (2 : ℝ) ^ j / (n : ℝ) ≤ 1 / 25 := by
    intro j hj
    rw [div_le_iff₀ hν]
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
    linarith
  -- the weight and the density
  have hk : Continuous (fun t : ℝ => |kap H1 H2 (z - t)|) :=
    continuous_abs.comp ((kap_continuous H1 H2).comp (continuous_const.sub continuous_id))
  have hF : Continuous (fun t : ℝ => ‖spec n w t - mdl n q a t‖ ^ 2) :=
    (((spec_continuous n w).sub (mdl_continuous n q a)).norm).pow 2
  have hF0 : ∀ t : ℝ, 0 ≤ ‖spec n w t - mdl n q a t‖ ^ 2 := fun t => sq_nonneg _
  have hΛ4 : 0 ≤ Real.log (n : ℝ) ^ 4 := by positivity
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = C0 * ((q : ℝ) * (n : ℝ) * b + 1) * Real.log (n : ℝ) ^ 4 :=
    ⟨_, rfl⟩
  obtain ⟨Bq, hBq⟩ : ∃ Bq : ℝ, Bq = C0 * (q : ℝ) * Real.log (n : ℝ) ^ 4 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    have h : 0 ≤ (q : ℝ) * (n : ℝ) * b := mul_nonneg (mul_nonneg hq0.le hν.le) hb0
    exact mul_nonneg (mul_nonneg hC0.le (by linarith)) hΛ4
  have hBq0 : 0 ≤ Bq := by
    rw [hBq]
    exact mul_nonneg (mul_nonneg hC0.le hq0.le) hΛ4
  -- the kernel on the shells
  have hkj : ∀ j : ℕ, j < J → ∀ t : ℝ, b + (2 : ℝ) ^ j / (n : ℝ) ≤ |t - c| →
      |t - c| ≤ b + (2 : ℝ) ^ (j + 1) / (n : ℝ) → |kap H1 H2 (z - t)| ≤ (1 / 2 : ℝ) ^ j := by
    intro j hj t ht1 ht2
    have hd := (le_dist z t c).2
    rw [← hbdef] at hd
    have hp := hpowJ (j + 1) (Nat.succ_le_of_lt hj)
    have hx : |z - t| ≤ 1 / 2 := by linarith
    have h := le_kap_shell n H1 H2 hn1 hH1 hH2 z c t ((2 : ℝ) ^ j) hx (by positivity)
      (by
        rw [← hbdef]
        exact ht1)
    rw [one_div_pow]
    exact h
  -- the energy on the shells
  have hE : ∀ j : ℕ, j ≤ J →
      (∫ t in (c - (b + (2 : ℝ) ^ j / (n : ℝ)))..(c + (b + (2 : ℝ) ^ j / (n : ℝ))),
        ‖spec n w t - mdl n q a t‖ ^ 2) ≤ A + Bq * (2 : ℝ) ^ j := by
    intro j hj
    have hp := hpowJ j hj
    have h1 : 1 / (n : ℝ) ≤ b + (2 : ℝ) ^ j / (n : ℝ) := by
      have h := div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j))
        hν.le
      linarith
    have h2 : b + (2 : ℝ) ^ j / (n : ℝ) + 1 / ((q : ℝ) * (n : ℝ)) ≤ 1 / 24 := by linarith
    have h := hsh n q a (b + (2 : ℝ) ^ j / (n : ℝ)) hn2 hq1 hqn hcop h1 h2
    rw [← hc] at h
    have e : C0 * ((q : ℝ) * (n : ℝ) * (b + (2 : ℝ) ^ j / (n : ℝ)) + 1) * Real.log (n : ℝ) ^ 4 =
        A + Bq * (2 : ℝ) ^ j := by
      rw [hA, hBq]
      field_simp
      ring
    rw [e] at h
    exact h
  -- the shell sum
  have hshell := le_shells (fun t : ℝ => |kap H1 H2 (z - t)|)
    (fun t : ℝ => ‖spec n w t - mdl n q a t‖ ^ 2) hk hF hF0 c b (n : ℝ) A Bq hb0 hν hA0 hBq0 J
    (fun t => (kap_bound n H1 H2 hn1 hH1 hH2 (z - t)).1) hkj hE J le_rfl
  -- beyond the last shell
  have hpJ := hpowJ J le_rfl
  have hJ50' : 1 / 50 ≤ (2 : ℝ) ^ J / (n : ℝ) := by
    rw [le_div_iff₀ hν]
    linarith
  have hzc := abs_le.mp (le_of_eq hbdef.symm)
  have hlast := le_step (fun t : ℝ => |kap H1 H2 (z - t)|)
    (fun t : ℝ => ‖spec n w t - mdl n q a t‖ ^ 2) hk hF hF0 (z - 1 / 2)
    (c - (b + (2 : ℝ) ^ J / (n : ℝ))) (c + (b + (2 : ℝ) ^ J / (n : ℝ))) (z + 1 / 2)
    (50 / (n : ℝ)) (by linarith [hzc.1, hzc.2]) (by linarith) (by linarith [hzc.1, hzc.2])
    (by positivity)
    (by
      intro t ht
      have hx : |z - t| ≤ 1 / 2 := by
        rcases ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
        · exact abs_le.mpr ⟨by linarith [hzc.1, hzc.2], by linarith⟩
        · exact abs_le.mpr ⟨by linarith, by linarith [hzc.1, hzc.2]⟩
      have hfar : |z - c| + (n : ℝ) / 50 / (n : ℝ) ≤ |t - c| := by
        have e : (n : ℝ) / 50 / (n : ℝ) = 1 / 50 := by field_simp
        rw [e, ← hbdef]
        rcases ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
        · exact le_abs.mpr (Or.inr (by linarith))
        · exact le_abs.mpr (Or.inl (by linarith))
      have h := le_kap_shell n H1 H2 hn1 hH1 hH2 z c t ((n : ℝ) / 50) hx (by positivity) hfar
      have e : 1 / ((n : ℝ) / 50) = 50 / (n : ℝ) := by field_simp
      rw [e] at h
      exact h)
  -- the whole period
  have hper : Function.Periodic
      (fun t : ℝ => |kap H1 H2 (z - t)| * ‖spec n w t - mdl n q a t‖ ^ 2) 1 := by
    intro t
    show |kap H1 H2 (z - (t + 1))| * ‖spec n w (t + 1) - mdl n q a (t + 1)‖ ^ 2 =
      |kap H1 H2 (z - t)| * ‖spec n w t - mdl n q a t‖ ^ 2
    have e : z - (t + 1) = z - t - 1 := by ring
    rw [le_spec_periodic, le_mdl_periodic, e, le_kap_periodic]
  have ehalf : z - 1 / 2 + 1 = z + 1 / 2 := by ring
  have hshift := hper.intervalIntegral_add_eq 0 (z - 1 / 2)
  rw [zero_add, ehalf] at hshift
  have hfull := le_full_energy n q a hq1 (z - 1 / 2)
  rw [ehalf] at hfull
  rw [hshift]
  have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ J := by positivity
  have hν1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  exact le_arith C0 (q : ℝ) (n : ℝ) b (Real.log (n : ℝ)) (J : ℝ) _ A Bq ((1 / 2 : ℝ) ^ J) _
    hC0 hq1r hν1 hb0 hlog hJlog hp0 hA hBq hfull (by linarith)

end
end LongLag0b

namespace LongLag0b
noncomputable section

/-- The sine wave has period one. -/
theorem me_sw_add_one (h : ℕ) (x : ℝ) : sw h (x + 1) = sw h x := by
  unfold sw
  have e : 2 * Real.pi * (h : ℝ) * (x + 1) =
      2 * Real.pi * (h : ℝ) * x + (h : ℝ) * (2 * Real.pi) := by ring
  rw [e, Real.sin_add_nat_mul_two_pi]

/-- The sine kernel has period one. -/
theorem me_kap_add_one (H1 H2 : ℕ) (x : ℝ) : kap H1 H2 (x + 1) = kap H1 H2 x := by
  unfold kap
  exact Finset.sum_congr rfl (fun h _ => me_sw_add_one h x)

theorem me_kap_sub_one (H1 H2 : ℕ) (x : ℝ) : kap H1 H2 (x - 1) = kap H1 H2 x := by
  have h := me_kap_add_one H1 H2 (x - 1)
  rw [sub_add_cancel] at h
  exact h.symm

/-- The Dirichlet kernel has period one. -/
theorem me_kern_add_one (n : ℕ) (x : ℝ) : kern n (x + 1) = kern n x := by
  rw [ml_kern_eq, ml_kern_eq]
  exact GoldbachGRHKernel.kernel_periodic n x

/-- Both bounds of `kap_bound` in one: for `|u| <= 1/2` the kernel is at most `2 / (1 + n |u|)`. -/
theorem me_kap_near (n H1 H2 : ℕ) (hn : 1 ≤ n) (hH1 : n / 2 ≤ H1) (hH2 : H2 ≤ n) (u : ℝ)
    (hu : |u| ≤ 1 / 2) : |kap H1 H2 u| ≤ 2 / (1 + (n : ℝ) * |u|) := by
  obtain ⟨h1, h2⟩ := kap_bound n H1 H2 hn hH1 hH2 u
  have hr : |u| ≤ |u - (round u : ℝ)| := mg_round u hu
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hk0 : 0 ≤ |kap H1 H2 u| := abs_nonneg _
  have hu0 : 0 ≤ |u| := abs_nonneg _
  have h3 : (n : ℝ) * |u| * |kap H1 H2 u| ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hn0) hk0) h2
  have hpos : (0 : ℝ) < 1 + (n : ℝ) * |u| := by
    have := mul_nonneg hn0 hu0
    linarith
  rw [le_div_iff₀ hpos]
  have e : |kap H1 H2 u| * (1 + (n : ℝ) * |u|) =
      |kap H1 H2 u| + (n : ℝ) * |u| * |kap H1 H2 u| := by ring
  rw [e]
  linarith

/-- A function below `2 / (1 + n u)` on `(0, 1/2)` has integral at most `(2 / n) log (1 + n / 2)`. -/
theorem me_ftc (n : ℕ) (hn : 1 ≤ n) (φ : ℝ → ℝ) (hφc : Continuous φ)
    (hφ : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2), φ u ≤ 2 / (1 + (n : ℝ) * u)) :
    (∫ u in (0 : ℝ)..(1 / 2), φ u) ≤ 2 / (n : ℝ) * Real.log (1 + (n : ℝ) / 2) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hd : ∀ x : ℝ, 0 ≤ x →
      HasDerivAt (fun u : ℝ => 2 / (n : ℝ) * Real.log (1 + (n : ℝ) * u))
        (2 / (1 + (n : ℝ) * x)) x := by
    intro x hx
    have hx0 : 0 < 1 + (n : ℝ) * x := by
      have := mul_nonneg hn0.le hx
      linarith
    have h1 : HasDerivAt (fun u : ℝ => 1 + (n : ℝ) * u) (n : ℝ) x := by
      have h0 := ((hasDerivAt_id x).const_mul (n : ℝ)).const_add 1
      simpa using h0
    have h2 := (h1.log hx0.ne').const_mul (2 / (n : ℝ))
    have e : 2 / (n : ℝ) * ((n : ℝ) / (1 + (n : ℝ) * x)) = 2 / (1 + (n : ℝ) * x) := by
      field_simp
    rw [e] at h2
    exact h2
  have key := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
    (a := (0 : ℝ)) (b := 1 / 2) (g := fun u : ℝ => 2 / (n : ℝ) * Real.log (1 + (n : ℝ) * u))
    (g' := fun u : ℝ => 2 / (1 + (n : ℝ) * u)) (φ := φ) (by norm_num)
    (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (hd x hx.1.le).hasDerivWithinAt)
    hφc.integrableOn_Icc hφ
  have e2 : 2 / (n : ℝ) * Real.log (1 + (n : ℝ) * (1 / 2)) -
      2 / (n : ℝ) * Real.log (1 + (n : ℝ) * 0) =
      2 / (n : ℝ) * Real.log (1 + (n : ℝ) / 2) := by
    have e3 : (1 : ℝ) + (n : ℝ) * 0 = 1 := by ring
    have e4 : (1 : ℝ) + (n : ℝ) * (1 / 2) = 1 + (n : ℝ) / 2 := by ring
    rw [e3, e4, Real.log_one, mul_zero, sub_zero]
  exact le_trans key (le_of_eq e2)

/-- The sine kernel has mean modulus at most `(4 / n) log (1 + n / 2)` over a period. -/
theorem me_kap_l1 (n H1 H2 : ℕ) (hn : 1 ≤ n) (hH1 : n / 2 ≤ H1) (hH2 : H2 ≤ n) (z x0 : ℝ) :
    (∫ t in x0..(x0 + 1), |kap H1 H2 (z - t)|) ≤
      4 / (n : ℝ) * Real.log (1 + (n : ℝ) / 2) := by
  have hc : Continuous (fun t : ℝ => |kap H1 H2 (z - t)|) :=
    continuous_abs.comp ((kap_continuous H1 H2).comp (continuous_const.sub continuous_id))
  have hper : Function.Periodic (fun t : ℝ => |kap H1 H2 (z - t)|) 1 := by
    intro t
    show |kap H1 H2 (z - (t + 1))| = |kap H1 H2 (z - t)|
    have e : z - (t + 1) = (z - t) - 1 := by ring
    rw [e, me_kap_sub_one]
  have e1 := hper.intervalIntegral_add_eq x0 (z - 1 / 2)
  have e2 : z - 1 / 2 + 1 = z + 1 / 2 := by ring
  rw [e1, e2, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (z - 1 / 2) z) (hc.intervalIntegrable z (z + 1 / 2))]
  have hl : (∫ t in (z - 1 / 2)..z, |kap H1 H2 (z - t)|) ≤
      2 / (n : ℝ) * Real.log (1 + (n : ℝ) / 2) := by
    have e3 := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1 / 2)
      (fun t : ℝ => |kap H1 H2 (z - t)|) z
    rw [sub_zero] at e3
    rw [← e3]
    apply me_ftc n hn
    · exact continuous_abs.comp ((kap_continuous H1 H2).comp
        (continuous_const.sub (continuous_const.sub continuous_id)))
    · intro u hu
      show |kap H1 H2 (z - (z - u))| ≤ 2 / (1 + (n : ℝ) * u)
      have e4 : z - (z - u) = u := by ring
      rw [e4]
      have hau : |u| = u := abs_of_pos hu.1
      have h := me_kap_near n H1 H2 hn hH1 hH2 u (by rw [hau]; exact hu.2.le)
      rw [hau] at h
      exact h
  have hr : (∫ t in z..(z + 1 / 2), |kap H1 H2 (z - t)|) ≤
      2 / (n : ℝ) * Real.log (1 + (n : ℝ) / 2) := by
    have e3 := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := 1 / 2)
      (fun t : ℝ => |kap H1 H2 (z - t)|) z
    rw [zero_add, add_comm (1 / 2 : ℝ) z] at e3
    rw [← e3]
    apply me_ftc n hn
    · exact continuous_abs.comp ((kap_continuous H1 H2).comp
        (continuous_const.sub (continuous_id.add continuous_const)))
    · intro u hu
      show |kap H1 H2 (z - (u + z))| ≤ 2 / (1 + (n : ℝ) * u)
      have e4 : z - (u + z) = -u := by ring
      rw [e4]
      have hau : |(-u)| = u := by rw [abs_neg]; exact abs_of_pos hu.1
      have h := me_kap_near n H1 H2 hn hH1 hH2 (-u) (by rw [hau]; exact hu.2.le)
      rw [hau] at h
      exact h
  have e5 : 4 / (n : ℝ) * Real.log (1 + (n : ℝ) / 2) =
      2 / (n : ℝ) * Real.log (1 + (n : ℝ) / 2) + 2 / (n : ℝ) * Real.log (1 + (n : ℝ) / 2) := by
    ring
  rw [e5]
  exact add_le_add hl hr

/-- First bound: the sine kernel is at most one, and the Dirichlet kernel has energy `n + 1`. -/
theorem me_first (n H1 H2 : ℕ) (hn : 1 ≤ n) (hH1 : n / 2 ≤ H1) (hH2 : H2 ≤ n) (z c x0 : ℝ) :
    (∫ t in x0..(x0 + 1), |kap H1 H2 (z - t)| * ‖kern n (t - c)‖ ^ 2) ≤ (n : ℝ) + 1 := by
  have hk : Continuous (fun t : ℝ => ‖kern n (t - c)‖ ^ 2) :=
    (((kern_continuous n).comp (continuous_id.sub continuous_const)).norm).pow 2
  have hka : Continuous (fun t : ℝ => |kap H1 H2 (z - t)|) :=
    continuous_abs.comp ((kap_continuous H1 H2).comp (continuous_const.sub continuous_id))
  have hc : Continuous (fun t : ℝ => |kap H1 H2 (z - t)| * ‖kern n (t - c)‖ ^ 2) := hka.mul hk
  have h1 : (∫ t in x0..(x0 + 1), |kap H1 H2 (z - t)| * ‖kern n (t - c)‖ ^ 2) ≤
      ∫ t in x0..(x0 + 1), ‖kern n (t - c)‖ ^ 2 := by
    apply intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
      (hk.intervalIntegrable _ _)
    intro t _
    have hb := (kap_bound n H1 H2 hn hH1 hH2 (z - t)).1
    have h0 : 0 ≤ ‖kern n (t - c)‖ ^ 2 := by positivity
    calc |kap H1 H2 (z - t)| * ‖kern n (t - c)‖ ^ 2 ≤ 1 * ‖kern n (t - c)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hb h0
      _ = ‖kern n (t - c)‖ ^ 2 := one_mul _
  exact le_trans h1 (ml_kern_sq_integral n x0 (x0 + 1) c (by linarith) le_rfl)

/-- Second bound over the period centred at `c`: near `c` the sine kernel is small, away from `c`
the Dirichlet kernel is small. -/
theorem me_second (n H1 H2 : ℕ) (hn : 1 ≤ n) (hH1 : n / 2 ≤ H1) (hH2 : H2 ≤ n) (z c : ℝ)
    (hb0 : 0 < |z - c|) (hb : |z - c| ≤ 1 / 2) :
    (∫ t in (c - 1 / 2)..(c - 1 / 2 + 1), |kap H1 H2 (z - t)| * ‖kern n (t - c)‖ ^ 2) ≤
      2 / ((n : ℝ) * |z - c|) * ((n : ℝ) + 1) +
        1 / |z - c| ^ 2 * (4 / (n : ℝ) * Real.log (1 + (n : ℝ) / 2)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hk : Continuous (fun t : ℝ => ‖kern n (t - c)‖ ^ 2) :=
    (((kern_continuous n).comp (continuous_id.sub continuous_const)).norm).pow 2
  have hka : Continuous (fun t : ℝ => |kap H1 H2 (z - t)|) :=
    continuous_abs.comp ((kap_continuous H1 H2).comp (continuous_const.sub continuous_id))
  have hc : Continuous (fun t : ℝ => |kap H1 H2 (z - t)| * ‖kern n (t - c)‖ ^ 2) := hka.mul hk
  have hpt : ∀ t ∈ Set.Icc (c - 1 / 2) (c - 1 / 2 + 1),
      |kap H1 H2 (z - t)| * ‖kern n (t - c)‖ ^ 2 ≤
        2 / ((n : ℝ) * |z - c|) * ‖kern n (t - c)‖ ^ 2 +
          1 / |z - c| ^ 2 * |kap H1 H2 (z - t)| := by
    intro t ht
    have hx : |t - c| ≤ 1 / 2 := by
      rw [abs_le]
      constructor
      · linarith [ht.1]
      · linarith [ht.2]
    have hk0 : 0 ≤ ‖kern n (t - c)‖ ^ 2 := by positivity
    have hka0 : 0 ≤ |kap H1 H2 (z - t)| := abs_nonneg _
    by_cases hcase : |t - c| ≤ |z - c| / 2
    · have hkb := (kap_bound n H1 H2 hn hH1 hH2 (z - t)).2
      have hy1 : |z - c| ≤ |z - t| + |t - c| := abs_sub_le z t c
      have hy2 : |z - t| ≤ |z - c| + |c - t| := abs_sub_le z c t
      rw [abs_sub_comm c t] at hy2
      have hdist : |z - c| / 2 ≤ |z - t - (round (z - t) : ℝ)| := by
        by_cases hr : round (z - t) = 0
        · rw [hr, Int.cast_zero, sub_zero]
          linarith
        · have h1 : (1 : ℝ) ≤ |(round (z - t) : ℝ)| := by
            have h0 : (1 : ℤ) ≤ |round (z - t)| := Int.one_le_abs hr
            exact_mod_cast h0
          have h2 : |(round (z - t) : ℝ)| - |z - t| ≤ |(round (z - t) : ℝ) - (z - t)| :=
            abs_sub_abs_le_abs_sub _ _
          rw [abs_sub_comm (round (z - t) : ℝ) (z - t)] at h2
          linarith
      have h2 : (n : ℝ) * (|z - c| / 2) * |kap H1 H2 (z - t)| ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist hn0.le) hka0) hkb
      have h1 : |kap H1 H2 (z - t)| ≤ 2 / ((n : ℝ) * |z - c|) := by
        rw [le_div_iff₀ (mul_pos hn0 hb0)]
        have e : |kap H1 H2 (z - t)| * ((n : ℝ) * |z - c|) =
            2 * ((n : ℝ) * (|z - c| / 2) * |kap H1 H2 (z - t)|) := by ring
        rw [e]
        linarith
      have h3 : 0 ≤ 1 / |z - c| ^ 2 * |kap H1 H2 (z - t)| := by positivity
      have h4 := mul_le_mul_of_nonneg_right h1 hk0
      linarith
    · have hcase' : |z - c| / 2 < |t - c| := not_le.mp hcase
      have hx0 : 0 < |t - c| := by linarith
      have hkern := mg_kern_inv n (t - c) hx0 hx
      have h1 : ‖kern n (t - c)‖ ≤ 1 / |z - c| :=
        le_trans hkern (one_div_le_one_div_of_le hb0 (by linarith))
      have h2 : ‖kern n (t - c)‖ ^ 2 ≤ 1 / |z - c| ^ 2 := by
        have h5 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        rw [div_pow, one_pow] at h5
        exact h5
      have h3 : 0 ≤ 2 / ((n : ℝ) * |z - c|) * ‖kern n (t - c)‖ ^ 2 := by positivity
      have h4 := mul_le_mul_of_nonneg_left h2 hka0
      have e : |kap H1 H2 (z - t)| * (1 / |z - c| ^ 2) =
          1 / |z - c| ^ 2 * |kap H1 H2 (z - t)| := by ring
      rw [e] at h4
      linarith
  have hint : (∫ t in (c - 1 / 2)..(c - 1 / 2 + 1),
      |kap H1 H2 (z - t)| * ‖kern n (t - c)‖ ^ 2) ≤
      ∫ t in (c - 1 / 2)..(c - 1 / 2 + 1),
        (2 / ((n : ℝ) * |z - c|) * ‖kern n (t - c)‖ ^ 2 +
          1 / |z - c| ^ 2 * |kap H1 H2 (z - t)|) :=
    intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
      (((hk.const_mul (2 / ((n : ℝ) * |z - c|))).add
        (hka.const_mul (1 / |z - c| ^ 2))).intervalIntegrable _ _) hpt
  have hsplit : (∫ t in (c - 1 / 2)..(c - 1 / 2 + 1),
      (2 / ((n : ℝ) * |z - c|) * ‖kern n (t - c)‖ ^ 2 +
        1 / |z - c| ^ 2 * |kap H1 H2 (z - t)|)) =
      2 / ((n : ℝ) * |z - c|) * (∫ t in (c - 1 / 2)..(c - 1 / 2 + 1), ‖kern n (t - c)‖ ^ 2) +
        1 / |z - c| ^ 2 * (∫ t in (c - 1 / 2)..(c - 1 / 2 + 1), |kap H1 H2 (z - t)|) := by
    rw [intervalIntegral.integral_add ((hk.const_mul _).intervalIntegrable _ _)
      ((hka.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hA : (∫ t in (c - 1 / 2)..(c - 1 / 2 + 1), ‖kern n (t - c)‖ ^ 2) ≤ (n : ℝ) + 1 :=
    ml_kern_sq_integral n (c - 1 / 2) (c - 1 / 2 + 1) c (by linarith) le_rfl
  have hB := me_kap_l1 n H1 H2 hn hH1 hH2 z (c - 1 / 2)
  have hcoefA : 0 ≤ 2 / ((n : ℝ) * |z - c|) := by positivity
  have hcoefB : 0 ≤ 1 / |z - c| ^ 2 := by positivity
  have hA' := mul_le_mul_of_nonneg_left hA hcoefA
  have hB' := mul_le_mul_of_nonneg_left hB hcoefB
  rw [hsplit] at hint
  linarith

/-- The energy of a Dirichlet kernel centred at `c`, weighted by the sine kernel centred at `z`. -/
theorem model_energy : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ H1 H2 : ℕ, n / 2 ≤ H1 → H2 ≤ n →
    ∀ (z c : ℝ), |z - c| ≤ 1 / 2 →
      (∫ t in (0 : ℝ)..1, |kap H1 H2 (z - t)| * ‖kern n (t - c)‖ ^ 2) ≤
          C * Real.log (n : ℝ) * ((n : ℝ) + 1) ∧
      |z - c| * (∫ t in (0 : ℝ)..1, |kap H1 H2 (z - t)| * ‖kern n (t - c)‖ ^ 2) ≤
          C * Real.log (n : ℝ) := by
  refine ⟨9, by norm_num, 3, fun n hn H1 H2 hH1 hH2 z c hzc => ?_⟩
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog : 1 ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp 1 ≤ (n : ℝ) := by
      have h0 := Real.exp_one_lt_d9
      linarith
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rw [Real.log_exp] at h2
    exact h2
  have hb0 : 0 ≤ |z - c| := abs_nonneg _
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ t in (0 : ℝ)..1, |kap H1 H2 (z - t)| * ‖kern n (t - c)‖ ^ 2 :=
    ⟨_, rfl⟩
  rw [← hI]
  have hI1 : I ≤ (n : ℝ) + 1 := by
    have h0 := me_first n H1 H2 hn1 hH1 hH2 z c 0
    rw [zero_add] at h0
    rw [hI]
    exact h0
  constructor
  · have h1 : (1 : ℝ) * ((n : ℝ) + 1) ≤ 9 * Real.log (n : ℝ) * ((n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · by_cases hcase : (n : ℝ) * |z - c| ≤ 4
    · have h1 : |z - c| * I ≤ |z - c| * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left hI1 hb0
      have e : |z - c| * ((n : ℝ) + 1) = (n : ℝ) * |z - c| + |z - c| := by ring
      linarith
    · have hcase' : 4 < (n : ℝ) * |z - c| := not_le.mp hcase
      have hbpos : 0 < |z - c| := by
        by_contra hneg
        have hz : |z - c| = 0 := le_antisymm (not_lt.mp hneg) hb0
        rw [hz, mul_zero] at hcase'
        linarith
      have hper : Function.Periodic
          (fun t : ℝ => |kap H1 H2 (z - t)| * ‖kern n (t - c)‖ ^ 2) 1 := by
        intro t
        show |kap H1 H2 (z - (t + 1))| * ‖kern n (t + 1 - c)‖ ^ 2 =
          |kap H1 H2 (z - t)| * ‖kern n (t - c)‖ ^ 2
        have e1 : z - (t + 1) = (z - t) - 1 := by ring
        have e2 : t + 1 - c = (t - c) + 1 := by ring
        rw [e1, e2, me_kap_sub_one, me_kern_add_one]
      have e0 : I = ∫ t in (c - 1 / 2)..(c - 1 / 2 + 1),
          |kap H1 H2 (z - t)| * ‖kern n (t - c)‖ ^ 2 := by
        have h0 := hper.intervalIntegral_add_eq 0 (c - 1 / 2)
        rw [zero_add] at h0
        rw [hI]
        exact h0
      have h2 := me_second n H1 H2 hn1 hH1 hH2 z c hbpos hzc
      rw [← e0] at h2
      have hl0 : 0 ≤ Real.log (1 + (n : ℝ) / 2) := Real.log_nonneg (by linarith)
      have hlog2 : Real.log (1 + (n : ℝ) / 2) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by linarith) (by linarith)
      have h3 : |z - c| * I ≤ |z - c| * (2 / ((n : ℝ) * |z - c|) * ((n : ℝ) + 1) +
          1 / |z - c| ^ 2 * (4 / (n : ℝ) * Real.log (1 + (n : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_left h2 hb0
      have e3 : |z - c| * (2 / ((n : ℝ) * |z - c|) * ((n : ℝ) + 1) +
          1 / |z - c| ^ 2 * (4 / (n : ℝ) * Real.log (1 + (n : ℝ) / 2))) =
          2 * ((n : ℝ) + 1) / (n : ℝ) +
            4 * Real.log (1 + (n : ℝ) / 2) / ((n : ℝ) * |z - c|) := by
        field_simp
      have h4 : 2 * ((n : ℝ) + 1) / (n : ℝ) ≤ 3 := by
        rw [div_le_iff₀ hn0]
        linarith
      have h5 : 4 * Real.log (1 + (n : ℝ) / 2) / ((n : ℝ) * |z - c|) ≤
          Real.log (1 + (n : ℝ) / 2) := by
        rw [div_le_iff₀ (mul_pos hn0 hbpos)]
        have h6 := mul_le_mul_of_nonneg_left hcase'.le hl0
        linarith
      rw [e3] at h3
      linarith

end
end LongLag0b

namespace LongLag0b
noncomputable section

/-- The lags of the window divisible by `d`, with the weights of the model kernel. -/
def mp_T (n H1 H2 d : ℕ) (x : ℝ) : ℝ :=
  ∑ h ∈ Finset.Ioc H1 H2, if d ∣ h then ((n + 1 - h : ℕ) : ℝ) * sw h x else 0

/-- The model kernel summed over the `d` shifts by multiples of `1 / d`. -/
def mp_S (n H1 H2 d : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range d, Fs n H1 H2 (x + (j : ℝ) / (d : ℝ))

/-- Telescoping sum of sines in arithmetic progression. -/
theorem mp_tel (d : ℕ) (θ α : ℝ) :
    2 * Real.sin (α / 2) * ∑ j ∈ Finset.range d, Real.sin (θ + (j : ℝ) * α) =
      Real.cos (θ - α / 2) - Real.cos (θ + (d : ℝ) * α - α / 2) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have e1 : θ + ((d + 1 : ℕ) : ℝ) * α - α / 2 = θ + (d : ℝ) * α + α / 2 := by
      push_cast
      ring
    have key : Real.cos (θ + (d : ℝ) * α - α / 2) - Real.cos (θ + (d : ℝ) * α + α / 2) =
        2 * Real.sin (α / 2) * Real.sin (θ + (d : ℝ) * α) := by
      have k1 := Real.cos_sub (θ + (d : ℝ) * α) (α / 2)
      have k2 := Real.cos_add (θ + (d : ℝ) * α) (α / 2)
      rw [k1, k2]
      ring
    rw [e1]
    linarith

/-- The sum of a sine wave of frequency `h` over the `d` shifts by multiples of `1 / d` keeps the
wave when `d` divides `h` and vanishes otherwise. -/
theorem mp_filter (d h : ℕ) (hd : 1 ≤ d) (x : ℝ) :
    (∑ j ∈ Finset.range d, Real.sin (2 * Real.pi * (h : ℝ) * (x + (j : ℝ) / (d : ℝ)))) =
      if d ∣ h then (d : ℝ) * Real.sin (2 * Real.pi * (h : ℝ) * x) else 0 := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hrw : ∀ j ∈ Finset.range d,
      Real.sin (2 * Real.pi * (h : ℝ) * (x + (j : ℝ) / (d : ℝ))) =
        Real.sin (2 * Real.pi * (h : ℝ) * x + (j : ℝ) * (2 * Real.pi * (h : ℝ) / (d : ℝ))) := by
    intro j _
    congr 1
    ring
  rw [Finset.sum_congr rfl hrw]
  by_cases hdh : d ∣ h
  · rw [ite_eq_left hdh]
    obtain ⟨c, hc⟩ := hdh
    have hterm : ∀ j ∈ Finset.range d,
        Real.sin (2 * Real.pi * (h : ℝ) * x + (j : ℝ) * (2 * Real.pi * (h : ℝ) / (d : ℝ))) =
          Real.sin (2 * Real.pi * (h : ℝ) * x) := by
      intro j _
      have e : (j : ℝ) * (2 * Real.pi * (h : ℝ) / (d : ℝ)) =
          ((c * j : ℕ) : ℝ) * (2 * Real.pi) := by
        rw [hc]
        push_cast
        field_simp
      rw [e, Real.sin_add_nat_mul_two_pi]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · rw [ite_eq_right hdh]
    have htel := mp_tel d (2 * Real.pi * (h : ℝ) * x) (2 * Real.pi * (h : ℝ) / (d : ℝ))
    have e : 2 * Real.pi * (h : ℝ) * x + (d : ℝ) * (2 * Real.pi * (h : ℝ) / (d : ℝ)) -
        2 * Real.pi * (h : ℝ) / (d : ℝ) / 2 =
        2 * Real.pi * (h : ℝ) * x - 2 * Real.pi * (h : ℝ) / (d : ℝ) / 2 +
          (h : ℝ) * (2 * Real.pi) := by
      field_simp
      ring
    rw [e, Real.cos_add_nat_mul_two_pi, sub_self] at htel
    have hsin : Real.sin (2 * Real.pi * (h : ℝ) / (d : ℝ) / 2) ≠ 0 := by
      intro h0
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h0
      apply hdh
      have h1 : Real.pi * ((k : ℝ) * (d : ℝ)) = Real.pi * (h : ℝ) := by
        have h2 : (k : ℝ) * Real.pi * (d : ℝ) = 2 * Real.pi * (h : ℝ) / (d : ℝ) / 2 * (d : ℝ) := by
          rw [hk]
        have h3 : 2 * Real.pi * (h : ℝ) / (d : ℝ) / 2 * (d : ℝ) = Real.pi * (h : ℝ) := by
          field_simp
        rw [h3] at h2
        linarith
      have h4 : (k : ℝ) * (d : ℝ) = (h : ℝ) := mul_left_cancel₀ Real.pi_ne_zero h1
      have h5 : k * (d : ℤ) = (h : ℤ) := by exact_mod_cast h4
      exact Int.natCast_dvd_natCast.mp ⟨k, by rw [← h5]; ring⟩
    rcases mul_eq_zero.mp htel with h1 | h1
    · exact absurd h1 (mul_ne_zero two_ne_zero hsin)
    · exact h1

/-- The shifted sum of the model kernel keeps exactly the lags divisible by `d`. -/
theorem mp_S_eq (n H1 H2 d : ℕ) (hd : 1 ≤ d) (x : ℝ) :
    mp_S n H1 H2 d x = (d : ℝ) * mp_T n H1 H2 d x := by
  unfold mp_S mp_T Fs
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  have hf := mp_filter d h hd x
  calc (∑ j ∈ Finset.range d, ((n + 1 - h : ℕ) : ℝ) * sw h (x + (j : ℝ) / (d : ℝ)))
      = ((n + 1 - h : ℕ) : ℝ) *
          ((∑ j ∈ Finset.range d, Real.sin (2 * Real.pi * (h : ℝ) * (x + (j : ℝ) / (d : ℝ)))) /
            (2 * Real.pi * (h : ℝ))) := by
        unfold sw
        rw [← Finset.mul_sum, ← Finset.sum_div]
    _ = ((n + 1 - h : ℕ) : ℝ) *
          ((if d ∣ h then (d : ℝ) * Real.sin (2 * Real.pi * (h : ℝ) * x) else 0) /
            (2 * Real.pi * (h : ℝ))) := by rw [hf]
    _ = (d : ℝ) * (if d ∣ h then ((n + 1 - h : ℕ) : ℝ) * sw h x else 0) := by
        by_cases hdh : d ∣ h
        · rw [ite_eq_left hdh, ite_eq_left hdh]
          unfold sw
          ring
        · rw [ite_eq_right hdh, ite_eq_right hdh, zero_div, mul_zero, mul_zero]

/-- A sine wave whose frequency is a multiple of `d` has the period `1 / d`. -/
theorem mp_sw_shift (d h k : ℕ) (hd : 1 ≤ d) (hdh : d ∣ h) (x : ℝ) :
    sw h (x + (k : ℝ) / (d : ℝ)) = sw h x := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  obtain ⟨c, hc⟩ := hdh
  unfold sw
  have e : 2 * Real.pi * (h : ℝ) * (x + (k : ℝ) / (d : ℝ)) =
      2 * Real.pi * (h : ℝ) * x + ((c * k : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [hc]
    push_cast
    field_simp
  rw [e, Real.sin_add_nat_mul_two_pi]

theorem mp_T_shift (n H1 H2 d k : ℕ) (hd : 1 ≤ d) (x : ℝ) :
    mp_T n H1 H2 d (x + (k : ℝ) / (d : ℝ)) = mp_T n H1 H2 d x := by
  unfold mp_T
  apply Finset.sum_congr rfl
  intro h _
  by_cases hdh : d ∣ h
  · rw [ite_eq_left hdh, ite_eq_left hdh, mp_sw_shift d h k hd hdh x]
  · rw [ite_eq_right hdh, ite_eq_right hdh]

/-- The wheel density as a combination of four divisibility indicators. -/
theorem mp_c30 (h : ℕ) :
    c30 h = 45 / 32 * (if 2 ∣ h then (1 : ℝ) else 0) + 45 / 32 * (if 6 ∣ h then (1 : ℝ) else 0) +
      15 / 32 * (if 10 ∣ h then (1 : ℝ) else 0) + 15 / 32 * (if 30 ∣ h then (1 : ℝ) else 0) := by
  unfold c30
  have h6 : 6 ∣ h ↔ 2 ∣ h ∧ 3 ∣ h := by omega
  have h10 : 10 ∣ h ↔ 2 ∣ h ∧ 5 ∣ h := by omega
  have h30 : 30 ∣ h ↔ 2 ∣ h ∧ 3 ∣ h ∧ 5 ∣ h := by omega
  by_cases h2 : 2 ∣ h <;> by_cases h3 : 3 ∣ h <;> by_cases h5 : 5 ∣ h <;>
    simp only [h2, h3, h5, h6, h10, h30, ite_true, ite_false, and_self, and_true, and_false] <;>
    norm_num

/-- The wheel part of the primitive as a combination of the four progressions. -/
theorem mp_Mod_eq (n H1 H2 : ℕ) (z : ℝ) :
    Mod n H1 H2 z = 45 / 32 * mp_T n H1 H2 2 z + 45 / 32 * mp_T n H1 H2 6 z +
      15 / 32 * mp_T n H1 H2 10 z + 15 / 32 * mp_T n H1 H2 30 z := by
  unfold Mod mp_T
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  rw [mp_c30 h]
  by_cases h2 : 2 ∣ h <;> by_cases h6 : 6 ∣ h <;> by_cases h10 : 10 ∣ h <;>
    by_cases h30 : 30 ∣ h <;>
    simp only [h2, h6, h10, h30, ite_true, ite_false] <;> ring

/-- A point at distance at most `1 / (31 M)` from a non-integral multiple of `1 / M` is at distance
at least `30 / (31 M)` from the integers, so the model kernel is at most `31 M / 30` there. -/
theorem mp_far (n H1 H2 : ℕ) (hn : 1 ≤ n) (hH1 : n / 2 ≤ H1) (hH2 : H2 ≤ n) (M : ℕ) (hM : 1 ≤ M)
    (y0 y : ℝ) (m : ℤ) (hm : (M : ℝ) * y0 = (m : ℝ)) (hni : ∀ k : ℤ, y0 ≠ (k : ℝ))
    (hy : |y - y0| ≤ 1 / (31 * (M : ℝ))) :
    |Fs n H1 H2 y| ≤ 31 * (M : ℝ) / 30 := by
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hF := (Fs_bound n H1 H2 hn hH1 hH2 y).2
  have h1 : 1 / (M : ℝ) ≤ |y0 - (round y : ℝ)| := by
    have hint : (M : ℝ) * (y0 - (round y : ℝ)) = ((m - (M : ℤ) * round y : ℤ) : ℝ) := by
      push_cast
      rw [← hm]
      ring
    have hne : m - (M : ℤ) * round y ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero] at hint
      rcases mul_eq_zero.mp hint with h | h
      · exact absurd h hM0.ne'
      · exact hni (round y) (by linarith)
    have habs : (1 : ℝ) ≤ |((m - (M : ℤ) * round y : ℤ) : ℝ)| := by
      have h0 : (1 : ℤ) ≤ |m - (M : ℤ) * round y| := Int.one_le_abs hne
      exact_mod_cast h0
    rw [← hint, abs_mul, abs_of_pos hM0] at habs
    rw [div_le_iff₀ hM0]
    linarith
  have h2 : 30 / (31 * (M : ℝ)) ≤ |y - (round y : ℝ)| := by
    have h3 : |y0 - (round y : ℝ)| ≤ |y0 - y| + |y - (round y : ℝ)| :=
      abs_sub_le y0 y (round y : ℝ)
    rw [abs_sub_comm y0 y] at h3
    have e : 30 / (31 * (M : ℝ)) = 1 / (M : ℝ) - 1 / (31 * (M : ℝ)) := by
      field_simp
      norm_num
    rw [e]
    linarith
  have h4 : 30 / (31 * (M : ℝ)) * |Fs n H1 H2 y| ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)) hF
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h4
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 30)]
  linarith

/-- A fraction `a / q` plus a multiple of `1 / d` is not an integer when `q` does not divide `d`. -/
theorem mp_nonint (q a d j : ℕ) (hq : 1 ≤ q) (hd : 1 ≤ d) (hcop : a.Coprime q) (hqd : ¬ q ∣ d)
    (k : ℤ) : (a : ℝ) / (q : ℝ) + (j : ℝ) / (d : ℝ) ≠ (k : ℝ) := by
  intro h
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h1 : (a : ℝ) * (d : ℝ) + (j : ℝ) * (q : ℝ) = (k : ℝ) * (q : ℝ) * (d : ℝ) := by
    rw [← h]
    field_simp
  have h2 : (a : ℤ) * (d : ℤ) + (j : ℤ) * (q : ℤ) = k * (q : ℤ) * (d : ℤ) := by exact_mod_cast h1
  have h3 : (q : ℤ) ∣ ((a * d : ℕ) : ℤ) := by
    refine ⟨k * (d : ℤ) - (j : ℤ), ?_⟩
    push_cast
    linear_combination h2
  have h5 : q ∣ a * d := Int.natCast_dvd_natCast.mp h3
  exact hqd ((Nat.Coprime.symm hcop).dvd_of_dvd_mul_left h5)

theorem mp_sum_le (d : ℕ) (g : ℕ → ℝ) (c : ℝ) (hg : ∀ j ∈ Finset.range d, |g j| ≤ c) :
    |∑ j ∈ Finset.range d, g j| ≤ (d : ℝ) * c := by
  calc |∑ j ∈ Finset.range d, g j| ≤ ∑ j ∈ Finset.range d, |g j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range d, c := Finset.sum_le_sum hg
    _ = (d : ℝ) * c := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- No resonance: `q` does not divide `d`, any `q`. Every shift is far from the integers. -/
theorem mp_T_far (n H1 H2 : ℕ) (hn : 1 ≤ n) (hH1 : n / 2 ≤ H1) (hH2 : H2 ≤ n) (q a d : ℕ)
    (hq : 1 ≤ q) (hd : 1 ≤ d) (hd30 : d ≤ 30) (hcop : a.Coprime q) (hqd : ¬ q ∣ d) (z : ℝ)
    (hz : |z - (a : ℝ) / (q : ℝ)| ≤ 1 / (930 * (q : ℝ))) :
    |mp_T n H1 H2 d z| ≤ 31 * (q : ℝ) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd30' : (d : ℝ) ≤ 30 := by exact_mod_cast hd30
  have hqd0 : (q : ℝ) * (d : ℝ) ≤ (q : ℝ) * 30 := mul_le_mul_of_nonneg_left hd30' hq0.le
  have hS := mp_S_eq n H1 H2 d hd z
  have hT : mp_T n H1 H2 d z = mp_S n H1 H2 d z / (d : ℝ) := by
    rw [hS]
    field_simp
  have hterm : ∀ j ∈ Finset.range d,
      |Fs n H1 H2 (z + (j : ℝ) / (d : ℝ))| ≤ 31 * (q : ℝ) := by
    intro j _
    have hm : ((q * d : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + (j : ℝ) / (d : ℝ)) =
        (((a : ℤ) * (d : ℤ) + (j : ℤ) * (q : ℤ) : ℤ) : ℝ) := by
      push_cast
      field_simp
    have hdist : |z + (j : ℝ) / (d : ℝ) - ((a : ℝ) / (q : ℝ) + (j : ℝ) / (d : ℝ))| ≤
        1 / (31 * ((q * d : ℕ) : ℝ)) := by
      have e : z + (j : ℝ) / (d : ℝ) - ((a : ℝ) / (q : ℝ) + (j : ℝ) / (d : ℝ)) =
          z - (a : ℝ) / (q : ℝ) := by ring
      rw [e]
      refine le_trans hz ?_
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h := mp_far n H1 H2 hn hH1 hH2 (q * d) (Nat.mul_pos hq hd)
      ((a : ℝ) / (q : ℝ) + (j : ℝ) / (d : ℝ)) (z + (j : ℝ) / (d : ℝ))
      ((a : ℤ) * (d : ℤ) + (j : ℤ) * (q : ℤ)) hm (mp_nonint q a d j hq hd hcop hqd) hdist
    refine le_trans h ?_
    push_cast
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have hb := mp_sum_le d (fun j => Fs n H1 H2 (z + (j : ℝ) / (d : ℝ))) (31 * (q : ℝ)) hterm
  rw [hT, abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
  unfold mp_S
  linarith

/-- No resonance, `q` and `d` divisors of 30: the shifts are multiples of `1 / 30`. -/
theorem mp_T_far30 (n H1 H2 : ℕ) (hn : 1 ≤ n) (hH1 : n / 2 ≤ H1) (hH2 : H2 ≤ n) (q a d : ℕ)
    (hq30 : q ∣ 30) (hd30 : d ∣ 30) (hcop : a.Coprime q) (hqd : ¬ q ∣ d) (z : ℝ)
    (hz : |z - (a : ℝ) / (q : ℝ)| ≤ 1 / (930 * (q : ℝ))) :
    |mp_T n H1 H2 d z| ≤ 31 := by
  have hq : 1 ≤ q := Nat.pos_of_dvd_of_pos hq30 (by norm_num)
  have hd : 1 ≤ d := Nat.pos_of_dvd_of_pos hd30 (by norm_num)
  obtain ⟨q', hq'⟩ := hq30
  obtain ⟨d', hd'⟩ := hd30
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hq'r : (30 : ℝ) = (q : ℝ) * (q' : ℝ) := by exact_mod_cast hq'
  have hd'r : (30 : ℝ) = (d : ℝ) * (d' : ℝ) := by exact_mod_cast hd'
  have hS := mp_S_eq n H1 H2 d hd z
  have hT : mp_T n H1 H2 d z = mp_S n H1 H2 d z / (d : ℝ) := by
    rw [hS]
    field_simp
  have hterm : ∀ j ∈ Finset.range d, |Fs n H1 H2 (z + (j : ℝ) / (d : ℝ))| ≤ 31 := by
    intro j _
    have hm : ((30 : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + (j : ℝ) / (d : ℝ)) =
        (((a : ℤ) * (q' : ℤ) + (j : ℤ) * (d' : ℤ) : ℤ) : ℝ) := by
      push_cast
      have e1 : (30 : ℝ) * ((a : ℝ) / (q : ℝ)) = (a : ℝ) * (q' : ℝ) := by
        rw [hq'r]
        field_simp
      have e2 : (30 : ℝ) * ((j : ℝ) / (d : ℝ)) = (j : ℝ) * (d' : ℝ) := by
        rw [hd'r]
        field_simp
      rw [mul_add, e1, e2]
    have hdist : |z + (j : ℝ) / (d : ℝ) - ((a : ℝ) / (q : ℝ) + (j : ℝ) / (d : ℝ))| ≤
        1 / (31 * ((30 : ℕ) : ℝ)) := by
      have e : z + (j : ℝ) / (d : ℝ) - ((a : ℝ) / (q : ℝ) + (j : ℝ) / (d : ℝ)) =
          z - (a : ℝ) / (q : ℝ) := by ring
      rw [e]
      refine le_trans hz ?_
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h := mp_far n H1 H2 hn hH1 hH2 30 (by norm_num)
      ((a : ℝ) / (q : ℝ) + (j : ℝ) / (d : ℝ)) (z + (j : ℝ) / (d : ℝ))
      ((a : ℤ) * (q' : ℤ) + (j : ℤ) * (d' : ℤ)) hm (mp_nonint q a d j hq hd hcop hqd) hdist
    refine le_trans h ?_
    norm_num
  have hb := mp_sum_le d (fun j => Fs n H1 H2 (z + (j : ℝ) / (d : ℝ))) 31 hterm
  rw [hT, abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
  unfold mp_S
  linarith

/-- Resonance: `q` divides `d`. One shift is the main term, the others are far from the integers. -/
theorem mp_T_near (n H1 H2 : ℕ) (hn : 1 ≤ n) (hH1 : n / 2 ≤ H1) (hH2 : H2 ≤ n) (q a d : ℕ)
    (hq : 1 ≤ q) (hd : 1 ≤ d) (hd30 : d ≤ 30) (hqd : q ∣ d) (z : ℝ)
    (hz : |z - (a : ℝ) / (q : ℝ)| ≤ 1 / (930 * (q : ℝ))) :
    |mp_T n H1 H2 d z - Fs n H1 H2 (z - (a : ℝ) / (q : ℝ)) / (d : ℝ)| ≤ 31 := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd30' : (d : ℝ) ≤ 30 := by exact_mod_cast hd30
  obtain ⟨e, he⟩ := hqd
  have he0 : (0 : ℝ) < (e : ℝ) := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h, mul_zero] at he
      omega
    · exact_mod_cast h
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = z - (a : ℝ) / (q : ℝ) := ⟨_, rfl⟩
  rw [← hβ] at hz ⊢
  have hshift : mp_T n H1 H2 d z = mp_T n H1 H2 d β := by
    have h1 := mp_T_shift n H1 H2 d (a * e) hd β
    have e1 : β + ((a * e : ℕ) : ℝ) / (d : ℝ) = z := by
      rw [hβ, he]
      push_cast
      field_simp
      ring
    rw [e1] at h1
    exact h1
  have hS := mp_S_eq n H1 H2 d hd β
  have hT : mp_T n H1 H2 d β = mp_S n H1 H2 d β / (d : ℝ) := by
    rw [hS]
    field_simp
  have hsum : mp_S n H1 H2 d β - Fs n H1 H2 β =
      ∑ j ∈ Finset.range d,
        (Fs n H1 H2 (β + (j : ℝ) / (d : ℝ)) - if j = 0 then Fs n H1 H2 β else 0) := by
    unfold mp_S
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' (Finset.range d) 0 (fun _ => Fs n H1 H2 β),
      ite_eq_left (Finset.mem_range.mpr hd)]
  have hterm : ∀ j ∈ Finset.range d,
      |Fs n H1 H2 (β + (j : ℝ) / (d : ℝ)) - if j = 0 then Fs n H1 H2 β else 0| ≤ 31 := by
    intro j hj
    have hjd : j < d := Finset.mem_range.mp hj
    by_cases hj0 : j = 0
    · rw [ite_eq_left hj0, hj0, Nat.cast_zero, zero_div, add_zero, sub_self, abs_zero]
      norm_num
    · rw [ite_eq_right hj0, sub_zero]
      have hm : (d : ℝ) * ((j : ℝ) / (d : ℝ)) = ((j : ℤ) : ℝ) := by
        push_cast
        field_simp
      have hni : ∀ k : ℤ, (j : ℝ) / (d : ℝ) ≠ (k : ℝ) := by
        intro k hk
        have h1 : (j : ℝ) = (k : ℝ) * (d : ℝ) := by
          rw [← hk]
          field_simp
        have h2 : (j : ℤ) = k * (d : ℤ) := by exact_mod_cast h1
        have h3 : (d : ℤ) ∣ (j : ℤ) := ⟨k, by rw [h2]; ring⟩
        have h4 : d ∣ j := Int.natCast_dvd_natCast.mp h3
        have h5 := Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) h4
        omega
      have hdist : |β + (j : ℝ) / (d : ℝ) - (j : ℝ) / (d : ℝ)| ≤ 1 / (31 * (d : ℝ)) := by
        have e2 : β + (j : ℝ) / (d : ℝ) - (j : ℝ) / (d : ℝ) = β := by ring
        rw [e2]
        refine le_trans hz ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have h := mp_far n H1 H2 hn hH1 hH2 d hd ((j : ℝ) / (d : ℝ)) (β + (j : ℝ) / (d : ℝ))
        (j : ℤ) hm hni hdist
      refine le_trans h ?_
      rw [div_le_iff₀ (by norm_num)]
      linarith
  have hb := mp_sum_le d
    (fun j => Fs n H1 H2 (β + (j : ℝ) / (d : ℝ)) - if j = 0 then Fs n H1 H2 β else 0) 31 hterm
  rw [← hsum] at hb
  have e2 : mp_S n H1 H2 d β / (d : ℝ) - Fs n H1 H2 β / (d : ℝ) =
      (mp_S n H1 H2 d β - Fs n H1 H2 β) / (d : ℝ) := by ring
  rw [hshift, hT, e2, abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
  linarith

/-- Both cases for divisors of 30: the progression of `d` carries the main term exactly when `q`
divides `d`. -/
theorem mp_T_ind (n H1 H2 : ℕ) (hn : 1 ≤ n) (hH1 : n / 2 ≤ H1) (hH2 : H2 ≤ n) (q a d : ℕ)
    (hq30 : q ∣ 30) (hd30 : d ∣ 30) (hcop : a.Coprime q) (z : ℝ)
    (hz : |z - (a : ℝ) / (q : ℝ)| ≤ 1 / (930 * (q : ℝ))) :
    |(if q ∣ d then (1 : ℝ) else 0) / (d : ℝ) * Fs n H1 H2 (z - (a : ℝ) / (q : ℝ)) -
      mp_T n H1 H2 d z| ≤ 31 := by
  have hq : 1 ≤ q := Nat.pos_of_dvd_of_pos hq30 (by norm_num)
  have hd : 1 ≤ d := Nat.pos_of_dvd_of_pos hd30 (by norm_num)
  have hdle : d ≤ 30 := Nat.le_of_dvd (by norm_num) hd30
  by_cases hqd : q ∣ d
  · rw [ite_eq_left hqd]
    have h := mp_T_near n H1 H2 hn hH1 hH2 q a d hq hd hdle hqd z hz
    rw [abs_sub_comm] at h
    have e : (1 : ℝ) / (d : ℝ) * Fs n H1 H2 (z - (a : ℝ) / (q : ℝ)) =
        Fs n H1 H2 (z - (a : ℝ) / (q : ℝ)) / (d : ℝ) := by ring
    rw [e]
    exact h
  · rw [ite_eq_right hqd, zero_div, zero_mul, zero_sub, abs_neg]
    exact mp_T_far30 n H1 H2 hn hH1 hH2 q a d hq30 hd30 hcop hqd z hz

theorem mp_sqf30 : Squarefree (30 : ℕ) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro x hx hdvd
  have h0 : 2 ≤ x := hx.two_le
  have h1 : x * x ≤ 30 := Nat.le_of_dvd (by norm_num) hdvd
  have h2 : x ≤ 5 := by nlinarith
  interval_cases x <;> revert hdvd <;> decide

/-- The weights of the progressions that carry the main term add up to its coefficient. -/
theorem mp_weight (q : ℕ) (hq30 : q ∣ 30) :
    ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 =
      45 / 32 * ((if q ∣ 2 then (1 : ℝ) else 0) / ((2 : ℕ) : ℝ)) +
      45 / 32 * ((if q ∣ 6 then (1 : ℝ) else 0) / ((6 : ℕ) : ℝ)) +
      15 / 32 * ((if q ∣ 10 then (1 : ℝ) else 0) / ((10 : ℕ) : ℝ)) +
      15 / 32 * ((if q ∣ 30 then (1 : ℝ) else 0) / ((30 : ℕ) : ℝ)) := by
  have hsq : Squarefree q := Squarefree.squarefree_of_dvd hq30 mp_sqf30
  have hmu : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 = 1 := by
    have h0 := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
    exact_mod_cast h0
  rw [hmu]
  have hle : q ≤ 30 := Nat.le_of_dvd (by norm_num) hq30
  have t1 : Nat.totient 1 = 1 := by decide
  have t2 : Nat.totient 2 = 1 := by decide
  have t3 : Nat.totient 3 = 2 := by decide
  have t5 : Nat.totient 5 = 4 := by decide
  have t6 : Nat.totient 6 = 2 := by decide
  have t10 : Nat.totient 10 = 4 := by decide
  have t15 : Nat.totient 15 = 8 := by decide
  have t30 : Nat.totient 30 = 8 := by decide
  interval_cases q <;> first
    | omega
    | (norm_num [t1, t2, t3, t5, t6, t10, t15, t30])

/-- The wheel part at a point near `a / q`: it cancels the main term when `q` divides 30 and is
small otherwise. -/
theorem model_point : ∃ N : ℕ, ∀ n ≥ N, ∀ H1 H2 : ℕ, n / 2 ≤ H1 → H2 ≤ n →
    ∀ (q a : ℕ) (z : ℝ), 1 ≤ q → (q : ℝ) ≤ Real.sqrt (n : ℝ) → a ≤ q → a.Coprime q →
      |z - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * Real.sqrt (n : ℝ)) →
      (q ∣ 30 → |((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 *
          Fs n H1 H2 (z - (a : ℝ) / (q : ℝ)) - Mod n H1 H2 z| ≤ 1000) ∧
      (¬ q ∣ 30 → |Mod n H1 H2 z| ≤ 1000 * (q : ℝ)) := by
  refine ⟨930 ^ 2, fun n hn H1 H2 hH1 hH2 q a z hq _ _ hcop hz => ?_⟩
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsqrt : (930 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h1 : ((930 : ℝ)) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : Real.sqrt ((930 : ℝ) ^ 2) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by norm_num)] at h2
    exact h2
  have hz' : |z - (a : ℝ) / (q : ℝ)| ≤ 1 / (930 * (q : ℝ)) := by
    refine le_trans hz ?_
    apply one_div_le_one_div_of_le (by positivity)
    have h3 := mul_le_mul_of_nonneg_left hsqrt hq0.le
    linarith
  rw [mp_Mod_eq]
  constructor
  · intro hq30
    rw [mp_weight q hq30]
    have b2 := mp_T_ind n H1 H2 hn1 hH1 hH2 q a 2 hq30 (by norm_num) hcop z hz'
    have b6 := mp_T_ind n H1 H2 hn1 hH1 hH2 q a 6 hq30 (by norm_num) hcop z hz'
    have b10 := mp_T_ind n H1 H2 hn1 hH1 hH2 q a 10 hq30 (by norm_num) hcop z hz'
    have b30 := mp_T_ind n H1 H2 hn1 hH1 hH2 q a 30 hq30 (by norm_num) hcop z hz'
    obtain ⟨F, hF⟩ : ∃ F : ℝ, F = Fs n H1 H2 (z - (a : ℝ) / (q : ℝ)) := ⟨_, rfl⟩
    rw [← hF] at b2 b6 b10 b30 ⊢
    obtain ⟨x2, hx2⟩ : ∃ x : ℝ, x = (if q ∣ 2 then (1 : ℝ) else 0) / ((2 : ℕ) : ℝ) := ⟨_, rfl⟩
    obtain ⟨x6, hx6⟩ : ∃ x : ℝ, x = (if q ∣ 6 then (1 : ℝ) else 0) / ((6 : ℕ) : ℝ) := ⟨_, rfl⟩
    obtain ⟨x10, hx10⟩ : ∃ x : ℝ, x = (if q ∣ 10 then (1 : ℝ) else 0) / ((10 : ℕ) : ℝ) :=
      ⟨_, rfl⟩
    obtain ⟨x30, hx30⟩ : ∃ x : ℝ, x = (if q ∣ 30 then (1 : ℝ) else 0) / ((30 : ℕ) : ℝ) :=
      ⟨_, rfl⟩
    rw [← hx2] at b2 ⊢
    rw [← hx6] at b6 ⊢
    rw [← hx10] at b10 ⊢
    rw [← hx30] at b30 ⊢
    have key : (45 / 32 * x2 + 45 / 32 * x6 + 15 / 32 * x10 + 15 / 32 * x30) * F -
        (45 / 32 * mp_T n H1 H2 2 z + 45 / 32 * mp_T n H1 H2 6 z +
          15 / 32 * mp_T n H1 H2 10 z + 15 / 32 * mp_T n H1 H2 30 z) =
        45 / 32 * (x2 * F - mp_T n H1 H2 2 z) + 45 / 32 * (x6 * F - mp_T n H1 H2 6 z) +
          15 / 32 * (x10 * F - mp_T n H1 H2 10 z) + 15 / 32 * (x30 * F - mp_T n H1 H2 30 z) := by
      ring
    rw [key]
    rw [abs_le] at b2 b6 b10 b30 ⊢
    constructor
    · linarith [b2.1, b6.1, b10.1, b30.1]
    · linarith [b2.2, b6.2, b10.2, b30.2]
  · intro hq30
    have hnd : ∀ d : ℕ, d ∣ 30 → ¬ q ∣ d := fun d hd hqd => hq30 (dvd_trans hqd hd)
    have b2 := mp_T_far n H1 H2 hn1 hH1 hH2 q a 2 hq (by norm_num) (by norm_num) hcop
      (hnd 2 (by norm_num)) z hz'
    have b6 := mp_T_far n H1 H2 hn1 hH1 hH2 q a 6 hq (by norm_num) (by norm_num) hcop
      (hnd 6 (by norm_num)) z hz'
    have b10 := mp_T_far n H1 H2 hn1 hH1 hH2 q a 10 hq (by norm_num) (by norm_num) hcop
      (hnd 10 (by norm_num)) z hz'
    have b30 := mp_T_far n H1 H2 hn1 hH1 hH2 q a 30 hq (by norm_num) (by norm_num) hcop
      (hnd 30 (by norm_num)) z hz'
    rw [abs_le] at b2 b6 b10 b30 ⊢
    constructor
    · linarith [b2.1, b6.1, b10.1, b30.1]
    · linarith [b2.2, b6.2, b10.2, b30.2]

end
end LongLag0b

namespace LongLag0b
noncomputable section

/-! Low primes, at the level of single lags -/

theorem pb_w_nonneg (k : ℕ) : 0 ≤ w k := by
  unfold w
  by_cases hp : Nat.Prime k
  · rw [ite_eq_left hp]
    exact Real.log_natCast_nonneg k
  · rw [ite_eq_right hp]

theorem pb_w_le (n k : ℕ) (hk : k ≤ n) : w k ≤ Real.log (n : ℝ) := by
  unfold w
  by_cases hp : Nat.Prime k
  · rw [ite_eq_left hp]
    have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hp.pos
    exact Real.log_le_log hk0 (by exact_mod_cast hk)
  · rw [ite_eq_right hp]
    exact Real.log_natCast_nonneg n

theorem pb_low_nonneg (n k : ℕ) : 0 ≤ low n k := by
  unfold low
  by_cases h : k ^ 3 ≤ n
  · rw [ite_eq_left h]
    exact pb_w_nonneg k
  · rw [ite_eq_right h]

theorem pb_low_le (n k : ℕ) (hk : k ≤ n) : low n k ≤ Real.log (n : ℝ) := by
  unfold low
  by_cases h : k ^ 3 ≤ n
  · rw [ite_eq_left h]
    exact pb_w_le n k hk
  · rw [ite_eq_right h]
    exact Real.log_natCast_nonneg n

/-- The low weight vanishes above the integer square root. -/
theorem pb_low_zero (n k : ℕ) (hk : Nat.sqrt n < k) : low n k = 0 := by
  have h1 : n < k ^ 2 := Nat.sqrt_lt'.mp hk
  have hk1 : 1 ≤ k := by omega
  have h2 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk1 (by norm_num)
  have h3 : ¬ k ^ 3 ≤ n := by omega
  unfold low
  exact ite_eq_right h3

/-- One term of the lag correlation: for a lag with cube above `n` only the first factor can be
a low prime. -/
theorem pb_term (n h k : ℕ) (hh : n < h ^ 3) :
    high n k * high n (k + h) - w k * w (k + h) = -(low n k * w (k + h)) := by
  have h1 : h ^ 3 ≤ (k + h) ^ 3 := Nat.pow_le_pow_left (Nat.le_add_left h k) 3
  have h3 : ¬ (k + h) ^ 3 ≤ n := by omega
  have h2 : low n (k + h) = 0 := by
    unfold low
    exact ite_eq_right h3
  unfold high
  rw [h2]
  ring

/-- The lag correlation of the high primes differs little from the one of all primes. -/
theorem pb_lag (n h : ℕ) (hh : n < h ^ 3) :
    |A n h (high n) - A n h w| ≤ (((Nat.sqrt n : ℕ) : ℝ) + 1) * Real.log (n : ℝ) ^ 2 := by
  have e : A n h (high n) - A n h w =
      -∑ k ∈ Finset.range (n + 1 - h), low n k * w (k + h) := by
    unfold A
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun k _ => pb_term n h k hh)
  have hsum0 : 0 ≤ ∑ k ∈ Finset.range (n + 1 - h), low n k * w (k + h) :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (pb_low_nonneg n k) (pb_w_nonneg _))
  rw [e, abs_neg, abs_of_nonneg hsum0]
  have hl0 : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hpt : ∀ k ∈ Finset.range (n + 1 - h), low n k * w (k + h) ≤
      Set.indicator (Finset.range (Nat.sqrt n + 1) : Set ℕ)
        (fun _ : ℕ => Real.log (n : ℝ) ^ 2) k := by
    intro k hk
    have hkn : k + h ≤ n := by
      have h1 := Finset.mem_range.mp hk
      omega
    by_cases hks : k ∈ Finset.range (Nat.sqrt n + 1)
    · have e1 : Set.indicator (Finset.range (Nat.sqrt n + 1) : Set ℕ)
          (fun _ : ℕ => Real.log (n : ℝ) ^ 2) k = Real.log (n : ℝ) ^ 2 :=
        Set.indicator_of_mem (Finset.mem_coe.mpr hks) _
      rw [e1, pow_two]
      exact mul_le_mul (pb_low_le n k (by omega)) (pb_w_le n (k + h) hkn) (pb_w_nonneg _) hl0
    · have e1 : Set.indicator (Finset.range (Nat.sqrt n + 1) : Set ℕ)
          (fun _ : ℕ => Real.log (n : ℝ) ^ 2) k = 0 :=
        Set.indicator_of_notMem (fun hc => hks (Finset.mem_coe.mp hc)) _
      have hk2 : Nat.sqrt n < k := by
        by_contra hc
        exact hks (Finset.mem_range.mpr (by omega))
      rw [e1, pb_low_zero n k hk2, zero_mul]
  have hsub : Finset.range (Nat.sqrt n + 1) ⊆ Finset.range (n + 1) := by
    have h1 := Nat.sqrt_le_self n
    exact Finset.range_subset_range.mpr (by omega)
  have h1 : (∑ k ∈ Finset.range (n + 1 - h), low n k * w (k + h)) ≤
      ∑ k ∈ Finset.range (n + 1 - h), Set.indicator (Finset.range (Nat.sqrt n + 1) : Set ℕ)
        (fun _ : ℕ => Real.log (n : ℝ) ^ 2) k := Finset.sum_le_sum hpt
  have h2 : (∑ k ∈ Finset.range (n + 1 - h),
      Set.indicator (Finset.range (Nat.sqrt n + 1) : Set ℕ)
        (fun _ : ℕ => Real.log (n : ℝ) ^ 2) k) ≤
      ∑ k ∈ Finset.range (n + 1), Set.indicator (Finset.range (Nat.sqrt n + 1) : Set ℕ)
        (fun _ : ℕ => Real.log (n : ℝ) ^ 2) k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      (fun k _ _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) k)
  have h3 : (∑ k ∈ Finset.range (n + 1), Set.indicator (Finset.range (Nat.sqrt n + 1) : Set ℕ)
        (fun _ : ℕ => Real.log (n : ℝ) ^ 2) k) =
      (((Nat.sqrt n : ℕ) : ℝ) + 1) * Real.log (n : ℝ) ^ 2 := by
    rw [Finset.sum_indicator_subset _ hsub, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
  linarith

/-- The sine wave of a lag above `n / 2` is at most `1 / (n + 1)`. -/
theorem pb_sw_le (n h : ℕ) (hh : n + 1 ≤ 2 * h) (z : ℝ) : |sw h z| ≤ 1 / ((n : ℝ) + 1) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hhR : (n : ℝ) + 1 ≤ 2 * (h : ℝ) := by exact_mod_cast hh
  have hpi : (1 : ℝ) ≤ Real.pi := by
    have h3 := Real.pi_gt_three
    linarith
  have hh0 : (0 : ℝ) ≤ 2 * (h : ℝ) := by positivity
  have h2 : 2 * (h : ℝ) * 1 ≤ 2 * (h : ℝ) * Real.pi := mul_le_mul_of_nonneg_left hpi hh0
  have hd : (n : ℝ) + 1 ≤ 2 * Real.pi * (h : ℝ) := by linarith
  have hd0 : (0 : ℝ) < 2 * Real.pi * (h : ℝ) := lt_of_lt_of_le hn1 hd
  unfold sw
  rw [abs_div, abs_of_pos hd0]
  calc |Real.sin (2 * Real.pi * (h : ℝ) * z)| / (2 * Real.pi * (h : ℝ))
      ≤ 1 / (2 * Real.pi * (h : ℝ)) :=
        div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hd0.le
    _ ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le hn1 hd

/-- The prime part of the primitive is close to the same sum with all primes. -/
theorem pb_gw (n H1 H2 : ℕ) (hn : 100 ≤ n) (hH1 : n / 2 ≤ H1) (hH2 : H2 ≤ n) (z : ℝ) :
    |Gp n H1 H2 z - ∑ h ∈ Finset.Ioc H1 H2, A n h w * sw h z| ≤
      (((Nat.sqrt n : ℕ) : ℝ) + 1) * Real.log (n : ℝ) ^ 2 := by
  have hX0 : 0 ≤ (((Nat.sqrt n : ℕ) : ℝ) + 1) * Real.log (n : ℝ) ^ 2 := by positivity
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold Gp
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ h ∈ Finset.Ioc H1 H2, |A n h (high n) * sw h z - A n h w * sw h z| ≤
      (((Nat.sqrt n : ℕ) : ℝ) + 1) * Real.log (n : ℝ) ^ 2 * (1 / ((n : ℝ) + 1)) := by
    intro h hh
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hh
    have h2h : n + 1 ≤ 2 * h := by omega
    have h3 : 3 ≤ h := by omega
    have hcube : n < h ^ 3 := by
      have h9 : 3 * 3 ≤ h * h := Nat.mul_le_mul h3 h3
      have h10 : 3 * 3 * h ≤ h * h * h := Nat.mul_le_mul_right h h9
      have e : h ^ 3 = h * h * h := by ring
      rw [e]
      omega
    have e : A n h (high n) * sw h z - A n h w * sw h z =
        (A n h (high n) - A n h w) * sw h z := by ring
    rw [e, abs_mul]
    exact mul_le_mul (pb_lag n h hcube) (pb_sw_le n h h2h z) (abs_nonneg _) hX0
  have hcard : ((Finset.Ioc H1 H2).card : ℝ) ≤ (n : ℝ) := by
    rw [Nat.card_Ioc]
    exact_mod_cast (by omega : H2 - H1 ≤ n)
  have hfrac : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hn1]
    linarith
  calc |∑ h ∈ Finset.Ioc H1 H2, (A n h (high n) * sw h z - A n h w * sw h z)|
      ≤ ∑ h ∈ Finset.Ioc H1 H2, |A n h (high n) * sw h z - A n h w * sw h z| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ h ∈ Finset.Ioc H1 H2,
          (((Nat.sqrt n : ℕ) : ℝ) + 1) * Real.log (n : ℝ) ^ 2 * (1 / ((n : ℝ) + 1)) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Ioc H1 H2).card : ℝ) *
          ((((Nat.sqrt n : ℕ) : ℝ) + 1) * Real.log (n : ℝ) ^ 2 * (1 / ((n : ℝ) + 1))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) *
          ((((Nat.sqrt n : ℕ) : ℝ) + 1) * Real.log (n : ℝ) ^ 2 * (1 / ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (((Nat.sqrt n : ℕ) : ℝ) + 1) * Real.log (n : ℝ) ^ 2 * ((n : ℝ) / ((n : ℝ) + 1)) := by
        ring
    _ ≤ (((Nat.sqrt n : ℕ) : ℝ) + 1) * Real.log (n : ℝ) ^ 2 :=
        mul_le_of_le_one_right hX0 hfrac

/-! The cross term -/

/-- The squared moduli of two complex numbers differ by a small multiple of one of them plus a
large multiple of the squared distance. -/
theorem pb_pt (u v : ℂ) (lam : ℝ) (hlam : 0 < lam) :
    |‖u‖ ^ 2 - ‖v‖ ^ 2| ≤ lam * ‖v‖ ^ 2 + (1 + 1 / lam) * ‖u - v‖ ^ 2 := by
  have h1 : |‖u‖ - ‖v‖| ≤ ‖u - v‖ := abs_norm_sub_norm_le u v
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1
  have hx : 0 ≤ ‖v‖ := norm_nonneg v
  have hs : 0 ≤ ‖u‖ := norm_nonneg u
  have hy : 0 ≤ ‖u - v‖ := norm_nonneg _
  have hxs : ‖v‖ - ‖u‖ ≤ ‖u - v‖ := by linarith
  have hsum : ‖u‖ + ‖v‖ ≤ 2 * ‖v‖ + ‖u - v‖ := by linarith
  have hsum0 : 0 ≤ ‖u‖ + ‖v‖ := by linarith
  have hU : ‖u‖ ^ 2 - ‖v‖ ^ 2 ≤ ‖u - v‖ * (2 * ‖v‖ + ‖u - v‖) := by
    calc ‖u‖ ^ 2 - ‖v‖ ^ 2 = (‖u‖ - ‖v‖) * (‖u‖ + ‖v‖) := by ring
      _ ≤ ‖u - v‖ * (‖u‖ + ‖v‖) := mul_le_mul_of_nonneg_right h1b hsum0
      _ ≤ ‖u - v‖ * (2 * ‖v‖ + ‖u - v‖) := mul_le_mul_of_nonneg_left hsum hy
  have hL : ‖v‖ ^ 2 - ‖u‖ ^ 2 ≤ ‖u - v‖ * (2 * ‖v‖ + ‖u - v‖) := by
    calc ‖v‖ ^ 2 - ‖u‖ ^ 2 = (‖v‖ - ‖u‖) * (‖u‖ + ‖v‖) := by ring
      _ ≤ ‖u - v‖ * (‖u‖ + ‖v‖) := mul_le_mul_of_nonneg_right hxs hsum0
      _ ≤ ‖u - v‖ * (2 * ‖v‖ + ‖u - v‖) := mul_le_mul_of_nonneg_left hsum hy
  have hc : lam * (1 / lam) = 1 := mul_one_div_cancel hlam.ne'
  have hamgm : 2 * ‖v‖ * ‖u - v‖ ≤ lam * ‖v‖ ^ 2 + (1 / lam) * ‖u - v‖ ^ 2 := by
    have h := mul_nonneg (one_div_pos.mpr hlam).le (sq_nonneg (lam * ‖v‖ - ‖u - v‖))
    have e : (1 / lam) * (lam * ‖v‖ - ‖u - v‖) ^ 2 =
        (lam * (1 / lam)) * (lam * ‖v‖ ^ 2) - (lam * (1 / lam)) * (2 * ‖v‖ * ‖u - v‖) +
          (1 / lam) * ‖u - v‖ ^ 2 := by ring
    rw [e, hc] at h
    linarith
  have hexp : ‖u - v‖ * (2 * ‖v‖ + ‖u - v‖) = 2 * ‖v‖ * ‖u - v‖ + ‖u - v‖ ^ 2 := by ring
  have hsplit : (1 + 1 / lam) * ‖u - v‖ ^ 2 = ‖u - v‖ ^ 2 + (1 / lam) * ‖u - v‖ ^ 2 := by ring
  rw [abs_le]
  constructor
  · linarith
  · linarith

/-- The energies of two continuous functions tested against a continuous kernel differ by a small
multiple of the weighted energy of one plus a large multiple of the weighted energy of the
difference. -/
theorem pb_cross (S M : ℝ → ℂ) (κ : ℝ → ℝ) (hS : Continuous S) (hM : Continuous M)
    (hκ : Continuous κ) (lam : ℝ) (hlam : 0 < lam) :
    |(∫ t in (0 : ℝ)..1, ‖S t‖ ^ 2 * κ t) - ∫ t in (0 : ℝ)..1, ‖M t‖ ^ 2 * κ t| ≤
      lam * (∫ t in (0 : ℝ)..1, |κ t| * ‖M t‖ ^ 2) +
        (1 + 1 / lam) * ∫ t in (0 : ℝ)..1, |κ t| * ‖S t - M t‖ ^ 2 := by
  have hc1 : Continuous (fun t : ℝ => ‖S t‖ ^ 2 * κ t) := ((hS.norm).pow 2).mul hκ
  have hc2 : Continuous (fun t : ℝ => ‖M t‖ ^ 2 * κ t) := ((hM.norm).pow 2).mul hκ
  have hc3 : Continuous (fun t : ℝ => |κ t| * ‖M t‖ ^ 2) := hκ.abs.mul ((hM.norm).pow 2)
  have hc4 : Continuous (fun t : ℝ => |κ t| * ‖S t - M t‖ ^ 2) :=
    hκ.abs.mul (((hS.sub hM).norm).pow 2)
  have hi3 : IntervalIntegrable (fun t : ℝ => lam * (|κ t| * ‖M t‖ ^ 2))
      MeasureTheory.volume 0 1 := (continuous_const.mul hc3).intervalIntegrable 0 1
  have hi4 : IntervalIntegrable (fun t : ℝ => (1 + 1 / lam) * (|κ t| * ‖S t - M t‖ ^ 2))
      MeasureTheory.volume 0 1 := (continuous_const.mul hc4).intervalIntegrable 0 1
  have e1 : (∫ t in (0 : ℝ)..1, ‖S t‖ ^ 2 * κ t) - (∫ t in (0 : ℝ)..1, ‖M t‖ ^ 2 * κ t) =
      ∫ t in (0 : ℝ)..1, (‖S t‖ ^ 2 * κ t - ‖M t‖ ^ 2 * κ t) :=
    (intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1)
      (hc2.intervalIntegrable 0 1)).symm
  have e2 : (∫ t in (0 : ℝ)..1, (lam * (|κ t| * ‖M t‖ ^ 2) +
        (1 + 1 / lam) * (|κ t| * ‖S t - M t‖ ^ 2))) =
      lam * (∫ t in (0 : ℝ)..1, |κ t| * ‖M t‖ ^ 2) +
        (1 + 1 / lam) * (∫ t in (0 : ℝ)..1, |κ t| * ‖S t - M t‖ ^ 2) := by
    rw [intervalIntegral.integral_add hi3 hi4, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [e1, ← e2]
  have habs : |∫ t in (0 : ℝ)..1, (‖S t‖ ^ 2 * κ t - ‖M t‖ ^ 2 * κ t)| ≤
      ∫ t in (0 : ℝ)..1, |‖S t‖ ^ 2 * κ t - ‖M t‖ ^ 2 * κ t| :=
    intervalIntegral.abs_integral_le_integral_abs zero_le_one
  have hpt : ∀ t : ℝ, |‖S t‖ ^ 2 * κ t - ‖M t‖ ^ 2 * κ t| ≤
      lam * (|κ t| * ‖M t‖ ^ 2) + (1 + 1 / lam) * (|κ t| * ‖S t - M t‖ ^ 2) := by
    intro t
    have h := pb_pt (S t) (M t) lam hlam
    have e3 : ‖S t‖ ^ 2 * κ t - ‖M t‖ ^ 2 * κ t = (‖S t‖ ^ 2 - ‖M t‖ ^ 2) * κ t := by ring
    rw [e3, abs_mul]
    calc |‖S t‖ ^ 2 - ‖M t‖ ^ 2| * |κ t|
        ≤ (lam * ‖M t‖ ^ 2 + (1 + 1 / lam) * ‖S t - M t‖ ^ 2) * |κ t| :=
          mul_le_mul_of_nonneg_right h (abs_nonneg _)
      _ = lam * (|κ t| * ‖M t‖ ^ 2) + (1 + 1 / lam) * (|κ t| * ‖S t - M t‖ ^ 2) := by ring
  have hmono : (∫ t in (0 : ℝ)..1, |‖S t‖ ^ 2 * κ t - ‖M t‖ ^ 2 * κ t|) ≤
      ∫ t in (0 : ℝ)..1, (lam * (|κ t| * ‖M t‖ ^ 2) +
        (1 + 1 / lam) * (|κ t| * ‖S t - M t‖ ^ 2)) :=
    intervalIntegral.integral_mono_on zero_le_one ((hc1.sub hc2).abs.intervalIntegrable 0 1)
      (hi3.add hi4) (fun t _ => hpt t)
  exact le_trans habs hmono

/-- The weighted energy of the local model is the coefficient times the one of the kernel. -/
theorem pb_IM (n H1 H2 q a : ℕ) (z : ℝ) :
    (∫ t in (0 : ℝ)..1, |kap H1 H2 (z - t)| * ‖mdl n q a t‖ ^ 2) =
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 *
        ∫ t in (0 : ℝ)..1, |kap H1 H2 (z - t)| * ‖kern n (t - (a : ℝ) / (q : ℝ))‖ ^ 2 := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  show |kap H1 H2 (z - t)| * ‖mdl n q a t‖ ^ 2 =
    ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 *
      (|kap H1 H2 (z - t)| * ‖kern n (t - (a : ℝ) / (q : ℝ))‖ ^ 2)
  rw [ml_mdl_sq]
  ring

/-- The sum over the window with all primes against the main term: the cross term inequality
with a free parameter. -/
theorem pb_mid (n H1 H2 q a : ℕ) (z lam : ℝ) (hlam : 0 < lam) :
    |(∑ h ∈ Finset.Ioc H1 H2, A n h w * sw h z) -
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 *
          Fs n H1 H2 (z - (a : ℝ) / (q : ℝ))| ≤
      lam * (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 *
        ∫ t in (0 : ℝ)..1, |kap H1 H2 (z - t)| * ‖kern n (t - (a : ℝ) / (q : ℝ))‖ ^ 2) +
      (1 + 1 / lam) *
        ∫ t in (0 : ℝ)..1, |kap H1 H2 (z - t)| * ‖spec n w t - mdl n q a t‖ ^ 2 := by
  rw [gp_integral n H1 H2 w z, ← main_term n H1 H2 q a z, ← pb_IM n H1 H2 q a z]
  exact pb_cross (spec n w) (mdl n q a) (fun t : ℝ => kap H1 H2 (z - t)) (spec_continuous n w)
    (mdl_continuous n q a) ((kap_continuous H1 H2).comp (continuous_const.sub continuous_id))
    lam hlam

/-! Real arithmetic -/

/-- The choice of the parameter: with `lam = q s max (1 / n) |beta|` both parts of the cross
term are of size `s log ^ 5`. -/
theorem pb_arith (CE CM nn s l qr b' c J IE : ℝ) (hCE : 0 < CE) (hCM : 0 < CM)
    (hnn : nn = s ^ 2) (hs : 10 ≤ s) (hl : 1 ≤ l) (hq1 : 1 ≤ qr) (hqs : qr ≤ s)
    (hb : b' ≤ 1 / (qr * s))
    (hIE : IE ≤ CE * qr * (nn * b' + l) * l ^ 4)
    (hJ0 : 0 ≤ J) (hJ1 : J ≤ CM * l * (nn + 1)) (hJ2 : b' * J ≤ CM * l)
    (hc : c * qr ≤ 9 * l ^ 2) :
    ∃ lam : ℝ, 0 < lam ∧
      lam * (c * J) + (1 + 1 / lam) * IE ≤ (18 * CM + 4 * CE) * s * l ^ 5 := by
  subst hnn
  have hs0 : 0 < s := by linarith
  have hs2 : 0 < s ^ 2 := by positivity
  have hq0 : 0 < qr := by linarith
  have hl0 : 0 < l := by linarith
  have hCMl : 0 ≤ CM * l := by positivity
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = max (1 / s ^ 2) b' := ⟨_, rfl⟩
  have hb1 : 1 / s ^ 2 ≤ b := by
    rw [hbdef]
    exact le_max_left _ _
  have hb2 : b' ≤ b := by
    rw [hbdef]
    exact le_max_right _ _
  have hbpos : 0 < b := lt_of_lt_of_le (one_div_pos.mpr hs2) hb1
  have hsb : 1 ≤ b * s ^ 2 := (div_le_iff₀ hs2).mp hb1
  have hlam : 0 < qr * s * b := by positivity
  refine ⟨qr * s * b, hlam, ?_⟩
  have hbJ : b * J ≤ 2 * (CM * l) := by
    rcases max_cases (1 / s ^ 2) b' with ⟨h, _⟩ | ⟨h, _⟩
    · have e : 1 / s ^ 2 * J = J / s ^ 2 := by ring
      rw [hbdef, h, e, div_le_iff₀ hs2]
      have h1 : (1 : ℝ) ≤ s ^ 2 := by nlinarith
      have h2 : CM * l * 1 ≤ CM * l * s ^ 2 := mul_le_mul_of_nonneg_left h1 hCMl
      linarith
    · rw [hbdef, h]
      linarith
  have hbJ0 : 0 ≤ b * J := mul_nonneg hbpos.le hJ0
  have hterm1 : qr * s * b * (c * J) ≤ 18 * CM * s * l ^ 5 := by
    have e : qr * s * b * (c * J) = (c * qr) * s * (b * J) := by ring
    rw [e]
    have h1 : (c * qr) * s ≤ 9 * l ^ 2 * s := mul_le_mul_of_nonneg_right hc hs0.le
    have h2 : (c * qr) * s * (b * J) ≤ 9 * l ^ 2 * s * (2 * (CM * l)) :=
      mul_le_mul h1 hbJ hbJ0 (by positivity)
    have h3 : 9 * l ^ 2 * s * (2 * (CM * l)) = 18 * CM * s * l ^ 3 := by ring
    have h4 : l ^ 3 ≤ l ^ 5 := pow_le_pow_right₀ hl (by norm_num)
    have h5 : 18 * CM * s * l ^ 3 ≤ 18 * CM * s * l ^ 5 :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    linarith
  have hIE2 : IE ≤ 2 * CE * qr * (s ^ 2 * b) * l ^ 5 := by
    have ha : s ^ 2 * b' ≤ s ^ 2 * b * l := by
      have h1 : s ^ 2 * b' ≤ s ^ 2 * b := mul_le_mul_of_nonneg_left hb2 hs2.le
      have h2 : s ^ 2 * b ≤ s ^ 2 * b * l := le_mul_of_one_le_right (by positivity) hl
      linarith
    have hb3 : l ≤ s ^ 2 * b * l := by
      have h1 : 1 ≤ s ^ 2 * b := by
        rw [mul_comm]
        exact hsb
      exact le_mul_of_one_le_left hl0.le h1
    have h3 : s ^ 2 * b' + l ≤ 2 * (s ^ 2 * b * l) := by linarith
    have h4 : CE * qr * (s ^ 2 * b' + l) * l ^ 4 ≤ CE * qr * (2 * (s ^ 2 * b * l)) * l ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)
    have h5 : CE * qr * (2 * (s ^ 2 * b * l)) * l ^ 4 = 2 * CE * qr * (s ^ 2 * b) * l ^ 5 := by
      ring
    linarith
  have hterm3 : 1 / (qr * s * b) * IE ≤ 2 * CE * s * l ^ 5 := by
    have h1 : 1 / (qr * s * b) * IE ≤
        1 / (qr * s * b) * (2 * CE * qr * (s ^ 2 * b) * l ^ 5) :=
      mul_le_mul_of_nonneg_left hIE2 (by positivity)
    have e1 : 1 / (qr * s * b) * (2 * CE * qr * (s ^ 2 * b) * l ^ 5) =
        2 * CE * s * l ^ 5 * ((qr * s * b) * (1 / (qr * s * b))) := by ring
    rw [e1, mul_one_div_cancel hlam.ne', mul_one] at h1
    exact h1
  have hterm2 : IE ≤ 2 * CE * s * l ^ 5 := by
    have hqs0 : 0 < qr * s := by positivity
    have h1 : b' * (qr * s) ≤ 1 := (le_div_iff₀ hqs0).mp hb
    have h2 : qr * (s ^ 2 * b') ≤ s := by
      have e : qr * (s ^ 2 * b') = s * (b' * (qr * s)) := by ring
      rw [e]
      exact mul_le_of_le_one_right hs0.le h1
    have h3 : qr * l ≤ s * l := mul_le_mul_of_nonneg_right hqs hl0.le
    have h4 : s ≤ s * l := le_mul_of_one_le_right hs0.le hl
    have h5 : qr * (s ^ 2 * b' + l) ≤ 2 * (s * l) := by
      have e : qr * (s ^ 2 * b' + l) = qr * (s ^ 2 * b') + qr * l := by ring
      rw [e]
      linarith
    have h6 : CE * qr * (s ^ 2 * b' + l) * l ^ 4 = CE * (qr * (s ^ 2 * b' + l)) * l ^ 4 := by
      ring
    have h7 : CE * (qr * (s ^ 2 * b' + l)) * l ^ 4 ≤ CE * (2 * (s * l)) * l ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hCE.le) (by positivity)
    have h8 : CE * (2 * (s * l)) * l ^ 4 = 2 * CE * s * l ^ 5 := by ring
    linarith
  have e : qr * s * b * (c * J) + (1 + 1 / (qr * s * b)) * IE =
      qr * s * b * (c * J) + IE + 1 / (qr * s * b) * IE := by ring
  have e2 : (18 * CM + 4 * CE) * s * l ^ 5 =
      18 * CM * s * l ^ 5 + 2 * CE * s * l ^ 5 + 2 * CE * s * l ^ 5 := by ring
  rw [e, e2]
  linarith

/-- The coefficient of the local model times its denominator is at most `9 log ^ 2 n`. -/
theorem pb_coef (n q : ℕ) (hq1 : 1 ≤ q) (hqn : q ≤ n) (hl : 1 ≤ Real.log (n : ℝ)) :
    ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 * (q : ℝ) ≤
      9 * Real.log (n : ℝ) ^ 2 := by
  have hq0 : 0 < q := by omega
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hφ : (0 : ℝ) < ((q.totient : ℕ) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
  have hμ1 : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 ≤ 1 := by
    have h := ArithmeticFunction.abs_moebius_le_one (n := q)
    have h' : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast h
    exact (sq_le_one_iff_abs_le_one _).mpr h'
  have ht := PacketAllMassRemainingSupport.GB4Bad.totientLogLower q hq0
  have hk : ((Nat.log 2 q : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have h2 : (2 : ℝ) ^ (Nat.log 2 q) ≤ (q : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : q ≠ 0)
    have h3 : (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast hqn
    have h4 : Real.log ((2 : ℝ) ^ (Nat.log 2 q)) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) (le_trans h2 h3)
    rw [Real.log_pow] at h4
    have h5 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have h6 : (0 : ℝ) ≤ ((Nat.log 2 q : ℕ) : ℝ) := Nat.cast_nonneg _
    have h7 : ((Nat.log 2 q : ℕ) : ℝ) * (1 / 2) ≤ ((Nat.log 2 q : ℕ) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left (by linarith) h6
    linarith
  have hfrac0 : (0 : ℝ) ≤ (q : ℝ) / ((q.totient : ℕ) : ℝ) ^ 2 := by positivity
  have h1 : (q : ℝ) / ((q.totient : ℕ) : ℝ) ^ 2 ≤ ((Nat.log 2 q : ℝ) + 1) ^ 2 := by
    have e : ((q : ℝ) / ((q.totient : ℕ) : ℝ)) ^ 2 =
        (q : ℝ) * ((q : ℝ) / ((q.totient : ℕ) : ℝ) ^ 2) := by ring
    have h2 : ((q : ℝ) / ((q.totient : ℕ) : ℝ)) ^ 2 ≤ ((Nat.log 2 q : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) ht 2
    have h3 : 1 * ((q : ℝ) / ((q.totient : ℕ) : ℝ) ^ 2) ≤
        (q : ℝ) * ((q : ℝ) / ((q.totient : ℕ) : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hqR hfrac0
    rw [e] at h2
    linarith
  have h3 : ((Nat.log 2 q : ℝ) + 1) ^ 2 ≤ 9 * Real.log (n : ℝ) ^ 2 := by
    have h4 : ((Nat.log 2 q : ℕ) : ℝ) + 1 ≤ 3 * Real.log (n : ℝ) := by linarith
    calc ((Nat.log 2 q : ℝ) + 1) ^ 2 ≤ (3 * Real.log (n : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h4 2
      _ = 9 * Real.log (n : ℝ) ^ 2 := by ring
  calc ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 * (q : ℝ)
      = ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 *
          ((q : ℝ) / ((q.totient : ℕ) : ℝ) ^ 2) := by ring
    _ ≤ 1 * ((q : ℝ) / ((q.totient : ℕ) : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hμ1 hfrac0
    _ = (q : ℝ) / ((q.totient : ℕ) : ℝ) ^ 2 := one_mul _
    _ ≤ ((Nat.log 2 q : ℝ) + 1) ^ 2 := h1
    _ ≤ 9 * Real.log (n : ℝ) ^ 2 := h3

/-! The main term against the wheel part -/

theorem pb_Fs_zero (n H1 H2 : ℕ) : Fs n H1 H2 0 = 0 := by
  unfold Fs
  apply Finset.sum_eq_zero
  intro h _
  unfold sw
  rw [mul_zero, Real.sin_zero, zero_div, mul_zero]

/-- The main term minus the wheel part is bounded up to the resonance weight. -/
theorem pb_tail (n q : ℕ) (β c F Md s : ℝ) (hq1 : 1 ≤ q) (hqs : (q : ℝ) ≤ s)
    (hcdef : c = ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2)
    (hP : (q ∣ 30 → |c * F - Md| ≤ 1000) ∧ (¬ q ∣ 30 → |Md| ≤ 1000 * (q : ℝ)))
    (hF1 : |F| ≤ (n : ℝ) + 1) (hF2 : |β| * |F| ≤ 1) (hF0 : β = 0 → F = 0) :
    |c * F - Md| ≤ 1000 * s + resw n q β := by
  classical
  have hq0 : 0 < q := by omega
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hs1 : 1 ≤ s := le_trans hqR hqs
  have hφ : (0 : ℝ) < ((q.totient : ℕ) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
  by_cases h30 : q ∣ 30
  · have hr : resw n q β = 0 := by
      unfold resw
      exact ite_eq_left (Or.inl h30)
    rw [hr]
    have h := hP.1 h30
    linarith
  · have hMd : |Md| ≤ 1000 * s := le_trans (hP.2 h30) (by linarith)
    have hcF : |c * F| ≤ resw n q β := by
      by_cases hsq : Squarefree q
      · have hr : resw n q β =
            min ((n : ℝ) + 1) (1 / |β|) / ((q.totient : ℕ) : ℝ) ^ 2 := by
          unfold resw
          exact ite_eq_right (fun hor => hor.elim h30 (fun h => h hsq))
        rw [hr]
        have hμ1 : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 ≤ 1 := by
          have h := ArithmeticFunction.abs_moebius_le_one (n := q)
          have h' : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast h
          exact (sq_le_one_iff_abs_le_one _).mpr h'
        have hc0 : 0 ≤ c := by
          rw [hcdef]
          positivity
        have hc1 : c ≤ 1 / ((q.totient : ℕ) : ℝ) ^ 2 := by
          rw [hcdef]
          exact div_le_div_of_nonneg_right hμ1 (by positivity)
        have hF3 : |F| ≤ 1 / |β| := by
          by_cases hβ0 : β = 0
          · rw [hF0 hβ0, hβ0, abs_zero, div_zero]
          · rw [le_div_iff₀' (abs_pos.mpr hβ0)]
            exact hF2
        have hFm : |F| ≤ min ((n : ℝ) + 1) (1 / |β|) := le_min hF1 hF3
        rw [abs_mul, abs_of_nonneg hc0]
        calc c * |F| ≤ 1 / ((q.totient : ℕ) : ℝ) ^ 2 * min ((n : ℝ) + 1) (1 / |β|) :=
              mul_le_mul hc1 hFm (abs_nonneg _) (by positivity)
          _ = min ((n : ℝ) + 1) (1 / |β|) / ((q.totient : ℕ) : ℝ) ^ 2 := by ring
      · have hμ : ArithmeticFunction.moebius q = 0 :=
          ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
        have hc : c = 0 := by
          rw [hcdef, hμ]
          simp
        have hr : resw n q β = 0 := by
          unfold resw
          exact ite_eq_left (Or.inr hsq)
        rw [hr, hc, zero_mul, abs_zero]
    calc |c * F - Md| ≤ |c * F| + |Md| := abs_sub _ _
      _ ≤ resw n q β + 1000 * s := add_le_add hcF hMd
      _ = 1000 * s + resw n q β := add_comm _ _

/-! Assembly -/

theorem pb_sqrt_ge (n : ℕ) (hn : 100 ≤ n) : (10 : ℝ) ≤ Real.sqrt (n : ℝ) := by
  have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Real.le_sqrt' (by norm_num)]
  have e : (10 : ℝ) ^ 2 = 100 := by norm_num
  rw [e]
  exact hnR

theorem pb_half (n q : ℕ) (x : ℝ) (hn : 100 ≤ n) (hq1 : 1 ≤ q)
    (hx : |x| ≤ 1 / ((q : ℝ) * Real.sqrt (n : ℝ))) : |x| ≤ 1 / 10 := by
  have hs10 : (10 : ℝ) ≤ Real.sqrt (n : ℝ) := pb_sqrt_ge n hn
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have h1 : (10 : ℝ) ≤ (q : ℝ) * Real.sqrt (n : ℝ) := by
    calc (10 : ℝ) = 1 * 10 := by norm_num
      _ ≤ (q : ℝ) * Real.sqrt (n : ℝ) := mul_le_mul hqR hs10 (by norm_num) (by linarith)
  exact le_trans hx (one_div_le_one_div_of_le (by norm_num) h1)

/-- The point bound from the three analytic inputs at one point. -/
theorem pb_final (CE CM : ℝ) (hCE : 0 < CE) (hCM : 0 < CM) (n H1 H2 : ℕ) (hn : 100 ≤ n)
    (hH1 : n / 2 ≤ H1) (hH2 : H2 ≤ n) (q a : ℕ) (z : ℝ) (hq1 : 1 ≤ q)
    (hqs : (q : ℝ) ≤ Real.sqrt (n : ℝ))
    (hβ : |z - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * Real.sqrt (n : ℝ)))
    (hE : (∫ t in (0 : ℝ)..1, |kap H1 H2 (z - t)| * ‖spec n w t - mdl n q a t‖ ^ 2) ≤
      CE * (q : ℝ) * ((n : ℝ) * |z - (a : ℝ) / (q : ℝ)| + Real.log (n : ℝ)) *
        Real.log (n : ℝ) ^ 4)
    (hM : (∫ t in (0 : ℝ)..1, |kap H1 H2 (z - t)| * ‖kern n (t - (a : ℝ) / (q : ℝ))‖ ^ 2) ≤
        CM * Real.log (n : ℝ) * ((n : ℝ) + 1) ∧
      |z - (a : ℝ) / (q : ℝ)| *
        (∫ t in (0 : ℝ)..1, |kap H1 H2 (z - t)| * ‖kern n (t - (a : ℝ) / (q : ℝ))‖ ^ 2) ≤
        CM * Real.log (n : ℝ))
    (hP : (q ∣ 30 → |((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 *
        Fs n H1 H2 (z - (a : ℝ) / (q : ℝ)) - Mod n H1 H2 z| ≤ 1000) ∧
      (¬ q ∣ 30 → |Mod n H1 H2 z| ≤ 1000 * (q : ℝ))) :
    |Gf n H1 H2 z| ≤ (1002 + 18 * CM + 4 * CE) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 6 +
      resw n q (z - (a : ℝ) / (q : ℝ)) := by
  have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hs2 : (n : ℝ) = Real.sqrt (n : ℝ) ^ 2 := (Real.sq_sqrt hn0).symm
  have hs10 : (10 : ℝ) ≤ Real.sqrt (n : ℝ) := pb_sqrt_ge n hn
  have hs0 : (0 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hl1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h := Real.exp_one_lt_d9
    linarith
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hqn : q ≤ n := by
    have h1 : Real.sqrt (n : ℝ) * 1 ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) hs0
    have h3 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0
    have h4 : (q : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast h4
  have hβ10 : |z - (a : ℝ) / (q : ℝ)| ≤ 1 / 10 := pb_half n q _ hn hq1 hβ
  have hround : round (z - (a : ℝ) / (q : ℝ)) = 0 := by
    rw [round_eq_zero_iff]
    obtain ⟨h1, h2⟩ := abs_le.mp hβ10
    exact ⟨by linarith, by linarith⟩
  have hFs := Fs_bound n H1 H2 (by omega) hH1 hH2 (z - (a : ℝ) / (q : ℝ))
  have hF2 : |z - (a : ℝ) / (q : ℝ)| * |Fs n H1 H2 (z - (a : ℝ) / (q : ℝ))| ≤ 1 := by
    have h := hFs.2
    rw [hround, Int.cast_zero, sub_zero] at h
    exact h
  have hF0 : z - (a : ℝ) / (q : ℝ) = 0 → Fs n H1 H2 (z - (a : ℝ) / (q : ℝ)) = 0 := by
    intro h
    rw [h]
    exact pb_Fs_zero n H1 H2
  have htail := pb_tail n q (z - (a : ℝ) / (q : ℝ))
    (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2)
    (Fs n H1 H2 (z - (a : ℝ) / (q : ℝ))) (Mod n H1 H2 z) (Real.sqrt (n : ℝ)) hq1 hqs rfl hP
    hFs.1 hF2 hF0
  have hJ0 : 0 ≤ ∫ t in (0 : ℝ)..1,
      |kap H1 H2 (z - t)| * ‖kern n (t - (a : ℝ) / (q : ℝ))‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one (fun t _ => by positivity)
  have hcq := pb_coef n q hq1 hqn hl1
  obtain ⟨lam, hlam, hlamle⟩ := pb_arith CE CM (n : ℝ) (Real.sqrt (n : ℝ)) (Real.log (n : ℝ))
    (q : ℝ) |z - (a : ℝ) / (q : ℝ)| _ _ _ hCE hCM hs2 hs10 hl1 hqR hqs hβ hE hJ0
    hM.1 hM.2 hcq
  have hmid := pb_mid n H1 H2 q a z lam hlam
  have hgw := pb_gw n H1 H2 hn hH1 hH2 z
  have hsq1 : ((Nat.sqrt n : ℕ) : ℝ) + 1 ≤ 2 * Real.sqrt (n : ℝ) := by
    have h := Real.nat_sqrt_le_real_sqrt (a := n)
    linarith
  have hl2 : Real.log (n : ℝ) ^ 2 ≤ Real.log (n : ℝ) ^ 6 := pow_le_pow_right₀ hl1 (by norm_num)
  have hl5 : Real.log (n : ℝ) ^ 5 ≤ Real.log (n : ℝ) ^ 6 := pow_le_pow_right₀ hl1 (by norm_num)
  have hl6 : (1 : ℝ) ≤ Real.log (n : ℝ) ^ 6 := one_le_pow₀ hl1
  have hA : (((Nat.sqrt n : ℕ) : ℝ) + 1) * Real.log (n : ℝ) ^ 2 ≤
      2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 6 :=
    mul_le_mul hsq1 hl2 (by positivity) (by positivity)
  have hB : (18 * CM + 4 * CE) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 5 ≤
      (18 * CM + 4 * CE) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 6 :=
    mul_le_mul_of_nonneg_left hl5 (by positivity)
  have hC : 1000 * Real.sqrt (n : ℝ) ≤ 1000 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 6 :=
    le_mul_of_one_le_right (by positivity) hl6
  have g1 : |Gp n H1 H2 z - ∑ h ∈ Finset.Ioc H1 H2, A n h w * sw h z| ≤
      2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 6 := le_trans hgw hA
  have g2 : |(∑ h ∈ Finset.Ioc H1 H2, A n h w * sw h z) -
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 *
        Fs n H1 H2 (z - (a : ℝ) / (q : ℝ))| ≤
      (18 * CM + 4 * CE) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 6 :=
    le_trans (le_trans hmid hlamle) hB
  have g3 : |((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 *
      Fs n H1 H2 (z - (a : ℝ) / (q : ℝ)) - Mod n H1 H2 z| ≤
      1000 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 6 + resw n q (z - (a : ℝ) / (q : ℝ)) := by
    linarith
  have htri : |Gp n H1 H2 z - Mod n H1 H2 z| ≤
      |Gp n H1 H2 z - ∑ h ∈ Finset.Ioc H1 H2, A n h w * sw h z| +
      |(∑ h ∈ Finset.Ioc H1 H2, A n h w * sw h z) -
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 *
          Fs n H1 H2 (z - (a : ℝ) / (q : ℝ))| +
      |((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 *
        Fs n H1 H2 (z - (a : ℝ) / (q : ℝ)) - Mod n H1 H2 z| := by
    have e : Gp n H1 H2 z - Mod n H1 H2 z =
        (Gp n H1 H2 z - ∑ h ∈ Finset.Ioc H1 H2, A n h w * sw h z) +
        ((∑ h ∈ Finset.Ioc H1 H2, A n h w * sw h z) -
          ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 *
            Fs n H1 H2 (z - (a : ℝ) / (q : ℝ))) +
        (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 *
          Fs n H1 H2 (z - (a : ℝ) / (q : ℝ)) - Mod n H1 H2 z) := by ring
    rw [e]
    exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
  have e : (1002 + 18 * CM + 4 * CE) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 6 =
      2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 6 +
      (18 * CM + 4 * CE) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 6 +
      1000 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 6 := by ring
  rw [Gf_split n H1 H2 z, e]
  linarith

/-- The primitive at a point with a fraction `a / q` at distance at most `1 / (q sqrt n)`: square
root size up to the resonance weight. -/
theorem point_bound : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ H1 H2 : ℕ, n / 2 ≤ H1 → H2 ≤ n →
    ∀ (q a : ℕ) (z : ℝ), 1 ≤ q → (q : ℝ) ≤ Real.sqrt (n : ℝ) → a ≤ q → a.Coprime q →
      |z - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * Real.sqrt (n : ℝ)) →
      |Gf n H1 H2 z| ≤ C * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 6 +
        resw n q (z - (a : ℝ) / (q : ℝ)) := by
  obtain ⟨CE, hCE, NE, hE⟩ := local_energy
  obtain ⟨CM, hCM, NM, hM⟩ := model_energy
  obtain ⟨NP, hP⟩ := model_point
  refine ⟨1002 + 18 * CM + 4 * CE, by positivity, max (max NE NM) (max NP 100), ?_⟩
  intro n hn H1 H2 hH1 hH2 q a z hq1 hqs haq hcop hβ
  have hnE : NE ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnM : NM ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnP : NP ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn100 : 100 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hhalf : |z - (a : ℝ) / (q : ℝ)| ≤ 1 / 2 :=
    le_trans (pb_half n q _ hn100 hq1 hβ) (by norm_num)
  exact pb_final CE CM hCE hCM n H1 H2 hn100 hH1 hH2 q a z hq1 hqs hβ
    (hE n hnE H1 H2 hH1 hH2 q a z hq1 hqs haq hcop hβ)
    (hM n hnM H1 H2 hH1 hH2 z ((a : ℝ) / (q : ℝ)) hhalf)
    (hP n hnP H1 H2 hH1 hH2 q a z hq1 hqs haq hcop hβ)

end
end LongLag0b

namespace LongLag0b
noncomputable section

/-- The exponential majorant of the level set at any threshold. -/
theorem he_markov (m : ℕ) (c s : ℝ) (hs : 0 ≤ s) (t : ℝ) :
    (if c - 13 < P m t then (1 : ℝ) else 0) ≤
      Real.exp (s * (13 - c)) * Real.exp (s * P m t) := by
  have e : s * (13 - c) + s * P m t = s * (P m t - (c - 13)) := by ring
  rw [← Real.exp_add, e]
  by_cases h : c - 13 < P m t
  · rw [ite_eq_left h]
    exact Real.one_le_exp_iff.mpr (mul_nonneg hs (by linarith))
  · rw [ite_eq_right h]
    exact (Real.exp_pos _).le

/-- Hit cells at any threshold, by the exponential moment of the packet. -/
theorem hit_exp (m : ℕ) (c s : ℝ) (hs : 0 ≤ s) :
    ((hit m c).card : ℝ) ≤ (2 : ℝ) ^ m * (Real.exp (s * (13 - c)) * Real.cosh s ^ m) := by
  have h1 := hit_card_le m c
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
  have hcont : Continuous (fun t : ℝ => Real.exp (s * (13 - c)) * Real.exp (s * P m t)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (P_continuous m)))
  have hmark : (∫ t in (0 : ℝ)..1, if c - 13 < P m t then (1 : ℝ) else 0) ≤
      ∫ t in (0 : ℝ)..1, Real.exp (s * (13 - c)) * Real.exp (s * P m t) :=
    intervalIntegral.integral_mono_on zero_le_one (hk_integrable m _)
      (hcont.intervalIntegrable 0 1) (fun t _ => he_markov m c s hs t)
  have hmom : (∫ t in (0 : ℝ)..1, Real.exp (s * P m t)) ≤ Real.cosh s ^ m :=
    Conjectures.Goldbach.PacketEnergyFromRationalRegions_aux.GoldbachPacket.exponentialMoment m s
  have hint : (∫ t in (0 : ℝ)..1, if c - 13 < P m t then (1 : ℝ) else 0) ≤
      Real.exp (s * (13 - c)) * Real.cosh s ^ m := by
    refine le_trans hmark ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hmom (Real.exp_pos _).le
  exact le_trans h1 (mul_le_mul_of_nonneg_left hint hpow)

end
end LongLag0b

namespace LongLag0b
noncomputable section

/-- A packet of length `l` is at most `l`. -/
theorem bs_P_le (l : ℕ) (x : ℝ) : P l x ≤ (l : ℝ) := by
  unfold P
  have h1 := Finset.sum_le_card_nsmul (Finset.range l)
    (fun j => Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (j + (1 : ℕ)) * x)) 1
    (fun j _ => Real.cos_le_one _)
  rw [Finset.card_range, nsmul_eq_mul, mul_one] at h1
  exact h1

/-- The counting step: a set of blocks outside of which every block is at most two fifths
holds more than one eighth of the blocks. -/
theorem bs_core (M l : ℕ) (t : ℝ) (hl : 1 ≤ l) (h100 : 100 * l ≤ M) (hM : 2000 ≤ M)
    (ht : (M : ℝ) / 2 - 13 < P M t) (G : Finset ℕ) (hsub : G ⊆ Finset.range (M / l))
    (hbad : ∀ i ∈ Finset.range (M / l), i ∉ G →
      P l ((2 : ℝ) ^ (i * l) * t) ≤ (2 / 5 : ℝ) * (l : ℝ)) :
    M / l ≤ 8 * G.card := by
  have hpt : ∀ i ∈ Finset.range (M / l), P l ((2 : ℝ) ^ (i * l) * t) ≤
      (2 / 5 : ℝ) * (l : ℝ) + (3 / 5 : ℝ) * (l : ℝ) *
        Set.indicator (G : Set ℕ) (fun _ : ℕ => (1 : ℝ)) i := by
    intro i hi
    by_cases h : i ∈ G
    · have e : Set.indicator (G : Set ℕ) (fun _ : ℕ => (1 : ℝ)) i = 1 :=
        Set.indicator_of_mem (Finset.mem_coe.mpr h) _
      rw [e]
      have h2 := bs_P_le l ((2 : ℝ) ^ (i * l) * t)
      linarith
    · have e : Set.indicator (G : Set ℕ) (fun _ : ℕ => (1 : ℝ)) i = 0 :=
        Set.indicator_of_notMem (fun hc => h (Finset.mem_coe.mp hc)) _
      rw [e]
      have h2 := hbad i hi h
      linarith
  have hind : (∑ i ∈ Finset.range (M / l),
      Set.indicator (G : Set ℕ) (fun _ : ℕ => (1 : ℝ)) i) = (G.card : ℝ) := by
    rw [Finset.sum_indicator_subset _ hsub, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum : (∑ i ∈ Finset.range (M / l), P l ((2 : ℝ) ^ (i * l) * t)) ≤
      ((M / l : ℕ) : ℝ) * ((2 / 5 : ℝ) * (l : ℝ)) + (3 / 5 : ℝ) * (l : ℝ) * (G.card : ℝ) := by
    have h1 := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, hind] at h1
    exact h1
  have hdm : (M / l) * l + M % l = M := by
    rw [mul_comm]
    exact Nat.div_add_mod M l
  have hr : M % l < l := Nat.mod_lt _ (by omega)
  have h1 : P M t ≤ P ((M / l) * l) t + ((M % l : ℕ) : ℝ) := by
    have h := wp_tail ((M / l) * l) (M % l) t
    rwa [hdm] at h
  rw [wp_block] at h1
  by_contra hcon
  have hlt : 8 * G.card + 1 ≤ M / l := by omega
  have hltR : 8 * (G.card : ℝ) + 1 ≤ ((M / l : ℕ) : ℝ) := by exact_mod_cast hlt
  have hdmR : ((M / l : ℕ) : ℝ) * (l : ℝ) + ((M % l : ℕ) : ℝ) = (M : ℝ) := by
    exact_mod_cast hdm
  have hrR : ((M % l : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast hr.le
  have h100R : 100 * (l : ℝ) ≤ (M : ℝ) := by exact_mod_cast h100
  have hMR : (2000 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
  have hprod : (8 * (G.card : ℝ) + 1) * (l : ℝ) ≤ ((M / l : ℕ) : ℝ) * (l : ℝ) :=
    mul_le_mul_of_nonneg_right hltR hl0
  linarith

open Classical in
/-- If the packet of length `M` is above one half (minus 13), then more than one eighth of the
blocks of length `l` are above two fifths. -/
theorem block_share (M l : ℕ) (t : ℝ) (hl : 1 ≤ l) (h100 : 100 * l ≤ M) (hM : 2000 ≤ M)
    (ht : (M : ℝ) / 2 - 13 < P M t) :
    M / l ≤ 8 * ((Finset.range (M / l)).filter
      (fun i => (2 / 5 : ℝ) * (l : ℝ) < P l ((2 : ℝ) ^ (i * l) * t))).card := by
  apply bs_core M l t hl h100 hM ht
  · exact Finset.filter_subset _ _
  · intro i hi hnot
    by_contra hlt
    exact hnot (Finset.mem_filter.mpr ⟨hi, not_le.mp hlt⟩)

end
end LongLag0b

namespace LongLag0b
noncomputable section

/-- The numerical inequality behind the base `93 / 100`. -/
theorem c2_num : Real.cosh (2 / 5 : ℝ) * Real.exp (-(4 / 25 : ℝ)) ≤ 93 / 100 := by
  have h1 : Real.cosh (2 / 5 : ℝ) ≤ Real.exp ((2 / 5 : ℝ) ^ 2 / 2) := Real.cosh_le_exp_half_sq _
  have h2 : Real.cosh (2 / 5 : ℝ) * Real.exp (-(4 / 25 : ℝ)) ≤
      Real.exp ((2 / 5 : ℝ) ^ 2 / 2) * Real.exp (-(4 / 25 : ℝ)) :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have h3 : Real.exp ((2 / 5 : ℝ) ^ 2 / 2) * Real.exp (-(4 / 25 : ℝ)) =
      Real.exp (-(2 / 25 : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    norm_num
  have h4 : (27 / 25 : ℝ) ≤ Real.exp (2 / 25 : ℝ) := by
    have h := Real.add_one_le_exp (2 / 25 : ℝ)
    linarith
  have h5 : Real.exp (-(2 / 25 : ℝ)) ≤ 25 / 27 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have h6 : ((25 / 27 : ℝ))⁻¹ = 27 / 25 := by norm_num
    rw [h6]
    exact h4
  have h7 : (25 / 27 : ℝ) ≤ 93 / 100 := by norm_num
  linarith

theorem c2_L_large (n : ℕ) (hn : 2 ^ 4000 ≤ n) : 2000 ≤ L n := by
  have h := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hn
  unfold L
  exact le_trans (by omega) (le_max_right _ _)

/-- Hit cells at threshold two fifths. -/
theorem c2_hit (l : ℕ) :
    ((hit l ((2 / 5 : ℝ) * (l : ℝ))).card : ℝ) ≤
      Real.exp (26 / 5) * ((2 : ℝ) ^ l * (93 / 100 : ℝ) ^ l) := by
  have h1 := hit_exp l ((2 / 5 : ℝ) * (l : ℝ)) (2 / 5) (by norm_num)
  have e : Real.exp ((2 / 5 : ℝ) * (13 - (2 / 5 : ℝ) * (l : ℝ))) =
      Real.exp (26 / 5) * Real.exp (-(4 / 25 : ℝ)) ^ l := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [e] at h1
  have hbase : (0 : ℝ) ≤ Real.cosh (2 / 5 : ℝ) * Real.exp (-(4 / 25 : ℝ)) :=
    mul_nonneg (Real.cosh_pos _).le (Real.exp_pos _).le
  have h2 : (Real.cosh (2 / 5 : ℝ) * Real.exp (-(4 / 25 : ℝ))) ^ l ≤ (93 / 100 : ℝ) ^ l :=
    pow_le_pow_left₀ hbase c2_num l
  calc ((hit l ((2 / 5 : ℝ) * (l : ℝ))).card : ℝ)
      ≤ (2 : ℝ) ^ l * (Real.exp (26 / 5) * Real.exp (-(4 / 25 : ℝ)) ^ l *
          Real.cosh (2 / 5) ^ l) := h1
    _ = Real.exp (26 / 5) *
          ((2 : ℝ) ^ l * (Real.cosh (2 / 5 : ℝ) * Real.exp (-(4 / 25 : ℝ))) ^ l) := by
        rw [mul_pow]
        ring
    _ ≤ Real.exp (26 / 5) * ((2 : ℝ) ^ l * (93 / 100 : ℝ) ^ l) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity))
          (Real.exp_pos _).le

/-- Double counting: the pairs counted along the first index are counted along the second. -/
theorem c2_double (A : Finset ℕ) (b : ℕ) (Ga Ai : ℕ → Finset ℕ)
    (h : ∀ a ∈ A, ∀ i ∈ Ga a, i < b ∧ a ∈ Ai i) :
    (∑ a ∈ A, (Ga a).card) ≤ ∑ i ∈ Finset.range b, (Ai i).card := by
  have e1 : (∑ a ∈ A, (Ga a).card) = (A.sigma Ga).card := (Finset.card_sigma A Ga).symm
  have e2 : (∑ i ∈ Finset.range b, (Ai i).card) = ((Finset.range b).sigma Ai).card :=
    (Finset.card_sigma (Finset.range b) Ai).symm
  rw [e1, e2]
  apply Finset.card_le_card_of_injOn (fun p : (Σ _ : ℕ, ℕ) => (⟨p.2, p.1⟩ : Σ _ : ℕ, ℕ))
  · intro p hp
    have hp' := Finset.mem_sigma.mp (Finset.mem_coe.mp hp)
    have h2 := h p.1 hp'.1 p.2 hp'.2
    exact Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr h2.1, h2.2⟩)
  · intro p _ p' _ hpp
    have h1 : p.2 = p'.2 := congrArg (fun r : (Σ _ : ℕ, ℕ) => (r.1 : ℕ)) hpp
    have h2 : p.1 = p'.1 := congrArg (fun r : (Σ _ : ℕ, ℕ) => (r.2 : ℕ)) hpp
    exact Sigma.ext h2 (heq_of_eq h1)

/-- Few reduced numerators of one denominator lie close to the mask at one half. -/
theorem cnt2_le : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ q : ℕ, 2 ≤ q → ¬ (4 ∣ q) →
    (cnt2 n q : ℝ) ≤ C * (q : ℝ) * (93 / 100 : ℝ) ^ (min (Nat.log 2 q) (L n / 100)) := by
  classical
  refine ⟨16 * Real.exp (26 / 5), by positivity, 2 ^ 4000, fun n hn q hq h4 => ?_⟩
  have hL : 2000 ≤ L n := c2_L_large n hn
  obtain ⟨l, hl⟩ : ∃ l : ℕ, l = min (Nat.log 2 q) (L n / 100) := ⟨_, rfl⟩
  rw [← hl]
  have hlog1 : 1 ≤ Nat.log 2 q := Nat.le_log_of_pow_le (by norm_num) (by simpa using hq)
  have hl1 : 1 ≤ l := by
    rw [hl]
    exact le_min hlog1 (by omega)
  have hl100 : 100 * l ≤ L n := by
    have h1 : l ≤ L n / 100 := by rw [hl]; exact min_le_right _ _
    have h2 := Nat.mul_div_le (L n) 100
    omega
  have h2l : 2 ^ l ≤ q := by
    have h1 : l ≤ Nat.log 2 q := by rw [hl]; exact min_le_left _ _
    exact le_trans (Nat.pow_le_pow_right (by norm_num) h1) (Nat.pow_log_le_self 2 (by omega))
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  unfold cnt2
  obtain ⟨A, hAdef⟩ : ∃ A : Finset ℕ, A = (Finset.range (q + 1)).filter (fun a : ℕ =>
      a.Coprime q ∧ (L n : ℝ) / 2 - 13 < P (L n) ((a : ℝ) / (q : ℝ))) := ⟨_, rfl⟩
  rw [← hAdef]
  have hA : ∀ a ∈ A, a < q ∧ a.Coprime q ∧
      (L n : ℝ) / 2 - 13 < P (L n) ((a : ℝ) / (q : ℝ)) := by
    intro a ha
    rw [hAdef, Finset.mem_filter, Finset.mem_range] at ha
    obtain ⟨hlt, hc, hP⟩ := ha
    refine ⟨?_, hc, hP⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
    · exact h
    · rw [h, Nat.coprime_self] at hc
      omega
  obtain ⟨Ga, hGa⟩ : ∃ Ga : ℕ → Finset ℕ, ∀ a, Ga a = (Finset.range (L n / l)).filter
      (fun i => (2 / 5 : ℝ) * (l : ℝ) < P l ((2 : ℝ) ^ (i * l) * ((a : ℝ) / (q : ℝ)))) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Ai, hAi⟩ : ∃ Ai : ℕ → Finset ℕ, ∀ i, Ai i = A.filter (fun a : ℕ =>
      (2 / 5 : ℝ) * (l : ℝ) < P l ((((2 ^ (i * l) * a) % q : ℕ) : ℝ) / (q : ℝ))) :=
    ⟨_, fun _ => rfl⟩
  have hshare : ∀ a ∈ A, L n / l ≤ 8 * (Ga a).card := by
    intro a ha
    rw [hGa a]
    exact block_share (L n) l ((a : ℝ) / (q : ℝ)) hl1 hl100 hL (hA a ha).2.2
  have hlink : ∀ a ∈ A, ∀ i ∈ Ga a, i < L n / l ∧ a ∈ Ai i := by
    intro a ha i hi
    rw [hGa a, Finset.mem_filter, Finset.mem_range] at hi
    refine ⟨hi.1, ?_⟩
    have hPi := hi.2
    rw [cn_P_mod l q (i * l) a hq0] at hPi
    rw [hAi i]
    exact Finset.mem_filter.mpr ⟨ha, hPi⟩
  have hcardAi : ∀ i, ((Ai i).card : ℝ) ≤
      ((q : ℝ) / (2 : ℝ) ^ l + 1) *
        (Real.exp (26 / 5) * ((2 : ℝ) ^ l * (93 / 100 : ℝ) ^ l)) := by
    intro i
    have hsub : ∀ a ∈ Ai i, a ∈ A ∧
        (2 / 5 : ℝ) * (l : ℝ) < P l ((((2 ^ (i * l) * a) % q : ℕ) : ℝ) / (q : ℝ)) := by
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
    have hg := grid_count q l ((2 / 5 : ℝ) * (l : ℝ)) (by omega)
      ((Ai i).image (fun a : ℕ => (2 ^ (i * l) * a) % q)) (by
        intro b hb
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        exact ⟨Nat.mod_lt _ hq0, (hsub a ha).2⟩)
    rw [hcard] at hg
    exact le_trans hg (mul_le_mul_of_nonneg_left (c2_hit l) (by positivity))
  have hdc : (∑ a ∈ A, (Ga a).card) ≤ ∑ i ∈ Finset.range (L n / l), (Ai i).card :=
    c2_double A (L n / l) Ga Ai hlink
  have hlow : A.card * (L n / l) ≤ 8 * ∑ a ∈ A, (Ga a).card := by
    rw [Finset.mul_sum]
    have h := Finset.card_nsmul_le_sum A (fun a => 8 * (Ga a).card) (L n / l) hshare
    rwa [smul_eq_mul] at h
  have hlowR : (A.card : ℝ) * ((L n / l : ℕ) : ℝ) ≤
      8 * ∑ i ∈ Finset.range (L n / l), ((Ai i).card : ℝ) := by
    have h := le_trans hlow (Nat.mul_le_mul_left 8 hdc)
    exact_mod_cast h
  have h2 : (∑ i ∈ Finset.range (L n / l), ((Ai i).card : ℝ)) ≤
      ((L n / l : ℕ) : ℝ) * (((q : ℝ) / (2 : ℝ) ^ l + 1) *
        (Real.exp (26 / 5) * ((2 : ℝ) ^ l * (93 / 100 : ℝ) ^ l))) := by
    have h := Finset.sum_le_card_nsmul (Finset.range (L n / l)) (fun i => ((Ai i).card : ℝ)) _
      (fun i _ => hcardAi i)
    rwa [Finset.card_range, nsmul_eq_mul] at h
  have hb1 : 0 < L n / l := Nat.div_pos (by omega) (by omega)
  have hb1R : (0 : ℝ) < ((L n / l : ℕ) : ℝ) := by exact_mod_cast hb1
  have hpow : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  have h2lR : (2 : ℝ) ^ l ≤ (q : ℝ) := by exact_mod_cast h2l
  have h93 : (0 : ℝ) < (93 / 100 : ℝ) ^ l := by positivity
  have hE : (0 : ℝ) < Real.exp (26 / 5) := Real.exp_pos _
  have h3 : ((q : ℝ) / (2 : ℝ) ^ l + 1) *
      (Real.exp (26 / 5) * ((2 : ℝ) ^ l * (93 / 100 : ℝ) ^ l)) ≤
      2 * Real.exp (26 / 5) * (q : ℝ) * (93 / 100 : ℝ) ^ l := by
    have h4' : ((q : ℝ) / (2 : ℝ) ^ l + 1) *
        (Real.exp (26 / 5) * ((2 : ℝ) ^ l * (93 / 100 : ℝ) ^ l)) =
        Real.exp (26 / 5) * (93 / 100 : ℝ) ^ l * ((q : ℝ) + (2 : ℝ) ^ l) := by
      field_simp
    rw [h4']
    have h5 : Real.exp (26 / 5) * (93 / 100 : ℝ) ^ l * ((q : ℝ) + (2 : ℝ) ^ l) ≤
        Real.exp (26 / 5) * (93 / 100 : ℝ) ^ l * ((q : ℝ) + (q : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have h6 : (A.card : ℝ) * ((L n / l : ℕ) : ℝ) ≤
      (16 * Real.exp (26 / 5) * (q : ℝ) * (93 / 100 : ℝ) ^ l) * ((L n / l : ℕ) : ℝ) := by
    calc (A.card : ℝ) * ((L n / l : ℕ) : ℝ)
        ≤ 8 * ∑ i ∈ Finset.range (L n / l), ((Ai i).card : ℝ) := hlowR
      _ ≤ 8 * (((L n / l : ℕ) : ℝ) * (((q : ℝ) / (2 : ℝ) ^ l + 1) *
            (Real.exp (26 / 5) * ((2 : ℝ) ^ l * (93 / 100 : ℝ) ^ l)))) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ ≤ 8 * (((L n / l : ℕ) : ℝ) *
            (2 * Real.exp (26 / 5) * (q : ℝ) * (93 / 100 : ℝ) ^ l)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hb1R.le) (by norm_num)
      _ = (16 * Real.exp (26 / 5) * (q : ℝ) * (93 / 100 : ℝ) ^ l) * ((L n / l : ℕ) : ℝ) := by
          ring
  exact le_of_mul_le_mul_right h6 hb1R

end
end LongLag0b

namespace LongLag0b
noncomputable section

/-- Angular frequency of the cosine number `j` of the packet. -/
def ro_a (j : ℕ) : ℝ := (2 : ℝ) * Real.pi * (2 : ℝ) ^ (j + (1 : ℕ))

theorem ro_a_pos (j : ℕ) : 0 < ro_a j := by
  unfold ro_a
  positivity

theorem ro_a_succ (j : ℕ) : ro_a (j + 1) = 2 * ro_a j := by
  unfold ro_a
  ring

/-- First derivative of the packet. -/
def ro_P1 (m : ℕ) (t : ℝ) : ℝ := ∑ j ∈ Finset.range m, -(ro_a j * Real.sin (ro_a j * t))

/-- Second derivative of the packet. -/
def ro_P2 (m : ℕ) (t : ℝ) : ℝ := ∑ j ∈ Finset.range m, -(ro_a j ^ 2 * Real.cos (ro_a j * t))

/-- Third derivative of the packet. -/
def ro_P3 (m : ℕ) (t : ℝ) : ℝ := ∑ j ∈ Finset.range m, ro_a j ^ 3 * Real.sin (ro_a j * t)

theorem ro_lin (a t : ℝ) : HasDerivAt (fun s : ℝ => a * s) a t := by
  simpa using (hasDerivAt_id t).const_mul a

theorem ro_d0 (m : ℕ) (t : ℝ) : HasDerivAt (P m) (ro_P1 m t) t := by
  have h : ∀ j ∈ Finset.range m, HasDerivAt (fun s : ℝ => Real.cos (ro_a j * s))
      (-(ro_a j * Real.sin (ro_a j * t))) t := by
    intro j _
    have h2 : HasDerivAt (fun s : ℝ => Real.cos (ro_a j * s))
        (-Real.sin (ro_a j * t) * ro_a j) t :=
      (Real.hasDerivAt_cos (ro_a j * t)).comp t (ro_lin (ro_a j) t)
    have h3 : -Real.sin (ro_a j * t) * ro_a j = -(ro_a j * Real.sin (ro_a j * t)) := by ring
    rw [h3] at h2
    exact h2
  exact HasDerivAt.fun_sum h

theorem ro_d1 (m : ℕ) (t : ℝ) : HasDerivAt (ro_P1 m) (ro_P2 m t) t := by
  have h : ∀ j ∈ Finset.range m, HasDerivAt (fun s : ℝ => -(ro_a j * Real.sin (ro_a j * s)))
      (-(ro_a j ^ 2 * Real.cos (ro_a j * t))) t := by
    intro j _
    have h2 : HasDerivAt (fun s : ℝ => Real.sin (ro_a j * s))
        (Real.cos (ro_a j * t) * ro_a j) t :=
      (Real.hasDerivAt_sin (ro_a j * t)).comp t (ro_lin (ro_a j) t)
    have h3 : HasDerivAt (fun s : ℝ => -(ro_a j * Real.sin (ro_a j * s)))
        (-(ro_a j * (Real.cos (ro_a j * t) * ro_a j))) t := (h2.const_mul (ro_a j)).neg
    have h4 : -(ro_a j * (Real.cos (ro_a j * t) * ro_a j)) =
        -(ro_a j ^ 2 * Real.cos (ro_a j * t)) := by ring
    rw [h4] at h3
    exact h3
  exact HasDerivAt.fun_sum h

theorem ro_d2 (m : ℕ) (t : ℝ) : HasDerivAt (ro_P2 m) (ro_P3 m t) t := by
  have h : ∀ j ∈ Finset.range m,
      HasDerivAt (fun s : ℝ => -(ro_a j ^ 2 * Real.cos (ro_a j * s)))
      (ro_a j ^ 3 * Real.sin (ro_a j * t)) t := by
    intro j _
    have h2 : HasDerivAt (fun s : ℝ => Real.cos (ro_a j * s))
        (-Real.sin (ro_a j * t) * ro_a j) t :=
      (Real.hasDerivAt_cos (ro_a j * t)).comp t (ro_lin (ro_a j) t)
    have h3 : HasDerivAt (fun s : ℝ => -(ro_a j ^ 2 * Real.cos (ro_a j * s)))
        (-(ro_a j ^ 2 * (-Real.sin (ro_a j * t) * ro_a j))) t := (h2.const_mul (ro_a j ^ 2)).neg
    have h4 : -(ro_a j ^ 2 * (-Real.sin (ro_a j * t) * ro_a j)) =
        ro_a j ^ 3 * Real.sin (ro_a j * t) := by ring
    rw [h4] at h3
    exact h3
  exact HasDerivAt.fun_sum h

theorem ro_sq_sum (k : ℕ) : 3 * ∑ j ∈ Finset.range k, ro_a j ^ 2 ≤ ro_a k ^ 2 := by
  induction k with
  | zero =>
    rw [Finset.sum_range_zero, mul_zero]
    positivity
  | succ k ih =>
    rw [Finset.sum_range_succ, ro_a_succ]
    have h : (2 * ro_a k) ^ 2 = 4 * ro_a k ^ 2 := by ring
    rw [h]
    have h2 : 0 ≤ ro_a k ^ 2 := sq_nonneg _
    linarith

theorem ro_cu_sum (k : ℕ) : 7 * ∑ j ∈ Finset.range k, ro_a j ^ 3 ≤ ro_a k ^ 3 := by
  induction k with
  | zero =>
    rw [Finset.sum_range_zero, mul_zero]
    exact pow_nonneg (ro_a_pos 0).le 3
  | succ k ih =>
    rw [Finset.sum_range_succ, ro_a_succ]
    have h : (2 * ro_a k) ^ 3 = 8 * ro_a k ^ 3 := by ring
    rw [h]
    have h2 : 0 ≤ ro_a k ^ 3 := pow_nonneg (ro_a_pos k).le 3
    linarith

theorem ro_P2_abs (k : ℕ) (t : ℝ) : |ro_P2 k t| ≤ ∑ j ∈ Finset.range k, ro_a j ^ 2 := by
  unfold ro_P2
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
  intro j _
  rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have h1 := Real.abs_cos_le_one (ro_a j * t)
  have h2 : 0 ≤ ro_a j ^ 2 := sq_nonneg _
  nlinarith

theorem ro_P3_abs (k : ℕ) (t : ℝ) : |ro_P3 k t| ≤ ∑ j ∈ Finset.range k, ro_a j ^ 3 := by
  unfold ro_P3
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
  intro j _
  have h2 : 0 ≤ ro_a j ^ 3 := pow_nonneg (ro_a_pos j).le 3
  rw [abs_mul, abs_of_nonneg h2]
  have h1 := Real.abs_sin_le_one (ro_a j * t)
  nlinarith

/-- Where the doubled top angle has nonnegative cosine, the second derivative does not vanish. -/
theorem ro_P2_ne (k : ℕ) (t : ℝ) (h : 0 ≤ Real.cos (2 * (ro_a k * t))) :
    ro_P2 (k + 1) t ≠ 0 := by
  intro h0
  have hsplit : ro_P2 (k + 1) t = ro_P2 k t + -(ro_a k ^ 2 * Real.cos (ro_a k * t)) := by
    unfold ro_P2
    rw [Finset.sum_range_succ]
  rw [hsplit] at h0
  have h1 : ro_a k ^ 2 * Real.cos (ro_a k * t) = ro_P2 k t := by linarith
  have h2 := ro_P2_abs k t
  have h3 := ro_sq_sum k
  have h7 : 0 < ro_a k ^ 2 := pow_pos (ro_a_pos k) 2
  have h5 : ro_a k ^ 2 * |Real.cos (ro_a k * t)| = |ro_P2 k t| := by
    rw [← h1, abs_mul, abs_of_nonneg (sq_nonneg (ro_a k))]
  have h6 : 3 * (ro_a k ^ 2 * |Real.cos (ro_a k * t)|) ≤ ro_a k ^ 2 := by
    rw [h5]
    linarith
  have h4 : 3 * |Real.cos (ro_a k * t)| ≤ 1 := by
    by_contra hcon
    have hcon' := not_le.mp hcon
    nlinarith
  have h8 : Real.cos (2 * (ro_a k * t)) = 2 * Real.cos (ro_a k * t) ^ 2 - 1 := Real.cos_two_mul _
  have h9 : |Real.cos (ro_a k * t)| ^ 2 = Real.cos (ro_a k * t) ^ 2 := sq_abs _
  have h10 := abs_nonneg (Real.cos (ro_a k * t))
  have h11 : |Real.cos (ro_a k * t)| ^ 2 ≤ 1 / 9 := by nlinarith
  linarith

/-- Where the doubled top angle has nonpositive cosine, the third derivative does not vanish. -/
theorem ro_P3_ne (k : ℕ) (t : ℝ) (h : Real.cos (2 * (ro_a k * t)) ≤ 0) :
    ro_P3 (k + 1) t ≠ 0 := by
  intro h0
  have hsplit : ro_P3 (k + 1) t = ro_P3 k t + ro_a k ^ 3 * Real.sin (ro_a k * t) := by
    unfold ro_P3
    rw [Finset.sum_range_succ]
  rw [hsplit] at h0
  have h1 : ro_a k ^ 3 * Real.sin (ro_a k * t) = -ro_P3 k t := by linarith
  have h2 := ro_P3_abs k t
  have h3 := ro_cu_sum k
  have h7 : 0 < ro_a k ^ 3 := pow_pos (ro_a_pos k) 3
  have h5 : ro_a k ^ 3 * |Real.sin (ro_a k * t)| = |ro_P3 k t| := by
    rw [← abs_neg (ro_P3 k t), ← h1, abs_mul, abs_of_nonneg h7.le]
  have h6 : 7 * (ro_a k ^ 3 * |Real.sin (ro_a k * t)|) ≤ ro_a k ^ 3 := by
    rw [h5]
    linarith
  have h4 : 7 * |Real.sin (ro_a k * t)| ≤ 1 := by
    by_contra hcon
    have hcon' := not_le.mp hcon
    nlinarith
  have h8 : Real.cos (2 * (ro_a k * t)) = 2 * Real.cos (ro_a k * t) ^ 2 - 1 := Real.cos_two_mul _
  have h9 : |Real.sin (ro_a k * t)| ^ 2 = Real.sin (ro_a k * t) ^ 2 := sq_abs _
  have h10 := abs_nonneg (Real.sin (ro_a k * t))
  have h12 := Real.sin_sq_add_cos_sq (ro_a k * t)
  have h11 : |Real.sin (ro_a k * t)| ^ 2 ≤ 1 / 49 := by nlinarith
  linarith

/-- Rolle: between the points of a level set of `f` in an interval there are zeros of the
derivative, one fewer at most. -/
theorem ro_step (f f' : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (f' t) t) (c u v : ℝ) (S : Finset ℝ)
    (hS : ∀ z ∈ S, u ≤ z ∧ z ≤ v ∧ f z = c) :
    ∃ S' : Finset ℝ, (∀ z ∈ S', u ≤ z ∧ z ≤ v ∧ f' z = 0) ∧ S.card ≤ S'.card + 1 := by
  classical
  have key : ∀ S : Finset ℝ, (∀ z ∈ S, u ≤ z ∧ z ≤ v ∧ f z = c) →
      ∃ S' : Finset ℝ, (∀ z ∈ S', u ≤ z ∧ z ≤ v ∧ f' z = 0) ∧ S.card ≤ S'.card + 1 ∧
        ∀ z ∈ S', ∃ y ∈ S, z < y := by
    intro S
    induction S using Finset.induction_on_max with
    | empty =>
      intro _
      exact ⟨∅, by simp, by simp, by simp⟩
    | insert a s hlt ih =>
      intro hS
      have hs : ∀ z ∈ s, u ≤ z ∧ z ≤ v ∧ f z = c :=
        fun z hz => hS z (Finset.mem_insert_of_mem hz)
      obtain ⟨S0, hS0, hcard, hbelow⟩ := ih hs
      have ha := hS a (Finset.mem_insert_self a s)
      have hnot : a ∉ s := fun h => lt_irrefl a (hlt a h)
      rcases s.eq_empty_or_nonempty with he | hne
      · refine ⟨∅, by simp, ?_, by simp⟩
        rw [he]
        simp
      · obtain ⟨b, hb⟩ : ∃ b, b = s.max' hne := ⟨_, rfl⟩
        have hbs : b ∈ s := by
          rw [hb]
          exact Finset.max'_mem s hne
        have hba : b < a := hlt b hbs
        have hbS := hs b hbs
        have hcont : ContinuousOn f (Set.Icc b a) :=
          fun x _ => (hf x).continuousAt.continuousWithinAt
        obtain ⟨ξ, hξ, hξ0⟩ := exists_hasDerivAt_eq_zero hba hcont
          (by rw [hbS.2.2, ha.2.2]) (fun x _ => hf x)
        have hξS0 : ξ ∉ S0 := by
          intro hmem
          obtain ⟨y, hy, hzy⟩ := hbelow ξ hmem
          have hyb : y ≤ b := by
            rw [hb]
            exact Finset.le_max' s y hy
          linarith [hξ.1]
        refine ⟨insert ξ S0, ?_, ?_, ?_⟩
        · intro z hz
          rcases Finset.mem_insert.mp hz with h | h
          · rw [h]
            exact ⟨by linarith [hbS.1, hξ.1], by linarith [ha.2.1, hξ.2], hξ0⟩
          · exact hS0 z h
        · rw [Finset.card_insert_of_notMem hnot, Finset.card_insert_of_notMem hξS0]
          omega
        · intro z hz
          rcases Finset.mem_insert.mp hz with h | h
          · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
            rw [h]
            exact hξ.2
          · obtain ⟨y, hy, hzy⟩ := hbelow z h
            exact ⟨y, Finset.mem_insert_of_mem hy, hzy⟩
  obtain ⟨S', h1, h2, _⟩ := key S hS
  exact ⟨S', h1, h2⟩

/-- On the quarter period number `i` the cosine of the doubled top angle has the sign of the
parity of `i`. -/
theorem ro_sign (k : ℕ) (i : ℤ) (t : ℝ)
    (h1 : ((i : ℝ) - 1 / 2) / (2 : ℝ) ^ (k + 3) ≤ t)
    (h2 : t ≤ ((i : ℝ) + 1 / 2) / (2 : ℝ) ^ (k + 3)) :
    Real.cos (2 * (ro_a k * t)) =
        (-1 : ℝ) ^ i * Real.cos (Real.pi * (t * (2 : ℝ) ^ (k + 3) - (i : ℝ))) ∧
      0 ≤ Real.cos (Real.pi * (t * (2 : ℝ) ^ (k + 3) - (i : ℝ))) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (k + 3) := by positivity
  have hs1 : -(1 / 2 : ℝ) ≤ t * (2 : ℝ) ^ (k + 3) - (i : ℝ) := by
    rw [div_le_iff₀ hpow] at h1
    linarith
  have hs2 : t * (2 : ℝ) ^ (k + 3) - (i : ℝ) ≤ 1 / 2 := by
    rw [le_div_iff₀ hpow] at h2
    linarith
  have hpi := Real.pi_pos
  constructor
  · have h : 2 * (ro_a k * t) =
        Real.pi * (t * (2 : ℝ) ^ (k + 3) - (i : ℝ)) + (i : ℝ) * Real.pi := by
      unfold ro_a
      ring
    rw [h, Real.cos_add_int_mul_pi]
  · apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    · nlinarith
    · nlinarith

/-- At most three points of a level set on one quarter period. -/
theorem ro_piece (k : ℕ) (c : ℝ) (i : ℤ) (S : Finset ℝ)
    (hS : ∀ z ∈ S, ((i : ℝ) - 1 / 2) / (2 : ℝ) ^ (k + 3) ≤ z ∧
      z ≤ ((i : ℝ) + 1 / 2) / (2 : ℝ) ^ (k + 3) ∧ P (k + 1) z = c) :
    S.card ≤ 3 := by
  classical
  rcases Int.even_or_odd i with hev | hodd
  · have hne : ∀ t : ℝ, ((i : ℝ) - 1 / 2) / (2 : ℝ) ^ (k + 3) ≤ t →
        t ≤ ((i : ℝ) + 1 / 2) / (2 : ℝ) ^ (k + 3) → ro_P2 (k + 1) t ≠ 0 := by
      intro t h1 h2
      obtain ⟨he, hc⟩ := ro_sign k i t h1 h2
      apply ro_P2_ne
      rw [he, hev.neg_one_zpow, one_mul]
      exact hc
    obtain ⟨S1, hS1, hc1⟩ := ro_step (P (k + 1)) (ro_P1 (k + 1)) (ro_d0 (k + 1)) c _ _ S hS
    obtain ⟨S2, hS2, hc2⟩ :=
      ro_step (ro_P1 (k + 1)) (ro_P2 (k + 1)) (ro_d1 (k + 1)) 0 _ _ S1 hS1
    have hS2e : S2 = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨h1, h2, h3⟩ := hS2 z hz
      exact hne z h1 h2 h3
    rw [hS2e, Finset.card_empty] at hc2
    omega
  · have hne : ∀ t : ℝ, ((i : ℝ) - 1 / 2) / (2 : ℝ) ^ (k + 3) ≤ t →
        t ≤ ((i : ℝ) + 1 / 2) / (2 : ℝ) ^ (k + 3) → ro_P3 (k + 1) t ≠ 0 := by
      intro t h1 h2
      obtain ⟨he, hc⟩ := ro_sign k i t h1 h2
      apply ro_P3_ne
      rw [he, hodd.neg_one_zpow]
      linarith
    obtain ⟨S1, hS1, hc1⟩ := ro_step (P (k + 1)) (ro_P1 (k + 1)) (ro_d0 (k + 1)) c _ _ S hS
    obtain ⟨S2, hS2, hc2⟩ :=
      ro_step (ro_P1 (k + 1)) (ro_P2 (k + 1)) (ro_d1 (k + 1)) 0 _ _ S1 hS1
    obtain ⟨S3, hS3, hc3⟩ :=
      ro_step (ro_P2 (k + 1)) (ro_P3 (k + 1)) (ro_d2 (k + 1)) 0 _ _ S2 hS2
    have hS3e : S3 = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨h1, h2, h3⟩ := hS3 z hz
      exact hne z h1 h2 h3
    rw [hS3e, Finset.card_empty] at hc3
    omega

/-- A level set of the packet of length `m` has at most 15 points in an interval of length
`2 ^ (-m)`. -/
theorem rolle_count (m : ℕ) (hm : 1 ≤ m) (c x : ℝ) (S : Finset ℝ)
    (hS : ∀ z ∈ S, x ≤ z ∧ z ≤ x + 1 / (2 : ℝ) ^ m ∧ P m z = c) : S.card ≤ 15 := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (k + 3) := by positivity
  obtain ⟨idx, hidx⟩ : ∃ idx : ℝ → ℤ, ∀ z : ℝ, idx z = ⌊z * (2 : ℝ) ^ (k + 3) + 1 / 2⌋ :=
    ⟨_, fun _ => rfl⟩
  have hpiece : ∀ z : ℝ, ((idx z : ℝ) - 1 / 2) / (2 : ℝ) ^ (k + 3) ≤ z ∧
      z ≤ ((idx z : ℝ) + 1 / 2) / (2 : ℝ) ^ (k + 3) := by
    intro z
    have h1 := Int.floor_le (z * (2 : ℝ) ^ (k + 3) + 1 / 2)
    have h2 := Int.lt_floor_add_one (z * (2 : ℝ) ^ (k + 3) + 1 / 2)
    rw [hidx z]
    constructor
    · rw [div_le_iff₀ hpow]
      linarith
    · rw [le_div_iff₀ hpow]
      linarith
  have h4 : (2 : ℝ) ^ (k + 3) = 4 * (2 : ℝ) ^ (k + 1) := by ring
  have hp1 : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have h6 : 1 / (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 3) = 4 := by
    rw [h4]
    field_simp
  have hmaps : ∀ z ∈ S, idx z ∈ Finset.Icc (idx x) (idx x + 4) := by
    intro z hz
    obtain ⟨h1, h2, _⟩ := hS z hz
    rw [Finset.mem_Icc, hidx z, hidx x]
    constructor
    · apply Int.floor_le_floor
      have h7 := mul_le_mul_of_nonneg_right h1 hpow.le
      linarith
    · have h7 := mul_le_mul_of_nonneg_right h2 hpow.le
      rw [add_mul, h6] at h7
      have h3 : z * (2 : ℝ) ^ (k + 3) + 1 / 2 ≤
          (x * (2 : ℝ) ^ (k + 3) + 1 / 2) + ((4 : ℤ) : ℝ) := by
        push_cast
        linarith
      have h5 := Int.floor_le_floor h3
      rw [Int.floor_add_intCast] at h5
      exact h5
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ b ∈ Finset.Icc (idx x) (idx x + 4),
      (S.filter (fun z => idx z = b)).card ≤ 3 := by
    intro b _
    apply ro_piece k c b
    intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨hzS, hzb⟩ := hz
    have hp := hpiece z
    rw [hzb] at hp
    exact ⟨hp.1, hp.2, (hS z hzS).2.2⟩
  have h := Finset.sum_le_card_nsmul _ _ 3 hfib
  have hc : (Finset.Icc (idx x) (idx x + 4)).card = 5 := by
    have h5 : idx x + 4 + 1 - idx x = 5 := by ring
    rw [Int.card_Icc, h5]
    rfl
  rw [hc] at h
  simpa using h

end
end LongLag0b

namespace LongLag0b
noncomputable section

/-- The integral of a derivative over a set that is constant on the gaps of a finite set of
points is at most twice the sum of the primitive over the end points of the gaps inside the set. -/
theorem bd_generic (S : Set ℝ) (hSm : MeasurableSet S) (Z T : Finset ℝ) (h0 : (0 : ℝ) ∈ Z)
    (h1 : (1 : ℝ) ∈ Z) (hZ : ∀ z ∈ Z, 0 ≤ z ∧ z ≤ 1)
    (hgap : ∀ x ∈ Z, ∀ y ∈ Z, x < y → (∀ z ∈ Z, ¬ (x < z ∧ z < y)) →
      ((∀ t ∈ Set.Ioo x y, t ∈ S) ∧ x ∈ T ∧ y ∈ T) ∨ (∀ t ∈ Set.Ioo x y, t ∉ S))
    (G G' : ℝ → ℝ) (hG : ∀ t, HasDerivAt G (G' t) t) (hG' : Continuous G') :
    |∫ t in (0 : ℝ)..1, S.indicator G' t| ≤ 2 * ∑ z ∈ T, |G z| := by
  classical
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ → ℝ, ∀ z, g z = if z ∈ T then |G z| else 0 := ⟨_, fun _ => rfl⟩
  have hg0 : ∀ z, 0 ≤ g z := by
    intro z
    rw [hgdef z]
    split_ifs
    · exact abs_nonneg _
    · exact le_refl _
  -- one gap
  have hper : ∀ x ∈ Z, ∀ y ∈ Z, x < y → (∀ z ∈ Z, ¬ (x < z ∧ z < y)) →
      |∫ t in x..y, S.indicator G' t| ≤ g x + g y := by
    intro x hx y hy hxy hno
    rcases hgap x hx y hy hxy hno with ⟨hin, hxT, hyT⟩ | hout
    · have heq : (∫ t in x..y, S.indicator G' t) = ∫ t in x..y, G' t := by
        rw [intervalIntegral.integral_of_le hxy.le, intervalIntegral.integral_of_le hxy.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        exact Set.indicator_of_mem (hin t ht) G'
      have hgx : g x = |G x| := by
        rw [hgdef x]
        simp [hxT]
      have hgy : g y = |G y| := by
        rw [hgdef y]
        simp [hyT]
      rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t)
        (hG'.intervalIntegrable x y), hgx, hgy]
      have ha := le_abs_self (G x)
      have hb := neg_abs_le (G x)
      have hc := le_abs_self (G y)
      have hd := neg_abs_le (G y)
      rw [abs_le]
      constructor <;> linarith
    · have heq : (∫ t in x..y, S.indicator G' t) = 0 := by
        rw [intervalIntegral.integral_of_le hxy.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        have hz : Set.EqOn (S.indicator G') (fun _ => (0 : ℝ)) (Set.Ioo x y) :=
          fun t ht => Set.indicator_of_notMem (hout t ht) G'
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hz]
        simp
      rw [heq, abs_zero]
      exact add_nonneg (hg0 x) (hg0 y)
  -- the points in increasing order
  obtain ⟨k, hk⟩ : ∃ k, Z.card = k := ⟨_, rfl⟩
  have hk2 : 2 ≤ k := by
    rw [← hk]
    have hsub : ({0, 1} : Finset ℝ) ⊆ Z := by
      intro z hz
      rcases Finset.mem_insert.mp hz with h | h
      · rw [h]
        exact h0
      · rw [Finset.mem_singleton.mp h]
        exact h1
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair (by norm_num : (0 : ℝ) ≠ 1)] at h2
    exact h2
  obtain ⟨e, he⟩ : ∃ e : Fin k ↪o ℝ, e = Z.orderEmbOfFin hk := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ i, a i = if h : i < k then e ⟨i, h⟩ else 1 :=
    ⟨_, fun _ => rfl⟩
  have ha_lt : ∀ i (h : i < k), a i = e ⟨i, h⟩ := fun i h => by
    rw [ha i]
    simp [h]
  have hamem : ∀ i, i < k → a i ∈ Z := by
    intro i h
    rw [ha_lt i h, he]
    exact Finset.orderEmbOfFin_mem Z hk _
  have hamono : ∀ i j, i < j → j < k → a i < a j := by
    intro i j hij hj
    rw [ha_lt i (by omega), ha_lt j hj]
    exact e.strictMono hij
  have ha0 : a 0 = 0 := by
    rw [ha_lt 0 (by omega), he, Finset.orderEmbOfFin_zero hk (by omega)]
    apply le_antisymm
    · exact Finset.min'_le Z 0 h0
    · exact Finset.le_min' Z _ _ (fun z hz => (hZ z hz).1)
  have ha1 : a (k - 1) = 1 := by
    rw [ha_lt (k - 1) (by omega), he, Finset.orderEmbOfFin_last hk (by omega)]
    apply le_antisymm
    · exact Finset.max'_le Z _ _ (fun z hz => (hZ z hz).2)
    · exact Finset.le_max' Z 1 h1
  have hnone : ∀ i, i + 1 < k → ∀ z ∈ Z, ¬ (a i < z ∧ z < a (i + 1)) := by
    intro i hi z hz hzz
    obtain ⟨hz1, hz2⟩ := hzz
    have hzr : z ∈ Set.range (Z.orderEmbOfFin hk) := by
      rw [Finset.range_orderEmbOfFin]
      exact hz
    obtain ⟨j, hj⟩ := hzr
    rw [← he] at hj
    rw [ha_lt i (by omega), ← hj] at hz1
    rw [ha_lt (i + 1) hi, ← hj] at hz2
    have h3 : (⟨i, by omega⟩ : Fin k) < j := e.lt_iff_lt.mp hz1
    have h4 : j < (⟨i + 1, hi⟩ : Fin k) := e.lt_iff_lt.mp hz2
    have h5 : i < j.val := h3
    have h6 : j.val < i + 1 := h4
    omega
  have hsplit : (∫ t in (0 : ℝ)..1, S.indicator G' t) =
      ∑ i ∈ Finset.range (k - 1), ∫ t in (a i)..(a (i + 1)), S.indicator G' t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
      (f := S.indicator G') (a := a) (n := k - 1)
      (fun i _ => ind_integrable hSm hG' (a i) (a (i + 1)))
    rw [ha0, ha1] at h
    exact h.symm
  rw [hsplit]
  have hgi : ∀ i ∈ Finset.range (k - 1),
      |∫ t in (a i)..(a (i + 1)), S.indicator G' t| ≤ g (a i) + g (a (i + 1)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    exact hper (a i) (hamem i (by omega)) (a (i + 1)) (hamem (i + 1) (by omega))
      (hamono i (i + 1) (by omega) (by omega)) (hnone i (by omega))
  have hgT : ∀ (I : Finset ℕ) (b : ℕ → ℝ), (∀ i ∈ I, ∀ j ∈ I, b i = b j → i = j) →
      (∀ i ∈ I, b i ∈ Z) → ∑ i ∈ I, g (b i) ≤ ∑ z ∈ T, |G z| := by
    intro I b hinj hmem
    rw [← Finset.sum_image (f := g) hinj]
    have hsub : I.image b ⊆ Z := by
      intro z hz
      obtain ⟨i, hi, hiz⟩ := Finset.mem_image.mp hz
      rw [← hiz]
      exact hmem i hi
    have hs1 : (∑ z ∈ I.image b, g z) ≤ ∑ z ∈ Z, g z :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hg0 z)
    have hs2 : (∑ z ∈ Z, g z) = ∑ z ∈ Z.filter (fun z => z ∈ T), |G z| := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl (fun z _ => hgdef z)
    have hs3 : (∑ z ∈ Z.filter (fun z => z ∈ T), |G z|) ≤ ∑ z ∈ T, |G z| :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun z hz => (Finset.mem_filter.mp hz).2) (fun z _ _ => abs_nonneg _)
    linarith
  have hA : (∑ i ∈ Finset.range (k - 1), g (a i)) ≤ ∑ z ∈ T, |G z| := by
    apply hgT (Finset.range (k - 1)) a
    · intro i hi j hj hij
      rw [Finset.mem_range] at hi hj
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact absurd hij (ne_of_lt (hamono i j h (by omega)))
      · exact absurd hij.symm (ne_of_lt (hamono j i h (by omega)))
    · intro i hi
      rw [Finset.mem_range] at hi
      exact hamem i (by omega)
  have hB : (∑ i ∈ Finset.range (k - 1), g (a (i + 1))) ≤ ∑ z ∈ T, |G z| := by
    apply hgT (Finset.range (k - 1)) (fun i => a (i + 1))
    · intro i hi j hj hij
      rw [Finset.mem_range] at hi hj
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact absurd hij (ne_of_lt (hamono (i + 1) (j + 1) (by omega) (by omega)))
      · exact absurd hij.symm (ne_of_lt (hamono (j + 1) (i + 1) (by omega) (by omega)))
    · intro i hi
      rw [Finset.mem_range] at hi
      exact hamem (i + 1) (by omega)
  calc |∑ i ∈ Finset.range (k - 1), ∫ t in (a i)..(a (i + 1)), S.indicator G' t|
      ≤ ∑ i ∈ Finset.range (k - 1), |∫ t in (a i)..(a (i + 1)), S.indicator G' t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (k - 1), (g (a i) + g (a (i + 1))) := Finset.sum_le_sum hgi
    _ = (∑ i ∈ Finset.range (k - 1), g (a i)) + ∑ i ∈ Finset.range (k - 1), g (a (i + 1)) :=
        Finset.sum_add_distrib
    _ ≤ 2 * ∑ z ∈ T, |G z| := by linarith

/-- A level set of the packet in the unit interval is finite. -/
theorem bd_zero_fin (m : ℕ) (hm : 1 ≤ m) (c : ℝ) :
    {z : ℝ | 0 ≤ z ∧ z ≤ 1 ∧ P m z = c}.Finite := by
  classical
  by_contra hinf
  obtain ⟨F, hFsub, hFcard⟩ :=
    (Set.not_finite.mp hinf).exists_subset_card_eq (15 * (2 ^ m + 1) + 1)
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hmaps : ∀ z ∈ F, ⌊z * (2 : ℝ) ^ m⌋₊ ∈ Finset.range (2 ^ m + 1) := by
    intro z hz
    obtain ⟨hz0, hz1, _⟩ := hFsub hz
    rw [Finset.mem_range]
    have h1 : z * (2 : ℝ) ^ m ≤ ((2 ^ m : ℕ) : ℝ) := by
      push_cast
      nlinarith
    have h2 := Nat.floor_le_floor h1
    rw [Nat.floor_natCast] at h2
    omega
  have hfib : ∀ b ∈ Finset.range (2 ^ m + 1),
      (F.filter (fun z => ⌊z * (2 : ℝ) ^ m⌋₊ = b)).card ≤ 15 := by
    intro b _
    apply rolle_count m hm c ((b : ℝ) / (2 : ℝ) ^ m)
    intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨hzF, hzb⟩ := hz
    obtain ⟨hz0, hz1, hzc⟩ := hFsub hzF
    have h1 : (0 : ℝ) ≤ z * (2 : ℝ) ^ m := by positivity
    have h2 := Nat.floor_le h1
    have h3 := Nat.lt_floor_add_one (z * (2 : ℝ) ^ m)
    rw [hzb] at h2 h3
    refine ⟨?_, ?_, hzc⟩
    · rw [div_le_iff₀ hpow]
      exact h2
    · rw [← add_div, le_div_iff₀ hpow]
      exact h3.le
  have hc := Finset.card_eq_sum_card_fiberwise hmaps
  have h := Finset.sum_le_card_nsmul _ _ 15 hfib
  rw [Finset.card_range, smul_eq_mul] at h
  omega

/-- The denominators of the arcs are small against the cell length. -/
theorem bd_sep : ∃ N : ℕ, ∀ n ≥ N,
    ((Q n : ℕ) : ℝ) ^ 2 * (1 / (2 : ℝ) ^ L n + 2 * ((Q n : ℕ) : ℝ) / (n : ℝ)) < 1 := by
  have hlim := tendsto_pow_const_mul_const_pow_of_abs_lt_one 6 (r := (1 / 2 : ℝ))
    (by rw [abs_of_pos (by norm_num)]; norm_num)
  have hev := hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 5832))
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max (4 ^ (max L0 3)) 4, fun n hn => ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hLge : max L0 3 ≤ L n := gl_L_ge n _ (le_trans (le_max_left _ _) hn)
  have hL3 : 3 ≤ L n := le_trans (le_max_right _ _) hLge
  have hLL0 : L0 ≤ L n := le_trans (le_max_left _ _) hLge
  have hlimL := hL0 (L n) hLL0
  have hl3 : (3 : ℝ) ≤ (L n : ℝ) := by exact_mod_cast hL3
  have hpowL : (0 : ℝ) < (2 : ℝ) ^ L n := by positivity
  -- the denominator bound
  have hlog : Nat.log 2 (n + 2) < 2 * L n + 3 := by
    apply Nat.log_lt_of_lt_pow (by omega)
    have h1 := ctr_lt_four_pow n
    have h2 : (4 : ℕ) ^ (L n + 1) = 2 ^ (2 * L n + 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul,
        show 2 * (L n + 1) = 2 * L n + 2 by ring]
    have h3 : (2 : ℕ) ^ (2 * L n + 3) = 2 * 2 ^ (2 * L n + 2) := by ring
    have h4 : 2 ≤ 2 ^ (2 * L n + 2) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * L n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hQ : ((Q n : ℕ) : ℝ) ≤ (2 * (L n : ℝ) + 3) ^ 2 := by
    unfold Q
    have h1 : ((Nat.log 2 (n + 2) : ℕ) : ℝ) ≤ 2 * (L n : ℝ) + 3 := by
      have h2 : Nat.log 2 (n + 2) ≤ 2 * L n + 3 := hlog.le
      exact_mod_cast h2
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
  have hQ0 : (0 : ℝ) ≤ ((Q n : ℕ) : ℝ) := Nat.cast_nonneg _
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 2 * (L n : ℝ) + 3 := ⟨_, rfl⟩
  rw [← hy] at hQ
  have hy1 : (1 : ℝ) ≤ y := by rw [hy]; linarith
  have hy3 : y ≤ 3 * (L n : ℝ) := by rw [hy]; linarith
  have hy6 : y ^ 6 ≤ 729 * (L n : ℝ) ^ 6 := by
    have h := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ y) hy3 6
    have h2 : (3 * (L n : ℝ)) ^ 6 = 729 * (L n : ℝ) ^ 6 := by ring
    linarith
  -- y ^ 6 / 2 ^ L < 1 / 8
  have hkey : y ^ 6 < (2 : ℝ) ^ L n / 8 := by
    have h1 : (L n : ℝ) ^ 6 * (1 / 2 : ℝ) ^ L n < 1 / 5832 := hlimL
    have h2 : (1 / 2 : ℝ) ^ L n = 1 / (2 : ℝ) ^ L n := by
      rw [one_div, inv_pow, one_div]
    rw [h2, mul_one_div, div_lt_iff₀ hpowL] at h1
    linarith
  have hQ2 : ((Q n : ℕ) : ℝ) ^ 2 ≤ y ^ 4 := by
    have h := pow_le_pow_left₀ hQ0 hQ 2
    have h2 : (y ^ 2) ^ 2 = y ^ 4 := by ring
    linarith
  have hQ3 : ((Q n : ℕ) : ℝ) ^ 3 ≤ y ^ 6 := by
    have h := pow_le_pow_left₀ hQ0 hQ 3
    have h2 : (y ^ 2) ^ 3 = y ^ 6 := by ring
    linarith
  have hy46 : y ^ 4 ≤ y ^ 6 := pow_le_pow_right₀ hy1 (by norm_num)
  have hn4L : (4 : ℝ) ^ L n ≤ (n : ℝ) := by exact_mod_cast gl_pow_le n hn4
  have h42 : (4 : ℝ) ^ L n = (2 : ℝ) ^ L n * (2 : ℝ) ^ L n := by
    rw [← mul_pow]
    norm_num
  have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ L n := one_le_pow₀ (by norm_num)
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    linarith
  -- first term
  have ht1 : ((Q n : ℕ) : ℝ) ^ 2 * (1 / (2 : ℝ) ^ L n) < 1 / 8 := by
    rw [mul_one_div, div_lt_iff₀ hpowL]
    linarith
  -- second term
  have ht2 : ((Q n : ℕ) : ℝ) ^ 2 * (2 * ((Q n : ℕ) : ℝ) / (n : ℝ)) < 1 / 4 := by
    have h1 : ((Q n : ℕ) : ℝ) ^ 2 * (2 * ((Q n : ℕ) : ℝ) / (n : ℝ)) =
        2 * ((Q n : ℕ) : ℝ) ^ 3 / (n : ℝ) := by ring
    rw [h1, div_lt_iff₀ hnpos]
    nlinarith
  have hsum : ((Q n : ℕ) : ℝ) ^ 2 * (1 / (2 : ℝ) ^ L n + 2 * ((Q n : ℕ) : ℝ) / (n : ℝ)) =
      ((Q n : ℕ) : ℝ) ^ 2 * (1 / (2 : ℝ) ^ L n) +
        ((Q n : ℕ) : ℝ) ^ 2 * (2 * ((Q n : ℕ) : ℝ) / (n : ℝ)) := by ring
  rw [hsum]
  linarith

/-- Two different reduced fractions with denominators up to `Qn` are at least `1 / Qn ^ 2` apart. -/
theorem bd_frac_sep (q a q' a' Qn : ℕ) (hq : 1 ≤ q) (hqQ : q ≤ Qn) (hq' : 1 ≤ q') (hqQ' : q' ≤ Qn)
    (hcop : a.Coprime q) (hcop' : a'.Coprime q') (hne : ¬ (q = q' ∧ a = a')) :
    1 / ((Qn : ℕ) : ℝ) ^ 2 ≤ |(a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ)| := by
  have hcross : a * q' ≠ a' * q := by
    intro h
    have h1 : q ∣ q' := by
      apply Nat.Coprime.dvd_of_dvd_mul_left hcop.symm
      exact ⟨a', by rw [h, mul_comm]⟩
    have h2 : q' ∣ q := by
      apply Nat.Coprime.dvd_of_dvd_mul_left hcop'.symm
      exact ⟨a, by rw [← h, mul_comm]⟩
    have h3 : q = q' := Nat.dvd_antisymm h1 h2
    rw [← h3] at h
    have h4 : a = a' := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) h
    exact hne ⟨h3, h4⟩
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqR' : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'
  have hQR : (0 : ℝ) < ((Qn : ℕ) : ℝ) := by
    have : 1 ≤ Qn := le_trans hq hqQ
    exact_mod_cast this
  have hint : (1 : ℝ) ≤ |(a : ℝ) * (q' : ℝ) - (a' : ℝ) * (q : ℝ)| := by
    have h1 : ((a * q' : ℕ) : ℤ) - ((a' * q : ℕ) : ℤ) ≠ 0 := by
      intro h
      apply hcross
      have h2 : ((a * q' : ℕ) : ℤ) = ((a' * q : ℕ) : ℤ) := by linarith
      exact_mod_cast h2
    have h2 : (1 : ℤ) ≤ |((a * q' : ℕ) : ℤ) - ((a' * q : ℕ) : ℤ)| := Int.one_le_abs h1
    have h3 : ((1 : ℤ) : ℝ) ≤ ((|((a * q' : ℕ) : ℤ) - ((a' * q : ℕ) : ℤ)| : ℤ) : ℝ) := by
      exact_mod_cast h2
    push_cast at h3
    exact h3
  have hdiff : (a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ) =
      ((a : ℝ) * (q' : ℝ) - (a' : ℝ) * (q : ℝ)) / ((q : ℝ) * (q' : ℝ)) := by
    field_simp
  rw [hdiff, abs_div, abs_of_pos (mul_pos hqR hqR')]
  have hqq : (q : ℝ) * (q' : ℝ) ≤ ((Qn : ℕ) : ℝ) ^ 2 := by
    have h1 : (q : ℝ) ≤ ((Qn : ℕ) : ℝ) := by exact_mod_cast hqQ
    have h2 : (q' : ℝ) ≤ ((Qn : ℕ) : ℝ) := by exact_mod_cast hqQ'
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (mul_pos hqR hqR')]
  nlinarith [abs_nonneg ((a : ℝ) * (q' : ℝ) - (a' : ℝ) * (q : ℝ))]

end
end LongLag0b
namespace LongLag0b
noncomputable section

open Classical in
/-- The end points of the arcs. -/
def bd_E (n : ℕ) : Finset ℝ :=
  (Finset.Icc 1 (Q n)).biUnion (fun q =>
    ((Finset.range (q + 1)).filter (fun a => a.Coprime q)).biUnion (fun a =>
      {(a : ℝ) / (q : ℝ) - ((Q n : ℕ) : ℝ) / ((q : ℝ) * (n : ℝ)),
        (a : ℝ) / (q : ℝ) + ((Q n : ℕ) : ℝ) / ((q : ℝ) * (n : ℝ))}))

theorem bd_mem_E {n : ℕ} {e : ℝ} : e ∈ bd_E n ↔ ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧
    a.Coprime q ∧ (e = (a : ℝ) / (q : ℝ) - ((Q n : ℕ) : ℝ) / ((q : ℝ) * (n : ℝ)) ∨
      e = (a : ℝ) / (q : ℝ) + ((Q n : ℕ) : ℝ) / ((q : ℝ) * (n : ℝ))) := by
  classical
  unfold bd_E
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨q, ⟨hq1, hq2⟩, a, ⟨ha, hc⟩, he⟩
    exact ⟨q, a, hq1, hq2, by omega, hc, he⟩
  · rintro ⟨q, a, hq1, hq2, ha, hc, he⟩
    exact ⟨q, ⟨hq1, hq2⟩, a, ⟨by omega, hc⟩, he⟩

/-- The mask is a finite union of intervals: the integral of a derivative over the mask is a sum
over finitely many active boundary points, at most 17 in each window of the length of a cell. -/
theorem boundary_set : ∃ N : ℕ, ∀ n ≥ N, ∃ T : Finset ℝ, good n T ∧
    ∀ (G G' : ℝ → ℝ), (∀ t, HasDerivAt G (G' t) t) → Continuous G' →
      |∫ t in (0 : ℝ)..1, (B n).indicator G' t| ≤ 2 * ∑ z ∈ T, |G z| := by
  classical
  obtain ⟨N0, hsep⟩ := bd_sep
  refine ⟨max N0 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hsepn := hsep n (le_trans (le_max_left _ _) hn)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hm : 1 ≤ L n := L_pos n
  have hmR : (0 : ℝ) < (L n : ℝ) := by exact_mod_cast hm
  have hQ1 : 1 ≤ Q n := by
    unfold Q
    have h : 1 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
    exact Nat.one_le_pow _ _ h
  have hQR : (1 : ℝ) ≤ ((Q n : ℕ) : ℝ) := by exact_mod_cast hQ1
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (L n : ℝ) / 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ, ∀ q, r q = ((Q n : ℕ) : ℝ) / ((q : ℝ) * (n : ℝ)) :=
    ⟨_, fun _ => rfl⟩
  have hfin := bd_zero_fin (L n) hm c
  obtain ⟨Zz, hZz⟩ : ∃ Zz : Finset ℝ, ∀ z, z ∈ Zz ↔ (0 ≤ z ∧ z ≤ 1 ∧ P (L n) z = c) :=
    ⟨hfin.toFinset, fun z => by
      rw [Set.Finite.mem_toFinset]
      exact Iff.rfl⟩
  obtain ⟨Z, hZdef⟩ : ∃ Z : Finset ℝ,
      Z = insert 0 (insert 1 ((Zz ∪ bd_E n).filter (fun z => 0 ≤ z ∧ z ≤ 1))) := ⟨_, rfl⟩
  have hZmem : ∀ z, z ∈ Z ↔ z = 0 ∨ z = 1 ∨ ((z ∈ Zz ∨ z ∈ bd_E n) ∧ 0 ≤ z ∧ z ≤ 1) := by
    intro z
    rw [hZdef]
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_union]
  obtain ⟨T, hTdef⟩ : ∃ T : Finset ℝ, T = Z.filter (fun z => act n z) := ⟨_, rfl⟩
  have hTmem : ∀ z, z ∈ T ↔ z ∈ Z ∧ act n z := by
    intro z
    rw [hTdef, Finset.mem_filter]
  have hZ01 : ∀ z ∈ Z, 0 ≤ z ∧ z ≤ 1 := by
    intro z hz
    rcases (hZmem z).mp hz with h | h | h
    · rw [h]
      norm_num
    · rw [h]
      norm_num
    · exact h.2
  have hZ0 : (0 : ℝ) ∈ Z := (hZmem 0).mpr (Or.inl rfl)
  have hZ1 : (1 : ℝ) ∈ Z := (hZmem 1).mpr (Or.inr (Or.inl rfl))
  -- membership in the mask
  have hBmem : ∀ t : ℝ, t ∈ B n ↔ (t ∉ arcs n ∧ c < P (L n) t) := by
    intro t
    have h0 : t ∈ B n ↔ (t ∉ arcs n ∧ (1 / 2 : ℝ) < P (L n) t / ((L n : ℕ) : ℝ)) := Iff.rfl
    rw [h0, lt_div_iff₀ hmR, hc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by linarith⟩
  have harcmem : ∀ t : ℝ, t ∈ arcs n ↔ ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ a.Coprime q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ r q := by
    intro t
    have h0 : t ∈ arcs n ↔ ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ a.Coprime q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ ((Q n : ℕ) : ℝ) / ((q : ℝ) * (n : ℝ)) := Iff.rfl
    rw [h0]
    constructor
    · rintro ⟨q, a, h1, h2, h3, h4, h5⟩
      exact ⟨q, a, h1, h2, h3, h4, by rw [hr q]; exact h5⟩
    · rintro ⟨q, a, h1, h2, h3, h4, h5⟩
      exact ⟨q, a, h1, h2, h3, h4, by rw [← hr q]; exact h5⟩
  -- the gaps
  have hgap : ∀ x ∈ Z, ∀ y ∈ Z, x < y → (∀ z ∈ Z, ¬ (x < z ∧ z < y)) →
      ((∀ t ∈ Set.Ioo x y, t ∈ B n) ∧ x ∈ T ∧ y ∈ T) ∨ (∀ t ∈ Set.Ioo x y, t ∉ B n) := by
    intro x hx y hy hxy hno
    have hx01 := hZ01 x hx
    have hy01 := hZ01 y hy
    have hz1 : ∀ t ∈ Set.Ioo x y, P (L n) t ≠ c := by
      intro t ht heq
      have htZ : t ∈ Z := (hZmem t).mpr (Or.inr (Or.inr
        ⟨Or.inl ((hZz t).mpr ⟨by linarith [ht.1], by linarith [ht.2], heq⟩),
          by linarith [ht.1], by linarith [ht.2]⟩))
      exact hno t htZ ⟨ht.1, ht.2⟩
    have hz2 : ∀ t ∈ Set.Ioo x y, t ∉ bd_E n := by
      intro t ht hE
      have htZ : t ∈ Z := (hZmem t).mpr (Or.inr (Or.inr
        ⟨Or.inr hE, by linarith [ht.1], by linarith [ht.2]⟩))
      exact hno t htZ ⟨ht.1, ht.2⟩
    have hsign : ∀ t ∈ Set.Ioo x y, ∀ s ∈ Set.Ioo x y, c < P (L n) t → c < P (L n) s := by
      intro t ht s hs htc
      by_contra hsc
      have hsc' : P (L n) s ≤ c := not_lt.mp hsc
      have hcont : ContinuousOn (P (L n)) (Set.uIcc t s) := (P_continuous (L n)).continuousOn
      have hmemc : c ∈ Set.uIcc (P (L n) t) (P (L n) s) := by
        rw [Set.mem_uIcc]
        right
        exact ⟨hsc', htc.le⟩
      obtain ⟨u, hu, huc⟩ := intermediate_value_uIcc hcont hmemc
      have huI : u ∈ Set.Ioo x y := by
        rw [Set.mem_uIcc] at hu
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨lt_of_lt_of_le ht.1 h1, lt_of_le_of_lt h2 hs.2⟩
        · exact ⟨lt_of_lt_of_le hs.1 h1, lt_of_le_of_lt h2 ht.2⟩
      exact hz1 u huI huc
    have harc : ∀ q a : ℕ, 1 ≤ q → q ≤ Q n → a ≤ q → a.Coprime q →
        ∀ t ∈ Set.Ioo x y, ∀ s ∈ Set.Ioo x y,
          |t - (a : ℝ) / (q : ℝ)| ≤ r q → |s - (a : ℝ) / (q : ℝ)| ≤ r q := by
      intro q a hq1 hq2 haq hcop t ht s hs htr
      by_contra hsr
      have hsr' : r q < |s - (a : ℝ) / (q : ℝ)| := not_le.mp hsr
      have he1 : (a : ℝ) / (q : ℝ) - r q ∈ bd_E n :=
        bd_mem_E.mpr ⟨q, a, hq1, hq2, haq, hcop, Or.inl (by rw [hr q])⟩
      have he2 : (a : ℝ) / (q : ℝ) + r q ∈ bd_E n :=
        bd_mem_E.mpr ⟨q, a, hq1, hq2, haq, hcop, Or.inr (by rw [hr q])⟩
      rw [abs_le] at htr
      rcases lt_abs.mp hsr' with h | h
      · exact hz2 ((a : ℝ) / (q : ℝ) + r q)
          ⟨by linarith [ht.1, htr.2], by linarith [hs.2]⟩ he2
      · exact hz2 ((a : ℝ) / (q : ℝ) - r q)
          ⟨by linarith [hs.1], by linarith [ht.2, htr.1]⟩ he1
    by_cases hB : ∃ t ∈ Set.Ioo x y, t ∈ B n
    · left
      obtain ⟨t0, ht0, ht0B⟩ := hB
      obtain ⟨ht0a, ht0c⟩ := (hBmem t0).mp ht0B
      have hallc : ∀ s ∈ Set.Ioo x y, c < P (L n) s := fun s hs => hsign t0 ht0 s hs ht0c
      have halla : ∀ s ∈ Set.Ioo x y, ∀ q a : ℕ, 1 ≤ q → q ≤ Q n → a ≤ q → a.Coprime q →
          r q < |s - (a : ℝ) / (q : ℝ)| := by
        intro s hs q a hq1 hq2 haq hcop
        by_contra hle
        have hle' := not_lt.mp hle
        have h0 := harc q a hq1 hq2 haq hcop s hs t0 ht0 hle'
        exact ht0a ((harcmem t0).mpr ⟨q, a, hq1, hq2, haq, hcop, h0⟩)
      have hallB : ∀ s ∈ Set.Ioo x y, s ∈ B n := by
        intro s hs
        rw [hBmem]
        refine ⟨?_, hallc s hs⟩
        intro hsa
        obtain ⟨q, a, hq1, hq2, haq, hcop, hle⟩ := (harcmem s).mp hsa
        have h := halla s hs q a hq1 hq2 haq hcop
        linarith
      have hclos : closure (Set.Ioo x y) = Set.Icc x y := closure_Ioo (ne_of_lt hxy)
      have hact : ∀ z ∈ Set.Icc x y, act n z := by
        intro z hz
        rw [← hclos] at hz
        constructor
        · have hcl : IsClosed {s : ℝ | (L n : ℝ) / 2 ≤ P (L n) s} :=
            isClosed_le continuous_const (P_continuous (L n))
          have hsub : Set.Ioo x y ⊆ {s : ℝ | (L n : ℝ) / 2 ≤ P (L n) s} := by
            intro s hs
            have h := hallc s hs
            rw [hc] at h
            exact h.le
          exact closure_minimal hsub hcl hz
        · intro q a hq1 hq2 haq hcop
          have hcl : IsClosed {s : ℝ | ((Q n : ℕ) : ℝ) / ((q : ℝ) * (n : ℝ)) ≤
              |s - (a : ℝ) / (q : ℝ)|} :=
            isClosed_le continuous_const
              (continuous_abs.comp (continuous_id.sub continuous_const))
          have hsub : Set.Ioo x y ⊆ {s : ℝ | ((Q n : ℕ) : ℝ) / ((q : ℝ) * (n : ℝ)) ≤
              |s - (a : ℝ) / (q : ℝ)|} := by
            intro s hs
            have h := halla s hs q a hq1 hq2 haq hcop
            rw [hr q] at h
            exact h.le
          exact closure_minimal hsub hcl hz
      exact ⟨hallB, (hTmem x).mpr ⟨hx, hact x ⟨le_refl x, hxy.le⟩⟩,
        (hTmem y).mpr ⟨hy, hact y ⟨hxy.le, le_refl y⟩⟩⟩
    · right
      intro t ht htB
      exact hB ⟨t, ht, htB⟩
  -- the active points are inside the open unit interval
  have hTpos : ∀ z ∈ T, 0 < z ∧ z < 1 ∧ act n z := by
    intro z hz
    obtain ⟨hzZ, hact⟩ := (hTmem z).mp hz
    obtain ⟨hz0, hz1⟩ := hZ01 z hzZ
    have hpos : (0 : ℝ) < ((Q n : ℕ) : ℝ) / (((1 : ℕ) : ℝ) * (n : ℝ)) := by
      apply div_pos (by linarith)
      push_cast
      linarith
    have h0 := hact.2 1 0 le_rfl hQ1 (Nat.zero_le 1) (Nat.coprime_one_right 0)
    have h1 := hact.2 1 1 le_rfl hQ1 le_rfl (Nat.coprime_one_right 1)
    have e0 : z - ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = z := by
      push_cast
      ring
    have e1 : z - ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = z - 1 := by
      push_cast
      ring
    rw [e0] at h0
    rw [e1] at h1
    refine ⟨?_, ?_, hact⟩
    · rcases hz0.lt_or_eq with h | h
      · exact h
      · exfalso
        rw [← h, abs_zero] at h0
        linarith
    · rcases hz1.lt_or_eq with h | h
      · exact h
      · exfalso
        rw [h, sub_self, abs_zero] at h1
        linarith
  -- radii
  have hrq : ∀ q : ℕ, 1 ≤ q → 0 ≤ r q ∧ r q ≤ ((Q n : ℕ) : ℝ) / (n : ℝ) := by
    intro q hq
    have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    rw [hr q]
    constructor
    · positivity
    · apply div_le_div_of_nonneg_left (by linarith) hnR
      nlinarith
  -- the windows
  have hwin : ∀ x0 : ℝ, (win n T x0).card ≤ 17 := by
    intro x0
    obtain ⟨W, hW⟩ : ∃ W : Finset ℝ, W = win n T x0 := ⟨_, rfl⟩
    rw [← hW]
    have hWmem : ∀ z ∈ W, z ∈ T ∧ x0 ≤ z ∧ z ≤ x0 + 1 / (2 : ℝ) ^ L n := by
      intro z hz
      rw [hW] at hz
      exact mem_win.mp hz
    have hsub : W ⊆ (W.filter (fun z => z ∈ Zz)) ∪ (W.filter (fun z => z ∈ bd_E n)) := by
      intro z hz
      obtain ⟨hzT, _, _⟩ := hWmem z hz
      obtain ⟨hz0, hz1, _⟩ := hTpos z hzT
      have hzZ := ((hTmem z).mp hzT).1
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases (hZmem z).mp hzZ with h | h | h
      · exact absurd h (ne_of_gt hz0)
      · exact absurd h (ne_of_lt hz1)
      · rcases h.1 with h' | h'
        · exact Or.inl ⟨hz, h'⟩
        · exact Or.inr ⟨hz, h'⟩
    have hc1 : (W.filter (fun z => z ∈ Zz)).card ≤ 15 := by
      apply rolle_count (L n) hm c x0
      intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨_, h1, h2⟩ := hWmem z hz.1
      exact ⟨h1, h2, ((hZz z).mp hz.2).2.2⟩
    have hc2 : (W.filter (fun z => z ∈ bd_E n)).card ≤ 2 := by
      obtain ⟨F, hF⟩ : ∃ F : Finset ℝ, F = W.filter (fun z => z ∈ bd_E n) := ⟨_, rfl⟩
      rw [← hF]
      rcases F.eq_empty_or_nonempty with he | hne
      · rw [he]
        simp
      · obtain ⟨e0, he0⟩ := hne
        have he0' : e0 ∈ W ∧ e0 ∈ bd_E n := by
          rw [hF] at he0
          exact Finset.mem_filter.mp he0
        obtain ⟨q0, a0, hq01, hq02, haq0, hcop0, hpm0⟩ := bd_mem_E.mp he0'.2
        rw [← hr q0] at hpm0
        have hsubF : F ⊆ {(a0 : ℝ) / (q0 : ℝ) - r q0, (a0 : ℝ) / (q0 : ℝ) + r q0} := by
          intro e he
          have he' : e ∈ W ∧ e ∈ bd_E n := by
            rw [hF] at he
            exact Finset.mem_filter.mp he
          obtain ⟨q, a, hq1, hq2, haq, hcop, hpm⟩ := bd_mem_E.mp he'.2
          rw [← hr q] at hpm
          by_cases hsame : q = q0 ∧ a = a0
          · obtain ⟨hq, ha⟩ := hsame
            rw [Finset.mem_insert, Finset.mem_singleton]
            rw [hq, ha] at hpm
            exact hpm
          · exfalso
            have hfs := bd_frac_sep q a q0 a0 (Q n) hq1 hq2 hq01 hq02 hcop hcop0 hsame
            obtain ⟨_, hw1, hw2⟩ := hWmem e he'.1
            obtain ⟨_, hw01, hw02⟩ := hWmem e0 he0'.1
            have h1 := hrq q hq1
            have h2 := hrq q0 hq01
            have hcc : |(a : ℝ) / (q : ℝ) - (a0 : ℝ) / (q0 : ℝ)| ≤
                1 / (2 : ℝ) ^ L n + 2 * ((Q n : ℕ) : ℝ) / (n : ℝ) := by
              have h3 : 2 * ((Q n : ℕ) : ℝ) / (n : ℝ) =
                  ((Q n : ℕ) : ℝ) / (n : ℝ) + ((Q n : ℕ) : ℝ) / (n : ℝ) := by ring
              rw [h3, abs_le]
              rcases hpm with h | h <;> rcases hpm0 with h' | h' <;>
                constructor <;> linarith
            have hQ2 : (0 : ℝ) < ((Q n : ℕ) : ℝ) ^ 2 := by positivity
            have h4 : 1 / ((Q n : ℕ) : ℝ) ^ 2 ≤
                1 / (2 : ℝ) ^ L n + 2 * ((Q n : ℕ) : ℝ) / (n : ℝ) := le_trans hfs hcc
            rw [div_le_iff₀ hQ2] at h4
            linarith
        calc F.card ≤ ({(a0 : ℝ) / (q0 : ℝ) - r q0, (a0 : ℝ) / (q0 : ℝ) + r q0} :
              Finset ℝ).card := Finset.card_le_card hsubF
          _ ≤ 2 := Finset.card_le_two
    calc W.card ≤ ((W.filter (fun z => z ∈ Zz)) ∪ (W.filter (fun z => z ∈ bd_E n))).card :=
          Finset.card_le_card hsub
      _ ≤ (W.filter (fun z => z ∈ Zz)).card + (W.filter (fun z => z ∈ bd_E n)).card :=
          Finset.card_union_le _ _
      _ ≤ 17 := by omega
  refine ⟨T, ⟨hTpos, hwin⟩, fun G G' hG hG' => ?_⟩
  exact bd_generic (B n) (measurable_B n) Z T hZ0 hZ1 hZ01 hgap G G' hG hG'

end
end LongLag0b

namespace LongLag0b
noncomputable section

/-- The numerical inequality behind the base `8 / 9`. -/
theorem cb_num : Real.cosh (1 / 2 : ℝ) * Real.exp (-(1 / 4 : ℝ)) ≤ 8 / 9 := by
  have h1 : Real.cosh (1 / 2 : ℝ) ≤ Real.exp ((1 / 2 : ℝ) ^ 2 / 2) := Real.cosh_le_exp_half_sq _
  have h2 : Real.cosh (1 / 2 : ℝ) * Real.exp (-(1 / 4 : ℝ)) ≤
      Real.exp ((1 / 2 : ℝ) ^ 2 / 2) * Real.exp (-(1 / 4 : ℝ)) :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have h3 : Real.exp ((1 / 2 : ℝ) ^ 2 / 2) * Real.exp (-(1 / 4 : ℝ)) =
      Real.exp (-(1 / 8 : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    norm_num
  have h4 : (9 / 8 : ℝ) ≤ Real.exp (1 / 8 : ℝ) := by
    have h := Real.add_one_le_exp (1 / 8 : ℝ)
    linarith
  have h5 : Real.exp (-(1 / 8 : ℝ)) ≤ 8 / 9 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have h6 : ((8 / 9 : ℝ))⁻¹ = 9 / 8 := by norm_num
    rw [h6]
    exact h4
  linarith

/-- Hit cells at threshold one half minus one. -/
theorem cb_hit (m : ℕ) :
    ((hit m ((m : ℝ) / 2 - 1)).card : ℝ) ≤ Real.exp 7 * ((2 : ℝ) ^ m * (8 / 9 : ℝ) ^ m) := by
  have h1 := hit_exp m ((m : ℝ) / 2 - 1) (1 / 2) (by norm_num)
  have e : Real.exp ((1 / 2 : ℝ) * (13 - ((m : ℝ) / 2 - 1))) =
      Real.exp 7 * Real.exp (-(1 / 4 : ℝ)) ^ m := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [e] at h1
  have hbase : (0 : ℝ) ≤ Real.cosh (1 / 2 : ℝ) * Real.exp (-(1 / 4 : ℝ)) :=
    mul_nonneg (Real.cosh_pos _).le (Real.exp_pos _).le
  have h2 : (Real.cosh (1 / 2 : ℝ) * Real.exp (-(1 / 4 : ℝ))) ^ m ≤ (8 / 9 : ℝ) ^ m :=
    pow_le_pow_left₀ hbase cb_num m
  calc ((hit m ((m : ℝ) / 2 - 1)).card : ℝ)
      ≤ (2 : ℝ) ^ m * (Real.exp 7 * Real.exp (-(1 / 4 : ℝ)) ^ m * Real.cosh (1 / 2) ^ m) := h1
    _ = Real.exp 7 *
          ((2 : ℝ) ^ m * (Real.cosh (1 / 2 : ℝ) * Real.exp (-(1 / 4 : ℝ))) ^ m) := by
        rw [mul_pow]
        ring
    _ ≤ Real.exp 7 * ((2 : ℝ) ^ m * (8 / 9 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity))
          (Real.exp_pos _).le

/-- Every point of a good set lies in a hit cell at threshold one half minus one. -/
theorem cb_maps (n : ℕ) (T : Finset ℝ) (hT : good n T) (z : ℝ) (hz : z ∈ T) :
    ⌊z * (2 : ℝ) ^ L n⌋₊ ∈ hit (L n) ((L n : ℝ) / 2 - 1) := by
  have hT' : (∀ z ∈ T, 0 < z ∧ z < 1 ∧ act n z) ∧ ∀ x : ℝ, (win n T x).card ≤ 17 := hT
  obtain ⟨hz0, hz1, hact⟩ := hT'.1 z hz
  have hact' : (L n : ℝ) / 2 ≤ P (L n) z ∧ ∀ q a : ℕ, 1 ≤ q → q ≤ Q n → a ≤ q → a.Coprime q →
      ((Q n : ℕ) : ℝ) / ((q : ℝ) * (n : ℝ)) ≤ |z - (a : ℝ) / (q : ℝ)| := hact
  have hP : (L n : ℝ) / 2 ≤ P (L n) z := hact'.1
  have hpow : (0 : ℝ) < (2 : ℝ) ^ L n := by positivity
  have hzn : 0 ≤ z * (2 : ℝ) ^ L n := mul_nonneg hz0.le hpow.le
  rw [mem_hit]
  refine ⟨?_, z, ?_, by linarith⟩
  · have h2 : z * (2 : ℝ) ^ L n < ((2 ^ L n : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      calc z * (2 : ℝ) ^ L n < 1 * (2 : ℝ) ^ L n := mul_lt_mul_of_pos_right hz1 hpow
        _ = (2 : ℝ) ^ L n := one_mul _
    exact (Nat.floor_lt hzn).mpr h2
  · rw [mem_J]
    constructor
    · rw [div_le_iff₀ hpow]
      exact Nat.floor_le hzn
    · rw [le_div_iff₀ hpow]
      exact (Nat.lt_floor_add_one _).le

/-- The points of a good set in one cell lie in one window. -/
theorem cb_fibre (n : ℕ) (T : Finset ℝ) (hT : good n T) (k : ℕ) (S : Finset ℝ)
    (hS : ∀ z ∈ S, z ∈ T ∧ ⌊z * (2 : ℝ) ^ L n⌋₊ = k) : S.card ≤ 17 := by
  have hT' : (∀ z ∈ T, 0 < z ∧ z < 1 ∧ act n z) ∧ ∀ x : ℝ, (win n T x).card ≤ 17 := hT
  have hpow : (0 : ℝ) < (2 : ℝ) ^ L n := by positivity
  have hsub : S ⊆ win n T ((k : ℝ) / (2 : ℝ) ^ L n) := by
    intro z hz
    obtain ⟨hzT, hzk⟩ := hS z hz
    have hz0 : 0 ≤ z * (2 : ℝ) ^ L n := mul_nonneg (hT'.1 z hzT).1.le hpow.le
    have h1 : (k : ℝ) ≤ z * (2 : ℝ) ^ L n := by
      rw [← hzk]
      exact Nat.floor_le hz0
    have h2 : z * (2 : ℝ) ^ L n < (k : ℝ) + 1 := by
      rw [← hzk]
      exact Nat.lt_floor_add_one _
    rw [mem_win]
    refine ⟨hzT, (div_le_iff₀ hpow).mpr h1, ?_⟩
    have e : (k : ℝ) / (2 : ℝ) ^ L n + 1 / (2 : ℝ) ^ L n = ((k : ℝ) + 1) / (2 : ℝ) ^ L n := by
      ring
    rw [e, le_div_iff₀ hpow]
    exact h2.le
  exact le_trans (Finset.card_le_card hsub) (hT'.2 _)

/-- A good set has at most 17 points for each hit cell at threshold one half minus one. -/
theorem cb_card (n : ℕ) (T : Finset ℝ) (hT : good n T) :
    (T.card : ℝ) ≤ 17 * ((hit (L n) ((L n : ℝ) / 2 - 1)).card : ℝ) := by
  have h1 : T.card ≤ 17 * (Finset.image (fun z : ℝ => ⌊z * (2 : ℝ) ^ L n⌋₊) T).card :=
    Finset.card_le_mul_card_image (f := fun z : ℝ => ⌊z * (2 : ℝ) ^ L n⌋₊) T 17
      (fun k _ => cb_fibre n T hT k _ (fun z hz => Finset.mem_filter.mp hz))
  have h2 : (Finset.image (fun z : ℝ => ⌊z * (2 : ℝ) ^ L n⌋₊) T).card ≤
      (hit (L n) ((L n : ℝ) / 2 - 1)).card := by
    apply Finset.card_le_card
    intro k hk
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hk
    exact cb_maps n T hT z hz
  have h3 : T.card ≤ 17 * (hit (L n) ((L n : ℝ) / 2 - 1)).card :=
    le_trans h1 (Nat.mul_le_mul_left _ h2)
  exact_mod_cast h3

/-- The active boundary points are fewer than the square root by a power. -/
theorem card_bound (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∀ T : Finset ℝ, good n T →
    (T.card : ℝ) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 6 ≤ ε * (n : ℝ) := by
  have habs : |(8 / 9 : ℝ)| < 1 := by
    rw [abs_of_pos (by norm_num)]
    norm_num
  have hlim := tendsto_pow_const_mul_const_pow_of_abs_lt_one 6 habs
  have hE : (0 : ℝ) < Real.exp 7 := Real.exp_pos 7
  have hδ : (0 : ℝ) < ε / (139264 * Real.exp 7) := by positivity
  have hev := hlim.eventually (gt_mem_nhds hδ)
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max 4 (4 ^ L0), fun n hn T hT => ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hnL : 4 ^ L0 ≤ n := le_trans (le_max_right _ _) hn
  have hLge : L0 ≤ L n := gl_L_ge n L0 hnL
  have hsmall : ((L n : ℕ) : ℝ) ^ 6 * (8 / 9 : ℝ) ^ (L n) < ε / (139264 * Real.exp 7) :=
    hL0 (L n) hLge
  have hsmall' : ((L n : ℕ) : ℝ) ^ 6 * (8 / 9 : ℝ) ^ (L n) * (139264 * Real.exp 7) < ε :=
    (lt_div_iff₀ (by positivity)).mp hsmall
  have hl1 : (1 : ℝ) ≤ ((L n : ℕ) : ℝ) := by exact_mod_cast L_pos n
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hlog : Real.log (n : ℝ) ≤ 2 * (L n : ℝ) + 2 := gl_log_le n hn4
  have hlog6 : Real.log (n : ℝ) ^ 6 ≤ 4096 * ((L n : ℕ) : ℝ) ^ 6 := by
    calc Real.log (n : ℝ) ^ 6 ≤ (4 * ((L n : ℕ) : ℝ)) ^ 6 :=
          pow_le_pow_left₀ hlog0 (by linarith) 6
      _ = 4096 * ((L n : ℕ) : ℝ) ^ 6 := by ring
  have hsqrt : Real.sqrt (n : ℝ) ≤ (2 : ℝ) ^ (L n + 1) := by
    have h1 : (n : ℝ) ≤ (4 : ℝ) ^ (L n + 1) := by exact_mod_cast (ctr_lt_four_pow n).le
    have e : ((2 : ℝ) ^ (L n + 1)) ^ 2 = (4 : ℝ) ^ (L n + 1) := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [e]
    exact h1
  have h4 : (2 : ℝ) ^ (L n) * (2 : ℝ) ^ (L n) ≤ (n : ℝ) := by
    have hR : (4 : ℝ) ^ (L n) ≤ (n : ℝ) := by exact_mod_cast gl_pow_le n hn4
    have e : (2 : ℝ) ^ (L n) * (2 : ℝ) ^ (L n) = (4 : ℝ) ^ (L n) := by
      rw [← mul_pow]
      norm_num
    rw [e]
    exact hR
  have hT1 : (T.card : ℝ) ≤ 17 * (Real.exp 7 * ((2 : ℝ) ^ (L n) * (8 / 9 : ℝ) ^ (L n))) :=
    le_trans (cb_card n T hT) (mul_le_mul_of_nonneg_left (cb_hit (L n)) (by norm_num))
  have hstep1 : (T.card : ℝ) * Real.sqrt (n : ℝ) ≤
      17 * (Real.exp 7 * ((2 : ℝ) ^ (L n) * (8 / 9 : ℝ) ^ (L n))) * (2 : ℝ) ^ (L n + 1) :=
    mul_le_mul hT1 hsqrt (Real.sqrt_nonneg _) (by positivity)
  have hstep2 : (T.card : ℝ) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 6 ≤
      17 * (Real.exp 7 * ((2 : ℝ) ^ (L n) * (8 / 9 : ℝ) ^ (L n))) * (2 : ℝ) ^ (L n + 1) *
        (4096 * ((L n : ℕ) : ℝ) ^ 6) :=
    mul_le_mul hstep1 hlog6 (by positivity) (by positivity)
  have hstep3 : 17 * (Real.exp 7 * ((2 : ℝ) ^ (L n) * (8 / 9 : ℝ) ^ (L n))) *
        (2 : ℝ) ^ (L n + 1) * (4096 * ((L n : ℕ) : ℝ) ^ 6) =
      (139264 * Real.exp 7 * (((L n : ℕ) : ℝ) ^ 6 * (8 / 9 : ℝ) ^ (L n))) *
        ((2 : ℝ) ^ (L n) * (2 : ℝ) ^ (L n)) := by
    rw [pow_succ]
    ring
  have hstep4 : (139264 * Real.exp 7 * (((L n : ℕ) : ℝ) ^ 6 * (8 / 9 : ℝ) ^ (L n))) *
        ((2 : ℝ) ^ (L n) * (2 : ℝ) ^ (L n)) ≤
      (139264 * Real.exp 7 * (((L n : ℕ) : ℝ) ^ 6 * (8 / 9 : ℝ) ^ (L n))) * (n : ℝ) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  have hstep5 : (139264 * Real.exp 7 * (((L n : ℕ) : ℝ) ^ 6 * (8 / 9 : ℝ) ^ (L n))) * (n : ℝ) =
      (((L n : ℕ) : ℝ) ^ 6 * (8 / 9 : ℝ) ^ (L n) * (139264 * Real.exp 7)) * (n : ℝ) := by
    ring
  have hstep6 : (((L n : ℕ) : ℝ) ^ 6 * (8 / 9 : ℝ) ^ (L n) * (139264 * Real.exp 7)) * (n : ℝ) ≤
      ε * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hsmall'.le hn0
  calc (T.card : ℝ) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 6
      ≤ 17 * (Real.exp 7 * ((2 : ℝ) ^ (L n) * (8 / 9 : ℝ) ^ (L n))) * (2 : ℝ) ^ (L n + 1) *
        (4096 * ((L n : ℕ) : ℝ) ^ 6) := hstep2
    _ = (139264 * Real.exp 7 * (((L n : ℕ) : ℝ) ^ 6 * (8 / 9 : ℝ) ^ (L n))) *
        ((2 : ℝ) ^ (L n) * (2 : ℝ) ^ (L n)) := hstep3
    _ ≤ (139264 * Real.exp 7 * (((L n : ℕ) : ℝ) ^ 6 * (8 / 9 : ℝ) ^ (L n))) * (n : ℝ) := hstep4
    _ = (((L n : ℕ) : ℝ) ^ 6 * (8 / 9 : ℝ) ^ (L n) * (139264 * Real.exp 7)) * (n : ℝ) := hstep5
    _ ≤ ε * (n : ℝ) := hstep6

end
end LongLag0b

namespace LongLag0b
noncomputable section

/-- A square times the geometric factor of the count is dominated by a slower geometric
sequence. -/
theorem rc_poly_geo : ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ,
    ((j : ℝ) + 1) ^ 2 * (93 / 100 : ℝ) ^ j ≤ K * (19 / 20 : ℝ) ^ j := by
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := (93 / 95 : ℝ))
    (by rw [abs_of_pos (by norm_num)]; norm_num)
  obtain ⟨K0, hK0⟩ := ht.bddAbove_range
  have hK : ∀ j : ℕ, (j : ℝ) ^ 2 * (93 / 95 : ℝ) ^ j ≤ K0 := fun j => hK0 ⟨j, rfl⟩
  have hK00 : 0 ≤ K0 := by
    have h := hK 0
    simpa using h
  refine ⟨4 * K0 + 1, by linarith, fun j => ?_⟩
  have hsplit : (93 / 100 : ℝ) ^ j = (93 / 95 : ℝ) ^ j * (19 / 20 : ℝ) ^ j := by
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
    have h2 : (0 : ℝ) ≤ (93 / 95 : ℝ) ^ j := by positivity
    calc ((j : ℝ) + 1) ^ 2 * (93 / 95 : ℝ) ^ j
        ≤ 4 * (j : ℝ) ^ 2 * (93 / 95 : ℝ) ^ j := mul_le_mul_of_nonneg_right h1 h2
      _ = 4 * ((j : ℝ) ^ 2 * (93 / 95 : ℝ) ^ j) := by ring
      _ ≤ 4 * K0 + 1 := by linarith [hK j]

theorem rc_geo (m : ℕ) :
    (∑ i ∈ Finset.range m, (19 / 20 : ℝ) ^ i) = 20 * (1 - (19 / 20 : ℝ) ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem rc_geo_Icc (a b : ℕ) :
    (∑ j ∈ Finset.Icc a b, (19 / 20 : ℝ) ^ j) ≤ 20 * (19 / 20 : ℝ) ^ a := by
  have hsub : Finset.Icc a b ⊆ Finset.Ico a (a + (b + 1)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_Ico]
    omega
  have h1 : (∑ j ∈ Finset.Icc a b, (19 / 20 : ℝ) ^ j) ≤
      ∑ j ∈ Finset.Ico a (a + (b + 1)), (19 / 20 : ℝ) ^ j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h2 : (∑ j ∈ Finset.Ico a (a + (b + 1)), (19 / 20 : ℝ) ^ j) =
      (19 / 20 : ℝ) ^ a * ∑ k ∈ Finset.range (b + 1), (19 / 20 : ℝ) ^ k := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_add]
  rw [h2, rc_geo] at h1
  have h3 : (0 : ℝ) ≤ (19 / 20 : ℝ) ^ (b + 1) := by positivity
  have h4 : (0 : ℝ) ≤ (19 / 20 : ℝ) ^ a := by positivity
  nlinarith

theorem rc_Q_pos (n : ℕ) : 1 ≤ Q n := by
  have h1 : 1 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  unfold Q
  exact Nat.one_le_pow _ _ (by omega)

/-- The binary logarithm of `Q n` is large when `n` is. -/
theorem rc_logQ_ge (n J0 : ℕ) (hn : 2 ^ (2 ^ J0) ≤ n) : J0 ≤ Nat.log 2 (Q n) := by
  have h1 : 2 ^ J0 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have h2 : 1 ≤ Nat.log 2 (n + 2) := le_trans (Nat.one_le_pow _ _ (by norm_num)) h1
  have h3 : Nat.log 2 (n + 2) ≤ Q n := by
    unfold Q
    calc Nat.log 2 (n + 2) = Nat.log 2 (n + 2) ^ 1 := (pow_one _).symm
      _ ≤ Nat.log 2 (n + 2) ^ 2 := Nat.pow_le_pow_right h2 (by norm_num)
  exact Nat.le_log_of_pow_le (by norm_num) (le_trans h1 h3)

/-- `Q n` is at most a square of the packet length. -/
theorem rc_Q_le (n : ℕ) (hn : 4 ≤ n) : Q n ≤ (2 * L n + 2) ^ 2 := by
  have h0 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h1 : n + 2 < 2 ^ (Nat.log 2 n + 1 + 1) := by
    rw [pow_succ]
    omega
  have h2 : Nat.log 2 (n + 2) < Nat.log 2 n + 1 + 1 := Nat.log_lt_of_lt_pow (by omega) h1
  have h3 : L n = Nat.log 2 n / 2 := gl_L_eq n hn
  unfold Q
  exact Nat.pow_le_pow_left (by omega) 2

/-- The dyadic majorant of the weighted count over the denominators up to `Q` tends to zero. -/
theorem rc_limit1 (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N,
    (∑ j ∈ Finset.Icc (Nat.log 2 1) (Nat.log 2 (Q n)),
      2 * C / ((Q n : ℕ) : ℝ) * ((2 : ℝ) ^ j *
        (((93 / 100 : ℝ) ^ j + (93 / 100 : ℝ) ^ (L n / 100)) * ((j : ℝ) + 1) ^ 2))) ≤ ε := by
  have habs : |(93 / 100 : ℝ)| < 1 := by
    rw [abs_of_pos (by norm_num)]
    norm_num
  have hv3 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 3 habs
  have hv6 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 6 habs
  have he1 : 0 < ε / (32 * C) := by positivity
  have he2 : 0 < ε / (4 * C * (401 : ℝ) ^ 6) := by positivity
  obtain ⟨J0, hJ0⟩ := Filter.eventually_atTop.mp (hv3.eventually_lt_const he1)
  obtain ⟨M0, hM0⟩ := Filter.eventually_atTop.mp (hv6.eventually_lt_const he2)
  refine ⟨max (2 ^ (2 ^ (J0 + 1))) (4 ^ (100 * M0 + 100)), fun n hn => ?_⟩
  have hnJ : 2 ^ (2 ^ (J0 + 1)) ≤ n := le_trans (le_max_left _ _) hn
  have hnL : 4 ^ (100 * M0 + 100) ≤ n := le_trans (le_max_right _ _) hn
  have hn4 : 4 ≤ n := by
    have h : 4 ^ 1 ≤ 4 ^ (100 * M0 + 100) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans (by norm_num) (le_trans h hnL)
  have hLge : 100 * M0 + 100 ≤ L n := gl_L_ge n _ hnL
  have hQle : Q n ≤ (2 * L n + 2) ^ 2 := rc_Q_le n hn4
  have hQ1 : 1 ≤ Q n := rc_Q_pos n
  have hQr : (0 : ℝ) < ((Q n : ℕ) : ℝ) := by exact_mod_cast hQ1
  obtain ⟨J, hJdef⟩ : ∃ J : ℕ, J = Nat.log 2 (Q n) := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = L n / 100 := ⟨_, rfl⟩
  rw [← hJdef, ← hMdef]
  have hJge : J0 + 1 ≤ J := by
    rw [hJdef]
    exact rc_logQ_ge n (J0 + 1) hnJ
  have hMge : M0 + 1 ≤ M := by
    rw [hMdef]
    omega
  have h2J : (2 : ℝ) ^ J ≤ ((Q n : ℕ) : ℝ) := by
    have h : 2 ^ J ≤ Q n := by
      rw [hJdef]
      exact Nat.pow_log_le_self 2 (by omega)
    exact_mod_cast h
  have hJQ : (J : ℝ) + 1 ≤ (401 * (M : ℝ)) ^ 2 := by
    have h1 : J ≤ Q n := by
      rw [hJdef]
      exact Nat.log_le_self 2 (Q n)
    have h3 : 2 * L n + 3 ≤ 401 * M := by
      rw [hMdef]
      omega
    have h5 : (2 * L n + 3) ^ 2 = (2 * L n + 2) ^ 2 + (4 * L n + 5) := by ring
    have h4 : J + 1 ≤ (401 * M) ^ 2 := by
      calc J + 1 ≤ (2 * L n + 3) ^ 2 := by omega
        _ ≤ (401 * M) ^ 2 := Nat.pow_le_pow_left h3 2
    exact_mod_cast h4
  have hb0 : (0 : ℝ) ≤ (93 / 100 : ℝ) ^ M := by positivity
  have ha0 : (0 : ℝ) ≤ (93 / 100 : ℝ) ^ J := by positivity
  have hterm : ∀ j ∈ Finset.Icc (Nat.log 2 1) J,
      2 * C / ((Q n : ℕ) : ℝ) * ((2 : ℝ) ^ j *
        (((93 / 100 : ℝ) ^ j + (93 / 100 : ℝ) ^ M) * ((j : ℝ) + 1) ^ 2)) ≤
      2 * C * (((93 / 100 : ℝ) ^ J + (93 / 100 : ℝ) ^ M) * ((J : ℝ) + 1) ^ 2) := by
    intro j hj
    have hjJ : j ≤ J := (Finset.mem_Icc.mp hj).2
    have hjJr : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast hjJ
    have h1 : (2 : ℝ) ^ j * (93 / 100 : ℝ) ^ j ≤ (2 : ℝ) ^ J * (93 / 100 : ℝ) ^ J := by
      rw [← mul_pow, ← mul_pow]
      exact pow_le_pow_right₀ (by norm_num) hjJ
    have h2 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ J := pow_le_pow_right₀ (by norm_num) hjJ
    have h3 : (2 : ℝ) ^ j * ((93 / 100 : ℝ) ^ j + (93 / 100 : ℝ) ^ M) ≤
        ((Q n : ℕ) : ℝ) * ((93 / 100 : ℝ) ^ J + (93 / 100 : ℝ) ^ M) := by
      calc (2 : ℝ) ^ j * ((93 / 100 : ℝ) ^ j + (93 / 100 : ℝ) ^ M)
          = (2 : ℝ) ^ j * (93 / 100 : ℝ) ^ j + (2 : ℝ) ^ j * (93 / 100 : ℝ) ^ M := by ring
        _ ≤ (2 : ℝ) ^ J * (93 / 100 : ℝ) ^ J + (2 : ℝ) ^ J * (93 / 100 : ℝ) ^ M :=
            (add_le_add h1 (mul_le_mul_of_nonneg_right h2 hb0))
        _ = (2 : ℝ) ^ J * ((93 / 100 : ℝ) ^ J + (93 / 100 : ℝ) ^ M) := by ring
        _ ≤ ((Q n : ℕ) : ℝ) * ((93 / 100 : ℝ) ^ J + (93 / 100 : ℝ) ^ M) :=
            mul_le_mul_of_nonneg_right h2J (by positivity)
    have h4 : ((j : ℝ) + 1) ^ 2 ≤ ((J : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h5 : (2 : ℝ) ^ j * (((93 / 100 : ℝ) ^ j + (93 / 100 : ℝ) ^ M) * ((j : ℝ) + 1) ^ 2) ≤
        ((Q n : ℕ) : ℝ) * (((93 / 100 : ℝ) ^ J + (93 / 100 : ℝ) ^ M) * ((J : ℝ) + 1) ^ 2) := by
      calc (2 : ℝ) ^ j * (((93 / 100 : ℝ) ^ j + (93 / 100 : ℝ) ^ M) * ((j : ℝ) + 1) ^ 2)
          = ((2 : ℝ) ^ j * ((93 / 100 : ℝ) ^ j + (93 / 100 : ℝ) ^ M)) * ((j : ℝ) + 1) ^ 2 := by
            ring
        _ ≤ (((Q n : ℕ) : ℝ) * ((93 / 100 : ℝ) ^ J + (93 / 100 : ℝ) ^ M)) *
              ((J : ℝ) + 1) ^ 2 :=
            mul_le_mul h3 h4 (by positivity) (by positivity)
        _ = ((Q n : ℕ) : ℝ) *
              (((93 / 100 : ℝ) ^ J + (93 / 100 : ℝ) ^ M) * ((J : ℝ) + 1) ^ 2) := by ring
    calc 2 * C / ((Q n : ℕ) : ℝ) * ((2 : ℝ) ^ j *
          (((93 / 100 : ℝ) ^ j + (93 / 100 : ℝ) ^ M) * ((j : ℝ) + 1) ^ 2))
        ≤ 2 * C / ((Q n : ℕ) : ℝ) * (((Q n : ℕ) : ℝ) *
          (((93 / 100 : ℝ) ^ J + (93 / 100 : ℝ) ^ M) * ((J : ℝ) + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = 2 * C * (((93 / 100 : ℝ) ^ J + (93 / 100 : ℝ) ^ M) * ((J : ℝ) + 1) ^ 2) := by
          field_simp
  have hsum : (∑ j ∈ Finset.Icc (Nat.log 2 1) J,
      2 * C / ((Q n : ℕ) : ℝ) * ((2 : ℝ) ^ j *
        (((93 / 100 : ℝ) ^ j + (93 / 100 : ℝ) ^ M) * ((j : ℝ) + 1) ^ 2))) ≤
      ((J : ℝ) + 1) *
        (2 * C * (((93 / 100 : ℝ) ^ J + (93 / 100 : ℝ) ^ M) * ((J : ℝ) + 1) ^ 2)) := by
    have h := Finset.sum_le_card_nsmul _ _ _ hterm
    rw [nsmul_eq_mul] at h
    have hcard : ((Finset.Icc (Nat.log 2 1) J).card : ℝ) ≤ (J : ℝ) + 1 := by
      rw [Nat.card_Icc]
      have h' : J + 1 - Nat.log 2 1 ≤ J + 1 := Nat.sub_le _ _
      exact_mod_cast h'
    exact le_trans h (mul_le_mul_of_nonneg_right hcard (by positivity))
  have hA : ((J : ℝ) + 1) ^ 3 * (93 / 100 : ℝ) ^ J ≤
      8 * ((J : ℝ) ^ 3 * (93 / 100 : ℝ) ^ J) := by
    have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (by omega : 1 ≤ J)
    have h : ((J : ℝ) + 1) ^ 3 ≤ (2 * (J : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    calc ((J : ℝ) + 1) ^ 3 * (93 / 100 : ℝ) ^ J ≤ (2 * (J : ℝ)) ^ 3 * (93 / 100 : ℝ) ^ J :=
          mul_le_mul_of_nonneg_right h ha0
      _ = 8 * ((J : ℝ) ^ 3 * (93 / 100 : ℝ) ^ J) := by ring
  have hB : ((J : ℝ) + 1) ^ 3 * (93 / 100 : ℝ) ^ M ≤
      (401 : ℝ) ^ 6 * ((M : ℝ) ^ 6 * (93 / 100 : ℝ) ^ M) := by
    have h : ((J : ℝ) + 1) ^ 3 ≤ ((401 * (M : ℝ)) ^ 2) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hJQ 3
    calc ((J : ℝ) + 1) ^ 3 * (93 / 100 : ℝ) ^ M
        ≤ ((401 * (M : ℝ)) ^ 2) ^ 3 * (93 / 100 : ℝ) ^ M := mul_le_mul_of_nonneg_right h hb0
      _ = (401 : ℝ) ^ 6 * ((M : ℝ) ^ 6 * (93 / 100 : ℝ) ^ M) := by ring
  have hJs : (J : ℝ) ^ 3 * (93 / 100 : ℝ) ^ J < ε / (32 * C) := hJ0 J (by omega)
  have hMs : (M : ℝ) ^ 6 * (93 / 100 : ℝ) ^ M < ε / (4 * C * (401 : ℝ) ^ 6) := hM0 M (by omega)
  have hJs' : 16 * C * ((J : ℝ) ^ 3 * (93 / 100 : ℝ) ^ J) ≤ ε / 2 := by
    calc 16 * C * ((J : ℝ) ^ 3 * (93 / 100 : ℝ) ^ J) ≤ 16 * C * (ε / (32 * C)) :=
          mul_le_mul_of_nonneg_left hJs.le (by positivity)
      _ = ε / 2 := by
          field_simp
          ring
  have hMs' : 2 * C * (401 : ℝ) ^ 6 * ((M : ℝ) ^ 6 * (93 / 100 : ℝ) ^ M) ≤ ε / 2 := by
    calc 2 * C * (401 : ℝ) ^ 6 * ((M : ℝ) ^ 6 * (93 / 100 : ℝ) ^ M)
        ≤ 2 * C * (401 : ℝ) ^ 6 * (ε / (4 * C * (401 : ℝ) ^ 6)) :=
          mul_le_mul_of_nonneg_left hMs.le (by positivity)
      _ = ε / 2 := by
          field_simp
          ring
  calc (∑ j ∈ Finset.Icc (Nat.log 2 1) J,
        2 * C / ((Q n : ℕ) : ℝ) * ((2 : ℝ) ^ j *
          (((93 / 100 : ℝ) ^ j + (93 / 100 : ℝ) ^ M) * ((j : ℝ) + 1) ^ 2)))
      ≤ ((J : ℝ) + 1) *
          (2 * C * (((93 / 100 : ℝ) ^ J + (93 / 100 : ℝ) ^ M) * ((J : ℝ) + 1) ^ 2)) := hsum
    _ = 2 * C * (((J : ℝ) + 1) ^ 3 * (93 / 100 : ℝ) ^ J) +
          2 * C * (((J : ℝ) + 1) ^ 3 * (93 / 100 : ℝ) ^ M) := by ring
    _ ≤ 2 * C * (8 * ((J : ℝ) ^ 3 * (93 / 100 : ℝ) ^ J)) +
          2 * C * ((401 : ℝ) ^ 6 * ((M : ℝ) ^ 6 * (93 / 100 : ℝ) ^ M)) :=
        (add_le_add (mul_le_mul_of_nonneg_left hA (by positivity))
          (mul_le_mul_of_nonneg_left hB (by positivity)))
    _ = 16 * C * ((J : ℝ) ^ 3 * (93 / 100 : ℝ) ^ J) +
          2 * C * (401 : ℝ) ^ 6 * ((M : ℝ) ^ 6 * (93 / 100 : ℝ) ^ M) := by ring
    _ ≤ ε / 2 + ε / 2 := add_le_add hJs' hMs'
    _ = ε := by ring

/-- The dyadic majorant of the count over the denominators between `Q` and the fourth root tends
to zero. -/
theorem rc_limit2 (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N,
    (∑ j ∈ Finset.Icc (Nat.log 2 (Q n)) (Nat.log 2 (R n)),
      C * (((93 / 100 : ℝ) ^ j + (93 / 100 : ℝ) ^ (L n / 100)) * ((j : ℝ) + 1) ^ 2)) ≤ ε := by
  obtain ⟨K, hK0, hK⟩ := rc_poly_geo
  have hu : Filter.Tendsto (fun J : ℕ => (19 / 20 : ℝ) ^ J) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have habs : |(93 / 100 : ℝ)| < 1 := by
    rw [abs_of_pos (by norm_num)]
    norm_num
  have hv := tendsto_pow_const_mul_const_pow_of_abs_lt_one 3 habs
  have he1 : 0 < ε / (40 * C * K) := by positivity
  have he2 : 0 < ε / (16000000 * C) := by positivity
  obtain ⟨J0, hJ0⟩ := Filter.eventually_atTop.mp (hu.eventually_lt_const he1)
  obtain ⟨M0, hM0⟩ := Filter.eventually_atTop.mp (hv.eventually_lt_const he2)
  refine ⟨max (2 ^ (2 ^ J0)) (4 ^ (100 * M0 + 100)), fun n hn => ?_⟩
  have hnJ : 2 ^ (2 ^ J0) ≤ n := le_trans (le_max_left _ _) hn
  have hnL : 4 ^ (100 * M0 + 100) ≤ n := le_trans (le_max_right _ _) hn
  have hLge : 100 * M0 + 100 ≤ L n := gl_L_ge n _ hnL
  have hj1 : Nat.log 2 (R n) ≤ L n := cl_logR n
  obtain ⟨J, hJdef⟩ : ∃ J : ℕ, J = Nat.log 2 (Q n) := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = L n / 100 := ⟨_, rfl⟩
  rw [← hJdef, ← hMdef]
  have hJge : J0 ≤ J := by
    rw [hJdef]
    exact rc_logQ_ge n J0 hnJ
  have hMge : M0 + 1 ≤ M := by
    rw [hMdef]
    omega
  have hb0 : (0 : ℝ) ≤ (93 / 100 : ℝ) ^ M := by positivity
  have hsplit : (∑ j ∈ Finset.Icc J (Nat.log 2 (R n)),
      C * (((93 / 100 : ℝ) ^ j + (93 / 100 : ℝ) ^ M) * ((j : ℝ) + 1) ^ 2)) =
      C * (∑ j ∈ Finset.Icc J (Nat.log 2 (R n)), ((j : ℝ) + 1) ^ 2 * (93 / 100 : ℝ) ^ j) +
      C * (93 / 100 : ℝ) ^ M * (∑ j ∈ Finset.Icc J (Nat.log 2 (R n)), ((j : ℝ) + 1) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hp1 : (∑ j ∈ Finset.Icc J (Nat.log 2 (R n)), ((j : ℝ) + 1) ^ 2 * (93 / 100 : ℝ) ^ j) ≤
      K * (20 * (19 / 20 : ℝ) ^ J) := by
    calc (∑ j ∈ Finset.Icc J (Nat.log 2 (R n)), ((j : ℝ) + 1) ^ 2 * (93 / 100 : ℝ) ^ j)
        ≤ ∑ j ∈ Finset.Icc J (Nat.log 2 (R n)), K * (19 / 20 : ℝ) ^ j :=
          Finset.sum_le_sum (fun j _ => hK j)
      _ = K * ∑ j ∈ Finset.Icc J (Nat.log 2 (R n)), (19 / 20 : ℝ) ^ j := by
          rw [Finset.mul_sum]
      _ ≤ K * (20 * (19 / 20 : ℝ) ^ J) :=
          mul_le_mul_of_nonneg_left (rc_geo_Icc _ _) hK0.le
  have hJs : (19 / 20 : ℝ) ^ J < ε / (40 * C * K) := hJ0 J hJge
  have hfirst : C * (∑ j ∈ Finset.Icc J (Nat.log 2 (R n)),
      ((j : ℝ) + 1) ^ 2 * (93 / 100 : ℝ) ^ j) ≤ ε / 2 := by
    calc C * (∑ j ∈ Finset.Icc J (Nat.log 2 (R n)), ((j : ℝ) + 1) ^ 2 * (93 / 100 : ℝ) ^ j)
        ≤ C * (K * (20 * (19 / 20 : ℝ) ^ J)) := mul_le_mul_of_nonneg_left hp1 hC.le
      _ = 20 * C * K * (19 / 20 : ℝ) ^ J := by ring
      _ ≤ 20 * C * K * (ε / (40 * C * K)) := mul_le_mul_of_nonneg_left hJs.le (by positivity)
      _ = ε / 2 := by
          field_simp
          ring
  have hp2 : (∑ j ∈ Finset.Icc J (Nat.log 2 (R n)), ((j : ℝ) + 1) ^ 2) ≤
      ((L n : ℝ) + 1) ^ 3 := by
    have h1 : ∀ j ∈ Finset.Icc J (Nat.log 2 (R n)),
        ((j : ℝ) + 1) ^ 2 ≤ ((L n : ℝ) + 1) ^ 2 := by
      intro j hj
      have h : j ≤ L n := le_trans (Finset.mem_Icc.mp hj).2 hj1
      have h' : (j : ℝ) ≤ (L n : ℝ) := by exact_mod_cast h
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 := Finset.sum_le_card_nsmul _ _ _ h1
    rw [nsmul_eq_mul] at h2
    have hcard : ((Finset.Icc J (Nat.log 2 (R n))).card : ℝ) ≤ (L n : ℝ) + 1 := by
      rw [Nat.card_Icc]
      have h : Nat.log 2 (R n) + 1 - J ≤ L n + 1 := by omega
      exact_mod_cast h
    calc (∑ j ∈ Finset.Icc J (Nat.log 2 (R n)), ((j : ℝ) + 1) ^ 2)
        ≤ ((Finset.Icc J (Nat.log 2 (R n))).card : ℝ) * ((L n : ℝ) + 1) ^ 2 := h2
      _ ≤ ((L n : ℝ) + 1) * ((L n : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((L n : ℝ) + 1) ^ 3 := by ring
  have hLM : (L n : ℝ) + 1 ≤ 200 * (M : ℝ) := by
    have h : L n + 1 ≤ 200 * M := by
      rw [hMdef]
      omega
    exact_mod_cast h
  have hMs : (M : ℝ) ^ 3 * (93 / 100 : ℝ) ^ M < ε / (16000000 * C) := hM0 M (by omega)
  have hsecond : C * (93 / 100 : ℝ) ^ M *
      (∑ j ∈ Finset.Icc J (Nat.log 2 (R n)), ((j : ℝ) + 1) ^ 2) ≤ ε / 2 := by
    have hB : (∑ j ∈ Finset.Icc J (Nat.log 2 (R n)), ((j : ℝ) + 1) ^ 2) ≤
        (200 * (M : ℝ)) ^ 3 :=
      le_trans hp2 (pow_le_pow_left₀ (by positivity) hLM 3)
    calc C * (93 / 100 : ℝ) ^ M * (∑ j ∈ Finset.Icc J (Nat.log 2 (R n)), ((j : ℝ) + 1) ^ 2)
        ≤ C * (93 / 100 : ℝ) ^ M * (200 * (M : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_left hB (mul_nonneg hC.le hb0)
      _ = 8000000 * C * ((M : ℝ) ^ 3 * (93 / 100 : ℝ) ^ M) := by ring
      _ ≤ 8000000 * C * (ε / (16000000 * C)) :=
          mul_le_mul_of_nonneg_left hMs.le (by positivity)
      _ = ε / 2 := by
          field_simp
          ring
  rw [hsplit]
  linarith

/-- One term of the count, by `cnt2_le` and the lower bound for the totient. -/
theorem rc_term (C : ℝ) (hC : 0 < C) (n : ℕ)
    (hcnt : ∀ q : ℕ, 2 ≤ q → ¬ (4 ∣ q) →
      (cnt2 n q : ℝ) ≤ C * (q : ℝ) * (93 / 100 : ℝ) ^ (min (Nat.log 2 q) (L n / 100)))
    (q : ℕ) (hq : 2 ≤ q) :
    ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cnt2 n q : ℝ) / ((q.totient : ℕ) : ℝ) ^ 2 ≤
      C * (((93 / 100 : ℝ) ^ (Nat.log 2 q) + (93 / 100 : ℝ) ^ (L n / 100)) *
        ((Nat.log 2 q : ℝ) + 1) ^ 2) / (q : ℝ) := by
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  have hφ : (0 : ℝ) < ((q.totient : ℕ) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
  have hsum0 : (0 : ℝ) ≤ (93 / 100 : ℝ) ^ (Nat.log 2 q) + (93 / 100 : ℝ) ^ (L n / 100) := by
    positivity
  by_cases hμ : ArithmeticFunction.moebius q = 0
  · have h0 : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cnt2 n q : ℝ) /
        ((q.totient : ℕ) : ℝ) ^ 2 = 0 := by
      rw [hμ]
      simp
    rw [h0]
    exact div_nonneg (mul_nonneg hC.le (mul_nonneg hsum0 (by positivity))) hqR.le
  · have hsq : Squarefree q := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hμ
    have h4 : ¬ (4 ∣ q) := by
      intro h
      have h2 : IsUnit (2 : ℕ) := hsq 2 (by simpa using h)
      exact absurd (Nat.isUnit_iff.mp h2) (by norm_num)
    have hμ1 : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 ≤ 1 := by
      have h := ArithmeticFunction.abs_moebius_le_one (n := q)
      have h' : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast h
      exact (sq_le_one_iff_abs_le_one _).mpr h'
    have hc := hcnt q hq h4
    have ht := PacketAllMassRemainingSupport.GB4Bad.totientLogLower q hq0
    have hmin : (93 / 100 : ℝ) ^ (min (Nat.log 2 q) (L n / 100)) ≤
        (93 / 100 : ℝ) ^ (Nat.log 2 q) + (93 / 100 : ℝ) ^ (L n / 100) := by
      have ha : (0 : ℝ) ≤ (93 / 100 : ℝ) ^ (Nat.log 2 q) := by positivity
      have hb : (0 : ℝ) ≤ (93 / 100 : ℝ) ^ (L n / 100) := by positivity
      rcases min_cases (Nat.log 2 q) (L n / 100) with ⟨h, _⟩ | ⟨h, _⟩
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
    have hCq : 0 ≤ C * (q : ℝ) := mul_nonneg hC.le hqR.le
    have hc2 : (cnt2 n q : ℝ) ≤ C * (q : ℝ) *
        ((93 / 100 : ℝ) ^ (Nat.log 2 q) + (93 / 100 : ℝ) ^ (L n / 100)) :=
      le_trans hc (mul_le_mul_of_nonneg_left hmin hCq)
    have hnum : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cnt2 n q : ℝ) ≤
        1 * (C * (q : ℝ) *
          ((93 / 100 : ℝ) ^ (Nat.log 2 q) + (93 / 100 : ℝ) ^ (L n / 100))) :=
      mul_le_mul hμ1 hc2 (Nat.cast_nonneg _) (by norm_num)
    have hC2 : 0 ≤ C * ((93 / 100 : ℝ) ^ (Nat.log 2 q) + (93 / 100 : ℝ) ^ (L n / 100)) :=
      mul_nonneg hC.le hsum0
    calc ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cnt2 n q : ℝ) /
          ((q.totient : ℕ) : ℝ) ^ 2
        ≤ 1 * (C * (q : ℝ) *
            ((93 / 100 : ℝ) ^ (Nat.log 2 q) + (93 / 100 : ℝ) ^ (L n / 100))) /
            ((q.totient : ℕ) : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = C * ((93 / 100 : ℝ) ^ (Nat.log 2 q) + (93 / 100 : ℝ) ^ (L n / 100)) *
            ((q : ℝ) / ((q.totient : ℕ) : ℝ) ^ 2) := by ring
      _ ≤ C * ((93 / 100 : ℝ) ^ (Nat.log 2 q) + (93 / 100 : ℝ) ^ (L n / 100)) *
            (((Nat.log 2 q : ℝ) + 1) ^ 2 / (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv hC2
      _ = C * (((93 / 100 : ℝ) ^ (Nat.log 2 q) + (93 / 100 : ℝ) ^ (L n / 100)) *
            ((Nat.log 2 q : ℝ) + 1) ^ 2) / (q : ℝ) := by ring

/-- The weighted number of resonant fractions tends to zero: denominators up to `Q` with the arc
weight `q / Q`, denominators between `Q` and the fourth root with weight 1. -/
theorem res_count (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N,
    (∑ q ∈ Finset.Icc 2 (Q n),
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cnt2 n q : ℝ) * (q : ℝ) /
        (((Q n : ℕ) : ℝ) * ((q.totient : ℕ) : ℝ) ^ 2)) +
    (∑ q ∈ Finset.Ioc (Q n) (R n),
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cnt2 n q : ℝ) /
        ((q.totient : ℕ) : ℝ) ^ 2) ≤ ε := by
  obtain ⟨C, hC, N1, hcnt⟩ := cnt2_le
  obtain ⟨N2, hlim1⟩ := rc_limit1 C (ε / 2) hC (by positivity)
  obtain ⟨N3, hlim2⟩ := rc_limit2 C (ε / 2) hC (by positivity)
  refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : N3 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hQ1 : 1 ≤ Q n := rc_Q_pos n
  have hQr : (0 : ℝ) < ((Q n : ℕ) : ℝ) := by exact_mod_cast hQ1
  obtain ⟨g2, hg2⟩ : ∃ g : ℕ → ℝ, ∀ j, g j = C *
      (((93 / 100 : ℝ) ^ j + (93 / 100 : ℝ) ^ (L n / 100)) * ((j : ℝ) + 1) ^ 2) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g : ℕ → ℝ, ∀ j, g j = 2 * C / ((Q n : ℕ) : ℝ) * ((2 : ℝ) ^ j *
      (((93 / 100 : ℝ) ^ j + (93 / 100 : ℝ) ^ (L n / 100)) * ((j : ℝ) + 1) ^ 2)) :=
    ⟨_, fun _ => rfl⟩
  have hg20 : ∀ j, 0 ≤ g2 j := by
    intro j
    rw [hg2 j]
    positivity
  have hg10 : ∀ j, 0 ≤ g1 j := by
    intro j
    rw [hg1 j]
    positivity
  have hterm2 : ∀ q ∈ Finset.Ioc (Q n) (R n),
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cnt2 n q : ℝ) /
        ((q.totient : ℕ) : ℝ) ^ 2 ≤ g2 (Nat.log 2 q) / (q : ℝ) := by
    intro q hq
    obtain ⟨hq1, _⟩ := Finset.mem_Ioc.mp hq
    rw [hg2]
    exact rc_term C hC n (hcnt n hn1) q (by omega)
  have hterm1 : ∀ q ∈ Finset.Ioc 1 (Q n),
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cnt2 n q : ℝ) * (q : ℝ) /
        (((Q n : ℕ) : ℝ) * ((q.totient : ℕ) : ℝ) ^ 2) ≤ g1 (Nat.log 2 q) / (q : ℝ) := by
    intro q hq
    obtain ⟨hq1, _⟩ := Finset.mem_Ioc.mp hq
    have hq0 : 0 < q := by omega
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
    have hφ : (0 : ℝ) < ((q.totient : ℕ) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
    have h1 := rc_term C hC n (hcnt n hn1) q (by omega)
    have hlt : q < 2 ^ (Nat.log 2 q + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
    have hltR : (q : ℝ) ≤ 2 * (2 : ℝ) ^ (Nat.log 2 q) := by
      have h : (q : ℝ) < ((2 ^ (Nat.log 2 q + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast at h
      rw [pow_succ] at h
      linarith
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X =
        ((93 / 100 : ℝ) ^ (Nat.log 2 q) + (93 / 100 : ℝ) ^ (L n / 100)) *
          ((Nat.log 2 q : ℝ) + 1) ^ 2 := ⟨_, rfl⟩
    have hX0 : 0 ≤ X := by
      rw [hX]
      positivity
    rw [← hX] at h1
    rw [hg1, ← hX]
    have hCX : 0 ≤ C * X / ((Q n : ℕ) : ℝ) := div_nonneg (mul_nonneg hC.le hX0) hQr.le
    calc ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cnt2 n q : ℝ) * (q : ℝ) /
          (((Q n : ℕ) : ℝ) * ((q.totient : ℕ) : ℝ) ^ 2)
        = (q : ℝ) / ((Q n : ℕ) : ℝ) *
            (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cnt2 n q : ℝ) /
              ((q.totient : ℕ) : ℝ) ^ 2) := by
          field_simp
      _ ≤ (q : ℝ) / ((Q n : ℕ) : ℝ) * (C * X / (q : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg hqR.le hQr.le)
      _ = C * X / ((Q n : ℕ) : ℝ) := by
          field_simp
      _ ≤ 2 * C / ((Q n : ℕ) : ℝ) * ((2 : ℝ) ^ (Nat.log 2 q) * X) / (q : ℝ) := by
          rw [le_div_iff₀ hqR]
          calc C * X / ((Q n : ℕ) : ℝ) * (q : ℝ)
              ≤ C * X / ((Q n : ℕ) : ℝ) * (2 * (2 : ℝ) ^ (Nat.log 2 q)) :=
                mul_le_mul_of_nonneg_left hltR hCX
            _ = 2 * C / ((Q n : ℕ) : ℝ) * ((2 : ℝ) ^ (Nat.log 2 q) * X) := by ring
  have hIcc : Finset.Icc 2 (Q n) = Finset.Ioc 1 (Q n) := by
    ext q
    rw [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hIcc]
  have hs1 : (∑ q ∈ Finset.Ioc 1 (Q n),
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cnt2 n q : ℝ) * (q : ℝ) /
        (((Q n : ℕ) : ℝ) * ((q.totient : ℕ) : ℝ) ^ 2)) ≤ ε / 2 := by
    calc (∑ q ∈ Finset.Ioc 1 (Q n),
          ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cnt2 n q : ℝ) * (q : ℝ) /
            (((Q n : ℕ) : ℝ) * ((q.totient : ℕ) : ℝ) ^ 2))
        ≤ ∑ q ∈ Finset.Ioc 1 (Q n), g1 (Nat.log 2 q) / (q : ℝ) := Finset.sum_le_sum hterm1
      _ ≤ ∑ j ∈ Finset.Icc (Nat.log 2 1) (Nat.log 2 (Q n)), g1 j :=
          dyadic_harmonic _ _ (le_refl 1) g1 hg10
      _ ≤ ε / 2 := by
          rw [Finset.sum_congr rfl (fun j _ => hg1 j)]
          exact hlim1 n hn2
  have hs2 : (∑ q ∈ Finset.Ioc (Q n) (R n),
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cnt2 n q : ℝ) /
        ((q.totient : ℕ) : ℝ) ^ 2) ≤ ε / 2 := by
    calc (∑ q ∈ Finset.Ioc (Q n) (R n),
          ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cnt2 n q : ℝ) /
            ((q.totient : ℕ) : ℝ) ^ 2)
        ≤ ∑ q ∈ Finset.Ioc (Q n) (R n), g2 (Nat.log 2 q) / (q : ℝ) :=
          Finset.sum_le_sum hterm2
      _ ≤ ∑ j ∈ Finset.Icc (Nat.log 2 (Q n)) (Nat.log 2 (R n)), g2 j :=
          dyadic_harmonic _ _ hQ1 g2 hg20
      _ ≤ ε / 2 := by
          rw [Finset.sum_congr rfl (fun j _ => hg2 j)]
          exact hlim2 n hn3
  linarith

end
end LongLag0b

namespace LongLag0b
noncomputable section

theorem rs_Q_pos (n : ℕ) : 1 ≤ Q n := by
  have h1 : 1 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  unfold Q
  exact Nat.one_le_pow _ _ (by omega)

/-- The set counted by `cnt2`. -/
theorem rs_cnt2_spec (n q : ℕ) : ∃ S : Finset ℕ, S.card = cnt2 n q ∧
    ∀ a : ℕ, a ∈ S ↔ a < q + 1 ∧ a.Coprime q ∧
      (L n : ℝ) / 2 - 13 < P (L n) ((a : ℝ) / (q : ℝ)) := by
  classical
  unfold cnt2
  exact ⟨_, rfl, fun a => by rw [Finset.mem_filter, Finset.mem_range]⟩

theorem rs_resw_zero (n q : ℕ) (β : ℝ) (h : q ∣ 30 ∨ ¬ Squarefree q) : resw n q β = 0 := by
  unfold resw
  exact ite_eq_left h

theorem rs_resw_val (n q : ℕ) (β : ℝ) (h : ¬ (q ∣ 30 ∨ ¬ Squarefree q)) :
    resw n q β = min ((n : ℝ) + 1) (1 / |β|) / ((q.totient : ℕ) : ℝ) ^ 2 := by
  unfold resw
  exact ite_eq_right h

/-- The resonance weight is at most `(n + 1) / phi(q) ^ 2`. -/
theorem rs_resw_le (n q : ℕ) (β : ℝ) :
    resw n q β ≤ ((n : ℝ) + 1) / ((q.totient : ℕ) : ℝ) ^ 2 := by
  by_cases hbad : q ∣ 30 ∨ ¬ Squarefree q
  · rw [rs_resw_zero n q β hbad]
    positivity
  · rw [rs_resw_val n q β hbad]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)

/-- The cell length is at least `1 / sqrt n`. -/
theorem rs_two_pow_le_sqrt (n : ℕ) (hn : 4 ≤ n) : (2 : ℝ) ^ L n ≤ Real.sqrt (n : ℝ) := by
  have h1 : (4 : ℝ) ^ L n ≤ (n : ℝ) := by exact_mod_cast gl_pow_le n hn
  have h2 : ((2 : ℝ) ^ L n) ^ 2 = (4 : ℝ) ^ L n := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  refine (Real.le_sqrt' (by positivity)).mpr ?_
  rw [h2]
  exact h1

/-- A point within `1 / (q sqrt n)` of a fraction is within one cell length of it. -/
theorem rs_close (n q : ℕ) (hn : 4 ≤ n) (hq : 1 ≤ q) (β : ℝ)
    (hβ : |β| ≤ 1 / ((q : ℝ) * Real.sqrt (n : ℝ))) : |β| ≤ 1 / (2 : ℝ) ^ L n := by
  have h1 := rs_two_pow_le_sqrt n hn
  have hpow : (0 : ℝ) < (2 : ℝ) ^ L n := by positivity
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hs : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have h2 : (2 : ℝ) ^ L n ≤ (q : ℝ) * Real.sqrt (n : ℝ) := by
    calc (2 : ℝ) ^ L n ≤ Real.sqrt (n : ℝ) := h1
      _ = 1 * Real.sqrt (n : ℝ) := (one_mul _).symm
      _ ≤ (q : ℝ) * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_right hq1 hs
  exact le_trans hβ (one_div_le_one_div_of_le hpow h2)

/-- The packet at a point within one cell length of a point where it is at least one half. -/
theorem rs_packet (n : ℕ) (z y : ℝ) (hzy : |z - y| ≤ 1 / (2 : ℝ) ^ L n)
    (hP : (L n : ℝ) / 2 ≤ P (L n) z) : (L n : ℝ) / 2 - 13 < P (L n) y := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ L n := by positivity
  have h1 := hc_lip (L n) z y
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hc0 : (0 : ℝ) ≤ 2 * Real.pi * (2 : ℝ) ^ (L n + 1) := by positivity
  have h2 : 2 * Real.pi * (2 : ℝ) ^ (L n + 1) * |z - y| ≤
      2 * Real.pi * (2 : ℝ) ^ (L n + 1) * (1 / (2 : ℝ) ^ L n) :=
    mul_le_mul_of_nonneg_left hzy hc0
  have h3 : (2 : ℝ) ^ L n * (1 / (2 : ℝ) ^ L n) = 1 := by
    rw [mul_one_div, div_self hpow.ne']
  have h4 : 2 * Real.pi * (2 : ℝ) ^ (L n + 1) * (1 / (2 : ℝ) ^ L n) = 4 * Real.pi := by
    rw [pow_succ (2 : ℝ) (L n)]
    calc 2 * Real.pi * ((2 : ℝ) ^ L n * 2) * (1 / (2 : ℝ) ^ L n)
        = 4 * Real.pi * ((2 : ℝ) ^ L n * (1 / (2 : ℝ) ^ L n)) := by ring
      _ = 4 * Real.pi := by rw [h3, mul_one]
  have h5 : 4 * Real.pi < 13 := by
    have h6 : (4 : ℝ) * 3.15 < 13 := by norm_num
    linarith
  have h7 := (abs_le.mp (le_trans h1 (le_trans h2 (le_of_eq h4)))).2
  linarith

/-- Denominators above the fourth root (and the denominator 1): the weight is small. -/
theorem rs_far (n : ℕ) (hn : 4 ≤ n) (q : ℕ) (hq1 : 1 ≤ q)
    (hqs : (q : ℝ) ≤ Real.sqrt (n : ℝ)) (hq : ¬ (2 ≤ q ∧ q ≤ R n)) (β : ℝ) :
    resw n q β ≤ ((n : ℝ) + 1) * ((L n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hs0 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  by_cases h2 : 2 ≤ q
  · have hqR : R n < q := by
      by_contra h
      exact hq ⟨h2, not_lt.mp h⟩
    have hq0 : 0 < q := by omega
    have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
    have hφ : (0 : ℝ) < ((q.totient : ℕ) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
    have h4 : (n : ℝ) ≤ ((q : ℝ) ^ 2) ^ 2 := by
      have h : n < q ^ 4 :=
        lt_of_lt_of_le (gl_R_lt n) (Nat.pow_le_pow_left (Nat.succ_le_of_lt hqR) 4)
      have h' : (n : ℝ) < (q : ℝ) ^ 4 := by exact_mod_cast h
      calc (n : ℝ) ≤ (q : ℝ) ^ 4 := h'.le
        _ = ((q : ℝ) ^ 2) ^ 2 := by ring
    have hsq : Real.sqrt (n : ℝ) ≤ (q : ℝ) ^ 2 := (Real.sqrt_le_left (by positivity)).mpr h4
    have hlog : Nat.log 2 q ≤ L n := by
      have h1 : (q : ℝ) ^ 2 ≤ (n : ℝ) := (Real.le_sqrt' hqr).mp hqs
      have h2' : q ^ 2 ≤ n := by exact_mod_cast h1
      have h3 : 2 ^ (2 * Nat.log 2 q) ≤ n := by
        calc 2 ^ (2 * Nat.log 2 q) = (2 ^ Nat.log 2 q) ^ 2 := by rw [← pow_mul, mul_comm]
          _ ≤ q ^ 2 := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 2
          _ ≤ n := h2'
      exact cl_L_ge _ n h3
    have ht := PacketAllMassRemainingSupport.GB4Bad.totientLogLower q hq0
    have hlogr : (Nat.log 2 q : ℝ) + 1 ≤ (L n : ℝ) + 1 := by
      have h : (Nat.log 2 q : ℝ) ≤ (L n : ℝ) := by exact_mod_cast hlog
      linarith
    have h5 : ((q : ℝ) / ((q.totient : ℕ) : ℝ)) ^ 2 ≤ ((L n : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (le_trans ht hlogr) 2
    have hinv : 1 / ((q.totient : ℕ) : ℝ) ^ 2 ≤
        ((L n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ) := by
      have h1 : 1 / ((q.totient : ℕ) : ℝ) ^ 2 =
          ((q : ℝ) / ((q.totient : ℕ) : ℝ)) ^ 2 / (q : ℝ) ^ 2 := by
        field_simp
      rw [h1]
      exact div_le_div₀ (by positivity) h5 hs0 hsq
    calc resw n q β ≤ ((n : ℝ) + 1) / ((q.totient : ℕ) : ℝ) ^ 2 := rs_resw_le n q β
      _ = ((n : ℝ) + 1) * (1 / ((q.totient : ℕ) : ℝ) ^ 2) := by ring
      _ ≤ ((n : ℝ) + 1) * (((L n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = ((n : ℝ) + 1) * ((L n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ) := by ring
  · have hq1' : q = 1 := by omega
    have hbad : q ∣ 30 ∨ ¬ Squarefree q := by
      left
      rw [hq1']
      exact one_dvd 30
    rw [rs_resw_zero n q β hbad]
    positivity

/-- Denominators from 2 up to the fourth root at an active point: the weight is the summand of
`res_count` times `n + 1`. -/
theorem rs_near (n : ℕ) (hn : 1 ≤ n) (q a : ℕ) (z : ℝ) (hq : 2 ≤ q) (ha : a ≤ q)
    (hc : a.Coprime q) (hact : act n z) :
    resw n q (z - (a : ℝ) / (q : ℝ)) ≤ ((n : ℝ) + 1) *
      (if q ≤ Q n then ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (q : ℝ) /
          (((Q n : ℕ) : ℝ) * ((q.totient : ℕ) : ℝ) ^ 2)
        else ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2) := by
  have hq0 : 0 < q := by omega
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  have hφ : (0 : ℝ) < ((q.totient : ℕ) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
  have hQ1 : 1 ≤ Q n := rs_Q_pos n
  have hQr : (0 : ℝ) < ((Q n : ℕ) : ℝ) := by exact_mod_cast hQ1
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  by_cases hbad : q ∣ 30 ∨ ¬ Squarefree q
  · rw [rs_resw_zero n q _ hbad]
    by_cases hqQ : q ≤ Q n
    · rw [ite_eq_left hqQ]
      positivity
    · rw [ite_eq_right hqQ]
      positivity
  · have hsq : Squarefree q := by
      by_contra h
      exact hbad (Or.inr h)
    have hμ : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 = 1 := by
      have h := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
      exact_mod_cast h
    rw [rs_resw_val n q _ hbad, hμ]
    by_cases hqQ : q ≤ Q n
    · rw [ite_eq_left hqQ]
      obtain ⟨_, harc⟩ := hact
      have hβ := harc q a (by omega) hqQ ha hc
      have hpos : 0 < ((Q n : ℕ) : ℝ) / ((q : ℝ) * (n : ℝ)) := by positivity
      have hβ0 : 0 < |z - (a : ℝ) / (q : ℝ)| := lt_of_lt_of_le hpos hβ
      have h1 : 1 / |z - (a : ℝ) / (q : ℝ)| ≤ (q : ℝ) * (n : ℝ) / ((Q n : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hβ0 hQr]
        have h := (div_le_iff₀ (by positivity)).mp hβ
        linarith
      calc min ((n : ℝ) + 1) (1 / |z - (a : ℝ) / (q : ℝ)|) / ((q.totient : ℕ) : ℝ) ^ 2
          ≤ ((q : ℝ) * (n : ℝ) / ((Q n : ℕ) : ℝ)) / ((q.totient : ℕ) : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (le_trans (min_le_right _ _) h1) (by positivity)
        _ = (n : ℝ) * ((q : ℝ) / (((Q n : ℕ) : ℝ) * ((q.totient : ℕ) : ℝ) ^ 2)) := by
            field_simp
        _ ≤ ((n : ℝ) + 1) * ((q : ℝ) / (((Q n : ℕ) : ℝ) * ((q.totient : ℕ) : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ((n : ℝ) + 1) *
              (1 * (q : ℝ) / (((Q n : ℕ) : ℝ) * ((q.totient : ℕ) : ℝ) ^ 2)) := by
            rw [one_mul]
    · rw [ite_eq_right hqQ]
      calc min ((n : ℝ) + 1) (1 / |z - (a : ℝ) / (q : ℝ)|) / ((q.totient : ℕ) : ℝ) ^ 2
          ≤ ((n : ℝ) + 1) / ((q.totient : ℕ) : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = ((n : ℝ) + 1) * (1 / ((q.totient : ℕ) : ℝ) ^ 2) := by ring

/-- At most 34 points of a good set use the same fraction: they lie in two windows. -/
theorem rs_fibre (n : ℕ) (hn : 4 ≤ n) (T : Finset ℝ) (qf af : ℝ → ℕ)
    (hwin : ∀ x : ℝ, (win n T x).card ≤ 17) (happ : approx n T qf af) (q a : ℕ) :
    (((T.filter (fun z => 2 ≤ qf z ∧ qf z ≤ R n)).filter (fun z => qf z = q)).filter
      (fun z => af z = a)).card ≤ 34 := by
  classical
  have hsub : ((T.filter (fun z => 2 ≤ qf z ∧ qf z ≤ R n)).filter (fun z => qf z = q)).filter
      (fun z => af z = a) ⊆
      win n T ((a : ℝ) / (q : ℝ) - 1 / (2 : ℝ) ^ L n) ∪ win n T ((a : ℝ) / (q : ℝ)) := by
    intro z hz
    obtain ⟨hz1, hza⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz2, hzq⟩ := Finset.mem_filter.mp hz1
    obtain ⟨hzT, _⟩ := Finset.mem_filter.mp hz2
    obtain ⟨hq1, _, _, _, hβ⟩ := happ z hzT
    rw [hzq, hza] at hβ
    rw [hzq] at hq1
    have hclose := rs_close n q hn hq1 _ hβ
    obtain ⟨hlo, hhi⟩ := abs_le.mp hclose
    rw [Finset.mem_union, mem_win, mem_win]
    by_cases hle : z ≤ (a : ℝ) / (q : ℝ)
    · left
      exact ⟨hzT, by linarith, by linarith⟩
    · right
      have hlt := not_le.mp hle
      exact ⟨hzT, by linarith, by linarith⟩
  calc (((T.filter (fun z => 2 ≤ qf z ∧ qf z ≤ R n)).filter (fun z => qf z = q)).filter
        (fun z => af z = a)).card
      ≤ (win n T ((a : ℝ) / (q : ℝ) - 1 / (2 : ℝ) ^ L n) ∪
          win n T ((a : ℝ) / (q : ℝ))).card := Finset.card_le_card hsub
    _ ≤ (win n T ((a : ℝ) / (q : ℝ) - 1 / (2 : ℝ) ^ L n)).card +
          (win n T ((a : ℝ) / (q : ℝ))).card := Finset.card_union_le _ _
    _ ≤ 17 + 17 := Nat.add_le_add (hwin _) (hwin _)

/-- Double counting: a sum of a function of the denominator over points whose fractions lie in
given sets, with at most 34 points for each fraction. -/
theorem rs_double (T : Finset ℝ) (qf af : ℝ → ℕ) (I : Finset ℕ) (S : ℕ → Finset ℕ)
    (W : ℕ → ℝ) (hW : ∀ q, 0 ≤ W q) (hq : ∀ z ∈ T, qf z ∈ I)
    (ha : ∀ z ∈ T, af z ∈ S (qf z))
    (hfib : ∀ q a : ℕ,
      ((T.filter (fun z => qf z = q)).filter (fun z => af z = a)).card ≤ 34) :
    (∑ z ∈ T, W (qf z)) ≤ 34 * ∑ q ∈ I, ((S q).card : ℝ) * W q := by
  have h1 : (∑ z ∈ T, W (qf z)) = ∑ q ∈ I, ∑ z ∈ T.filter (fun z => qf z = q), W (qf z) :=
    (Finset.sum_fiberwise_of_maps_to hq (fun z => W (qf z))).symm
  rw [h1, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q _
  have hmaps : ∀ z ∈ T.filter (fun z => qf z = q), af z ∈ S q := by
    intro z hz
    obtain ⟨hzT, hzq⟩ := Finset.mem_filter.mp hz
    have h := ha z hzT
    rw [hzq] at h
    exact h
  have h2 : (∑ z ∈ T.filter (fun z => qf z = q), W (qf z)) =
      ∑ a ∈ S q, ∑ z ∈ (T.filter (fun z => qf z = q)).filter (fun z => af z = a),
        W (qf z) :=
    (Finset.sum_fiberwise_of_maps_to hmaps (fun z => W (qf z))).symm
  rw [h2]
  have hinner : ∀ a ∈ S q,
      (∑ z ∈ (T.filter (fun z => qf z = q)).filter (fun z => af z = a), W (qf z)) ≤
        34 * W q := by
    intro a _
    have h3 : ∀ z ∈ (T.filter (fun z => qf z = q)).filter (fun z => af z = a),
        W (qf z) = W q := by
      intro z hz
      have hz1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
      rw [hz1]
    rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul]
    have h4 : ((((T.filter (fun z => qf z = q)).filter (fun z => af z = a)).card : ℕ) : ℝ) ≤
        34 := by
      exact_mod_cast hfib q a
    exact mul_le_mul_of_nonneg_right h4 (hW q)
  calc (∑ a ∈ S q, ∑ z ∈ (T.filter (fun z => qf z = q)).filter (fun z => af z = a),
        W (qf z))
      ≤ ∑ a ∈ S q, 34 * W q := Finset.sum_le_sum hinner
    _ = 34 * (((S q).card : ℝ) * W q) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- The resonance weights of the active boundary points add up to little. -/
theorem resonance_sum (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∀ (T : Finset ℝ) (qf af : ℝ → ℕ),
    good n T → approx n T qf af →
    (∑ z ∈ T, resw n (qf z) (z - (af z : ℝ) / (qf z : ℝ))) ≤ ε * (n : ℝ) := by
  obtain ⟨N1, hcard⟩ := card_bound (ε / 16) (by positivity)
  obtain ⟨N2, hres⟩ := res_count (ε / 136) (by positivity)
  refine ⟨max (max N1 N2) 16, fun n hn T qf af hgood happ => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hn
  have hn4 : 4 ≤ n := by omega
  have hcardT := hcard n hn1 T hgood
  obtain ⟨hact, hwin⟩ := hgood
  have hnr : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hs0 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  have hss : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
  -- the denominators above the fourth root
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    have h : Real.exp 1 ≤ (n : ℝ) := by
      have h' := Real.exp_one_lt_d9
      linarith
    exact (Real.le_log_iff_exp_le hn0).mpr h
  have hLlog : (L n : ℝ) ≤ Real.log (n : ℝ) := by
    have h4 : (4 : ℝ) ^ L n ≤ (n : ℝ) := by exact_mod_cast gl_pow_le n hn4
    have h5 : Real.log ((4 : ℝ) ^ L n) ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) h4
    rw [Real.log_pow] at h5
    have h6 : (1 : ℝ) ≤ Real.log 4 := by
      have h7 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      have h8 := Real.log_two_gt_d9
      linarith
    have h9 : (0 : ℝ) ≤ (L n : ℝ) := Nat.cast_nonneg _
    calc (L n : ℝ) = (L n : ℝ) * 1 := (mul_one _).symm
      _ ≤ (L n : ℝ) * Real.log 4 := mul_le_mul_of_nonneg_left h6 h9
      _ ≤ Real.log (n : ℝ) := h5
  have hL2 : ((L n : ℝ) + 1) ^ 2 ≤ 4 * Real.log (n : ℝ) ^ 6 := by
    have h5 : ((L n : ℝ) + 1) ^ 2 ≤ (2 * Real.log (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h6 : Real.log (n : ℝ) ^ 2 ≤ Real.log (n : ℝ) ^ 6 :=
      pow_le_pow_right₀ hlog1 (by norm_num)
    calc ((L n : ℝ) + 1) ^ 2 ≤ (2 * Real.log (n : ℝ)) ^ 2 := h5
      _ = 4 * Real.log (n : ℝ) ^ 2 := by ring
      _ ≤ 4 * Real.log (n : ℝ) ^ 6 := mul_le_mul_of_nonneg_left h6 (by norm_num)
  have hb2 : ((n : ℝ) + 1) * ((L n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ) ≤
      8 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 6) := by
    rw [div_le_iff₀ hs0]
    calc ((n : ℝ) + 1) * ((L n : ℝ) + 1) ^ 2
        ≤ (2 * (n : ℝ)) * (4 * Real.log (n : ℝ) ^ 6) :=
          mul_le_mul (by linarith) hL2 (by positivity) (by positivity)
      _ = 8 * Real.log (n : ℝ) ^ 6 * (n : ℝ) := by ring
      _ = 8 * Real.log (n : ℝ) ^ 6 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by rw [hss]
      _ = 8 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 6) * Real.sqrt (n : ℝ) := by ring
  have hfar : (∑ z ∈ T.filter (fun z => ¬ (2 ≤ qf z ∧ qf z ≤ R n)),
      resw n (qf z) (z - (af z : ℝ) / (qf z : ℝ))) ≤ ε / 2 * (n : ℝ) := by
    have hb : ∀ z ∈ T.filter (fun z => ¬ (2 ≤ qf z ∧ qf z ≤ R n)),
        resw n (qf z) (z - (af z : ℝ) / (qf z : ℝ)) ≤
          ((n : ℝ) + 1) * ((L n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ) := by
      intro z hz
      obtain ⟨hzT, hzq⟩ := Finset.mem_filter.mp hz
      obtain ⟨hq1, hqs, _, _, _⟩ := happ z hzT
      exact rs_far n hn4 (qf z) hq1 hqs hzq _
    have h1 := Finset.sum_le_card_nsmul _ _ _ hb
    rw [nsmul_eq_mul] at h1
    have h2 : ((T.filter (fun z => ¬ (2 ≤ qf z ∧ qf z ≤ R n))).card : ℝ) ≤ (T.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    calc (∑ z ∈ T.filter (fun z => ¬ (2 ≤ qf z ∧ qf z ≤ R n)),
          resw n (qf z) (z - (af z : ℝ) / (qf z : ℝ)))
        ≤ ((T.filter (fun z => ¬ (2 ≤ qf z ∧ qf z ≤ R n))).card : ℝ) *
            (((n : ℝ) + 1) * ((L n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) := h1
      _ ≤ (T.card : ℝ) * (8 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 6)) :=
          mul_le_mul h2 hb2 (by positivity) (Nat.cast_nonneg _)
      _ = 8 * ((T.card : ℝ) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 6) := by ring
      _ ≤ 8 * (ε / 16 * (n : ℝ)) := mul_le_mul_of_nonneg_left hcardT (by norm_num)
      _ = ε / 2 * (n : ℝ) := by ring
  -- the denominators from 2 up to the fourth root
  have hnear : (∑ z ∈ T.filter (fun z => 2 ≤ qf z ∧ qf z ≤ R n),
      resw n (qf z) (z - (af z : ℝ) / (qf z : ℝ))) ≤ ε / 2 * (n : ℝ) := by
    obtain ⟨W, hW⟩ : ∃ W : ℕ → ℝ, ∀ q, W q = ((n : ℝ) + 1) *
        (if q ≤ Q n then ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (q : ℝ) /
            (((Q n : ℕ) : ℝ) * ((q.totient : ℕ) : ℝ) ^ 2)
          else ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2) :=
      ⟨_, fun _ => rfl⟩
    have hW0 : ∀ q, 0 ≤ W q := by
      intro q
      rw [hW q]
      by_cases hqQ : q ≤ Q n
      · rw [ite_eq_left hqQ]
        positivity
      · rw [ite_eq_right hqQ]
        positivity
    have hS : ∀ q : ℕ, ∃ S : Finset ℕ, S.card = cnt2 n q ∧
        ∀ a : ℕ, a ∈ S ↔ a < q + 1 ∧ a.Coprime q ∧
          (L n : ℝ) / 2 - 13 < P (L n) ((a : ℝ) / (q : ℝ)) := fun q => rs_cnt2_spec n q
    choose S hScard hSmem using hS
    have hA : ∀ z ∈ T.filter (fun z => 2 ≤ qf z ∧ qf z ≤ R n),
        resw n (qf z) (z - (af z : ℝ) / (qf z : ℝ)) ≤ W (qf z) := by
      intro z hz
      obtain ⟨hzT, hzq, _⟩ := Finset.mem_filter.mp hz
      obtain ⟨_, _, hactz⟩ := hact z hzT
      obtain ⟨_, _, ha, hc, _⟩ := happ z hzT
      rw [hW]
      exact rs_near n (by omega) (qf z) (af z) z hzq ha hc hactz
    have hB := rs_double (T.filter (fun z => 2 ≤ qf z ∧ qf z ≤ R n)) qf af
      (Finset.Icc 2 (R n)) S W hW0
      (by
        intro z hz
        obtain ⟨_, hzq1, hzq2⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_Icc.mpr ⟨hzq1, hzq2⟩)
      (by
        intro z hz
        obtain ⟨hzT, _, _⟩ := Finset.mem_filter.mp hz
        obtain ⟨_, _, hactz⟩ := hact z hzT
        obtain ⟨hq1, _, ha, hc, hβ⟩ := happ z hzT
        obtain ⟨hPz, _⟩ := hactz
        rw [hSmem]
        exact ⟨by omega, hc, rs_packet n z _ (rs_close n (qf z) hn4 hq1 _ hβ) hPz⟩)
      (fun q a => rs_fibre n hn4 T qf af hwin happ q a)
    have hC : (∑ q ∈ Finset.Icc 2 (R n), ((S q).card : ℝ) * W q) ≤
        ((n : ℝ) + 1) * (ε / 136) := by
      have hr := hres n hn2
      have h1 : ∀ q ∈ Finset.Icc 2 (R n), ((S q).card : ℝ) * W q = ((n : ℝ) + 1) *
          (if q ≤ Q n then
            ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cnt2 n q : ℝ) * (q : ℝ) /
              (((Q n : ℕ) : ℝ) * ((q.totient : ℕ) : ℝ) ^ 2)
          else ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cnt2 n q : ℝ) /
            ((q.totient : ℕ) : ℝ) ^ 2) := by
        intro q _
        rw [hW q, hScard q]
        by_cases hqQ : q ≤ Q n
        · rw [ite_eq_left hqQ, ite_eq_left hqQ]
          ring
        · rw [ite_eq_right hqQ, ite_eq_right hqQ]
          ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_ite]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans (add_le_add ?_ ?_) hr
      · apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro q hq
          obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq1).1, hq2⟩
        · intro q _ _
          positivity
      · apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro q hq
          obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
          exact Finset.mem_Ioc.mpr ⟨not_le.mp hq2, (Finset.mem_Icc.mp hq1).2⟩
        · intro q _ _
          positivity
    calc (∑ z ∈ T.filter (fun z => 2 ≤ qf z ∧ qf z ≤ R n),
          resw n (qf z) (z - (af z : ℝ) / (qf z : ℝ)))
        ≤ ∑ z ∈ T.filter (fun z => 2 ≤ qf z ∧ qf z ≤ R n), W (qf z) := Finset.sum_le_sum hA
      _ ≤ 34 * ∑ q ∈ Finset.Icc 2 (R n), ((S q).card : ℝ) * W q := hB
      _ ≤ 34 * (((n : ℝ) + 1) * (ε / 136)) := mul_le_mul_of_nonneg_left hC (by norm_num)
      _ ≤ 34 * ((2 * (n : ℝ)) * (ε / 136)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 2 * (n : ℝ) := by ring
  have hsplit := Finset.sum_filter_add_sum_filter_not T (fun z => 2 ≤ qf z ∧ qf z ≤ R n)
    (fun z => resw n (qf z) (z - (af z : ℝ) / (qf z : ℝ)))
  calc (∑ z ∈ T, resw n (qf z) (z - (af z : ℝ) / (qf z : ℝ)))
      = (∑ z ∈ T.filter (fun z => 2 ≤ qf z ∧ qf z ≤ R n),
          resw n (qf z) (z - (af z : ℝ) / (qf z : ℝ))) +
        (∑ z ∈ T.filter (fun z => ¬ (2 ≤ qf z ∧ qf z ≤ R n)),
          resw n (qf z) (z - (af z : ℝ) / (qf z : ℝ))) := hsplit.symm
    _ ≤ ε / 2 * (n : ℝ) + ε / 2 * (n : ℝ) := (add_le_add hnear hfar)
    _ = ε * (n : ℝ) := by ring

end
end LongLag0b

namespace LongLag0b
noncomputable section

/-- Dirichlet: a fraction with denominator at most the square root, at distance at most
`1 / (q sqrt n)`. -/
theorem eg_dirichlet (n : ℕ) (hn : 1 ≤ n) (z : ℝ) (h0 : 0 < z) (h1 : z < 1) :
    ∃ q a : ℕ, 1 ≤ q ∧ ((q : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) ∧ a ≤ q ∧ a.Coprime q ∧
      |z - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * Real.sqrt (n : ℝ)) := by
  have hM : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.mpr hn
  obtain ⟨q, a, hq1, hqM, haq, hcop, hd⟩ := ctr_rat z h0 h1 (Nat.sqrt n) hM
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hs1 : ((Nat.sqrt n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := Real.nat_sqrt_le_real_sqrt
  have hs2 : Real.sqrt (n : ℝ) < ((Nat.sqrt n : ℕ) : ℝ) + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  have hsp : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hqM' : ((q : ℕ) : ℝ) ≤ ((Nat.sqrt n : ℕ) : ℝ) := by exact_mod_cast hqM
  refine ⟨q, a, hq1, le_trans hqM' hs1, haq, hcop, le_trans hd ?_⟩
  apply one_div_le_one_div_of_le (by positivity)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hs2.le hqpos.le

/-- The engine: the signed excess of every window of lags above `n / 2` against the mask
coefficients is `o(n)`. -/
theorem engine (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∀ H1 H2 : ℕ, n / 2 ≤ H1 → H2 ≤ n →
    |∑ h ∈ Finset.Ioc H1 H2, D n h * V n h| ≤ ε * (n : ℝ) := by
  obtain ⟨N1, hbs⟩ := boundary_set
  obtain ⟨C, hC, N2, hpt⟩ := point_bound
  obtain ⟨N3, hcard⟩ := card_bound (ε / (4 * C)) (by positivity)
  obtain ⟨N4, hres⟩ := resonance_sum (ε / 4) (by positivity)
  refine ⟨max (max N1 N2) (max (max N3 N4) 1), fun n hn H1 H2 hH1 hH2 => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨⟨hn1, hn2⟩, ⟨hn3, hn4⟩, hn0⟩ := hn
  obtain ⟨T, hgood, hint⟩ := hbs n hn1
  have hdir : ∀ z ∈ T, ∃ q a : ℕ, 1 ≤ q ∧ ((q : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) ∧ a ≤ q ∧
      a.Coprime q ∧ |z - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * Real.sqrt (n : ℝ)) := by
    intro z hz
    obtain ⟨hz0, hz1, _⟩ := hgood.1 z hz
    exact eg_dirichlet n hn0 z hz0 hz1
  choose! qf af hqa using hdir
  have happ : approx n T qf af := hqa
  rw [lag_sum_integral]
  have h1 := hint (Gf n H1 H2) (Gd n H1 H2) (Gf_hasDerivAt n H1 H2) (Gd_continuous n H1 H2)
  have h2 : ∀ z ∈ T, |Gf n H1 H2 z| ≤ C * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 6 +
      resw n (qf z) (z - (af z : ℝ) / (qf z : ℝ)) := by
    intro z hz
    obtain ⟨hq1, hqs, haq, hcop, hd⟩ := hqa z hz
    exact hpt n hn2 H1 H2 hH1 hH2 (qf z) (af z) z hq1 hqs haq hcop hd
  have h3 : (∑ z ∈ T, |Gf n H1 H2 z|) ≤
      (T.card : ℝ) * (C * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 6) +
        ∑ z ∈ T, resw n (qf z) (z - (af z : ℝ) / (qf z : ℝ)) := by
    have h := Finset.sum_le_sum h2
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h
    exact h
  have h4 := hcard n hn3 T hgood
  have h5 := hres n hn4 T qf af hgood happ
  have h6 : (T.card : ℝ) * (C * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 6) =
      C * ((T.card : ℝ) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 6) := by ring
  have h7 : C * ((T.card : ℝ) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 6) ≤
      C * (ε / (4 * C) * (n : ℝ)) := mul_le_mul_of_nonneg_left h4 hC.le
  have h8 : C * (ε / (4 * C) * (n : ℝ)) = ε / 4 * (n : ℝ) := by
    field_simp
  linarith

end
end LongLag0b

namespace LongLag0b
noncomputable section

/-- The mask coefficients at lags above `n / 2` are small in the mean. -/
theorem V_l1 (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N,
    (∑ h ∈ Finset.Ioc (n / 2) n, |V n h|) ≤ ε * (n : ℝ) := by
  obtain ⟨N1, hbs⟩ := boundary_set
  obtain ⟨N3, hcard⟩ := card_bound ε hε
  refine ⟨max (max N1 N3) 3, fun n hn => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨⟨hn1, hn3⟩, hn0⟩ := hn
  obtain ⟨T, hgood, hint⟩ := hbs n hn1
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  -- each coefficient
  have hV : ∀ h ∈ Finset.Ioc (n / 2) n, |V n h| ≤ 2 * (T.card : ℝ) / ((n : ℝ) + 1) := by
    intro h hh
    rw [Finset.mem_Ioc] at hh
    have hh1 : 1 ≤ h := by omega
    have hhR : ((n : ℝ) + 1) / 2 ≤ (h : ℝ) := by
      have h2 : n + 1 ≤ 2 * h := by omega
      have h3 : ((n + 1 : ℕ) : ℝ) ≤ ((2 * h : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at h3
      linarith
    have hh0 : (0 : ℝ) < (h : ℝ) := by linarith
    have h1 := hint (sw h) (fun t => Real.cos ((2 : ℝ) * Real.pi * (h : ℝ) * t))
      (sw_hasDerivAt h hh1) (by fun_prop)
    have hVdef : V n h = ∫ t in (0 : ℝ)..1,
        (B n).indicator (fun t => Real.cos ((2 : ℝ) * Real.pi * (h : ℝ) * t)) t := rfl
    rw [hVdef]
    have hden : (0 : ℝ) < 2 * Real.pi * (h : ℝ) := by positivity
    have h2 : ∀ z ∈ T, |sw h z| ≤ 1 / (2 * Real.pi * (h : ℝ)) := by
      intro z _
      unfold sw
      rw [abs_div, abs_of_pos hden]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hden.le
    have h3 : (∑ z ∈ T, |sw h z|) ≤ (T.card : ℝ) * (1 / (2 * Real.pi * (h : ℝ))) := by
      have h := Finset.sum_le_sum h2
      rw [Finset.sum_const, nsmul_eq_mul] at h
      exact h
    have hc0 : (0 : ℝ) ≤ (T.card : ℝ) := Nat.cast_nonneg _
    have h4 : 1 / (2 * Real.pi * (h : ℝ)) ≤ 1 / ((n : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by linarith)
      nlinarith
    have h5 : (T.card : ℝ) * (1 / (2 * Real.pi * (h : ℝ))) ≤ (T.card : ℝ) * (1 / ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left h4 hc0
    have h6 : 2 * (T.card : ℝ) / ((n : ℝ) + 1) = 2 * ((T.card : ℝ) * (1 / ((n : ℝ) + 1))) := by ring
    rw [h6]
    linarith
  have hsum := Finset.sum_le_card_nsmul (Finset.Ioc (n / 2) n) (fun h => |V n h|)
    (2 * (T.card : ℝ) / ((n : ℝ) + 1)) hV
  rw [Nat.card_Ioc, nsmul_eq_mul] at hsum
  have hk : ((n - n / 2 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) / 2 := by
    have h2 : 2 * (n - n / 2) ≤ n + 1 := by omega
    have h3 : ((2 * (n - n / 2) : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h3
    linarith
  have hc0 : (0 : ℝ) ≤ (T.card : ℝ) := Nat.cast_nonneg _
  have hT : ((n - n / 2 : ℕ) : ℝ) * (2 * (T.card : ℝ) / ((n : ℝ) + 1)) ≤ (T.card : ℝ) := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have h1 : ((n - n / 2 : ℕ) : ℝ) * (2 * (T.card : ℝ) / ((n : ℝ) + 1)) ≤
        (((n : ℝ) + 1) / 2) * (2 * (T.card : ℝ) / ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    have h2 : (((n : ℝ) + 1) / 2) * (2 * (T.card : ℝ) / ((n : ℝ) + 1)) = (T.card : ℝ) := by
      field_simp
    linarith
  -- the cardinality is small
  have hcb := hcard n hn3 T hgood
  have hs1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h1 := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (n : ℝ) by linarith)
    rwa [Real.sqrt_one] at h1
  have hl1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp 1 ≤ (n : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hl6 : (1 : ℝ) ≤ Real.log (n : ℝ) ^ 6 := one_le_pow₀ hl1
  have hcard1 : (T.card : ℝ) ≤ (T.card : ℝ) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ^ 6 := by
    have h1 : (T.card : ℝ) ≤ (T.card : ℝ) * Real.sqrt (n : ℝ) := by nlinarith
    have h2 : (0 : ℝ) ≤ (T.card : ℝ) * Real.sqrt (n : ℝ) := by positivity
    nlinarith
  linarith

end
end LongLag0b

namespace LongLag0b
noncomputable section

/-- The verified comparison of the wheel correlation with the wheel density
(module `Task97f2f73c3f4d394af1f5c84a`). -/
theorem wheel_cmp (m h : ℕ) :
    |∑ k ∈ Finset.range m, wheel k * wheel (k + h) - (m : ℝ) * c30 h| ≤ (450 : ℝ) :=
  Conjectures.Cuts.Task97f2f73c3f4d394af1f5c84a m h

theorem wn_three (l : ℕ) : 3 * l + 1 ≤ 4 ^ l := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    have h1 : 4 ^ (l + 1) = 4 * 4 ^ l := by ring
    rw [h1]
    omega

theorem wn_two_sq (l : ℕ) : 2 * l ^ 2 ≤ 4 ^ l := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    have h0 := wn_three l
    have h1 : 4 ^ (l + 1) = 4 * 4 ^ l := by ring
    have h2 : 2 * (l + 1) ^ 2 = 2 * l ^ 2 + (4 * l + 2) := by ring
    rw [h1, h2]
    omega

/-- Lags above `n / 2` are above the short range of the statement. -/
theorem window_low (n : ℕ) (hn : 4 ≤ n) (h : ℕ) (hh : n / 2 < h) : L n ^ 2 + 1 ≤ h := by
  have h1 : 4 ^ L n ≤ n := gl_pow_le n hn
  have h2 := wn_two_sq (L n)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = L n ^ 2 := ⟨_, rfl⟩
  rw [← hm] at h2 ⊢
  omega

/-- Lags above `n / 2` are above the square root. -/
theorem window_sqrt (n : ℕ) (hn : 4 ≤ n) (h : ℕ) (hh : n / 2 < h) : n.sqrt < h := by
  rw [Nat.sqrt_lt]
  have h3 : 3 ≤ h := by omega
  have h4 : n + 1 ≤ 2 * h := by omega
  nlinarith

/-- First statement, with the definitions of this file. -/
theorem main_0b : ∃ N : ℕ, ∀ n ≥ N, Even n →
    ((2 : ℝ) * ∑ h ∈ Finset.Icc (L n ^ (2 : ℕ) + (1 : ℕ)) n,
      if n.sqrt < h ∧ n / (2 : ℕ) < h then
        (A n h (high n) - ((n + (1 : ℕ) - h : ℕ) : ℝ) * c30 h) * V n h else (0 : ℝ)) ≤
      (n : ℝ) / (9216 : ℝ) := by
  obtain ⟨N, hN⟩ := engine (1 / 18432) (by norm_num)
  refine ⟨max N 4, fun n hn _ => ?_⟩
  have hn1 : N ≤ n := le_trans (le_max_left _ _) hn
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hsum : (∑ h ∈ Finset.Icc (L n ^ (2 : ℕ) + (1 : ℕ)) n,
      if n.sqrt < h ∧ n / (2 : ℕ) < h then
        (A n h (high n) - ((n + (1 : ℕ) - h : ℕ) : ℝ) * c30 h) * V n h else (0 : ℝ)) =
      ∑ h ∈ Finset.Ioc (n / 2) n, D n h * V n h := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext h
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨_, h2⟩, _, h4⟩
        exact ⟨h4, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨window_low n hn4 h h1, h2⟩, window_sqrt n hn4 h h1, h1⟩
    · intro h _
      rfl
  rw [hsum]
  have h := hN n hn1 (n / 2) n le_rfl le_rfl
  have h' := (abs_le.mp h).2
  linarith

/-- Second statement, with the definitions of this file. -/
theorem main_09 : ∃ N : ℕ, ∀ n ≥ N, Even n →
    (2 : ℝ) * ∑ h ∈ Finset.Icc (Max.max (L n ^ (2 : ℕ) + (1 : ℕ)) (n / (2 : ℕ) + (1 : ℕ))) n,
      (A n h (high n) - A n h wheel) * V n h ≤ (n : ℝ) / (2304 : ℝ) := by
  obtain ⟨N1, hN1⟩ := engine (1 / 9216) (by norm_num)
  obtain ⟨N2, hN2⟩ := V_l1 (1 / (9216 * 450)) (by norm_num)
  refine ⟨max (max N1 N2) 4, fun n hn _ => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hmax : Max.max (L n ^ (2 : ℕ) + (1 : ℕ)) (n / (2 : ℕ) + (1 : ℕ)) = n / 2 + 1 :=
    max_eq_right (window_low n hn4 (n / 2 + 1) (Nat.lt_succ_self _))
  have hIcc : Finset.Icc (n / 2 + 1) n = Finset.Ioc (n / 2) n := by
    ext h
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hmax, hIcc]
  have hterm : ∀ h ∈ Finset.Ioc (n / 2) n,
      (A n h (high n) - A n h wheel) * V n h ≤ D n h * V n h + 450 * |V n h| := by
    intro h _
    have hc : |A n h wheel - ((n + (1 : ℕ) - h : ℕ) : ℝ) * c30 h| ≤ 450 :=
      wheel_cmp (n + 1 - h) h
    have hd : (A n h (high n) - A n h wheel) =
        D n h - (A n h wheel - ((n + (1 : ℕ) - h : ℕ) : ℝ) * c30 h) := by
      unfold D
      ring
    rw [hd, sub_mul]
    have h1 : |(A n h wheel - ((n + (1 : ℕ) - h : ℕ) : ℝ) * c30 h) * V n h| ≤ 450 * |V n h| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    have h2 := neg_abs_le ((A n h wheel - ((n + (1 : ℕ) - h : ℕ) : ℝ) * c30 h) * V n h)
    linarith
  have h1 := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have h2 := (abs_le.mp (hN1 n hn1 (n / 2) n le_rfl le_rfl)).2
  have h3 := hN2 n hn2
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

end
end LongLag0b

theorem Conjectures.Cuts.Task0b1b6b5438d48e6ec02b6121 : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(x2 x3) / (↑x5 * ↑x3)}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => if x5 ^ (3 : ℕ) ≤ x4 then x1 x5 else (0 : ℝ); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => x1 x6 - x4 x5 x6; have x6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ)); have x7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(x6 x7); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ x3 x8 ∧ (1 / 2 : ℝ) < x7 x8 x9}; have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((x8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x10 : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun (x10 x11 : ℕ) (x12 : ℕ → ℝ) => ∑ x13 ∈ Finset.range (x10 + (1 : ℕ) - x11), x12 x13 * x12 (x13 + x11); have x11 : ℕ → ℝ := fun (x11 : ℕ) => if (2 : ℕ) ∣ x11 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x11 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x11 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ); ∃ (x12 : ℕ), ∀ x13 ≥ x12, Even x13 → ((2 : ℝ) * ∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13, if x13.sqrt < x16 ∧ x13 / (2 : ℕ) < x16 then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ)) ≤ ↑x13 / (9216 : ℝ)) := by
  exact LongLag0b.main_0b
