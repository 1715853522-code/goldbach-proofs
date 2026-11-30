import Mathlib
import Main
import Conjectures.Goldbach.FrontierSqrtModulusArcBand
import Conjectures.Goldbach.PacketEvenMaskPrimitive
import Conjectures.Goldbach.PacketMaskLogDecay

namespace PacketLongBlockMean

noncomputable section

/-- Prime logarithm weight. -/
def w (k : ℕ) : ℝ := if Nat.Prime k then Real.log (k : ℝ) else (0 : ℝ)

def Q (n : ℕ) : ℕ := Nat.log (2 : ℕ) (n + (2 : ℕ)) ^ (2 : ℕ)

def arcs (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ (q : ℕ) (a : ℕ), (1 : ℕ) ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ ((Q n : ℕ) : ℝ) / ((q : ℝ) * (n : ℝ))}

def low (n k : ℕ) : ℝ := if k ^ (3 : ℕ) ≤ n then w k else (0 : ℝ)

def high (n k : ℕ) : ℝ := w k - low n k

def L (n : ℕ) : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) n / (2 : ℕ))

def K (n : ℕ) (t : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (L n), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (j + (1 : ℕ)) * t)) /
    ((L n : ℕ) : ℝ)

def B (n : ℕ) : Set ℝ := {t : ℝ | t ∉ arcs n ∧ (1 / 2 : ℝ) < K n t}

def V (n h : ℕ) : ℝ :=
  intervalIntegral ((B n).indicator fun (t : ℝ) => Real.cos ((2 : ℝ) * Real.pi * (h : ℝ) * t))
    (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume

def A (n h : ℕ) (f : ℕ → ℝ) : ℝ := ∑ k ∈ Finset.range (n + (1 : ℕ) - h), f k * f (k + h)

def c30 (h : ℕ) : ℝ :=
  if (2 : ℕ) ∣ h then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ h then (2 : ℝ) else (1 : ℝ)) *
    if (5 : ℕ) ∣ h then (4 : ℝ) else (3 : ℝ) else (0 : ℝ)

def X0 (n : ℕ) : Finset ℕ :=
  {h ∈ Finset.Icc (L n ^ (2 : ℕ) + (1 : ℕ)) n | Even h ∧ h ≤ n.sqrt.sqrt}

def X (n : ℕ) : Finset ℕ :=
  X0 n \ {h ∈ X0 n | h < ⌊Real.exp (((L n : ℕ) : ℝ) / (16 : ℝ))⌋₊}

def D (n h : ℕ) : ℝ := A n h (high n) - ((n + (1 : ℕ) - h : ℕ) : ℝ) * c30 h

def M (n h : ℕ) : ℝ :=
  (∑ k ∈ ({k ∈ X n | Nat.log (2 : ℕ) k = Nat.log (2 : ℕ) h} : Finset ℕ), V n k) /
    ((({k ∈ X n | Nat.log (2 : ℕ) k = Nat.log (2 : ℕ) h} : Finset ℕ).card : ℕ) : ℝ)

/-- Measure of the mask inside the unit interval. -/
def mu (n : ℕ) : ℝ :=
  intervalIntegral ((B n).indicator (fun _ => (1 : ℝ))) (0 : ℝ) 1 MeasureTheory.volume

theorem mu_nonneg (n : ℕ) : 0 ≤ mu n :=
  intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1)
    (fun t _ => Set.indicator_nonneg (fun _ _ => by norm_num) t)

theorem mask_decay (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (1 + Real.log (n : ℝ)) ^ d * mu n ≤ ε :=
  Conjectures.Goldbach.PacketMaskLogDecay d ε hε

theorem evenMask (n a m : ℕ) :
    |∑ j ∈ Finset.range m, V n (2 * (a + j))| ≤
      intervalIntegral ((B n).indicator (fun t => if Real.sin (2 * Real.pi * t) = 0 then (m : ℝ)
        else min (m : ℝ) (1 / |Real.sin (2 * Real.pi * t)|))) (0 : ℝ) 1 MeasureTheory.volume :=
  Conjectures.Goldbach.PacketEvenMaskPrimitive n a m

theorem mem_X {n h : ℕ} : h ∈ X n ↔ (L n ^ 2 + 1 ≤ h ∧ h ≤ n ∧ Even h ∧ h ≤ n.sqrt.sqrt ∧
    ⌊Real.exp ((L n : ℝ) / 16)⌋₊ ≤ h) := by
  unfold X X0
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, not_and, not_lt]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
    exact ⟨h1, h2, h3, h4, h5 ⟨⟨h1, h2⟩, h3, h4⟩⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨⟨h1, h2⟩, h3, h4⟩, fun _ => h5⟩

/-- A nonempty set of even numbers that contains every even number between two of its members
is a run of consecutive even numbers. -/
theorem fibre_image (F : Finset ℕ) (hne : F.Nonempty) (hev : ∀ x ∈ F, Even x)
    (hpos : ∀ x ∈ F, 2 ≤ x)
    (hconv : ∀ x ∈ F, ∀ z ∈ F, ∀ y, Even y → x ≤ y → y ≤ z → y ∈ F) :
    ∃ a m : ℕ, 1 ≤ a ∧ 1 ≤ m ∧ 2 * (a + m - 1) ∈ F ∧
      F = (Finset.range m).image (fun j => 2 * (a + j)) := by
  have hmin := F.min'_mem hne
  have hmax := F.max'_mem hne
  obtain ⟨a, ha⟩ := hev _ hmin
  obtain ⟨c, hc⟩ := hev _ hmax
  have hle : F.min' hne ≤ F.max' hne := F.min'_le _ hmax
  have h2 := hpos _ hmin
  refine ⟨a, c - a + 1, by omega, by omega, ?_, ?_⟩
  · have h3 : 2 * (a + (c - a + 1) - 1) = F.max' hne := by omega
    rw [h3]
    exact hmax
  · ext y
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · intro hy
      obtain ⟨d, hd⟩ := hev y hy
      have h1 : F.min' hne ≤ y := F.min'_le y hy
      have h4 : y ≤ F.max' hne := F.le_max' y hy
      exact ⟨d - a, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      exact hconv _ hmin _ hmax _ (even_two_mul _) (by omega) (by omega)

theorem arcs_measurable (n : ℕ) : MeasurableSet (arcs n) := by
  have h : arcs n = ⋃ q : ℕ, ⋃ a : ℕ, ({t : ℝ | 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q}
      ∩ {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) / ((q : ℝ) * (n : ℝ))}) := by
    ext t
    simp only [arcs, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨q, a, h1, h2, h3, h4, h5⟩
      exact ⟨q, a, ⟨h1, h2, h3, h4⟩, h5⟩
    · rintro ⟨q, a, ⟨h1, h2, h3, h4⟩, h5⟩
      exact ⟨q, a, h1, h2, h3, h4, h5⟩
  rw [h]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  refine (MeasurableSet.const _).inter ?_
  exact measurableSet_le (by fun_prop) (by fun_prop)

theorem B_measurable (n : ℕ) : MeasurableSet (B n) := by
  have hK : Continuous (fun t : ℝ => K n t) := by
    unfold K
    fun_prop
  have h_eq : B n = (arcs n)ᶜ ∩ {t : ℝ | (1 : ℝ) / 2 < K n t} := by
    ext t
    simp only [B, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
  rw [h_eq]
  exact (arcs_measurable n).compl.inter (isOpen_lt continuous_const hK).measurableSet

/-- In the unit interval the sine of `2 π t` is small only near `0`, `1/2` and `1`. -/
theorem sin_small_cover (s t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hs : |Real.sin (2 * Real.pi * t)| < s) :
    t ∈ Set.Icc (0 : ℝ) (s / 4) ∪ Set.Icc (1 / 2 - s / 4) (1 / 2 + s / 4) ∪
      Set.Icc (1 - s / 4) 1 := by
  have hpi := Real.pi_pos
  have hpi0 : Real.pi ≠ 0 := hpi.ne'
  obtain ⟨hs1, hs2⟩ := abs_lt.mp hs
  rcases le_total t (1 / 4) with h1 | h1
  · have e1 := mul_le_mul_of_nonneg_left h1 hpi.le
    have e0 := mul_nonneg hpi.le ht0
    have hj := Real.mul_le_sin (x := 2 * Real.pi * t) (by linarith) (by linarith)
    have h4 : 2 / Real.pi * (2 * Real.pi * t) = 4 * t := by
      field_simp
      ring
    rw [h4] at hj
    left; left
    exact ⟨ht0, by linarith⟩
  · rcases le_total t (1 / 2) with h2 | h2
    · have e1 := mul_le_mul_of_nonneg_left h1 hpi.le
      have e2 := mul_le_mul_of_nonneg_left h2 hpi.le
      have hj := Real.mul_le_sin (x := Real.pi - 2 * Real.pi * t) (by linarith) (by linarith)
      rw [Real.sin_pi_sub] at hj
      have h4 : 2 / Real.pi * (Real.pi - 2 * Real.pi * t) = 4 * (1 / 2 - t) := by
        field_simp
        ring
      rw [h4] at hj
      left; right
      exact ⟨by linarith, by linarith⟩
    · rcases le_total t (3 / 4) with h3 | h3
      · have e2 := mul_le_mul_of_nonneg_left h2 hpi.le
        have e3 := mul_le_mul_of_nonneg_left h3 hpi.le
        have hj := Real.mul_le_sin (x := 2 * Real.pi * t - Real.pi) (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at hj
        have h4 : 2 / Real.pi * (2 * Real.pi * t - Real.pi) = 4 * (t - 1 / 2) := by
          field_simp
          ring
        rw [h4] at hj
        left; right
        exact ⟨by linarith, by linarith⟩
      · have e3 := mul_le_mul_of_nonneg_left h3 hpi.le
        have e4 := mul_le_mul_of_nonneg_left ht1 hpi.le
        have hj := Real.mul_le_sin (x := 2 * Real.pi - 2 * Real.pi * t) (by linarith)
          (by linarith)
        rw [Real.sin_two_pi_sub] at hj
        have h4 : 2 / Real.pi * (2 * Real.pi - 2 * Real.pi * t) = 4 * (1 - t) := by
          field_simp
          ring
        rw [h4] at hj
        right
        exact ⟨by linarith, ht1⟩

/-- The envelope integral over the mask is at most `mu/s + m s`. -/
theorem envelope_bound (n m : ℕ) (s : ℝ) (hs : 0 < s) :
    intervalIntegral ((B n).indicator (fun t => if Real.sin (2 * Real.pi * t) = 0 then (m : ℝ)
        else min (m : ℝ) (1 / |Real.sin (2 * Real.pi * t)|))) (0 : ℝ) 1 MeasureTheory.volume ≤
      mu n / s + (m : ℝ) * s := by
  have hBm := B_measurable n
  have hcovm : MeasurableSet (Set.Icc (0 : ℝ) (s / 4) ∪ Set.Icc (1 / 2 - s / 4) (1 / 2 + s / 4) ∪
      Set.Icc (1 - s / 4) 1) :=
    (measurableSet_Icc.union measurableSet_Icc).union measurableSet_Icc
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (B n).indicator (fun t => if Real.sin (2 * Real.pi * t) = 0 then (m : ℝ)
        else min (m : ℝ) (1 / |Real.sin (2 * Real.pi * t)|)) t ≤
      (1 / s) * (B n).indicator (fun _ => (1 : ℝ)) t + (m : ℝ) *
        (Set.Icc (0 : ℝ) (s / 4) ∪ Set.Icc (1 / 2 - s / 4) (1 / 2 + s / 4) ∪
          Set.Icc (1 - s / 4) 1).indicator (fun _ => (1 : ℝ)) t := by
    intro t ht
    have hc0 : 0 ≤ (Set.Icc (0 : ℝ) (s / 4) ∪ Set.Icc (1 / 2 - s / 4) (1 / 2 + s / 4) ∪
          Set.Icc (1 - s / 4) 1).indicator (fun _ => (1 : ℝ)) t :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) t
    have hs1 : 0 ≤ 1 / s := by positivity
    by_cases hB : t ∈ B n
    · rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB]
      by_cases hsmall : |Real.sin (2 * Real.pi * t)| < s
      · have hcv := sin_small_cover s t ht.1.le ht.2 hsmall
        rw [Set.indicator_of_mem hcv]
        have hgm : (if Real.sin (2 * Real.pi * t) = 0 then (m : ℝ)
            else min (m : ℝ) (1 / |Real.sin (2 * Real.pi * t)|)) ≤ (m : ℝ) := by
          split_ifs
          · exact le_rfl
          · exact min_le_left _ _
        linarith
      · have hsmall' : s ≤ |Real.sin (2 * Real.pi * t)| := not_lt.mp hsmall
        have hne : Real.sin (2 * Real.pi * t) ≠ 0 := by
          intro h0
          rw [h0, abs_zero] at hsmall'
          linarith
        rw [ite_eq_right hne]
        have hgs : min (m : ℝ) (1 / |Real.sin (2 * Real.pi * t)|) ≤ 1 / s :=
          le_trans (min_le_right _ _) (one_div_le_one_div_of_le hs hsmall')
        have h2 := mul_nonneg hm0 hc0
        linarith
    · rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB]
      have h2 := mul_nonneg hm0 hc0
      linarith
  have hnn : ∀ t, 0 ≤ (B n).indicator (fun t => if Real.sin (2 * Real.pi * t) = 0 then (m : ℝ)
        else min (m : ℝ) (1 / |Real.sin (2 * Real.pi * t)|)) t := by
    intro t
    refine Set.indicator_nonneg (fun u _ => ?_) t
    split_ifs
    · exact hm0
    · exact le_min hm0 (by positivity)
  have hI1 : MeasureTheory.Integrable (fun t => (B n).indicator (fun _ => (1 : ℝ)) t)
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    (MeasureTheory.integrable_const (1 : ℝ)).indicator hBm
  have hI2 : MeasureTheory.Integrable (fun t =>
      (Set.Icc (0 : ℝ) (s / 4) ∪ Set.Icc (1 / 2 - s / 4) (1 / 2 + s / 4) ∪
          Set.Icc (1 - s / 4) 1).indicator (fun _ => (1 : ℝ)) t)
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    (MeasureTheory.integrable_const (1 : ℝ)).indicator hcovm
  have hGi : MeasureTheory.Integrable (fun t => (1 / s) * (B n).indicator (fun _ => (1 : ℝ)) t +
      (m : ℝ) * (Set.Icc (0 : ℝ) (s / 4) ∪ Set.Icc (1 / 2 - s / 4) (1 / 2 + s / 4) ∪
          Set.Icc (1 - s / 4) 1).indicator (fun _ => (1 : ℝ)) t)
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    (hI1.const_mul (1 / s)).add (hI2.const_mul (m : ℝ))
  have hmono := MeasureTheory.integral_mono_of_nonneg
    (μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))
    (Filter.Eventually.of_forall hnn) hGi
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc hpt)
  rw [MeasureTheory.integral_add (hI1.const_mul (1 / s)) (hI2.const_mul (m : ℝ)),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
  have hmu : (∫ t, (B n).indicator (fun _ => (1 : ℝ)) t
      ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) = mu n := by
    unfold mu
    rw [intervalIntegral.integral_of_le zero_le_one]
  have hcov : (∫ t, (Set.Icc (0 : ℝ) (s / 4) ∪ Set.Icc (1 / 2 - s / 4) (1 / 2 + s / 4) ∪
          Set.Icc (1 - s / 4) 1).indicator (fun _ => (1 : ℝ)) t
      ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) ≤ s := by
    rw [MeasureTheory.integral_indicator_const (1 : ℝ) hcovm, smul_eq_mul, mul_one]
    have hle : (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))
        (Set.Icc (0 : ℝ) (s / 4) ∪ Set.Icc (1 / 2 - s / 4) (1 / 2 + s / 4) ∪
          Set.Icc (1 - s / 4) 1) ≤ ENNReal.ofReal s := by
      calc (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))
            (Set.Icc (0 : ℝ) (s / 4) ∪ Set.Icc (1 / 2 - s / 4) (1 / 2 + s / 4) ∪
              Set.Icc (1 - s / 4) 1)
          ≤ MeasureTheory.volume (Set.Icc (0 : ℝ) (s / 4) ∪
              Set.Icc (1 / 2 - s / 4) (1 / 2 + s / 4) ∪ Set.Icc (1 - s / 4) 1) :=
            MeasureTheory.Measure.le_iff'.mp MeasureTheory.Measure.restrict_le_self _
        _ ≤ MeasureTheory.volume (Set.Icc (0 : ℝ) (s / 4) ∪
              Set.Icc (1 / 2 - s / 4) (1 / 2 + s / 4)) +
              MeasureTheory.volume (Set.Icc (1 - s / 4) (1 : ℝ)) :=
            MeasureTheory.measure_union_le _ _
        _ ≤ (MeasureTheory.volume (Set.Icc (0 : ℝ) (s / 4)) +
              MeasureTheory.volume (Set.Icc (1 / 2 - s / 4) (1 / 2 + s / 4))) +
              MeasureTheory.volume (Set.Icc (1 - s / 4) (1 : ℝ)) := by
            exact add_le_add (MeasureTheory.measure_union_le _ _) le_rfl
        _ = ENNReal.ofReal s := by
            rw [Real.volume_Icc, Real.volume_Icc, Real.volume_Icc,
              ← ENNReal.ofReal_add (by linarith) (by linarith),
              ← ENNReal.ofReal_add (by linarith) (by linarith)]
            congr 1
            ring
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal hs.le] at h2
    exact h2
  rw [intervalIntegral.integral_of_le zero_le_one]
  rw [hmu] at hmono
  have h3 := mul_le_mul_of_nonneg_left hcov hm0
  calc _ ≤ 1 / s * mu n + (m : ℝ) * _ := hmono
    _ ≤ 1 / s * mu n + (m : ℝ) * s := by linarith
    _ = mu n / s + (m : ℝ) * s := by ring

theorem sumV_bound (n a m : ℕ) (hm : 1 ≤ m) :
    |∑ j ∈ Finset.range m, V n (2 * (a + j))| ≤ 2 * Real.sqrt ((m : ℝ) * mu n) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmu := mu_nonneg n
  refine (evenMask n a m).trans ?_
  rcases hmu.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, Real.sqrt_zero, mul_zero]
    apply le_of_forall_pos_le_add
    intro ε hε
    have h1 := envelope_bound n m (ε / (m : ℝ)) (by positivity)
    have h2 : mu n / (ε / (m : ℝ)) + (m : ℝ) * (ε / (m : ℝ)) = 0 + ε := by
      rw [← h0, zero_div]
      congr 1
      field_simp
    rw [h2] at h1
    exact h1
  · obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.sqrt (mu n) := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.sqrt (m : ℝ) := ⟨_, rfl⟩
    have hy0 : 0 < y := by
      rw [hy]
      exact Real.sqrt_pos.mpr hm0
    have hx0 : 0 < x := by
      rw [hx]
      exact Real.sqrt_pos.mpr hpos
    have e1 : x * x = mu n := by
      rw [hx]
      exact Real.mul_self_sqrt hmu
    have e2 : y * y = (m : ℝ) := by
      rw [hy]
      exact Real.mul_self_sqrt hm0.le
    have h1 := envelope_bound n m (x / y) (by positivity)
    rw [Real.sqrt_mul hm0.le, ← hx, ← hy]
    have h2 : mu n / (x / y) + (m : ℝ) * (x / y) = 2 * (y * x) := by
      rw [← e1, ← e2]
      field_simp
      ring
    rw [h2] at h1
    exact h1

theorem w_nonneg (k : ℕ) : 0 ≤ w k := by
  unfold w
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_lt.le)
  · exact le_rfl

theorem w_le_log (k n : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) : w k ≤ Real.log (n : ℝ) := by
  unfold w
  split_ifs with h
  · exact Real.log_le_log (by exact_mod_cast h.pos) (by exact_mod_cast hk)
  · exact Real.log_nonneg (by exact_mod_cast hn)

theorem high_eq (n k : ℕ) : high n k = if k ^ 3 ≤ n then 0 else w k := by
  unfold high low
  split_ifs <;> simp

theorem high_nonneg (n k : ℕ) : 0 ≤ high n k := by
  rw [high_eq]
  split_ifs
  · exact le_rfl
  · exact w_nonneg k

theorem high_le_w (n k : ℕ) : high n k ≤ w k := by
  rw [high_eq]
  split_ifs
  · exact w_nonneg k
  · exact le_rfl

theorem high_ne_zero {n k : ℕ} (h : high n k ≠ 0) : Nat.Prime k ∧ n < k ^ 3 := by
  rw [high_eq] at h
  by_cases h1 : k ^ 3 ≤ n
  · rw [ite_eq_left h1] at h
    exact absurd rfl h
  · rw [ite_eq_right h1] at h
    refine ⟨?_, not_le.mp h1⟩
    by_contra hp
    apply h
    unfold w
    rw [ite_eq_right hp]

/-- Sum over a truncated window as a sum over offsets. -/
theorem window_sum (f : ℕ → ℝ) (lo N n : ℕ) (hN : 1 ≤ N) :
    ∑ i ∈ Finset.Icc lo (min (lo + N - 1) n), f i =
      ∑ r ∈ Finset.range N, if lo + r ≤ n then f (lo + r) else 0 := by
  have h1 : Finset.Icc lo (min (lo + N - 1) n) =
      (Finset.Ico lo (lo + N)).filter (fun i => i ≤ n) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ico, le_min_iff]
    omega
  rw [h1, Finset.sum_filter, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]

theorem even_sum (f : ℕ → ℝ) (hodd : ∀ r, f (2 * r + 1) = 0) (m : ℕ) :
    ∑ r ∈ Finset.range (2 * m + 1), f r = ∑ j ∈ Finset.range (m + 1), f (2 * j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by ring
    have e' : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih, hodd m, add_zero,
      Finset.sum_range_succ (fun j => f (2 * j)) (m + 1), e']

theorem A_eq (n h : ℕ) (f : ℕ → ℝ) :
    A n h f = ∑ k ∈ Finset.range (n + 1), f k * (if k + h ≤ n then f (k + h) else 0) := by
  unfold A
  have h1 : Finset.range (n + 1 - h) = (Finset.range (n + 1)).filter (fun k => k + h ≤ n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  rw [h1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

/-- The block of even lags of the autocorrelation of the high weight is a sum of the high weight
against short window sums of the prime weight. -/
theorem block_identity (n a m : ℕ) (hn : 8 ≤ n) (ha : 1 ≤ a) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range m, A n (2 * (a + j)) (high n) =
      ∑ k ∈ Finset.range (n + 1), high n k *
        ∑ i ∈ Finset.Icc (k + 2 * a) (min (k + 2 * (a + m - 1)) n), w i := by
  simp only [A_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]
  by_cases hk : high n k = 0
  · rw [hk, zero_mul, zero_mul]
  · obtain ⟨hp, hk3⟩ := high_ne_zero hk
    congr 1
    have hk2 : 3 ≤ k := by
      by_contra hlt
      have h2 : k ≤ 2 := by omega
      have h3 : k ^ 3 ≤ 2 ^ 3 := Nat.pow_le_pow_left h2 3
      norm_num at h3
      omega
    have hodd : ¬ 2 ∣ k := by
      intro hd
      have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
      omega
    have hw : k + 2 * a + (2 * (m - 1) + 1) - 1 = k + 2 * (a + m - 1) := by omega
    have hoddz : ∀ r, (fun r => if k + 2 * a + r ≤ n then w (k + 2 * a + r) else (0 : ℝ))
        (2 * r + 1) = 0 := by
      intro r
      beta_reduce
      have hnp : ¬ Nat.Prime (k + 2 * a + (2 * r + 1)) := by
        intro hq
        have h2 : 2 ∣ k + 2 * a + (2 * r + 1) := by omega
        have h3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2
        omega
      have hw0 : w (k + 2 * a + (2 * r + 1)) = 0 := by
        unfold w
        rw [ite_eq_right hnp]
      rw [hw0]
      split_ifs <;> rfl
    have key := even_sum (fun r => if k + 2 * a + r ≤ n then w (k + 2 * a + r) else (0 : ℝ))
      hoddz (m - 1)
    beta_reduce at key
    rw [← hw, window_sum w (k + 2 * a) (2 * (m - 1) + 1) n (by omega), key,
      show m - 1 + 1 = m by omega]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : k + 2 * (a + j) = k + 2 * a + 2 * j := by ring
    rw [e]
    by_cases hle : k + 2 * a + 2 * j ≤ n
    · rw [ite_eq_left hle, ite_eq_left hle, high_eq, ite_eq_right]
      have h3 : k ^ 3 ≤ (k + 2 * a + 2 * j) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    · rw [ite_eq_right hle, ite_eq_right hle]

theorem winErr_one (I : Finset ℕ) :
    ‖SqrtBandGRH.winErr GoldbachGRHWindow.primeLog (1 : DirichletCharacter ℂ 1) I‖ ^ 2 =
      ((∑ i ∈ I, w i) - (I.card : ℝ)) ^ 2 := by
  have h1 : SqrtBandGRH.winErr GoldbachGRHWindow.primeLog (1 : DirichletCharacter ℂ 1) I =
      (((∑ i ∈ I, w i) - (I.card : ℝ) : ℝ) : ℂ) := by
    unfold SqrtBandGRH.winErr
    rw [ite_eq_left rfl]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MulChar.one_apply (isUnit_of_subsingleton _), mul_one]
    unfold GoldbachGRHWindow.primeLog w
    rfl
  rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Selberg's mean square for the prime weight in short windows (from the Riemann hypothesis). -/
theorem selberg : ∃ C : ℝ, 0 < C ∧ ∀ (n h : ℕ), 2 ≤ n → 1 ≤ h → h ≤ n →
    ∑ i ∈ Finset.range (n + 1 + h),
      ((∑ j ∈ Finset.Icc (i + 1 - h) (min i n), w j) -
        ((Finset.Icc (i + 1 - h) (min i n)).card : ℝ)) ^ 2 ≤
      C * (n : ℝ) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
  obtain ⟨C, hC, hms⟩ := SqrtBandGRH.ms_prime
  refine ⟨C, hC, fun n h hn hh hhn => ?_⟩
  have h1 := hms n 1 h (1 : DirichletCharacter ℂ 1) hn (by omega) hh hhn
  simp only [winErr_one] at h1
  exact h1

theorem sum_shift_le (G : ℕ → ℝ) (hG : ∀ i, 0 ≤ G i) (N M c : ℕ)
    (hz : ∀ i, M ≤ i → G i = 0) :
    ∑ k ∈ Finset.range N, G (k + c) ≤ ∑ i ∈ Finset.range M, G i := by
  have h1 : ∑ k ∈ Finset.range N, G (k + c) = ∑ i ∈ Finset.Ico c (N + c), G i := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [add_comm]
  rw [h1]
  calc ∑ i ∈ Finset.Ico c (N + c), G i ≤ ∑ i ∈ Finset.range (max M (N + c)), G i :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by
          have h2 := (Finset.mem_Ico.mp hi).2
          exact Finset.mem_range.mpr (lt_of_lt_of_le h2 (le_max_right _ _))) (fun i _ _ => hG i)
    _ = ∑ i ∈ Finset.range M, G i := by
        symm
        apply Finset.sum_subset (Finset.range_mono (le_max_left _ _))
        intro i _ hi
        exact hz i (by simpa using hi)

theorem sum_w_sq_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (w k) ^ 2 ≤ 2 * (n : ℝ) * (1 + Real.log (n : ℝ)) := by
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hth : ∑ k ∈ Finset.range (n + 1), w k = Chebyshev.theta (n : ℝ) :=
    (GoldbachFourthMoment.theta_eq_prime_log_sum n).symm
  have h1 : ∑ k ∈ Finset.range (n + 1), (w k) ^ 2 ≤
      ∑ k ∈ Finset.range (n + 1), Real.log (n : ℝ) * w k := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' : k ≤ n := by
      have h2 := Finset.mem_range.mp hk
      omega
    have h3 := w_le_log k n hn hk'
    have h0 := w_nonneg k
    nlinarith
  have h2 := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) hn0
  have h4 : Real.log 4 ≤ 2 := by
    have h5 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [h5]
    have h6 := Real.log_two_lt_d9
    linarith
  rw [← Finset.mul_sum, hth] at h1
  calc ∑ k ∈ Finset.range (n + 1), (w k) ^ 2 ≤ Real.log (n : ℝ) * Chebyshev.theta (n : ℝ) := h1
    _ ≤ Real.log (n : ℝ) * (Real.log 4 * (n : ℝ)) := mul_le_mul_of_nonneg_left h2 hlog
    _ ≤ Real.log (n : ℝ) * (2 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hn0) hlog
    _ ≤ 2 * (n : ℝ) * (1 + Real.log (n : ℝ)) := by nlinarith

/-- The error part: high weight against the window errors, by Cauchy and Selberg. -/
theorem err_bound : ∃ C : ℝ, 0 < C ∧ ∀ (n a m : ℕ), 2 ≤ n → 1 ≤ a → 1 ≤ m →
    2 * (a + m - 1) ≤ n →
    |∑ k ∈ Finset.range (n + 1), high n k *
        ((∑ i ∈ Finset.Icc (k + 2 * a) (min (k + 2 * (a + m - 1)) n), w i) -
          ((Finset.Icc (k + 2 * a) (min (k + 2 * (a + m - 1)) n)).card : ℝ))| ≤
      C * ((n : ℝ) * Real.sqrt (m : ℝ) * (1 + Real.log (n : ℝ)) ^ 3) := by
  obtain ⟨C0, hC0, hsel⟩ := selberg
  refine ⟨2 * (C0 + 1), by positivity, fun n a m hn ha hm hc => ?_⟩
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hG0 : ∀ i, 0 ≤ ((∑ j ∈ Finset.Icc (i + 1 - (2 * m - 1)) (min i n), w j) -
        ((Finset.Icc (i + 1 - (2 * m - 1)) (min i n)).card : ℝ)) ^ 2 := fun i => sq_nonneg _
  have hGz : ∀ i, n + 1 + (2 * m - 1) ≤ i →
      ((∑ j ∈ Finset.Icc (i + 1 - (2 * m - 1)) (min i n), w j) -
        ((Finset.Icc (i + 1 - (2 * m - 1)) (min i n)).card : ℝ)) ^ 2 = 0 := by
    intro i hi
    have he : Finset.Icc (i + 1 - (2 * m - 1)) (min i n) = ∅ :=
      Finset.Icc_eq_empty (by omega)
    rw [he, Finset.sum_empty, Finset.card_empty]
    norm_num
  have hshift := sum_shift_le (fun i => ((∑ j ∈ Finset.Icc (i + 1 - (2 * m - 1)) (min i n), w j) -
        ((Finset.Icc (i + 1 - (2 * m - 1)) (min i n)).card : ℝ)) ^ 2) hG0 (n + 1)
        (n + 1 + (2 * m - 1)) (2 * (a + m - 1)) hGz
  beta_reduce at hshift
  have hwin : ∀ k : ℕ, k + 2 * (a + m - 1) + 1 - (2 * m - 1) = k + 2 * a := by
    intro k
    omega
  simp only [hwin] at hshift
  have hS := hsel n (2 * m - 1) hn (by omega) (by omega)
  have h2 := hshift.trans hS
  have h1 : ∑ k ∈ Finset.range (n + 1), (high n k) ^ 2 ≤
      2 * (n : ℝ) * (1 + Real.log (n : ℝ)) := by
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) (sum_w_sq_le n (by omega))
    exact pow_le_pow_left₀ (high_nonneg n k) (high_le_w n k) 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1)) (fun k => high n k)
    (fun k => (∑ i ∈ Finset.Icc (k + 2 * a) (min (k + 2 * (a + m - 1)) n), w i) -
          ((Finset.Icc (k + 2 * a) (min (k + 2 * (a + m - 1)) n)).card : ℝ))
  beta_reduce at hcs
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have e1 : Real.log (n : ℝ) ^ 4 ≤ (1 + Real.log (n : ℝ)) ^ 4 :=
    pow_le_pow_left₀ hlog (by linarith) 4
  have e2 : ((2 * m - 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
    have h3 : 2 * m - 1 ≤ 2 * m := Nat.sub_le _ _
    exact_mod_cast h3
  have hsq : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt hm0
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 + Real.log (n : ℝ) := ⟨_, rfl⟩
  rw [← hu] at h1 e1 ⊢
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 ≤ u := by linarith
  have e3 : u ^ 5 ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
  have e4 : C0 ≤ (C0 + 1) ^ 2 := by nlinarith
  have hS2 : C0 * (n : ℝ) * ((2 * m - 1 : ℕ) : ℝ) * Real.log (n : ℝ) ^ 4 ≤
      C0 * (n : ℝ) * (2 * (m : ℝ)) * u ^ 4 := by
    have h3 : C0 * (n : ℝ) * ((2 * m - 1 : ℕ) : ℝ) ≤ C0 * (n : ℝ) * (2 * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left e2 (mul_nonneg hC0.le hn0)
    exact mul_le_mul h3 e1 (pow_nonneg hlog 4) (by positivity)
  have e5 : C0 * u ^ 5 ≤ (C0 + 1) ^ 2 * u ^ 6 := mul_le_mul e4 e3 (by positivity) (by positivity)
  have e6 := mul_le_mul_of_nonneg_left e5 (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ) ^ 2 * (m : ℝ))
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc (∑ k ∈ Finset.range (n + 1), high n k *
        ((∑ i ∈ Finset.Icc (k + 2 * a) (min (k + 2 * (a + m - 1)) n), w i) -
          ((Finset.Icc (k + 2 * a) (min (k + 2 * (a + m - 1)) n)).card : ℝ))) ^ 2
      ≤ (∑ k ∈ Finset.range (n + 1), high n k ^ 2) *
          ∑ k ∈ Finset.range (n + 1),
            ((∑ i ∈ Finset.Icc (k + 2 * a) (min (k + 2 * (a + m - 1)) n), w i) -
              ((Finset.Icc (k + 2 * a) (min (k + 2 * (a + m - 1)) n)).card : ℝ)) ^ 2 := hcs
    _ ≤ (2 * (n : ℝ) * u) * (C0 * (n : ℝ) * (2 * (m : ℝ)) * u ^ 4) :=
        mul_le_mul h1 (h2.trans hS2) (Finset.sum_nonneg fun k _ => sq_nonneg _) (by positivity)
    _ = 4 * (n : ℝ) ^ 2 * (m : ℝ) * (C0 * u ^ 5) := by ring
    _ ≤ 4 * (n : ℝ) ^ 2 * (m : ℝ) * ((C0 + 1) ^ 2 * u ^ 6) := e6
    _ = 4 * (C0 + 1) ^ 2 * (n : ℝ) ^ 2 * (Real.sqrt (m : ℝ)) ^ 2 * u ^ 6 := by
        rw [hsq]
        ring
    _ = (2 * (C0 + 1) * ((n : ℝ) * Real.sqrt (m : ℝ) * u ^ 3)) ^ 2 := by ring

/-- Prime number theorem with square-root error for the prime weight (from GRH). -/
theorem theta_bound : ∃ C : ℝ, 0 < C ∧ ∀ (n y : ℕ), 2 ≤ n → y ≤ n →
    |(∑ k ∈ Finset.range (y + 1), w k) - (y : ℝ)| ≤
      C * (Real.sqrt (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 2) := by
  obtain ⟨C, hC, hb⟩ := GoldbachGRHCharacter.twistedMangoldtInterval SqrtBandGRH.grh
  refine ⟨C + 3, by positivity, fun n y hn hy => ?_⟩
  have h1 := hb 1 (1 : DirichletCharacter ℂ 1) n 0 y hn (Nat.zero_le _) hy
  have hs : (∑ k ∈ Finset.Icc 0 y, (ArithmeticFunction.vonMangoldt k : ℂ) *
      (1 : DirichletCharacter ℂ 1) ((k : ℕ) : ZMod 1)) =
      ((∑ k ∈ Finset.range (y + 1), ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) := by
    rw [Nat.range_succ_eq_Icc_zero, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MulChar.one_apply (isUnit_of_subsingleton _), mul_one]
  have hcard : ((Finset.Icc 0 y).card : ℂ) = (((y : ℝ) + 1 : ℝ) : ℂ) := by
    rw [Nat.card_Icc, Nat.sub_zero]
    push_cast
    rfl
  rw [ite_eq_left rfl, hs, hcard, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Nat.cast_one, mul_one] at h1
  have hg : ∀ k : ℕ, 0 ≤ (ArithmeticFunction.vonMangoldt k : ℝ) - w k :=
    SqrtBandGRH.ms_prime_aux1
  have hG : ∑ k ∈ Finset.range (n + 1), ((ArithmeticFunction.vonMangoldt k : ℝ) - w k) ≤
      2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := SqrtBandGRH.ms_prime_aux2 n (by omega)
  have hGy : ∑ k ∈ Finset.range (y + 1), ((ArithmeticFunction.vonMangoldt k : ℝ) - w k) ≤
      2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun k _ _ => hg k)) hG
  have hGy0 : 0 ≤ ∑ k ∈ Finset.range (y + 1), ((ArithmeticFunction.vonMangoldt k : ℝ) - w k) :=
    Finset.sum_nonneg fun k _ => hg k
  rw [Finset.sum_sub_distrib] at hGy hGy0
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hl2 : Real.log (2 * (n : ℝ)) = Real.log 2 + Real.log (n : ℝ) :=
    Real.log_mul (by norm_num) (ne_of_gt (by linarith))
  have hlog2 : Real.log 2 ≤ 1 := by
    have h6 := Real.log_two_lt_d9
    linarith
  have hlog2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hs1 : 1 ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt' (by norm_num)]
    norm_num
    linarith
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Real.sqrt (n : ℝ) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 + Real.log (n : ℝ) := ⟨_, rfl⟩
  obtain ⟨l2, hl2def⟩ : ∃ l2 : ℝ, l2 = Real.log (2 * (n : ℝ)) := ⟨_, rfl⟩
  rw [← hsdef] at h1 hGy hs1 ⊢
  rw [← hl2def] at h1
  rw [← hu]
  have hl2a : 0 ≤ l2 := by
    rw [hl2def, hl2]
    linarith
  have hl2b : l2 ≤ u := by
    rw [hl2def, hl2, hu]
    linarith
  have hu1 : 1 ≤ u := by linarith
  have hu2 : 1 ≤ u ^ 2 := one_le_pow₀ hu1
  have hsu : 1 ≤ s * u ^ 2 := one_le_mul_of_one_le_of_one_le hs1 hu2
  have hs0 : 0 ≤ s := by linarith
  have hL2 : C * s * l2 ^ 2 ≤ C * s * u ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl2a hl2b 2) (mul_nonneg hC.le hs0)
  have hsl : s * Real.log (n : ℝ) ≤ s * u ^ 2 := by
    have h7 : Real.log (n : ℝ) ≤ u ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left h7 hs0
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1
  rw [abs_le]
  constructor <;> nlinarith

theorem low_sum_le (n y : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (y + 1), low n k ≤ 2 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hterm : ∀ k ∈ Finset.range (y + 1),
      low n k ≤ if k ≤ Nat.sqrt n then Real.log (n : ℝ) else 0 := by
    intro k _
    unfold low
    by_cases h : k ^ 3 ≤ n
    · rw [ite_eq_left h]
      have hk2 : k * k ≤ n := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · subst h0
          omega
        · have h3 : k * k ≤ k * k * k := Nat.le_mul_of_pos_right _ h0
          have e : k ^ 3 = k * k * k := by ring
          omega
      have hks : k ≤ Nat.sqrt n := Nat.le_sqrt.mpr hk2
      have hkn : k ≤ n := le_trans (Nat.le_mul_self k) hk2
      rw [ite_eq_left hks]
      exact w_le_log k n hn hkn
    · rw [ite_eq_right h]
      split_ifs
      · exact hlog
      · exact le_rfl
  calc ∑ k ∈ Finset.range (y + 1), low n k
      ≤ ∑ k ∈ Finset.range (y + 1), (if k ≤ Nat.sqrt n then Real.log (n : ℝ) else 0) :=
        Finset.sum_le_sum hterm
    _ = ∑ k ∈ (Finset.range (y + 1)).filter (fun k => k ≤ Nat.sqrt n), Real.log (n : ℝ) :=
        (Finset.sum_filter _ _).symm
    _ ≤ ∑ k ∈ Finset.range (Nat.sqrt n + 1), Real.log (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
          have h2 := (Finset.mem_filter.mp hk).2
          exact Finset.mem_range.mpr (by omega)) (fun _ _ _ => hlog)
    _ = ((Nat.sqrt n : ℕ) + 1 : ℝ) * Real.log (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ 2 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
        have h1 : ((Nat.sqrt n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := Real.nat_sqrt_le_real_sqrt
        have h2 : 1 ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt' (by norm_num)]
          norm_num
          exact_mod_cast hn
        nlinarith [mul_le_mul_of_nonneg_right h1 hlog, mul_le_mul_of_nonneg_right h2 hlog]

theorem thetaH_bound : ∃ C : ℝ, 0 < C ∧ ∀ (n y : ℕ), 2 ≤ n → y ≤ n →
    |(∑ k ∈ Finset.range (y + 1), high n k) - (y : ℝ)| ≤
      C * (Real.sqrt (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 2) := by
  obtain ⟨C, hC, hth⟩ := theta_bound
  refine ⟨C + 2, by positivity, fun n y hn hy => ?_⟩
  have h1 := hth n y hn hy
  have h2 := low_sum_le n y (by omega)
  have h3 : 0 ≤ ∑ k ∈ Finset.range (y + 1), low n k := Finset.sum_nonneg fun k _ => by
    unfold low
    split_ifs
    · exact w_nonneg k
    · exact le_rfl
  have h4 : ∑ k ∈ Finset.range (y + 1), high n k =
      (∑ k ∈ Finset.range (y + 1), w k) - ∑ k ∈ Finset.range (y + 1), low n k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => rfl
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hs0 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have h5 : Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
      Real.sqrt (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ hs0
    nlinarith
  rw [h4]
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1
  rw [abs_le]
  constructor <;> linarith

/-- The main part: high weight against the window lengths. -/
theorem main1_bound : ∃ C : ℝ, 0 < C ∧ ∀ (n a m : ℕ), 2 ≤ n → 1 ≤ a → 1 ≤ m →
    2 * (a + m - 1) ≤ n.sqrt.sqrt →
    |(∑ k ∈ Finset.range (n + 1), high n k *
        ((Finset.Icc (k + 2 * a) (min (k + 2 * (a + m - 1)) n)).card : ℝ)) -
      (2 * (m : ℝ) - 1) * (n : ℝ)| ≤
      C * ((n : ℝ) * Real.sqrt (m : ℝ) * (1 + Real.log (n : ℝ)) ^ 3) := by
  obtain ⟨C2, hC2, hth⟩ := thetaH_bound
  refine ⟨2 * C2 + 2, by positivity, fun n a m hn ha hm hc => ?_⟩
  have hc2 : 2 * (a + m - 1) = 2 * a + (2 * m - 2) := by omega
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ, c = 2 * (a + m - 1) := ⟨_, rfl⟩
  rw [← hcdef] at hc hc2 ⊢
  have hcc : c * c ≤ n := by
    have h1 : c * c ≤ n.sqrt := Nat.le_sqrt.mp hc
    have h2 : n.sqrt ≤ n := Nat.sqrt_le_self n
    omega
  have hmc : m ≤ c := by omega
  have hcn : c ≤ n := le_trans (Nat.le_mul_self c) hcc
  have hmcn : m * c ≤ n := le_trans (Nat.mul_le_mul_right c hmc) hcc
  have h2m : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hcard_le : ∀ k : ℕ,
      ((Finset.Icc (k + 2 * a) (min (k + c) n)).card : ℝ) ≤ 2 * (m : ℝ) - 1 := by
    intro k
    have h1 : (Finset.Icc (k + 2 * a) (min (k + c) n)).card ≤ 2 * m - 1 := by
      rw [Nat.card_Icc]
      omega
    rw [← h2m]
    exact_mod_cast h1
  have hcard_eq : ∀ k : ℕ, k + c ≤ n →
      ((Finset.Icc (k + 2 * a) (min (k + c) n)).card : ℝ) = 2 * (m : ℝ) - 1 := by
    intro k hk
    have h1 : (Finset.Icc (k + 2 * a) (min (k + c) n)).card = 2 * m - 1 := by
      rw [Nat.card_Icc]
      omega
    rw [← h2m, h1]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h2m0 : (0 : ℝ) ≤ 2 * (m : ℝ) - 1 := by linarith
  have hup : ∑ k ∈ Finset.range (n + 1), high n k *
      ((Finset.Icc (k + 2 * a) (min (k + c) n)).card : ℝ) ≤
      (∑ k ∈ Finset.range (n + 1), high n k) * (2 * (m : ℝ) - 1) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (hcard_le k) (high_nonneg n k)
  have hlo : (∑ k ∈ Finset.range (n - c + 1), high n k) * (2 * (m : ℝ) - 1) ≤
      ∑ k ∈ Finset.range (n + 1), high n k *
        ((Finset.Icc (k + 2 * a) (min (k + c) n)).card : ℝ) := by
    rw [Finset.sum_mul]
    calc ∑ k ∈ Finset.range (n - c + 1), high n k * (2 * (m : ℝ) - 1)
        = ∑ k ∈ Finset.range (n - c + 1), high n k *
            ((Finset.Icc (k + 2 * a) (min (k + c) n)).card : ℝ) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have h1 := Finset.mem_range.mp hk
          rw [hcard_eq k (by omega)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun k _ _ => mul_nonneg (high_nonneg n k) (Nat.cast_nonneg _))
  have hT1 := hth n n hn le_rfl
  have hT2 := hth n (n - c) hn (Nat.sub_le _ _)
  rw [Nat.cast_sub hcn] at hT2
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have k2 : (m : ℝ) * (c : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmcn
  have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans hmc hcn)
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Real.sqrt (n : ℝ) := ⟨_, rfl⟩
  obtain ⟨sm, hsmdef⟩ : ∃ sm : ℝ, sm = Real.sqrt (m : ℝ) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 + Real.log (n : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by
    rw [hsdef]
    exact Real.sqrt_nonneg _
  have hss : s * s = (n : ℝ) := by
    rw [hsdef]
    exact Real.mul_self_sqrt hn0
  have hsm0 : 0 ≤ sm := by
    rw [hsmdef]
    exact Real.sqrt_nonneg _
  have hsm : sm * sm = (m : ℝ) := by
    rw [hsmdef]
    exact Real.mul_self_sqrt (by linarith)
  have hsmle : sm ≤ s := by
    rw [hsmdef, hsdef]
    exact Real.sqrt_le_sqrt hmn
  have hsm1 : 1 ≤ sm := by
    have h1sq : (1 : ℝ) ^ 2 ≤ (m : ℝ) := by
      rw [one_pow]
      exact hm1
    rw [hsmdef]
    exact (Real.le_sqrt' one_pos).mpr h1sq
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 ≤ u := by linarith
  rw [← hsdef, ← hu] at hT1 hT2
  rw [← hsmdef, ← hu]
  obtain ⟨h1a, h1b⟩ := abs_le.mp hT1
  obtain ⟨h2a, h2b⟩ := abs_le.mp hT2
  have k1 : (m : ℝ) * s ≤ (n : ℝ) * sm := by
    calc (m : ℝ) * s = (sm * s) * sm := by
          rw [← hsm]
          ring
      _ ≤ (sm * s) * s := mul_le_mul_of_nonneg_left hsmle (mul_nonneg hsm0 hs0)
      _ = (n : ℝ) * sm := by
          rw [← hss]
          ring
  have k3 : u ^ 2 ≤ u ^ 3 := pow_le_pow_right₀ hu1 (by norm_num)
  have R0 : 0 ≤ C2 * (s * u ^ 2) := by positivity
  have P1 := mul_le_mul_of_nonneg_right h1b h2m0
  have P2 := mul_le_mul_of_nonneg_right h2a h2m0
  have P3 : C2 * (s * u ^ 2) * (2 * (m : ℝ) - 1) ≤ C2 * (s * u ^ 2) * (2 * (m : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) R0
  have P4 : C2 * ((m : ℝ) * s) * u ^ 2 ≤ C2 * ((n : ℝ) * sm) * u ^ 3 :=
    mul_le_mul (mul_le_mul_of_nonneg_left k1 hC2.le) k3 (by positivity) (by positivity)
  have P5 : (c : ℝ) * (2 * (m : ℝ) - 1) ≤ 2 * (n : ℝ) := by linarith
  have P6 : (n : ℝ) ≤ (n : ℝ) * sm * u ^ 3 := by
    have h7 : 1 ≤ sm * u ^ 3 := one_le_mul_of_one_le_of_one_le hsm1 (one_le_pow₀ hu1)
    have h8 := mul_le_mul_of_nonneg_left h7 hn0
    linarith
  rw [abs_le]
  constructor
  · linarith
  · linarith

theorem c30_period (h : ℕ) : c30 (h + 30) = c30 h := by
  unfold c30
  have h2 : (2 ∣ h + 30) ↔ (2 ∣ h) := by omega
  have h3 : (3 ∣ h + 30) ↔ (3 ∣ h) := by omega
  have h5 : (5 ∣ h + 30) ↔ (5 ∣ h) := by omega
  simp only [h2, h3, h5]

theorem c30_bounds (h : ℕ) : 0 ≤ c30 h ∧ c30 h ≤ 4 := by
  unfold c30
  split_ifs <;> norm_num

/-- The model weight over fifteen consecutive even numbers sums to thirty. -/
theorem c30_block (a : ℕ) : ∑ j ∈ Finset.range 15, c30 (2 * (a + j)) = 30 := by
  induction a with
  | zero =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, c30]
    norm_num
  | succ a ih =>
    have h1 : ∑ j ∈ Finset.range 15, c30 (2 * (a + 1 + j)) =
        ∑ j ∈ Finset.range 15, c30 (2 * (a + (j + 1))) :=
      Finset.sum_congr rfl fun j _ => by
        rw [show a + 1 + j = a + (j + 1) by ring]
    rw [h1]
    have h2 := Finset.sum_range_succ' (fun j => c30 (2 * (a + j))) 15
    have h3 := Finset.sum_range_succ (fun j => c30 (2 * (a + j))) 15
    have h4 : c30 (2 * (a + 15)) = c30 (2 * (a + 0)) := by
      rw [show 2 * (a + 15) = 2 * (a + 0) + 30 by ring]
      exact c30_period _
    beta_reduce at h2 h3
    linarith

theorem c30_run (a m : ℕ) :
    |(∑ j ∈ Finset.range m, c30 (2 * (a + j))) - 2 * (m : ℝ)| ≤ 30 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases lt_or_ge m 15 with hlt | hge
    · have h1 : (∑ j ∈ Finset.range m, c30 (2 * (a + j))) - 2 * (m : ℝ) =
          ∑ j ∈ Finset.range m, (c30 (2 * (a + j)) - 2) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      rw [h1]
      calc |∑ j ∈ Finset.range m, (c30 (2 * (a + j)) - 2)|
          ≤ ∑ j ∈ Finset.range m, |c30 (2 * (a + j)) - 2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range m, (2 : ℝ) := Finset.sum_le_sum fun j _ => by
            have h2 := c30_bounds (2 * (a + j))
            rw [abs_le]
            constructor <;> linarith [h2.1, h2.2]
        _ = 2 * (m : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
        _ ≤ 30 := by
            have h3 : (m : ℝ) ≤ 15 := by exact_mod_cast hlt.le
            linarith
    · have ih' := ih (m - 15) (by omega)
      have hsplit : ∑ j ∈ Finset.range m, c30 (2 * (a + j)) =
          ∑ j ∈ Finset.range (m - 15), c30 (2 * (a + j)) + 30 := by
        have e : m = (m - 15) + 15 := by omega
        have h1 : ∑ j ∈ Finset.range m, c30 (2 * (a + j)) =
            ∑ j ∈ Finset.range ((m - 15) + 15), c30 (2 * (a + j)) := by
          rw [← e]
        rw [h1, Finset.sum_range_add]
        congr 1
        rw [← c30_block (a + (m - 15))]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [add_assoc]
      have hc : (m : ℝ) = ((m - 15 : ℕ) : ℝ) + 15 := by
        rw [Nat.cast_sub hge]
        push_cast
        ring
      rw [hsplit, hc]
      have h2 : (∑ j ∈ Finset.range (m - 15), c30 (2 * (a + j)) + 30) -
          2 * (((m - 15 : ℕ) : ℝ) + 15) =
          (∑ j ∈ Finset.range (m - 15), c30 (2 * (a + j))) - 2 * ((m - 15 : ℕ) : ℝ) := by ring
      rw [h2]
      exact ih'

/-- The model part of the block. -/
theorem model_bound (n a m : ℕ) (ha : 1 ≤ a) (hm : 1 ≤ m)
    (hcc : 2 * (a + m - 1) * (2 * (a + m - 1)) ≤ n) :
    |(∑ j ∈ Finset.range m, ((n + 1 - 2 * (a + j) : ℕ) : ℝ) * c30 (2 * (a + j))) -
      2 * (m : ℝ) * (n : ℝ)| ≤ 34 * (n : ℝ) := by
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ, c = 2 * (a + m - 1) := ⟨_, rfl⟩
  rw [← hcdef] at hcc
  have hmc : m ≤ c := by omega
  have hcn : c ≤ n := le_trans (Nat.le_mul_self c) hcc
  have hmcn : m * c ≤ n := le_trans (Nat.mul_le_mul_right c hmc) hcc
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have k2 : (m : ℝ) * (c : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmcn
  have hterm : ∀ j ∈ Finset.range m, ((n + 1 - 2 * (a + j) : ℕ) : ℝ) * c30 (2 * (a + j)) =
      (n : ℝ) * c30 (2 * (a + j)) - (2 * ((a : ℝ) + (j : ℝ)) - 1) * c30 (2 * (a + j)) := by
    intro j hj
    have h1 := Finset.mem_range.mp hj
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hp := c30_run a m
  have hq0 : 0 ≤ ∑ j ∈ Finset.range m, (2 * ((a : ℝ) + (j : ℝ)) - 1) * c30 (2 * (a + j)) := by
    refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (c30_bounds _).1
    have h1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have h2 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hq1 : ∑ j ∈ Finset.range m, (2 * ((a : ℝ) + (j : ℝ)) - 1) * c30 (2 * (a + j)) ≤
      4 * (n : ℝ) := by
    calc ∑ j ∈ Finset.range m, (2 * ((a : ℝ) + (j : ℝ)) - 1) * c30 (2 * (a + j))
        ≤ ∑ _j ∈ Finset.range m, (c : ℝ) * 4 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have h1 := Finset.mem_range.mp hj
          have h2 : 2 * (a + j) ≤ c := by omega
          have h3 : (2 * ((a : ℝ) + (j : ℝ))) ≤ (c : ℝ) := by exact_mod_cast h2
          have h4 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
          have h5 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          exact mul_le_mul (by linarith) (c30_bounds _).2 (c30_bounds _).1 (Nat.cast_nonneg c)
      _ = 4 * ((m : ℝ) * (c : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ ≤ 4 * (n : ℝ) := by linarith
  obtain ⟨hp1, hp2⟩ := abs_le.mp hp
  have e1 := mul_le_mul_of_nonneg_left hp1 hn0
  have e2 := mul_le_mul_of_nonneg_left hp2 hn0
  rw [abs_le]
  constructor
  · linarith
  · linarith

/-- Lemma (B): the block sum of the centred autocorrelations of the high weight. -/
theorem sumD_bound : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ a m : ℕ, 1 ≤ a → 1 ≤ m →
    2 * (a + m - 1) ≤ n.sqrt.sqrt →
    |∑ j ∈ Finset.range m, D n (2 * (a + j))| ≤
      C * (n : ℝ) * Real.sqrt (m : ℝ) * (1 + Real.log (n : ℝ)) ^ 3 := by
  obtain ⟨CE, hCE, hE⟩ := err_bound
  obtain ⟨CM, hCM, hM⟩ := main1_bound
  refine ⟨CE + CM + 35, by positivity, 8, fun n hn a m ha hm hc => ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hcc : 2 * (a + m - 1) * (2 * (a + m - 1)) ≤ n := by
    have h1 : 2 * (a + m - 1) * (2 * (a + m - 1)) ≤ n.sqrt := Nat.le_sqrt.mp hc
    have h2 : n.sqrt ≤ n := Nat.sqrt_le_self n
    omega
  have hcn : 2 * (a + m - 1) ≤ n := le_trans (Nat.le_mul_self _) hcc
  have hEb := hE n a m hn2 ha hm hcn
  have hMb := hM n a m hn2 ha hm hc
  have hMod := model_bound n a m ha hm hcc
  have hid := block_identity n a m hn ha hm
  have hsplit : ∑ j ∈ Finset.range m, D n (2 * (a + j)) =
      (∑ k ∈ Finset.range (n + 1), high n k *
        ((∑ i ∈ Finset.Icc (k + 2 * a) (min (k + 2 * (a + m - 1)) n), w i) -
          ((Finset.Icc (k + 2 * a) (min (k + 2 * (a + m - 1)) n)).card : ℝ))) +
      (∑ k ∈ Finset.range (n + 1), high n k *
        ((Finset.Icc (k + 2 * a) (min (k + 2 * (a + m - 1)) n)).card : ℝ)) -
      ∑ j ∈ Finset.range m, ((n + 1 - 2 * (a + j) : ℕ) : ℝ) * c30 (2 * (a + j)) := by
    unfold D
    rw [Finset.sum_sub_distrib, hid, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsplit]
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsm1 : 1 ≤ Real.sqrt (m : ℝ) := by
    have h1sq : (1 : ℝ) ^ 2 ≤ (m : ℝ) := by
      rw [one_pow]
      exact hm1
    exact (Real.le_sqrt' one_pos).mpr h1sq
  have hu1 : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
  have hP : (n : ℝ) ≤ (n : ℝ) * Real.sqrt (m : ℝ) * (1 + Real.log (n : ℝ)) ^ 3 := by
    have h7 : 1 ≤ Real.sqrt (m : ℝ) * (1 + Real.log (n : ℝ)) ^ 3 :=
      one_le_mul_of_one_le_of_one_le hsm1 (one_le_pow₀ hu1)
    have h8 := mul_le_mul_of_nonneg_left h7 hn0
    linarith
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ,
      P = (n : ℝ) * Real.sqrt (m : ℝ) * (1 + Real.log (n : ℝ)) ^ 3 := ⟨_, rfl⟩
  rw [← hPdef] at hEb hMb hP
  have hgoal : (CE + CM + 35) * (n : ℝ) * Real.sqrt (m : ℝ) * (1 + Real.log (n : ℝ)) ^ 3 =
      (CE + CM + 35) * P := by
    rw [hPdef]
    ring
  rw [hgoal]
  obtain ⟨hE1, hE2⟩ := abs_le.mp hEb
  obtain ⟨hM1, hM2⟩ := abs_le.mp hMb
  obtain ⟨hD1, hD2⟩ := abs_le.mp hMod
  rw [abs_le]
  constructor
  · linarith
  · linarith

/-- One fibre: product of the block sums divided by the block length. -/
theorem fibre_term (n : ℕ) (hn : 1 ≤ n) (C : ℝ) (hC : 0 < C)
    (hD : ∀ a m : ℕ, 1 ≤ a → 1 ≤ m → 2 * (a + m - 1) ≤ n.sqrt.sqrt →
      |∑ j ∈ Finset.range m, D n (2 * (a + j))| ≤
        C * (n : ℝ) * Real.sqrt (m : ℝ) * (1 + Real.log (n : ℝ)) ^ 3)
    (F : Finset ℕ) (hev : ∀ x ∈ F, Even x) (hpos : ∀ x ∈ F, 2 ≤ x)
    (hss : ∀ x ∈ F, x ≤ n.sqrt.sqrt)
    (hconv : ∀ x ∈ F, ∀ z ∈ F, ∀ y, Even y → x ≤ y → y ≤ z → y ∈ F) :
    |(∑ h ∈ F, D n h) * ((∑ h ∈ F, V n h) / ((F.card : ℕ) : ℝ))| ≤
      2 * Real.sqrt (mu n) * (C * (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 3) := by
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hP : 0 ≤ (1 + Real.log (n : ℝ)) ^ 3 := pow_nonneg (by linarith) 3
  have hCn : 0 ≤ C * (n : ℝ) := mul_nonneg hC.le (Nat.cast_nonneg n)
  have hR : 0 ≤ 2 * Real.sqrt (mu n) * (C * (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 3) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (mul_nonneg hCn hP)
  rcases F.eq_empty_or_nonempty with he | hne
  · subst he
    simpa using hR
  · obtain ⟨a, m, ha, hm, hmax, hEq⟩ := fibre_image F hne hev hpos hconv
    have hinj : Set.InjOn (fun j => 2 * (a + j)) (Finset.range m : Set ℕ) := by
      intro x _ y _ hxy
      have hxy' : 2 * (a + x) = 2 * (a + y) := hxy
      omega
    have h1 := hD a m ha hm (hss _ hmax)
    have h2 := sumV_bound n a m hm
    have hsD : ∑ h ∈ F, D n h = ∑ j ∈ Finset.range m, D n (2 * (a + j)) := by
      rw [hEq, Finset.sum_image hinj]
    have hsV : ∑ h ∈ F, V n h = ∑ j ∈ Finset.range m, V n (2 * (a + j)) := by
      rw [hEq, Finset.sum_image hinj]
    have hcard : F.card = m := by
      rw [hEq, Finset.card_image_of_injOn hinj, Finset.card_range]
    rw [hsD, hsV, hcard]
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hsm : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) / (m : ℝ) = 1 := by
      rw [Real.mul_self_sqrt hm0.le]
      exact div_self hm0.ne'
    rw [Real.sqrt_mul hm0.le] at h2
    rw [abs_mul, abs_div, abs_of_pos hm0]
    calc |∑ j ∈ Finset.range m, D n (2 * (a + j))| *
          (|∑ j ∈ Finset.range m, V n (2 * (a + j))| / (m : ℝ))
        ≤ (C * (n : ℝ) * Real.sqrt (m : ℝ) * (1 + Real.log (n : ℝ)) ^ 3) *
            ((2 * (Real.sqrt (m : ℝ) * Real.sqrt (mu n))) / (m : ℝ)) :=
          mul_le_mul h1 (div_le_div_of_nonneg_right h2 hm0.le)
            (div_nonneg (abs_nonneg _) hm0.le)
            (mul_nonneg (mul_nonneg hCn (Real.sqrt_nonneg _)) hP)
      _ = 2 * Real.sqrt (mu n) * (C * (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 3) *
            (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) / (m : ℝ)) := by ring
      _ = 2 * Real.sqrt (mu n) * (C * (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 3) := by
          rw [hsm, mul_one]

theorem main : ∃ N : ℕ, ∀ n ≥ N, Even n →
    (2 : ℝ) * ∑ h ∈ X n, D n h * M n h ≤ (n : ℝ) / (73728 : ℝ) := by
  obtain ⟨C, hC, N1, hB⟩ := sumD_bound
  have hδ0 : 0 < 1 / (8 * C * 73728) := by positivity
  obtain ⟨N2, hN2⟩ := mask_decay 8 ((1 / (8 * C * 73728)) ^ 2) (by positivity)
  refine ⟨max (max N1 N2) 1, fun n hn _ => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn0 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn0)
  have hmu : 0 ≤ mu n := mu_nonneg n
  have hP : 0 ≤ (1 + Real.log (n : ℝ)) ^ 3 := pow_nonneg (by linarith) 3
  have hCn : 0 ≤ C * (n : ℝ) := mul_nonneg hC.le (Nat.cast_nonneg n)
  have hτ0 : 0 ≤ 2 * Real.sqrt (mu n) * (C * (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 3) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (mul_nonneg hCn hP)
  have hmaps : ∀ h ∈ X n, Nat.log 2 h ∈ Finset.range (Nat.log 2 n + 1) := by
    intro h hh
    have h1 := (mem_X.mp hh).2.1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right h1))
  have hsplit : ∑ h ∈ X n, D n h * M n h = ∑ b ∈ Finset.range (Nat.log 2 n + 1),
      (∑ h ∈ X n with Nat.log 2 h = b, D n h) * ((∑ h ∈ X n with Nat.log 2 h = b, V n h) /
        ((Finset.card {h ∈ X n | Nat.log 2 h = b} : ℕ) : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun h hh => ?_
    have hb : Nat.log 2 h = b := (Finset.mem_filter.mp hh).2
    unfold M
    rw [hb]
  have hterm : ∀ b ∈ Finset.range (Nat.log 2 n + 1),
      (∑ h ∈ X n with Nat.log 2 h = b, D n h) * ((∑ h ∈ X n with Nat.log 2 h = b, V n h) /
        ((Finset.card {h ∈ X n | Nat.log 2 h = b} : ℕ) : ℝ)) ≤
      2 * Real.sqrt (mu n) * (C * (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 3) := by
    intro b _
    refine le_trans (le_abs_self _) (fibre_term n hn0 C hC (hB n hn1) _ ?_ ?_ ?_ ?_)
    · intro x hx
      exact (mem_X.mp (Finset.mem_filter.mp hx).1).2.2.1
    · intro x hx
      have h1 := (mem_X.mp (Finset.mem_filter.mp hx).1).1
      have hL : 0 < L n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
      have hL2 : 0 < L n ^ 2 := pow_pos hL 2
      omega
    · intro x hx
      exact (mem_X.mp (Finset.mem_filter.mp hx).1).2.2.2.1
    · intro x hx z hz y hy hxy hyz
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
      obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
      have hx3 := mem_X.mp hx1
      have hz3 := mem_X.mp hz1
      refine Finset.mem_filter.mpr ⟨mem_X.mpr ⟨by omega, by omega, hy, by omega, by omega⟩, ?_⟩
      have h1 : Nat.log 2 x ≤ Nat.log 2 y := Nat.log_mono_right hxy
      have h2 : Nat.log 2 y ≤ Nat.log 2 z := Nat.log_mono_right hyz
      omega
  have hsum : ∑ h ∈ X n, D n h * M n h ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) *
      (2 * Real.sqrt (mu n) * (C * (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 3)) := by
    rw [hsplit]
    calc _ ≤ ∑ _b ∈ Finset.range (Nat.log 2 n + 1),
          2 * Real.sqrt (mu n) * (C * (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 3) :=
          Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hlogn : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 2 * (1 + Real.log (n : ℝ)) := by
    have h1 : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h2 : Real.log ((2 : ℝ) ^ Nat.log 2 n) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 := Real.log_two_gt_d9
    have h4 : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
    push_cast
    nlinarith
  have hdec := hN2 n hn2
  have hsq : Real.sqrt (mu n) * (1 + Real.log (n : ℝ)) ^ 4 ≤ 1 / (8 * C * 73728) := by
    have h1 : (Real.sqrt (mu n) * (1 + Real.log (n : ℝ)) ^ 4) ^ 2 ≤ (1 / (8 * C * 73728)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hmu]
      calc mu n * ((1 + Real.log (n : ℝ)) ^ 4) ^ 2 = (1 + Real.log (n : ℝ)) ^ 8 * mu n := by ring
        _ ≤ _ := hdec
    exact (abs_le_of_sq_le_sq' h1 hδ0.le).2
  calc (2 : ℝ) * ∑ h ∈ X n, D n h * M n h
      ≤ 2 * (((Nat.log 2 n + 1 : ℕ) : ℝ) *
          (2 * Real.sqrt (mu n) * (C * (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 3))) := by linarith
    _ ≤ 2 * ((2 * (1 + Real.log (n : ℝ))) *
          (2 * Real.sqrt (mu n) * (C * (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 3))) := by
        have h1 := mul_le_mul_of_nonneg_right hlogn hτ0
        linarith
    _ = 8 * (C * (n : ℝ)) * (Real.sqrt (mu n) * (1 + Real.log (n : ℝ)) ^ 4) := by ring
    _ ≤ 8 * (C * (n : ℝ)) * (1 / (8 * C * 73728)) :=
        mul_le_mul_of_nonneg_left hsq (mul_nonneg (by norm_num) hCn)
    _ = (n : ℝ) / (73728 : ℝ) := by
        field_simp

end

end PacketLongBlockMean

theorem Conjectures.Cuts.Taskc4409f40917c72cfa746baa6 : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(x2 x3) / (↑x5 * ↑x3)}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => if x5 ^ (3 : ℕ) ≤ x4 then x1 x5 else (0 : ℝ); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => x1 x6 - x4 x5 x6; have x6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ)); have x7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(x6 x7); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ x3 x8 ∧ (1 / 2 : ℝ) < x7 x8 x9}; have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((x8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x10 : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun (x10 x11 : ℕ) (x12 : ℕ → ℝ) => ∑ x13 ∈ Finset.range (x10 + (1 : ℕ) - x11), x12 x13 * x12 (x13 + x11); have x11 : ℕ → ℝ := fun (x11 : ℕ) => if (2 : ℕ) ∣ x11 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x11 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x11 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ); have x12 : ℕ → Finset ℕ := fun (x12 : ℕ) => {x13 ∈ Finset.Icc (x6 x12 ^ (2 : ℕ) + (1 : ℕ)) x12 | Even x13 ∧ x13 ≤ x12.sqrt.sqrt}; have x13 : ℕ → Finset ℕ := fun (x13 : ℕ) => x12 x13 \ {x14 ∈ x12 x13 | x14 < ⌊Real.exp (↑(x6 x13) / (16 : ℝ))⌋₊}; have x14 : ℕ → ℕ → ℝ := fun (x14 x15 : ℕ) => x10 x14 x15 (x5 x14) - ↑(x14 + (1 : ℕ) - x15) * x11 x15; have x15 : ℕ → ℕ → ℝ := fun (x15 x16 : ℕ) =>   have x17 : Finset ℕ := {x17 ∈ x13 x15 | Nat.log (2 : ℕ) x17 = Nat.log (2 : ℕ) x16};   (∑ x18 ∈ x17, x9 x15 x18) / ↑x17.card; ∃ (x16 : ℕ), ∀ x17 ≥ x16, Even x17 → (2 : ℝ) * ∑ x20 ∈ x13 x17, x14 x17 x20 * x15 x17 x20 ≤ ↑x17 / (73728 : ℝ)) := by
  exact PacketLongBlockMean.main
