import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

private theorem sum_weighted_kernel {m n : ℕ} (ρ k : Fin m → ℝ)
    (G : Fin m → Fin n → ℝ) :
    (∑ x, ∑ z, ρ z * (G z x * k z)) = ∑ z, ρ z * ((∑ x, G z x) * k z) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [← Finset.mul_sum, ← Finset.sum_mul]

theorem Conjectures.LogRank.FiniteEventPosteriorCoupling :
    ∀ (m n : ℕ) (ρ : (Fin m) → ℝ) (F : (Fin m) → (Fin n) → ℝ) (μ : (Fin n) → ℝ) (E : Finset (Fin n)) (p q : ℝ)
    (hρ : ∀ z, 0≤ρ z) (hρ1 : ∑ z, ρ z=1) (hF : ∀ z x, 0≤F z x) (hF1 : ∀ z, ∑ x, F z x=1)
    (hμ : ∀ x, 0<μ x) (hμ1 : ∑ x, μ x=1) (hmarg : ∀ x, ∑ z, ρ z*F z x=μ x)
    (hp : 0<p) (hpE : (∑ x, if x ∈ E then μ x else 0)=p) (hpq : p≤q) (hq1 : q≤1/8)
    (hover : (∑ z, ρ z*max 0 ((∑ x, if x ∈ E then F z x else 0)-q))≤p/32),
    let P := fun z => ∑ x, if x ∈ E then F z x else 0
    ∃ (γ : ℝ) (u v g : (Fin n) → ℝ), (3*p/(4*q)≤γ ∧ γ≤p/q) ∧
      (∀ x, 0≤u x) ∧ (∑ x, u x=1) ∧ (∀ x, 0≤v x) ∧ (∑ x, v x=1) ∧
      (∀ x, x ∉ E → u x=0) ∧ (∀ x, u x≤4*μ x/(3*p)) ∧
      (∀ x, 0≤g x ∧ g x≤4*q/(3*p)) ∧ (∀ x, v x=g x*μ x) ∧
      (∀ x, (∑ z, ρ z*F z x*(if x ∈ E then (if P z ≤ q then 1 else q / P z) else (if P z ≤ q then (q - P z) / (1 - P z) else 0)))/q-μ x=γ*(u x-v x)) := by
  intro m n ρ F μ E p q hρ _ hF hF1 hμ _ hmarg hp hpE hpq hq1 hover P
  have hq : 0 < q := hp.trans_le hpq
  let U (z : Fin m) (x : Fin n) := if x ∈ E then F z x else 0
  let V (z : Fin m) (x : Fin n) := if x ∈ E then 0 else F z x
  change (∑ z, ρ z * max 0 (P z - q)) ≤ p / 32 at hover
  have hU (z : Fin m) (x : Fin n) : 0 ≤ U z x ∧ U z x ≤ F z x := by
    by_cases hx : x ∈ E <;> simp [U, hx, hF z x]
  have hV (z : Fin m) (x : Fin n) : 0 ≤ V z x ∧ V z x ≤ F z x := by
    by_cases hx : x ∈ E <;> simp [V, hx, hF z x]
  have hP (z : Fin m) : 0 ≤ P z ∧ P z ≤ 1 := by
    change 0 ≤ (∑ x, U z x) ∧ (∑ x, U z x) ≤ 1
    refine ⟨Finset.sum_nonneg (fun x _ => (hU z x).1), ?_⟩
    rw [← hF1 z]
    exact Finset.sum_le_sum fun x _ => (hU z x).2
  have hVsum (z : Fin m) : (∑ x, V z x) = 1 - P z := by
    have h : (∑ x, U z x) + (∑ x, V z x) = 1 := by
      rw [← Finset.sum_add_distrib, ← hF1 z]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ E <;> simp [U, V, hx]
    change (∑ x, V z x) = 1 - (∑ x, U z x)
    linarith
  have hPsum : (∑ z, ρ z * P z) = p := calc
    (∑ z, ρ z * P z) = ∑ x, ∑ z, ρ z * U z x := by
      change (∑ z, ρ z * ∑ x, U z x) = _
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ = (∑ x, if x ∈ E then μ x else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ E <;> simp [U, hx, hmarg]
    _ = p := hpE
  let I (z : Fin m) := if P z ≤ q then 1 else q / P z
  let O (z : Fin m) := if P z ≤ q then (q - P z) / (1 - P z) else 0
  have hI (z : Fin m) : q ≤ I z ∧ I z ≤ 1 := by
    by_cases hz : P z ≤ q
    · simpa [I, hz] using (show q ≤ 1 by linarith)
    · have hz' : q < P z := lt_of_not_ge hz
      have hpos : 0 < P z := hq.trans hz'
      simp only [I, ite_eq_right hz]
      exact ⟨(le_div_iff₀ hpos).2 (by nlinarith [mul_nonneg hq.le (sub_nonneg.mpr (hP z).2)]),
        (div_le_iff₀ hpos).2 (by linarith)⟩
  have hO (z : Fin m) : 0 ≤ O z ∧ O z ≤ q := by
    by_cases hz : P z ≤ q
    · have hd : 0 < 1 - P z := by linarith
      simp only [O, ite_eq_left hz]
      exact ⟨div_nonneg (sub_nonneg.mpr hz) hd.le,
        (div_le_iff₀ hd).2 (by nlinarith [mul_nonneg (hP z).1 (show 0 ≤ 1-q by linarith)])⟩
    · simp [O, hz, hq.le]
  have hImass (z : Fin m) : P z * I z = P z - max 0 (P z - q) := by
    by_cases hz : P z ≤ q
    · simp [I, hz]
    · have hz' : q < P z := lt_of_not_ge hz
      have hpos : 0 < P z := hq.trans hz'
      simp only [I, ite_eq_right hz, max_eq_right (sub_nonneg.mpr hz'.le)]
      field_simp [ne_of_gt hpos] <;> ring
  have htotal (z : Fin m) : P z * I z + (1 - P z) * O z = q := by
    rw [hImass]
    by_cases hz : P z ≤ q
    · have hd : 0 < 1 - P z := by linarith
      simp only [O, ite_eq_left hz, max_eq_left (sub_nonpos.mpr hz)]
      field_simp [ne_of_gt hd] <;> ring
    · have hz' : q < P z := lt_of_not_ge hz
      simp [O, hz, max_eq_right (sub_nonneg.mpr hz'.le)]
  let A (x : Fin n) := ∑ z, ρ z * (U z x * (I z - q))
  let B (x : Fin n) := ∑ z, ρ z * (V z x * (q - O z))
  let M := ∑ x, A x
  have hA (x : Fin n) : 0 ≤ A x ∧ A x ≤ μ x := by
    constructor
    · exact Finset.sum_nonneg fun z _ =>
        mul_nonneg (hρ z) (mul_nonneg (hU z x).1 (sub_nonneg.mpr (hI z).1))
    · rw [← hmarg x]
      apply Finset.sum_le_sum
      intro z _
      apply mul_le_mul_of_nonneg_left _ (hρ z)
      calc
        U z x * (I z - q) ≤ U z x * 1 :=
          mul_le_mul_of_nonneg_left (by linarith [(hI z).2]) (hU z x).1
        _ ≤ F z x := by simpa using (hU z x).2
  have hB (x : Fin n) : 0 ≤ B x ∧ B x ≤ q * μ x := by
    constructor
    · exact Finset.sum_nonneg fun z _ =>
        mul_nonneg (hρ z) (mul_nonneg (hV z x).1 (sub_nonneg.mpr (hO z).2))
    · rw [← hmarg x, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro z _
      calc
        ρ z * (V z x * (q - O z)) ≤ ρ z * (F z x * q) := by
          apply mul_le_mul_of_nonneg_left _ (hρ z)
          exact (mul_le_mul_of_nonneg_left (sub_le_self _ (hO z).1) (hV z x).1).trans
            (mul_le_mul_of_nonneg_right (hV z x).2 hq.le)
        _ = q * (ρ z * F z x) := by ring
  have hMs : M = ∑ z, ρ z * (P z * (I z - q)) := sum_weighted_kernel ρ _ U
  have hBs : (∑ x, B x) = M := calc
    (∑ x, B x) = ∑ z, ρ z * ((∑ x, V z x) * (q - O z)) := sum_weighted_kernel ρ _ V
    _ = M := by
      rw [hMs]
      apply Finset.sum_congr rfl
      intro z _
      rw [hVsum]
      congr 1
      nlinarith only [htotal z]
  have hMass : M = p - (∑ z, ρ z * max 0 (P z - q)) - q * p := calc
    M = ∑ z, ρ z * (P z * (I z - q)) := hMs
    _ = ∑ z, (ρ z * P z - ρ z * max 0 (P z - q) - q * (ρ z * P z)) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [mul_sub (P z), hImass]
      ring
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hPsum]
  have hMlow : 3*p/4 ≤ M := by
    have hqp := mul_le_mul_of_nonneg_right hq1 hp.le
    linarith only [hover, hqp, hMass, hp]
  have hMhigh : M ≤ p := by
    have hnon : 0 ≤ ∑ z, ρ z * max 0 (P z - q) :=
      Finset.sum_nonneg fun z _ => mul_nonneg (hρ z) (le_max_left _ _)
    linarith only [hMass, hnon, mul_nonneg hq.le hp.le]
  have hM : 0 < M := by linarith
  refine ⟨M/q, fun x => A x/M, fun x => B x/M, fun x => (B x/M)/μ x, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, div_le_div_of_nonneg_right hMhigh hq.le⟩
    convert div_le_div_of_nonneg_right hMlow hq.le using 1 <;> ring
  · exact fun x => div_nonneg (hA x).1 hM.le
  · simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (ne_of_gt hM)
  · exact fun x => div_nonneg (hB x).1 hM.le
  · simp only [div_eq_mul_inv, ← Finset.sum_mul, hBs, mul_inv_cancel₀ (ne_of_gt hM)]
  · intro x hx
    simp [A, U, hx]
  · intro x
    calc
      A x / M ≤ μ x / M := div_le_div_of_nonneg_right (hA x).2 hM.le
      _ ≤ μ x / (3*p/4) := div_le_div_of_nonneg_left (hμ x).le (by positivity) hMlow
      _ = 4*μ x/(3*p) := by ring
  · intro x
    refine ⟨div_nonneg (div_nonneg (hB x).1 hM.le) (hμ x).le, ?_⟩
    calc
      (B x / M) / μ x ≤ ((q * μ x) / M) / μ x :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hB x).2 hM.le) (hμ x).le
      _ = q / M := by field_simp [ne_of_gt hM, ne_of_gt (hμ x)]
      _ ≤ q / (3*p/4) := div_le_div_of_nonneg_left hq.le (by positivity) hMlow
      _ = 4*q/(3*p) := by ring
  · intro x
    rw [div_mul_cancel₀ _ (ne_of_gt (hμ x))]
  · intro x
    let W := ∑ z, ρ z * F z x * (if x ∈ E then I z else O z)
    change W/q - μ x = (M/q) * (A x/M - B x/M)
    have hbal : W - q * μ x = A x - B x := by
      dsimp only [W, A, B]
      rw [← hmarg x, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hx : x ∈ E <;> simp [U, V, hx] <;> ring
    calc
      W/q - μ x = (W - q * μ x)/q := by field_simp [ne_of_gt hq] <;> ring
      _ = (A x - B x)/q := by rw [hbal]
      _ = _ := by field_simp [ne_of_gt hM, ne_of_gt hq] <;> ring
