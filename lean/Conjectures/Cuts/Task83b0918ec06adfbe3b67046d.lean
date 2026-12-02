import Mathlib
import Main
import Conjectures.Goldbach.FrontierGrhMediumZones

section

namespace ProgressionRationalPhase

def translate (q v j : ℕ) := 1 + q * v * j

theorem coordinate_translation (q v j a k : ℕ) :
    (a + q * k) * translate q v j =
      a + q * (k + v * j * (a + q * k)) := by
  unfold translate
  ring

theorem translated_phase (q v j h a k : ℕ) :
    h * (k + v * j * (a + q * k)) ≡ h * k + v * (h * a * j) [MOD q * v] := by
  rw [show h * (k + v * j * (a + q * k)) =
      (h * k + v * (h * a * j)) + (q * v) * (h * j * k) by ring]
  simp [Nat.ModEq]

theorem translate_mul (q v j j' : ℕ) :
    translate q v j * translate q v j' ≡ translate q v (j+j') [MOD q * (q * v)] := by
  rw [show translate q v j * translate q v j' =
      translate q v (j+j') + (q * (q * v)) * (v*j*j') by unfold translate; ring]
  simp [Nat.ModEq]

theorem translate_period (q v j : ℕ) :
    translate q v (j+q) ≡ translate q v j [MOD q * (q*v)] := by
  rw [show translate q v (j+q) = translate q v j + (q * (q*v)) by unfold translate; ring]
  simp [Nat.ModEq]

theorem translate_inverse (q v j : ℕ) (hj : j ≤ q) :
    translate q v j * translate q v (q-j) ≡ 1 [MOD q*(q*v)] := by
  have e := translate_mul q v j (q-j)
  rw [Nat.add_sub_of_le hj] at e
  exact e.trans (by simpa [translate] using translate_period q v 0)

theorem translate_injective (q v : ℕ) (hq : 0 < q) (hv : 0 < v)
    {i j : ℕ} (hi : i < q) (hj : j < q)
    (e : translate q v i ≡ translate q v j [MOD q * (q * v)]) : i = j := by
  have hp : 0 < q*v := Nat.mul_pos hq hv
  have cancelAdd : (q*v)*i ≡ (q*v)*j [MOD q*(q*v)] := by
    exact Nat.ModEq.add_left_cancel' 1 e
  have commMod : (q*v)*i ≡ (q*v)*j [MOD (q*v)*q] := by
    simpa only [Nat.mul_comm q (q*v)] using cancelAdd
  have e' : i ≡ j [MOD q] := Nat.ModEq.mul_left_cancel' hp.ne' commMod
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using e'

theorem sum_endpoint (N q a : ℕ) (ha : a < q) :
    a + q * (N / q) < N + q := by
  have h := Nat.mul_div_le N q
  omega

/-- A q-progression from k=0 through M has last endpoint a+q*M, in both sums. -/
theorem sum_on_residue {R : Type*} [AddCommMonoid R] (q a M : ℕ) (ha : a < q)
    (f : ℕ → R) :
    ∑ k ∈ Finset.range (M+1), f (a+q*k) =
    ∑ n ∈ (Finset.range (a+q*M+1)).filter (fun n => n % q = a), f n := by
  classical
  have hq : 0 < q := by omega
  refine Finset.sum_bij' (fun k _ => a+q*k) (fun n _ => n/q) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    have hk' : k ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk') _)), ?_⟩
    simp [Nat.mod_eq_of_lt ha]
  · intro n hn
    obtain ⟨hn', hr⟩ := Finset.mem_filter.mp hn
    have hle : n ≤ a+q*M := Nat.le_of_lt_succ (Finset.mem_range.mp hn')
    have hdiv := Nat.div_le_div_right (c := q) hle
    simpa [Nat.add_mul_div_left, hq, Nat.div_eq_of_lt ha] using
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hdiv))
  · intro k hk
    simp [Nat.add_mul_div_left, hq, Nat.div_eq_of_lt ha]
  · intro n hn
    rw [← (Finset.mem_filter.mp hn).2]
    exact Nat.mod_add_div n q

section
variable {R : Type*} [MonoidWithZero R]

def residueWeight (q a h : ℕ) (e : ℕ → R) (n : ℕ) : R :=
  if n % q = a then e (h*(n/q)) else 0

theorem residueWeight_mod (q v a h : ℕ) (e : ℕ → R)
    (he : ∀ {x y}, x ≡ y [MOD q*v] → e x = e y) (n : ℕ) :
    residueWeight q a h e (n % (q*(q*v))) = residueWeight q a h e n := by
  unfold residueWeight
  rw [Nat.mod_mod_of_dvd n (Nat.dvd_mul_right q (q*v)), Nat.mod_mul_right_div_self]
  split
  · apply he
    exact (Nat.mod_modEq _ _).mul_left _
  · rfl

theorem residueWeight_translate (q v j a h n : ℕ) (hq : 0 < q) (ha : a < q)
    (e : ℕ → R) (he : ∀ {x y}, x ≡ y [MOD q*v] → e x = e y)
    (hadd : ∀ x y, e (x+y) = e x * e y) :
    residueWeight q a h e (n * translate q v j) =
      residueWeight q a h e n * e (v*(h*a*j)) := by
  have hres : n * translate q v j % q = n % q := by
    rw [show n * translate q v j = n + q*(n*v*j) by unfold translate; ring]
    simp
  unfold residueWeight
  rw [hres]
  split_ifs with hx
  · let k := n/q
    have repr : n = a+q*k := by rw [← hx]; exact (Nat.mod_add_div _ _).symm
    have divrep : (n * translate q v j) / q = k + v*j*(a+q*k) := by
      conv_lhs => rw [repr, coordinate_translation]
      simp [Nat.add_mul_div_left, hq, Nat.div_eq_of_lt ha]
    rw [divrep, he (translated_phase q v j h a k), hadd]
  · simp

end

end ProgressionRationalPhase

open scoped BigOperators ComplexConjugate
open Finset

namespace ProgressionRationalPhase
section
variable {G D : Type*} [Fintype G] [Fintype D] [DecidableEq G]

noncomputable def transform (U : D → G → ℂ) (f : G → ℂ) (j : D) : ℂ :=
  ∑ x, f x * U j x

theorem transform_parseval (U : D → G → ℂ) (f : G → ℂ) (r : ℝ)
    (orth : ∀ x y, ∑ j, (starRingEnd ℂ) (U j x) * U j y =
      if x = y then (r : ℂ) else 0) :
    ∑ j, ‖transform U f j‖ ^ 2 = r * ∑ x, ‖f x‖ ^ 2 := by
  have hc : ∑ j, (starRingEnd ℂ) (transform U f j) * transform U f j =
      (r : ℂ) * ∑ x, (starRingEnd ℂ) (f x) * f x := by
    calc
      _ = ∑ j, ∑ x, ∑ y, ((starRingEnd ℂ) (f x) * f y) *
            ((starRingEnd ℂ) (U j x) * U j y) := by
        simp only [transform, map_sum, map_mul, Finset.sum_mul]
        simp only [Finset.mul_sum]
        congr! 3; ring
      _ = ∑ x, ∑ y, ((starRingEnd ℂ) (f x) * f y) *
            ∑ j, (starRingEnd ℂ) (U j x) * U j y := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ = _ := by
        simp_rw [orth]
        simp [Finset.mul_sum, mul_comm]
  simp only [Complex.conj_mul'] at hc
  exact_mod_cast hc

theorem transform_inversion (U : D → G → ℂ) (f : G → ℂ) (r : ℝ) (hr : r ≠ 0)
    (orth : ∀ x y, ∑ j, (starRingEnd ℂ) (U j x) * U j y =
      if x = y then (r : ℂ) else 0) (y : G) :
    ∑ j, (transform U f j / (r : ℂ)) * (starRingEnd ℂ) (U j y) = f y := by
  have hc : ∑ j, transform U f j * (starRingEnd ℂ) (U j y) = (r : ℂ) * f y := by
    calc
      _ = ∑ x, f x * ∑ j, (starRingEnd ℂ) (U j y) * U j x := by
        simp only [transform, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
        congr! 2; ring
      _ = _ := by simp_rw [orth]; simp [mul_comm]
  have scale : ∑ j, (transform U f j / (r : ℂ)) * (starRingEnd ℂ) (U j y) =
      (∑ j, transform U f j * (starRingEnd ℂ) (U j y)) / (r : ℂ) := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
    congr! 1; ring
  rw [scale, hc]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast hr)

omit [Fintype D] [DecidableEq G] in
theorem transform_eigenvalue [Group G] (U : D → G → ℂ) (f : G → ℂ)
    (j : D) (u : G) (z : ℂ)
    (character : ∀ x, U j (u*x) = U j u * U j x)
    (eigen : ∀ x, f (u*x) = z * f x) (hn : transform U f j ≠ 0) :
    z * U j u = 1 := by
  have hx : (z * U j u) * transform U f j = transform U f j := by
    calc
      _ = ∑ x, f (u*x) * U j (u*x) := by
        simp only [transform, Finset.mul_sum, character, eigen]
        apply Finset.sum_congr rfl
        intro x hx
        ring
      _ = _ := Equiv.sum_comp (Equiv.mulLeft u) (fun x => f x * U j x)
  exact (mul_right_cancel₀ hn) (hx.trans (one_mul _).symm)

/-- A function with a prescribed character under translations in T has Fourier L1 at
most sqrt(v), after normalization, if its physical squared norm is at most |T| v. -/
theorem transform_l1_of_translations [Group G] (U : D → G → ℂ) (f : G → ℂ)
    (T : Finset G) (kappa : G → ℂ) (r v : ℝ) (hr : 0 < r) (hv : 0 ≤ v)
    (hT : T.Nonempty)
    (orth : ∀ x y, ∑ j, (starRingEnd ℂ) (U j x) * U j y =
      if x = y then (r : ℂ) else 0)
    (char : ∀ j u x, U j (u*x) = U j u * U j x)
    (cov : ∀ u ∈ T, ∀ x, f (u*x) = kappa u * f x)
    (unit : ∀ u ∈ T, ‖kappa u‖ = 1)
    (support : ∑ x, ‖f x‖ ^ 2 ≤ (T.card : ℝ)*v) :
    ((∑ j, ‖transform U f j‖) / r) ^ 2 ≤ v := by
  classical
  let R := univ.filter (fun j => transform U f j ≠ 0)
  let mask := fun x => if x ∈ T then kappa x else 0
  have hmass : ∑ x, ‖mask x‖ ^ 2 = (T.card : ℝ) := by
    have pt (x : G) : ‖mask x‖ ^ 2 = if x ∈ T then (1 : ℝ) else 0 := by
      by_cases hx : x ∈ T <;> simp [mask, hx, unit]
    simp_rw [pt]
    simp [Finset.univ_inter]
  have hfreq (j : D) (hj : j ∈ R) : transform U mask j = T.card := by
    have hn := (mem_filter.mp hj).2
    have point (x : G) : mask x * U j x = if x ∈ T then (1 : ℂ) else 0 := by
      by_cases hx : x ∈ T
      · simpa [mask, hx] using transform_eigenvalue U f j x _ (char j x) (cov x hx) hn
      · simp [mask, hx]
    simp [transform, point, Finset.univ_inter]
  have hcard : (R.card : ℝ) * T.card ≤ r := by
    apply le_of_mul_le_mul_right (a := (T.card : ℝ)) _ (by exact_mod_cast hT.card_pos)
    calc
      _ = ∑ j ∈ R, ‖transform U mask j‖ ^ 2 := by
        rw [show (∑ j ∈ R, ‖transform U mask j‖ ^ 2) = ∑ _j ∈ R, (T.card : ℝ)^2 from
          sum_congr rfl (fun j hj => by simp [hfreq j hj])]
        simp; ring
      _ ≤ ∑ j, ‖transform U mask j‖ ^ 2 := by
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i hi hn => sq_nonneg _)
      _ = _ := by rw [transform_parseval U mask r orth, hmass]
  have total : (∑ j, ‖transform U f j‖) = ∑ j ∈ R, ‖transform U f j‖ := by
    symm
    exact sum_subset (subset_univ _) (fun j _ hj => by simpa [R] using hj)
  rw [total, div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hr)).2
  calc
    _ ≤ (R.card : ℝ) * ∑ j ∈ R, ‖transform U f j‖ ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq R (fun _ => (1 : ℝ)) (fun j => ‖transform U f j‖)
    _ ≤ (R.card : ℝ) * (r * ((T.card : ℝ) * v)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc
        _ ≤ ∑ j, ‖transform U f j‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i hi hn => sq_nonneg _)
        _ ≤ _ := by rw [transform_parseval U f r orth]; exact mul_le_mul_of_nonneg_left support hr.le
    _ = ((R.card : ℝ) * T.card) * (r*v) := by ring
    _ ≤ r * (r*v) := mul_le_mul_of_nonneg_right hcard (mul_nonneg hr.le hv)
    _ = _ := by ring

end
end ProgressionRationalPhase
namespace ProgressionRationalPhase

theorem character_orthogonal (m : ℕ) [NeZero m] (x y : (ZMod m)ˣ) :
    (∑ χ : DirichletCharacter ℂ m, (starRingEnd ℂ) (χ x) * χ y) =
      if x = y then (m.totient : ℂ) else 0 := by
  classical
  have f (χ : DirichletCharacter ℂ m) : (starRingEnd ℂ) (χ x) = χ ((x : ZMod m)⁻¹) := by
    rw [ZMod.inv_coe_unit, map_units_inv, Complex.inv_eq_conj (χ.unit_norm_eq_one x)]
  simp_rw [f]
  simpa [Units.val_inj] using DirichletCharacter.sum_char_inv_mul_char_eq ℂ x.isUnit (y : ZMod m)

theorem translate_coprime (q v j : ℕ) : (translate q v j).Coprime (q*(q*v)) := by
  have hc : (translate q v j).Coprime (q*v) := by
    simp [translate, Nat.coprime_add_mul_left_left]
  exact Nat.coprime_mul_iff_right.mpr ⟨hc.of_dvd_right (Nat.dvd_mul_right q v), hc⟩

def translateUnit (q v : ℕ) (i : Fin q) : (ZMod (q*(q*v)))ˣ :=
  ZMod.unitOfCoprime (translate q v i) (translate_coprime q v i)

theorem translateUnit_injective {q v : ℕ} (hq : 0 < q) (hv : 0 < v) :
    Function.Injective (translateUnit q v) := by
  intro i j h
  apply Fin.ext
  apply translate_injective q v hq hv i.isLt j.isLt
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [translateUnit, ZMod.coe_unitOfCoprime] using
    congrArg (fun x : (ZMod (q*(q*v)))ˣ => (x : ZMod (q*(q*v)))) h

noncomputable def eNat (m : ℕ) [NeZero m] (n : ℕ) : ℂ :=
  ZMod.stdAddChar (n : ZMod m)

theorem eNat_period {m : ℕ} [NeZero m] {x y : ℕ} (h : x ≡ y [MOD m]) :
    eNat m x = eNat m y :=
  congrArg (ZMod.stdAddChar (N := m)) ((ZMod.natCast_eq_natCast_iff _ _ _).mpr h)

theorem eNat_add (m : ℕ) [NeZero m] (x y : ℕ) :
    eNat m (x+y) = eNat m x * eNat m y := by
  simp [eNat, AddChar.map_add_eq_mul]

noncomputable def unitWeight (q v a h : ℕ) [NeZero (q*v)] (x : (ZMod (q*(q*v)))ˣ) : ℂ :=
  residueWeight q a h (eNat (q*v)) (x : ZMod (q*(q*v))).val

theorem unitWeight_translate (q v a h : ℕ) [NeZero (q*v)]
    (hq : 0 < q) (ha : a < q) (i : Fin q) (x : (ZMod (q*(q*v)))ˣ) :
    unitWeight q v a h (translateUnit q v i * x) =
      eNat (q*v) (v*(h*a*i)) * unitWeight q v a h x := by
  unfold unitWeight
  simp only [Units.val_mul, translateUnit, ZMod.coe_unitOfCoprime]
  rw [mul_comm ((translate q v i : ℕ) : ZMod (q*(q*v))) (x : ZMod (q*(q*v))), ZMod.val_mul, ZMod.val_natCast,
    residueWeight_mod q v a h _ (fun hxy => eNat_period hxy)]
  have mulmod (m n t : ℕ) :
      m * (n % t) ≡ m*n [MOD t] := (Nat.mod_modEq _ _).mul_left _
  have peri {u z : ℕ} (hz : u ≡ z [MOD q*(q*v)]) :
      residueWeight q a h (eNat (q*v)) u = residueWeight q a h (eNat (q*v)) z := by
    rw [← residueWeight_mod q v a h _ (fun hxy => eNat_period hxy) u,
        ← residueWeight_mod q v a h _ (fun hxy => eNat_period hxy) z, hz]
  rw [peri (mulmod _ _ _), residueWeight_translate q v i a h _ hq ha _
    (fun hxy => eNat_period hxy) (eNat_add _), mul_comm]

theorem unitWeight_l2 (q v a h : ℕ) [NeZero (q*v)] [NeZero (q*(q*v))]
    (hq : 0 < q) :
    ∑ x : (ZMod (q*(q*v)))ˣ, ‖unitWeight q v a h x‖ ^ 2 ≤ (q*v : ℕ) := by
  classical
  let A := univ.filter (fun x : (ZMod (q*(q*v)))ˣ => (x : ZMod (q*(q*v))).val % q = a)
  have pt (x : (ZMod (q*(q*v)))ˣ) : ‖unitWeight q v a h x‖ ^ 2 = if x ∈ A then (1:ℝ) else 0 := by
    by_cases hx : (x : ZMod (q*(q*v))).val % q = a <;>
      simp [unitWeight, residueWeight, eNat, A, hx, AddChar.norm_apply]
  have card : A.card ≤ q*v := by
    apply (show A.card ≤ (Finset.range (q*v)).card from ?_).trans_eq (Finset.card_range _)
    apply Finset.card_le_card_of_injOn (fun x : (ZMod (q*(q*v)))ˣ => (x : ZMod (q*(q*v))).val / q)
    · intro x hx
      exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).mpr (by simpa [mul_comm] using ZMod.val_lt (x : ZMod (q*(q*v)))))
    · intro x hx y hy he
      apply Units.ext
      apply ZMod.val_injective
      have xr := (Finset.mem_filter.mp hx).2
      have yr := (Finset.mem_filter.mp hy).2
      change (x : ZMod (q*(q*v))).val / q = (y : ZMod (q*(q*v))).val / q at he
      calc
        _ = (x : ZMod (q*(q*v))).val % q + q*((x : ZMod (q*(q*v))).val / q) := (Nat.mod_add_div ..).symm
        _ = (y : ZMod (q*(q*v))).val % q + q*((y : ZMod (q*(q*v))).val / q) := by rw [xr, yr, he]
        _ = _ := Nat.mod_add_div .. 
  simp_rw [pt]
  simpa [Finset.univ_inter] using (show (A.card : ℝ) ≤ ((q*v : ℕ) : ℝ) by exact_mod_cast card)

noncomputable def coefficient (q v a h : ℕ) [NeZero (q*v)] [NeZero (q*(q*v))] (χ : DirichletCharacter ℂ (q*(q*v))) : ℂ :=
  transform (fun ψ : DirichletCharacter ℂ (q*(q*v)) => fun x : (ZMod (q*(q*v)))ˣ => ψ x)
    (unitWeight q v a h) χ / ((q*(q*v)).totient : ℂ)

theorem coefficient_l1_sq (q v a h : ℕ) [NeZero (q*v)] [NeZero (q*(q*v))]
    (hq : 0 < q) (hv : 0 < v) (ha : a < q) :
    (∑ χ : DirichletCharacter ℂ (q*(q*v)), ‖coefficient q v a h χ‖) ^ 2 ≤ v := by
  classical
  let m := q*(q*v)
  let T := univ.image (translateUnit q v)
  let kappa (u : (ZMod m)ˣ) : ℂ := if hi : ∃ i, translateUnit q v i = u
    then eNat (q*v) (v*(h*a*hi.choose)) else 0
  have ke (i : Fin q) : kappa (translateUnit q v i) = eNat (q*v) (v*(h*a*i)) := by
    have ex : ∃ j, translateUnit q v j = translateUnit q v i := ⟨i,rfl⟩
    simp only [kappa, dite_eq_left ex, (translateUnit_injective hq hv) ex.choose_spec]
  have tc : T.card = q := by simp [T, Finset.card_image_of_injective _ (translateUnit_injective hq hv)]
  have pos : 0 < m.totient := Nat.totient_pos.mpr (Nat.mul_pos hq (Nat.mul_pos hq hv))
  have bound := transform_l1_of_translations
    (fun ψ : DirichletCharacter ℂ m => fun x : (ZMod m)ˣ => ψ x) (unitWeight q v a h)
    T kappa (m.totient : ℝ) (v : ℝ) (by exact_mod_cast pos) (Nat.cast_nonneg _)
    (Finset.card_pos.mp (tc ▸ hq))
    (by simpa [m] using character_orthogonal m)
    (fun χ u x => by rw [Units.val_mul, map_mul])
    (fun u hu x => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      rw [ke]
      exact unitWeight_translate q v a h hq ha i x)
    (fun u hu => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      rw [ke]
      exact AddChar.norm_apply ..)
    (by rw [tc]; exact_mod_cast unitWeight_l2 q v a h hq)
  simpa only [coefficient, norm_div, norm_mul, norm_inv, Complex.norm_natCast, div_eq_mul_inv, Finset.sum_mul, m] using bound

theorem coefficient_inversion (q v a h : ℕ) [NeZero (q*v)] [NeZero (q*(q*v))]
    (x : (ZMod (q*(q*v)))ˣ) :
    ∑ χ : DirichletCharacter ℂ (q*(q*v)), coefficient q v a h χ *
      χ⁻¹ (x : ZMod (q*(q*v))) = unitWeight q v a h x := by
  let m := q*(q*v)
  have pos : 0 < m.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have starval (χ : DirichletCharacter ℂ m) (y : (ZMod m)ˣ) :
      (starRingEnd ℂ) (χ y) = χ⁻¹ (y : ZMod m) := by
    rw [MulChar.inv_apply_eq_inv', Complex.inv_eq_conj (χ.unit_norm_eq_one y)]
  simpa only [coefficient, starval, Complex.ofReal_natCast, m] using
    transform_inversion (fun ψ : DirichletCharacter ℂ m => fun y : (ZMod m)ˣ => ψ y)
      (unitWeight q v a h) (m.totient : ℝ) (by exact_mod_cast pos.ne')
      (by simpa using character_orthogonal m) x

theorem principal_zero (q v a h : ℕ) [NeZero (q*v)] [NeZero (q*(q*v))]
    (hq : 1 < q) (hv : 0 < v) (ha : a < q) (ac : a.Coprime q) (hh : ¬q ∣ h) :
    coefficient q v a h 1 = 0 := by
  let m := q*(q*v)
  let U := fun χ : DirichletCharacter ℂ m => fun y : (ZMod m)ˣ => χ y
  let i : Fin q := ⟨1,hq⟩
  have zf : transform U (unitWeight q v a h) 1 = 0 := by
    by_contra hn
    have eg := transform_eigenvalue U (unitWeight q v a h) 1 (translateUnit q v i)
      (eNat (q*v) (v*(h*a*i))) (fun x => by simp [U])
      (unitWeight_translate q v a h (by omega) ha i) hn
    have z : eNat (q*v) (v*(h*a)) = 1 := by
      simpa [U,i, MulChar.one_apply_coe] using eg
    have zero : ((v*(h*a) : ℕ) : ZMod (q*v)) = 0 := by
      apply ZMod.injective_stdAddChar
      simpa [eNat] using z
    have dvd := (ZMod.natCast_eq_zero_iff _ _).mp zero
    have hd : v*q ∣ v*(h*a) := by simpa only [Nat.mul_comm v q] using dvd
    exact hh (ac.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left hv hd))
  change transform U (unitWeight q v a h) 1 / _ = _
  rw [zf, zero_div]

noncomputable def invCoefficient (q v a h : ℕ) [NeZero (q*v)] [NeZero (q*(q*v))]
    (χ : DirichletCharacter ℂ (q*(q*v))) : ℂ := coefficient q v a h χ⁻¹

theorem invCoefficient_l1 (q v a h : ℕ) [NeZero (q*v)] [NeZero (q*(q*v))]
    (hq : 0 < q) (hv : 0 < v) (ha : a < q) :
    (∑ χ : DirichletCharacter ℂ (q*(q*v)), ‖invCoefficient q v a h χ‖) ≤ Real.sqrt v := by
  have hs : (∑ χ : DirichletCharacter ℂ (q*(q*v)), ‖invCoefficient q v a h χ‖) =
      ∑ χ : DirichletCharacter ℂ (q*(q*v)), ‖coefficient q v a h χ‖ :=
    by simpa only [invCoefficient, Equiv.inv_apply] using
         Equiv.sum_comp (Equiv.inv _) (fun χ : DirichletCharacter ℂ (q*(q*v)) => ‖coefficient q v a h χ‖)
  rw [hs]
  exact Real.le_sqrt_of_sq_le (coefficient_l1_sq q v a h hq hv ha)

theorem coefficient_all_nat (q v a h n : ℕ) [NeZero (q*v)] [NeZero (q*(q*v))] :
    (∑ χ : DirichletCharacter ℂ (q*(q*v)), invCoefficient q v a h χ * χ (n : ZMod (q*(q*v)))) =
      if n.Coprime (q*(q*v)) then residueWeight q a h (eNat (q*v)) n else 0 := by
  classical
  split_ifs with hc
  · let x := ZMod.unitOfCoprime n hc
    have reindex :
        (∑ χ : DirichletCharacter ℂ (q*(q*v)), invCoefficient q v a h χ * χ (n : ZMod (q*(q*v)))) =
          ∑ χ : DirichletCharacter ℂ (q*(q*v)), coefficient q v a h χ * χ⁻¹ (n : ZMod (q*(q*v))) := by
      simpa only [invCoefficient, Equiv.inv_apply, inv_inv] using
        Equiv.sum_comp (Equiv.inv _) (fun χ : DirichletCharacter ℂ (q*(q*v)) =>
          coefficient q v a h χ * χ⁻¹ (n : ZMod (q*(q*v))))
    rw [reindex]
    simpa only [unitWeight, x, ZMod.coe_unitOfCoprime, ZMod.val_natCast,
      residueWeight_mod q v a h _ (fun hxy => eNat_period hxy)] using coefficient_inversion q v a h x
  · have hn := (ZMod.isUnit_iff_coprime n (q*(q*v))).not.mpr hc
    exact Finset.sum_eq_zero (fun χ _ => by rw [χ.map_nonunit hn, mul_zero])

theorem prime_omission_le (m : ℕ) [NeZero m] (X : Finset ℕ) (z : ℕ → ℂ)
    (hz : ∀ n, ‖z n‖ ≤ 1) :
    ‖∑ n ∈ X, if n.Coprime m then 0 else
      ((if n.Prime then Real.log (n : ℝ) else 0 : ℝ) : ℂ) * z n‖ ≤ Real.log m := by
  classical
  let W (n : ℕ) : ℂ := if n.Coprime m then 0 else
    ((if n.Prime then Real.log (n : ℝ) else 0 : ℝ) : ℂ) * z n
  let B := X.filter fun n => n ∈ m.primeFactors
  have hsubset : B ⊆ m.primeFactors := fun n hn => (Finset.mem_filter.mp hn).2
  have lnn {n : ℕ} (hn : n ∈ m.primeFactors) : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hn).one_le)
  have hsum : ∑ n ∈ X, W n = ∑ n ∈ B, W n := by
    apply Eq.symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hnb
    have hnf : n ∉ m.primeFactors := fun h => hnb (Finset.mem_filter.mpr ⟨hn,h⟩)
    by_cases cp : n.Coprime m
    · simp only [W, ite_eq_left cp]
    · have hnp : ¬n.Prime := fun np => hnf (Nat.mem_primeFactors.mpr ⟨np,
          not_not.mp (np.coprime_iff_not_dvd.not.mp cp), NeZero.ne m⟩)
      simp [W, cp, hnp]
  change ‖∑ n ∈ X, W n‖ ≤ _
  rw [hsum]
  calc
    _ ≤ ∑ n ∈ B, ‖W n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ B, Real.log (n : ℝ) := by
      refine Finset.sum_le_sum ?_
      intro n hn
      have hp := Nat.prime_of_mem_primeFactors (hsubset hn)
      by_cases cp : n.Coprime m
      · simpa only [W, ite_eq_left cp, norm_zero] using lnn (hsubset hn)
      · simpa only [W, ite_eq_right cp, ite_eq_left hp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (lnn (hsubset hn)), mul_one]
          using mul_le_mul_of_nonneg_left (hz n) (lnn (hsubset hn))
    _ ≤ ∑ n ∈ m.primeFactors, Real.log (n : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun n hn _ => lnn hn)
    _ = Real.log ((∏ n ∈ m.primeFactors, n : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod (fun n hn => by exact_mod_cast (Nat.prime_of_mem_primeFactors hn).ne_zero)]
    _ ≤ _ := by
      apply Real.log_le_log
      · exact_mod_cast Finset.prod_pos (fun n hn => (Nat.prime_of_mem_primeFactors hn).pos)
      · exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne m)) (Nat.prod_primeFactors_dvd m)

end ProgressionRationalPhase

end

section

namespace ProgressionRationalPhase
open Finset
noncomputable section

private theorem pull_average {G H : Type*} [Fintype G] [Fintype H] [Group G] [Group H]
    (f : G →* H) (hs : Function.Surjective f) (w : H → ℂ) :
    (∑ x : G, w (f x)) / (Fintype.card G : ℂ) = (∑ y : H, w y) / (Fintype.card H : ℂ) := by
  classical
  have hlt (y : H) : (∑ x : G, w (y * f x)) = ∑ x : G, w (f x) := by
    obtain ⟨z, rfl⟩ := hs y
    have he := Equiv.sum_comp (Equiv.mulLeft z) (fun x => w (f x))
    change (∑ x : G, w (f (z * x))) = _ at he
    simpa only [map_mul] using he
  have hrt (x : G) : (∑ y : H, w (y * f x)) = ∑ y : H, w y :=
    Equiv.sum_comp (Equiv.mulRight (f x)) w
  have eq : (Fintype.card H : ℂ) * (∑ x : G, w (f x)) =
      (Fintype.card G : ℂ) * (∑ y : H, w y) := calc
    _ = ∑ y : H, ∑ x : G, w (y * f x) := by simp [hlt]
    _ = ∑ x : G, ∑ y : H, w (y * f x) := Finset.sum_comm
    _ = _ := by simp [hrt]
  apply (div_eq_div_iff (by exact_mod_cast Fintype.card_ne_zero) (by exact_mod_cast Fintype.card_ne_zero)).2
  linear_combination eq

private def principalCRT {q v : ℕ} (hc : q.Coprime v) :
    (ZMod (q*(q*v)))ˣ →* (ZMod q)ˣ × (ZMod v)ˣ :=
  ((Units.mapEquiv (ZMod.chineseRemainder hc).toMulEquiv).trans
    MulEquiv.prodUnits).toMonoidHom.comp (ZMod.unitsMap (Nat.dvd_mul_left _ _))

private theorem principalCRT_surj {q v : ℕ} [NeZero (q*(q*v))] (hc : q.Coprime v) :
    Function.Surjective (principalCRT hc) :=
  ((Units.mapEquiv (ZMod.chineseRemainder hc).toMulEquiv).trans
     MulEquiv.prodUnits).surjective.comp (ZMod.unitsMap_surjective _)

private theorem principalCRT_values {q v : ℕ} [NeZero (q*(q*v))] (hc : q.Coprime v)
    (x : (ZMod (q*(q*v)))ˣ) :
    (((principalCRT hc x).1 : (ZMod q)ˣ) : ZMod q) = (x : ZMod (q*(q*v))).val ∧
    (((principalCRT hc x).2 : (ZMod v)ˣ) : ZMod v) = (x : ZMod (q*(q*v))).val := by
  let n := (x : ZMod (q*(q*v))).val
  have hi : ((ZMod.unitsMap (Nat.dvd_mul_left (q*v) q) x : (ZMod (q*v))ˣ) : ZMod (q*v)) = (n : ZMod (q*v)) := by
    rw [ZMod.unitsMap_val, ZMod.cast_eq_val]
  change ((ZMod.chineseRemainder hc) _).1 = _ ∧ ((ZMod.chineseRemainder hc) _).2 = _
  rw [hi, map_natCast]
  exact ⟨rfl, rfl⟩

private theorem eNat_scale {q v : ℕ} [NeZero q] [NeZero v] [NeZero (q*v)] (j : ℕ) :
    eNat (q*v) (q*j) = eNat v j := by
  unfold eNat
  have e (u n : ℕ) [NeZero u] : ZMod.stdAddChar (n : ZMod u) =
      Complex.exp (2 * Real.pi * Complex.I * n / u) := by
    simpa only [Int.cast_natCast] using (ZMod.stdAddChar_coe (N := u) (n : ℤ))
  rw [e, e]
  congr 1
  push_cast
  field_simp [show (q : ℂ) ≠ 0 by exact_mod_cast NeZero.ne q,
    show (v : ℂ) ≠ 0 by exact_mod_cast NeZero.ne v]

private theorem principalCRT_weight {q v : ℕ} [NeZero q] [NeZero v] [NeZero (q*v)] [NeZero (q*(q*v))]
    (a k : ℕ) (ha : a < q) (haq : a.Coprime q) (hc : q.Coprime v)
    (x : (ZMod (q*(q*v)))ˣ) :
    let u := ZMod.unitOfCoprime q hc
    let t : ZMod v := (k : ZMod v) * ↑u⁻¹
    unitWeight q v a (q*k) x =
      if (principalCRT hc x).1 = ZMod.unitOfCoprime a haq then
        ZMod.stdAddChar (t * (((principalCRT hc x).2 : ZMod v) - (a : ZMod v))) else 0 := by
  classical
  let u := ZMod.unitOfCoprime q hc
  let t : ZMod v := (k : ZMod v) * ↑u⁻¹
  let n := (x : ZMod (q*(q*v))).val
  obtain ⟨hyq, hyv⟩ := principalCRT_values hc x
  have hiff : (principalCRT hc x).1 = ZMod.unitOfCoprime a haq ↔ n % q = a := by
    rw [Units.ext_iff, ZMod.coe_unitOfCoprime, hyq, ZMod.natCast_eq_natCast_iff]
    simp only [Nat.ModEq, Nat.mod_eq_of_lt ha]
    rfl
  change (if n % q = a then eNat (q*v) ((q*k)*(n/q)) else 0) = _
  by_cases hn : n % q = a
  · rw [ite_eq_left hn, ite_eq_left (hiff.mpr hn), mul_assoc, eNat_scale, hyv]
    have hn' : (n : ZMod v) = (a : ZMod v) + (q : ZMod v) * ((n/q : ℕ) : ZMod v) := by
      rw [← Nat.cast_mul, ← Nat.cast_add]
      exact congrArg (fun z : ℕ => (z : ZMod v)) ((hn ▸ Nat.mod_add_div n q).symm)
    have hqt : t * (q : ZMod v) = k := by
      change ((k : ZMod v) * ↑u⁻¹) * (q : ZMod v) = _
      have hu : (q : ZMod v) = (u : ZMod v) := (ZMod.coe_unitOfCoprime q hc).symm
      rw [hu, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    change ZMod.stdAddChar ((k * (n/q) : ℕ) : ZMod v) = ZMod.stdAddChar (t * ((n : ZMod v) - (a : ZMod v)))
    rw [hn', add_sub_cancel_left, ← mul_assoc, hqt, Nat.cast_mul]
  · rw [ite_eq_right hn, ite_eq_right (fun e => hn (hiff.mp e))]

theorem principal_coefficient_formula (q v a k : ℕ)
    [NeZero q] [NeZero v] [NeZero (q*v)] [NeZero (q*(q*v))]
    (ha : a < q) (haq : a.Coprime q) (hc : q.Coprime v) (hkv : k.Coprime v) :
    let u := ZMod.unitOfCoprime q hc
    let t : ZMod v := (k : ZMod v) * ↑u⁻¹
    coefficient q v a (q*k) 1 =
      ZMod.stdAddChar (-(t*(a : ZMod v))) * ((ArithmeticFunction.moebius v : ℤ) : ℂ) /
        ((q.totient : ℂ) * (v.totient : ℂ)) := by
  classical
  let u := ZMod.unitOfCoprime q hc
  let t : ZMod v := (k : ZMod v) * ↑u⁻¹
  let A := ZMod.unitOfCoprime a haq
  let W (y : (ZMod q)ˣ × (ZMod v)ˣ) : ℂ :=
    if y.1 = A then ZMod.stdAddChar (t * ((y.2 : ZMod v) - (a : ZMod v))) else 0
  have HW (x : (ZMod (q*(q*v)))ˣ) : unitWeight q v a (q*k) x = W (principalCRT hc x) :=
    principalCRT_weight a k ha haq hc x
  have PA := pull_average (principalCRT hc) (principalCRT_surj hc) W
  have hsum : (∑ y, W y) = ZMod.stdAddChar (-(t*(a : ZMod v))) *
      ∑ y : (ZMod v)ˣ, ZMod.stdAddChar (t*(y : ZMod v)) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    simp only [W, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    apply Finset.sum_congr rfl
    intro i _
    rw [show t * ((i : ZMod v) - a) = -(t*(a : ZMod v)) + t*(i : ZMod v) by ring,
      AddChar.map_add_eq_mul]
  have ht : IsUnit t := ((ZMod.isUnit_iff_coprime k v).2 hkv).mul u⁻¹.isUnit
  have HM := GoldbachGRHWindow.additiveModel_eq_moebius t ht
  unfold GoldbachGRHWindow.additiveModel at HM
  have hpq : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  have hpv : (v.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne v))).ne'
  have HH : (∑ y : (ZMod v)ˣ, ZMod.stdAddChar (t*(y : ZMod v))) =
      ((ArithmeticFunction.moebius v : ℤ) : ℂ) := (div_left_inj₀ hpv).1 HM
  simp only [Fintype.card_prod, Nat.cast_mul, ZMod.card_units_eq_totient] at PA
  rw [hsum, HH] at PA
  change coefficient q v a (q*k) 1 = _
  unfold coefficient transform
  simp only [MulChar.one_apply_coe, mul_one, HW]
  exact PA

theorem principal_coefficient_bound (q v a h : ℕ)
    [NeZero q] [NeZero v] [NeZero (q*v)] [NeZero (q*(q*v))]
    (ha : a < q) (haq : a.Coprime q) (hhv : h.Coprime v) (hqh : q ∣ h) :
    ‖coefficient q v a h 1‖ ≤ 1 / ((q.totient : ℝ) * (v.totient : ℝ)) := by
  obtain ⟨k, rfl⟩ := hqh
  have hc : q.Coprime v := hhv.coprime_dvd_left (Nat.dvd_mul_right q k)
  have hk : k.Coprime v := hhv.coprime_dvd_left (Nat.dvd_mul_left k q)
  rw [principal_coefficient_formula q v a k ha haq hc hk, norm_div, norm_mul,
    AddChar.norm_apply, one_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Complex.norm_intCast]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := v))

end
end ProgressionRationalPhase

end

section

/-! Uniform character-sum errors and Abel summation on any interval [a,a+L].
The ambient analytic input is the registered GRH prime-interval theorem. -/

namespace ProgressionCharacterAbel

open Finset
open scoped BigOperators Classical

noncomputable def centered {m : ℕ} (S : Finset (DirichletCharacter ℂ m))
    (c : DirichletCharacter ℂ m → ℂ) (w : ℕ → ℝ) (k : ℕ) : ℂ :=
  ∑ χ ∈ S, c χ * ((w k : ℂ) * χ (k : ZMod m) - if χ = 1 then 1 else 0)

theorem centered_eq {m : ℕ} (S : Finset (DirichletCharacter ℂ m))
    (c : DirichletCharacter ℂ m → ℂ) (w : ℕ → ℝ) (k : ℕ) :
    centered S c w k = (w k : ℂ) * (∑ χ ∈ S, c χ * χ (k : ZMod m)) -
      ∑ χ ∈ S, (if χ = 1 then c χ else 0) := by
  classical
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro χ _
  by_cases h : χ = 1 <;> simp [h] <;> ring

theorem centered_interval {m : ℕ} (S : Finset (DirichletCharacter ℂ m))
    (c : DirichletCharacter ℂ m → ℂ) (w : ℕ → ℝ) (a b : ℕ) (D : ℝ)
    (h : ∀ χ ∈ S,
      ‖(∑ k ∈ Icc a b, (w k : ℂ) * χ (k : ZMod m)) -
        (if χ = 1 then ((Icc a b).card : ℂ) else 0)‖ ≤ D) :
    ‖∑ k ∈ Icc a b, centered S c w k‖ ≤ (∑ χ ∈ S, ‖c χ‖) * D := by
  classical
  let f (χ : DirichletCharacter ℂ m) (k : ℕ) : ℂ :=
    (w k : ℂ) * χ (k : ZMod m) - if χ = 1 then 1 else 0
  have hf (χ : DirichletCharacter ℂ m) :
      (∑ k ∈ Icc a b, f χ k) =
        (∑ k ∈ Icc a b, (w k : ℂ) * χ (k : ZMod m)) -
          (if χ = 1 then ((Icc a b).card : ℂ) else 0) := by
    unfold f
    rw [sum_sub_distrib]
    by_cases e : χ = 1 <;> simp [e]
  change ‖∑ k ∈ Icc a b, ∑ χ ∈ S, c χ * f χ k‖ ≤ _
  rw [sum_comm]
  simp_rw [← mul_sum]
  calc
    _ ≤ ∑ χ ∈ S, ‖c χ * ∑ k ∈ Icc a b, f χ k‖ := norm_sum_le _ _
    _ ≤ ∑ χ ∈ S, ‖c χ‖ * D := by
      apply sum_le_sum
      intro χ hχ
      rw [norm_mul, hf]
      exact mul_le_mul_of_nonneg_left (h χ hχ) (norm_nonneg _)
    _ = _ := (sum_mul ..).symm

/-- The same bound holds for every initial segment starting at a. -/
theorem range_prefix {m : ℕ} (S : Finset (DirichletCharacter ℂ m))
    (c : DirichletCharacter ℂ m → ℂ) (w : ℕ → ℝ) (a N : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ b ≤ N, ∀ χ ∈ S,
      ‖(∑ k ∈ Icc a b, (w k : ℂ) * χ (k : ZMod m)) -
        (if χ = 1 then ((Icc a b).card : ℂ) else 0)‖ ≤ D)
    (L : ℕ) (hL : a + L ≤ N) :
    ∀ n ≤ L+1, ‖∑ j ∈ range n, centered S c w (a+j)‖ ≤ (∑ χ ∈ S, ‖c χ‖) * D := by
  intro n hn
  cases n with
  | zero => simpa using mul_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hD
  | succ u =>
    have e : Icc a (a+u) = Ico a (a+u+1) := by ext k; simp
    have v := centered_interval S c w a (a+u) D (h _ (by omega))
    rw [e, sum_Ico_eq_sum_range] at v
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using v

/-- Abel's inequality for an arbitrary complex phase of bounded one-step variation. -/
theorem abel {f z : ℕ → ℂ} (L : ℕ) (E V : ℝ)
    (hz : ∀ j, ‖z j‖ = 1) (hV : ∀ j, ‖z (j+1) - z j‖ ≤ V)
    (hE : 0 ≤ E)
    (hp : ∀ n ≤ L+1, ‖∑ j ∈ range n, f j‖ ≤ E) :
    ‖∑ j ∈ range (L+1), z j * f j‖ ≤ E * (1 + L * V) := by
  have eqn := sum_range_by_parts z f (L+1)
  simp only [smul_eq_mul, Nat.add_sub_cancel] at eqn
  rw [eqn]
  calc
    _ ≤ ‖z L * ∑ i ∈ range (L+1), f i‖ +
        ‖∑ i ∈ range L, (z (i+1)-z i) * ∑ j ∈ range (i+1), f j‖ := norm_sub_le _ _
    _ ≤ E + ∑ _i ∈ range L, V * E := by
      apply add_le_add
      · rw [norm_mul, hz, one_mul]
        exact hp _ le_rfl
      · apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro i hi
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (hp _ (by have := mem_range.mp hi; omega)) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (hV i) hE)
    _ = _ := by simp; ring

noncomputable def phase (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_step (s x : ℝ) : ‖phase (x+s) - phase x‖ ≤ 2 * Real.pi * |s| := by
  have hu (y : ℝ) : ‖phase y‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [phase_add, ← mul_sub_one, norm_mul, hu, one_mul]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*s)
  simpa only [phase, mul_comm Complex.I, Real.norm_eq_abs, abs_mul,
    abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0:ℝ)<2)] using h

theorem abel_phase (f : ℕ → ℂ) (a L : ℕ) (s E : ℝ) (hE : 0 ≤ E)
    (hp : ∀ n ≤ L+1, ‖∑ j ∈ range n, f (a+j)‖ ≤ E) :
    ‖∑ j ∈ range (L+1), phase (s * ((a+j : ℕ) : ℝ)) * f (a+j)‖ ≤
      E * (1 + L * (2 * Real.pi * |s|)) := by
  apply abel (f := fun j => f (a+j)) (z := fun j => phase (s*((a+j:ℕ):ℝ))) L E
    (2*Real.pi*|s|) (fun _ => Complex.norm_exp_ofReal_mul_I _) _ hE hp
  intro j
  have hh : s * ((a+(j+1):ℕ):ℝ) = s * ((a+j:ℕ):ℝ) + s := by push_cast; ring
  rw [hh]
  exact phase_step s _

/-- The analytic constant is independent of the modulus, interval, coefficients and frequency.
With the platform GRH module imported, supply `LFunction_eq_zero_re` for `hGRH`. -/
theorem prime_character_abel (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) [NeZero m] (N a L : ℕ)
      (S : Finset (DirichletCharacter ℂ m)) (c : DirichletCharacter ℂ m → ℂ)
      (β : ℝ) (q : ℕ),
      2 ≤ N → m ≤ N → a+L ≤ N →
      ‖∑ j ∈ range (L+1), phase ((β / q) * ((a+j : ℕ) : ℝ)) *
        centered S c GoldbachFourthMoment.primeWeight (a+j)‖ ≤
        ((∑ χ ∈ S, ‖c χ‖) * (C * Real.sqrt N * (Real.log N)^2)) *
          (1 + L * (2 * Real.pi * |β / q|)) := by
  obtain ⟨C, hC, h⟩ := GoldbachGRHPrimeError.twisted_prime_interval hGRH
  refine ⟨C, hC, ?_⟩
  intro m hm N a L S c β q hN hmN he
  have hD : 0 ≤ C * Real.sqrt N * (Real.log N)^2 := by positivity
  apply abel_phase _ _ _ _ _ (mul_nonneg (sum_nonneg (fun _ _ => norm_nonneg _)) hD)
  apply range_prefix _ _ _ _ _ _ hD _ _ he
  intro b hb χ _
  exact h m χ N a b hN hmN hb

end ProgressionCharacterAbel

end

section

namespace ProgressionPrimeSum

open Finset ProgressionRationalPhase
open ProgressionCharacterAbel (phase)
open GoldbachFourthMoment (primeWeight)
open scoped BigOperators Classical

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem eNat_eq_phase (m n : ℕ) [NeZero m] :
    eNat m n = phase ((n : ℝ) / m) := by
  unfold eNat
  rw [show (n : ZMod m) = ((n : ℤ) : ZMod m) by simp, ZMod.stdAddChar_coe]
  unfold phase
  congr 1
  push_cast
  ring

private theorem natural_remainder (n q : ℕ) : Nat.mod n q = n % q := rfl

/-- Reindex the actual progression sum on its exact ambient interval [a,a+qM]. -/
theorem residue_sum (q a h M : ℕ) (ha : a < q) (e F : ℕ → ℂ) :
    (∑ j ∈ range (q*M+1), F (a+j) * residueWeight q a h e (a+j)) =
      ∑ k ∈ range (M+1), F (a+q*k) * e (h*k) := by
  classical
  let f (n : ℕ) := F n * residueWeight q a h e n
  have van : (∑ n ∈ range a, f n) = 0 := by
    apply sum_eq_zero
    intro n hn
    have hna := mem_range.mp hn
    simp [f, residueWeight, Nat.mod_eq_of_lt (hna.trans ha), hna.ne]
  have hshift := sum_range_add f a (q*M+1)
  rw [van, zero_add] at hshift
  change ∑ j ∈ range (q*M+1), f (a+j) = _
  rw [← hshift]
  have hh : (∑ n ∈ range (a+(q*M+1)), f n) =
      ∑ n ∈ (range (a+q*M+1)).filter (fun n => (Nat.mod n q)=a), F n * e (h*(n/q)) := by
    rw [Finset.sum_filter]
    apply sum_congr (by rw [Nat.add_assoc])
    intro n _
    by_cases he : (Nat.mod n q)=a <;> simp only [natural_remainder] at he <;> simp [f, residueWeight, natural_remainder, he]
  simp only [natural_remainder] at hh
  rw [hh, ← sum_on_residue q a M ha (fun n => F n * e (h*(n/q)))]
  apply sum_congr rfl
  intro k _
  simp [Nat.add_mul_div_left, Nat.zero_lt_of_lt ha, Nat.div_eq_of_lt ha]

/-- Multiplication by the harmless phase at the left endpoint identifies the
character-sum expression with the actual sum at the requested real frequency. -/
theorem physical_sum (q v a h M : ℕ) [NeZero (q*v)] (ha : a<q)
    (β : ℝ) :
    (∑ j ∈ range (q*M+1), phase ((β/q)*((a+j : ℕ):ℝ)) * (primeWeight (a+j) : ℂ) *
       residueWeight q a h (eNat (q*v)) (a+j)) =
      phase ((β/q)*a) * ∑ k ∈ range (M+1), (primeWeight (a+q*k) : ℂ) *
        phase (((h:ℝ) / ((q:ℝ)*v) + β) * k) := by
  rw [residue_sum q a h M ha (eNat (q*v))
    (fun n => phase ((β/q)*(n:ℝ)) * (primeWeight n : ℂ)), mul_sum]
  apply sum_congr rfl
  intro k _
  rw [eNat_eq_phase]
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt ha).ne'
  have he : β / (q:ℝ) * ((a+q*k:ℕ):ℝ) + (↑(h*k : ℕ) : ℝ) / ↑(q*v:ℕ) =
      β / (q:ℝ) * a + ((h:ℝ) / ((q:ℝ)*v) + β) * k := by
    push_cast
    field_simp
    ring
  have ph := congrArg phase he
  rw [ProgressionCharacterAbel.phase_add, ProgressionCharacterAbel.phase_add] at ph
  calc
    _ = (primeWeight (a+q*k) : ℂ) *
        (phase ((β/q)*((a+q*k:ℕ):ℝ)) * phase (((h*k:ℕ):ℝ) / ↑(q*v:ℕ))) := by ring
    _ = _ := by rw [ph]; ring

theorem residue_norm_le (q v a h n : ℕ) [NeZero (q*v)] :
    ‖residueWeight q a h (eNat (q*v)) n‖ ≤ 1 := by
  by_cases he : (Nat.mod n q)=a <;> simp only [natural_remainder] at he <;> simp [residueWeight, he, eNat, AddChar.norm_apply]


/-- Assemble an exact expansion on units, a bound for omitted primes, and the
uniform analytic estimate. The only terms left on the right are explicit. -/
theorem prime_sum_bound_of_expansion (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q v a h M N : ℕ) [NeZero (q*v)] [NeZero (q*(q*v))]
      (c : DirichletCharacter ℂ (q*(q*v)) → ℂ) (β : ℝ),
      a < q → 2 ≤ N → q*(q*v) ≤ N → a+q*M ≤ N →
      (∀ n : ℕ, (∑ χ, c χ * χ (n : ZMod (q*(q*v)))) =
        if n.Coprime (q*(q*v)) then residueWeight q a h (eNat (q*v)) n else 0) →
      (∀ (X : Finset ℕ) (z : ℕ → ℂ), (∀ n, ‖z n‖ ≤ 1) →
        ‖∑ n ∈ X, (if n.Coprime (q*(q*v)) then 0 else (primeWeight n : ℂ) * z n)‖ ≤
          Real.log (q*(q*v) : ℕ)) →
      ‖∑ k ∈ range (M+1), (primeWeight (a+q*k) : ℂ) *
        phase (((h:ℝ) / ((q:ℝ)*v) + β) * k)‖ ≤
      ‖c 1‖ * ‖∑ j ∈ range (q*M+1), phase ((β/q)*((a+j:ℕ):ℝ))‖ +
        ((∑ χ, ‖c χ‖) * (C * Real.sqrt N * (Real.log N)^2)) *
          (1 + 2 * Real.pi * M * |β|) + Real.log (q*(q*v) : ℕ) := by
  obtain ⟨C, hC, h⟩ := ProgressionCharacterAbel.prime_character_abel hGRH
  refine ⟨C, hC, ?_⟩
  intro q v a h₀ M N hqv hm c β ha hN hmN hlast hinv homit
  let m := q*(q*v)
  let z (n : ℕ) := phase ((β/q)*(n:ℝ))
  let r (n : ℕ) := residueWeight q a h₀ (eNat (q*v)) n
  let err (n : ℕ) := ProgressionCharacterAbel.centered univ c primeWeight n
  let omitted (n : ℕ) : ℂ := if n.Coprime m then 0 else (primeWeight n : ℂ) * (z n * r n)
  have hpt (n : ℕ) : z n * (primeWeight n : ℂ) * r n =
      c 1 * z n + z n * err n + omitted n := by
    have he := ProgressionCharacterAbel.centered_eq univ c primeWeight n
    rw [hinv] at he
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at he
    dsimp only [err, omitted, m]
    rw [he]
    split_ifs <;> dsimp only [r] <;> ring
  have heq :
      (∑ j ∈ range (q*M+1), z (a+j) * (primeWeight (a+j) : ℂ) * r (a+j)) =
      c 1 * (∑ j ∈ range (q*M+1), z (a+j)) +
      (∑ j ∈ range (q*M+1), z (a+j) * err (a+j)) +
      ∑ j ∈ range (q*M+1), omitted (a+j) := by
    simp only [hpt, sum_add_distrib, mul_sum]
  have hq : (0:ℝ)<q := by exact_mod_cast Nat.zero_lt_of_lt ha
  have hs : ((q*M : ℕ):ℝ) * (2 * Real.pi * |β/(q:ℝ)|) = 2 * Real.pi * M * |β| := by
    rw [Nat.cast_mul, abs_div, abs_of_pos hq]
    field_simp
  have herr := h m N a (q*M) univ c β q hN hmN hlast
  rw [hs] at herr
  have ho := homit (Ico a (a+q*M+1)) (fun n => z n * r n) (fun n => by
      rw [norm_mul, phase_norm, one_mul]
      exact residue_norm_le q v a h₀ n)
  change ‖∑ n ∈ Ico a (a+q*M+1), omitted n‖ ≤ _ at ho
  rw [sum_Ico_eq_sum_range] at ho
  have ho' : ‖∑ j ∈ range (q*M+1), omitted (a+j)‖ ≤ Real.log (q*(q*v):ℕ) := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ho
  have hphys := congrArg norm (physical_sum q v a h₀ M ha β)
  rw [norm_mul,phase_norm,one_mul] at hphys
  rw [← hphys]
  change ‖∑ j ∈ range (q*M+1), z (a+j) * (primeWeight (a+j) : ℂ) * r (a+j)‖ ≤ _
  rw [heq]
  apply (norm_add_le _ _).trans
  apply add_le_add _ ho'
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact add_le_add le_rfl herr


/-- Pointwise estimate for the actual progression prime sum with its principal
term, valid for every rational centre h/(qv) and real displacement β. -/
theorem actual_prime_sum (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q v a h M N : ℕ) [NeZero (q*v)] [NeZero (q*(q*v))]
      (β : ℝ), a < q → 0 < v → 2 ≤ N → q*(q*v) ≤ N → a+q*M ≤ N →
      ‖∑ k ∈ range (M+1), (primeWeight (a+q*k) : ℂ) *
        phase (((h:ℝ) / ((q:ℝ)*v) + β) * k)‖ ≤
      ‖coefficient q v a h 1‖ * ‖∑ j ∈ range (q*M+1), phase ((β/q)*((a+j:ℕ):ℝ))‖ +
        (Real.sqrt v * (C * Real.sqrt N * (Real.log N)^2)) *
          (1 + 2 * Real.pi * M * |β|) + Real.log (q*(q*v) : ℕ) := by
  obtain ⟨C, hC, h⟩ := prime_sum_bound_of_expansion hGRH
  refine ⟨C, hC, ?_⟩
  intro q v a h₀ M N hqv hm β ha hv hN hmN hlast
  have estimate := h q v a h₀ M N (invCoefficient q v a h₀) β ha hN hmN hlast
    (fun n => coefficient_all_nat q v a h₀ n) (prime_omission_le _)
  have e : invCoefficient q v a h₀ 1 = coefficient q v a h₀ 1 := by
    simp only [invCoefficient, inv_one]
  rw [e] at estimate
  apply estimate.trans
  apply add_le_add _ le_rfl
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right (invCoefficient_l1 q v a h₀ (Nat.zero_lt_of_lt ha) hv ha)
    (by positivity)

end ProgressionPrimeSum

end

section

namespace ProgressionMinorArcs

/-- The part of a reduced denominator outside the fixed progression modulus
divides the denominator used to approximate the dilated frequency. -/
theorem conductorPart_dvd {q d v : ℕ} (hq : 0 < q) (hd : d ∣ q * v) :
    d / Nat.gcd d q ∣ v := by
  have hl : Nat.lcm q d ∣ q * v :=
    Nat.lcm_dvd (Nat.dvd_mul_right q v) hd
  have he : Nat.lcm q d = q * (d / Nat.gcd d q) := by
    rw [Nat.lcm_eq_mul_div, Nat.gcd_comm d q,
      Nat.mul_div_assoc q (Nat.gcd_dvd_right q d)]
  rw [he] at hl
  exact Nat.dvd_of_mul_dvd_mul_left hq hl

/-- Dirichlet approximation after dilation by the modulus. The numerator
is in the frozen major-arc convention, even at either endpoint of the unit interval. -/
theorem exists_reduced_dilated_approximation
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {q T : ℕ} (hq : 0 < q) (hT : 0 < T) :
    ∃ v h d : ℕ, 0 < v ∧ v ≤ T ∧ 0 < d ∧ h ≤ d ∧ Nat.Coprime h d ∧
      d ∣ q * v ∧ d / Nat.gcd d q ∣ v ∧ d / Nat.gcd d q ≤ v ∧
      |α - (h : ℝ) / d| ≤ 1 / ((q : ℝ) * v * (T + 1)) := by
  obtain ⟨v, hv, hvT, ha⟩ := Real.exists_nat_abs_mul_sub_round_le ((q : ℝ) * α) hT
  let j : ℤ := round ((v : ℝ) * ((q : ℝ) * α))
  change |(v : ℝ) * ((q : ℝ) * α) - (j : ℝ)| ≤ 1 / ((T : ℝ) + 1) at ha
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hsmall : 1 / ((T : ℝ) + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hnear := abs_lt.mp (ha.trans_lt hsmall)
  have hprod : 0 ≤ (v : ℝ) * ((q : ℝ) * α) := by positivity
  have hu : (v : ℝ) * ((q : ℝ) * α) ≤ q * v := by
    calc (v : ℝ) * ((q : ℝ) * α) = ((q : ℝ) * v) * α := by ring
         _ ≤ ((q : ℝ) * v) * 1 := mul_le_mul_of_nonneg_left hα₁ (by positivity)
         _ = _ := mul_one _
  have hj₀ : 0 ≤ j := by
    by_contra! h
    have h' : j ≤ -1 := by omega
    have hr : (j : ℝ) ≤ -1 := by exact_mod_cast h'
    linarith
  have hj₁ : j ≤ (q : ℤ) * v := by
    by_contra! h
    have h' : (q : ℤ) * v + 1 ≤ j := by omega
    have hr : (q : ℝ) * v + 1 ≤ j := by exact_mod_cast h'
    linarith
  let n := j.toNat
  have hnj : (n : ℤ) = j := Int.toNat_of_nonneg hj₀
  have hnjr : (n : ℝ) = (j : ℝ) := by exact_mod_cast hnj
  have hn : n ≤ q * v := by exact_mod_cast (hnj.trans_le hj₁)
  obtain ⟨h, d, hcop, hh, hd⟩ := Nat.exists_coprime n (q * v)
  let g := Nat.gcd n (q * v)
  change n = h * g at hh
  change q * v = d * g at hd
  have hqv := Nat.mul_pos hq hv
  have hdpos : 0 < d := by
    by_contra! hzero
    have : d = 0 := by omega
    simp [this] at hd
    omega
  have hgpos : 0 < g := by
    by_contra! hzero
    have : g = 0 := by omega
    simp [this] at hd
    omega
  have hle : h ≤ d := (Nat.le_of_mul_le_mul_right (c := g) (by simpa only [← hh, ← hd] using hn) hgpos)
  have hdvd : d ∣ q * v := ⟨g, hd⟩
  have hsv := conductorPart_dvd hq hdvd
  refine ⟨v, h, d, hv, hvT, hdpos, hle, hcop, hdvd, hsv, Nat.le_of_dvd hv hsv, ?_⟩
  have hdr : 0 < (d : ℝ) := by exact_mod_cast hdpos
  have hgr : 0 < (g : ℝ) := by exact_mod_cast hgpos
  have hhr : (n : ℝ) = h * g := by exact_mod_cast hh
  have heq : (q : ℝ) * v = d * g := by exact_mod_cast hd
  have hfrac : (h : ℝ) / d = (j : ℝ) / ((q : ℝ) * v) := by
    rw [← hnjr, heq, hhr]
    field_simp
  rw [hfrac, sub_div' (ne_of_gt (mul_pos hqr hvr)), abs_div,
    abs_of_pos (mul_pos hqr hvr)]
  rw [show α * ((q : ℝ) * v) = (v : ℝ) * ((q : ℝ) * α) by ring]
  calc _ ≤ (1 / ((T : ℝ) + 1)) / ((q : ℝ) * v) :=
            (div_le_div_iff_of_pos_right (mul_pos hqr hvr)).2 ha
       _ = _ := by rw [div_div]; congr 1; ring


/-- A reduced rational approximation to the dilated frequency. -/
theorem exists_coprime_dilated_approximation
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {q T : ℕ} (hq : 0 < q) (hT : 0 < T) :
    ∃ v h : ℕ, 1 ≤ v ∧ v ≤ T ∧ h ≤ q * v ∧ h.Coprime v ∧
      |α - (h : ℝ) / ((q : ℝ) * v)| ≤ 1 / ((q : ℝ) * v * T) := by
  obtain ⟨u, c, d, hu, huT, hd, hcd, hcop, _, _, hvu, hb⟩ :=
    exists_reduced_dilated_approximation hα₀ hα₁ hq hT
  let g := Nat.gcd d q
  let v := d / g
  let l := q / g
  have hgd : g ∣ d := Nat.gcd_dvd_left d q
  have hgq : g ∣ q := Nat.gcd_dvd_right d q
  have hgp : 0 < g := Nat.gcd_pos_of_pos_left q hd
  have hd' : v * g = d := Nat.div_mul_cancel hgd
  have hq' : l * g = q := Nat.div_mul_cancel hgq
  have hv : 0 < v := Nat.pos_of_mul_pos_right (hd'.symm ▸ hd)
  have hl : 0 < l := Nat.pos_of_mul_pos_right (hq'.symm ▸ hq)
  have hlv : l.Coprime v := (Nat.coprime_div_gcd_div_gcd hgp).symm
  have hcv : c.Coprime v := hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hgd)
  have hlcd : l * c ≤ q * v := calc
    l * c ≤ l * d := Nat.mul_le_mul_left l hcd
    _ = q * v := by rw [← hd', ← hq']; ac_rfl
  refine ⟨v, l*c, hv, hvu.trans huT, hlcd, hlv.mul_left hcv, ?_⟩
  have hfrac : ((l * c : ℕ) : ℝ) / ((q : ℝ) * v) = (c : ℝ) / d := by
    have hqv : q * v = l * d := by rw [← hq', ← hd']; ac_rfl
    rw [← Nat.cast_mul, hqv]
    push_cast
    field_simp
  rw [hfrac]
  apply hb.trans
  apply one_div_le_one_div_of_le (by positivity)
  have hvur : (v : ℝ) ≤ u := by exact_mod_cast hvu
  gcongr
  linarith

end ProgressionMinorArcs

end

section

namespace InsideProgression

theorem floor_parameter {r L : ℝ} (h : 2 ≤ r * L ^ 8) :
    1 ≤ ⌊r * L ^ 8⌋₊ ∧ (⌊r * L ^ 8⌋₊ : ℝ) ≤ r * L ^ 8 ∧
      r * L ^ 8 ≤ 2 * (⌊r * L ^ 8⌋₊ : ℝ) := by
  have hlo : 1 ≤ ⌊r * L ^ 8⌋₊ := Nat.le_floor (by simpa using (by linarith : (1 : ℝ) ≤ r*L^8))
  have hr : (1 : ℝ) ≤ (⌊r * L ^ 8⌋₊ : ℝ) := by exact_mod_cast hlo
  have hlt := Nat.lt_floor_add_one (r * L ^ 8)
  exact ⟨hlo, Nat.floor_le (by linarith), by linarith⟩

theorem approximation_error_budget {x q M L r T v β : ℝ}
    (hL : 1 ≤ L) (hq : 0 < q) (hM : 0 ≤ M)
    (hr : L ^ 24 ≤ r) (hx : x = q*r) (hwidth : x*r ≤ 2*M)
    (hT : 0 ≤ T) (hTlo : r * L ^ 8 ≤ 2*T) (hThi : T ≤ r * L ^ 8)
    (hv : 1 ≤ v) (hvT : v ≤ T) (hβ : q*v*T*|β| ≤ 1) :
    x * L ^ 2 * Real.sqrt v * (1 + M * |β|) ≤ 4 * M / L ^ 6 := by
  have hLp : 0 < L := by linarith
  have hrp : 0 ≤ r := le_trans (by positivity : 0 ≤ L^24) hr
  have hxp : 0 ≤ x := by rw [hx]; positivity
  have hsv := Real.sqrt_nonneg v
  have hvp : 0 ≤ v := by linarith
  have hsv2 := Real.sq_sqrt hvp
  have hroot : Real.sqrt v * L^8 ≤ r := by
    apply le_of_sq_le_sq _ hrp
    calc (Real.sqrt v * L ^ 8) ^ 2 = v * (L ^ 8) ^ 2 := by rw [mul_pow, hsv2]
         _ ≤ (r * L ^ 8) * (L ^ 8) ^ 2 :=
           mul_le_mul_of_nonneg_right (hvT.trans hThi) (sq_nonneg _)
         _ = r * L^24 := by ring
         _ ≤ r^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hr hrp
  have hb1 : x * Real.sqrt v * L^8 ≤ 2*M := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hroot hxp).trans hwidth
  have hsle : Real.sqrt v ≤ v := Real.sqrt_le_self_iff.mpr (Or.inr hv)
  have hcritical : q * Real.sqrt v * T * |β| ≤ 1 := by
    refine le_trans ?_ hβ
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsle hq.le) hT) (abs_nonneg β)
  have hb2 : x * Real.sqrt v * |β| * L ^ 8 ≤ 2 := by
    calc x * Real.sqrt v * |β| * L ^ 8
          = (q * Real.sqrt v * |β|) * (r*L^8) := by rw [hx]; ring
         _ ≤ (q * Real.sqrt v * |β|) * (2*T) :=
            mul_le_mul_of_nonneg_left hTlo (by positivity)
         _ = 2 * (q * Real.sqrt v * T * |β|) := by ring
         _ ≤ 2 := by linarith
  apply (le_div_iff₀ (pow_pos hLp 6)).mpr
  calc x * L^2 * Real.sqrt v * (1+M*|β|) * L^6
        = (x * Real.sqrt v * L^8) + M * (x * Real.sqrt v * |β| * L^8) := by ring
       _ ≤ 2*M + M*2 := add_le_add hb1 (mul_le_mul_of_nonneg_left hb2 hM)
       _ = 4*M := by ring

end InsideProgression

end

section

namespace InsideProgression

theorem width_of_division {N q : ℕ} (hq : 0 < q) (hqN : q ≤ N) :
    1 ≤ N/q ∧ (Real.sqrt N) * ((Real.sqrt N)/(q:ℝ)) ≤ 2*((N/q : ℕ):ℝ) := by
  have hM : 1 ≤ N/q := (Nat.le_div_iff_mul_le hq).mpr (by simpa using hqN)
  have hM' : (1:ℝ) ≤ (↑(N/q):ℝ) := by exact_mod_cast hM
  have hid := Nat.mod_add_div N q
  have hmod := Nat.mod_lt N hq
  have hN : N ≤ q*(N/q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have hn' : (N:ℝ) ≤ (q:ℝ)*((↑(N/q):ℝ)+1) := by exact_mod_cast hN
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  refine ⟨hM, ?_⟩
  rw [← mul_div_assoc, ← sq, Real.sq_sqrt (Nat.cast_nonneg _), div_le_iff₀ hqr]
  calc (N:ℝ) ≤ (q:ℝ)*((↑(N/q):ℝ)+1) := hn'
       _ ≤ (q:ℝ)*(2*(↑(N/q):ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hqr.le
       _ = _ := mul_comm _ _

theorem log_major_width (N : ℕ) (hN : 2 ≤ N) (hL : 2 ≤ Real.log (N:ℝ)) :
    (Real.log (N:ℝ)/2)^12 ≤ ((Nat.log 2 (N+2))^12 : ℕ) := by
  let t := Nat.log 2 (N+2)
  have hpos : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hn : N ≤ 2^(t+1) := by
    dsimp [t]
    exact le_trans (by omega : N ≤ N+2) (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le
  have hr : (N:ℝ) ≤ (2:ℝ)^(t+1) := by exact_mod_cast hn
  have hlog := Real.log_le_log hpos hr
  rw [Real.log_pow] at hlog
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hstep := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg (t+1) : 0≤((t+1:ℕ):ℝ))
  push_cast at hlog hstep
  have hmid : Real.log (N:ℝ) / 2 ≤ (t:ℝ) := by linarith
  have hp := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log (N:ℝ)/2) hmid 12
  simpa only [Nat.cast_pow, t] using hp

theorem sqrt_scale {N q : ℕ} (hq : 0 < q) (hN : 2 ≤ N)
    (hL : 2 ≤ Real.log (N:ℝ))
    (h : (q:ℝ)*(Real.log (N:ℝ))^48 ≤ Real.sqrt N) :
    q ≤ N ∧ (Real.log (N:ℝ))^24 ≤ Real.sqrt N/q ∧
      (q:ℝ)^2*((Real.sqrt N/q)*(Real.log (N:ℝ))^8) ≤ N := by
  let L := Real.log (N:ℝ)
  have hl : 1 ≤ L := by dsimp [L]; linarith
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have h1 : 1 ≤ L^48 := one_le_pow₀ hl
  have h8 : L^8 ≤ L^48 := pow_le_pow_right₀ hl (by decide)
  have h24 : L^24 ≤ L^48 := pow_le_pow_right₀ hl (by decide)
  have ha : (q:ℝ) ≤ Real.sqrt N := by
    calc (q:ℝ) = (q:ℝ)*1 := (mul_one _).symm
         _ ≤ (q:ℝ)*L^48 := mul_le_mul_of_nonneg_left h1 hq'.le
         _ ≤ _ := h
  have hqN : q ≤ N := by
    exact_mod_cast ha.trans (Real.sqrt_le_self_iff.mpr (Or.inr hN'))
  refine ⟨hqN, (le_div_iff₀ hq').mpr (?_), ?_⟩
  · calc (Real.log (N:ℝ))^24 * (q:ℝ) ≤ L^48 * (q:ℝ) :=
           mul_le_mul_of_nonneg_right h24 hq'.le
         _ = _ := mul_comm _ _
         _ ≤ _ := h
  · calc (q:ℝ)^2*((Real.sqrt N/q)*(Real.log (N:ℝ))^8)
          = Real.sqrt N*((q:ℝ)*L^8) := by dsimp [L]; field_simp
         _ ≤ Real.sqrt N * Real.sqrt N := by
            apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
            exact (mul_le_mul_of_nonneg_left h8 hq'.le).trans h
         _ = N := Real.mul_self_sqrt (Nat.cast_nonneg _)

end InsideProgression

end

section

open MeasureTheory Set

namespace InsideProgression

theorem fourth_on_set_le {S : ℝ → ℂ} {A : Set ℝ} {K : ℝ}
    (hS : Continuous S) (hA : MeasurableSet A)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ A → ‖S t‖ ≤ K) :
    (∫ t in (0 : ℝ)..1, A.indicator (fun x => ‖S x‖ ^ 4) t) ≤
      K ^ 2 * ∫ t in (0 : ℝ)..1, ‖S t‖ ^ 2 := by
  have hfour := (hS.norm.pow 4).intervalIntegrable (μ := volume) (0 : ℝ) 1
  have hband : IntervalIntegrable (A.indicator (fun t => ‖S t‖ ^ 4))
      volume (0 : ℝ) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hfour ⊢
    exact hfour.indicator hA
  have htwo : IntervalIntegrable (fun t => K ^ 2 * ‖S t‖ ^ 2)
      volume (0 : ℝ) 1 := (continuous_const.mul (hS.norm.pow 2)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one hband htwo
  intro t ht
  by_cases ha : t ∈ A
  · rw [indicator_of_mem ha]
    calc ‖S t‖ ^ 4 = ‖S t‖ ^ 2 * ‖S t‖ ^ 2 := by ring
         _ ≤ K ^ 2 * ‖S t‖ ^ 2 := by
           exact mul_le_mul_of_nonneg_right
             (pow_le_pow_left₀ (norm_nonneg _) (hbound t ht ha) 2) (sq_nonneg _)
  · rw [indicator_of_notMem ha]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

def majorArcs (Q M : ℕ) : Set ℝ :=
  {t | ∃ d c : ℕ, 1 ≤ d ∧ d ≤ Q ∧ c ≤ d ∧ c.Coprime d ∧
    |t - (c : ℝ) / (d : ℝ)| ≤ (Q : ℝ) / (M : ℝ)}

theorem measurable_majorArcs (Q M : ℕ) : MeasurableSet (majorArcs Q M) := by
  have hset : majorArcs Q M =
      ⋃ d : ℕ, ⋃ c : ℕ,
        {t : ℝ | 1 ≤ d ∧ d ≤ Q ∧ c ≤ d ∧ c.Coprime d} ∩
        {t : ℝ | |t - (c : ℝ) / (d : ℝ)| ≤ (Q : ℝ) / (M : ℝ)} := by
    ext t
    simp only [majorArcs, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨d, c, hd, hQ, hc, hcop, hnear⟩
      exact ⟨d, c, ⟨hd, hQ, hc, hcop⟩, hnear⟩
    · rintro ⟨d, c, ⟨hd, hQ, hc, hcop⟩, hnear⟩
      exact ⟨d, c, hd, hQ, hc, hcop, hnear⟩
  rw [hset]
  refine MeasurableSet.iUnion fun d => MeasurableSet.iUnion fun c => ?_
  exact (MeasurableSet.const _).inter (measurableSet_le (by fun_prop) (by fun_prop))

theorem weight_sq_sum_le (q a M N : ℕ) (hN : 2 ≤ N) (hend : q * M + a ≤ 2 * N) :
    (∑ k ∈ Finset.range (M+1),
      (if Nat.Prime (q*k+a) then Real.log ((q*k+a : ℕ) : ℝ) else 0) ^ 2) ≤
      (M+1 : ℕ) * (Real.log ((2*N : ℕ) : ℝ)) ^ 2 := by
  have htop : 1 ≤ (↑(2*N) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2*N)
  have hterm (k : ℕ) (hk : k ∈ Finset.range (M+1)) :
      (if Nat.Prime (q*k+a) then Real.log ((q*k+a : ℕ) : ℝ) else 0) ^ 2 ≤
        (Real.log ((2*N : ℕ) : ℝ)) ^ 2 := by
    split_ifs with hp
    · have hpos : 0 < (↑(q*k+a) : ℝ) := by exact_mod_cast hp.pos
      have hlo : 1 ≤ (↑(q*k+a) : ℝ) := by exact_mod_cast hp.one_le
      have hk' : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hle : q*k+a ≤ 2*N :=
        (Nat.add_le_add_right (Nat.mul_le_mul_left q hk') a).trans hend
      exact pow_le_pow_left₀ (Real.log_nonneg hlo)
        (Real.log_le_log hpos (by exact_mod_cast hle)) 2
    · simp only [zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
  calc _ ≤ ∑ _k ∈ Finset.range (M+1), (Real.log ((2*N : ℕ) : ℝ)) ^ 2 :=
          Finset.sum_le_sum hterm
       _ = _ := by simp

theorem fourth_prime_budget
    (S : ℝ → ℂ) (Q M q a N : ℕ) (K : ℝ) (hN : 2 ≤ N)
    (hend : q*M+a ≤ 2*N) (hcont : Continuous S)
    (hsup : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ (majorArcs Q M)ᶜ → ‖S t‖ ≤ K)
    (hparseval : (∫ t in (0 : ℝ)..1, ‖S t‖ ^ 2) =
      ∑ k ∈ Finset.range (M+1),
        (if Nat.Prime (q*k+a) then Real.log ((q*k+a : ℕ) : ℝ) else 0)^2) :
    (∫ t in (0 : ℝ)..1, (majorArcs Q M)ᶜ.indicator (fun x => ‖S x‖ ^ 4) t)
      ≤ K^2 * ((M+1 : ℕ) * Real.log ((2*N : ℕ) : ℝ)^2) := by
  refine (fourth_on_set_le hcont (measurable_majorArcs Q M).compl hsup).trans ?_
  rw [hparseval]
  exact mul_le_mul_of_nonneg_left (weight_sq_sum_le q a M N hN hend) (sq_nonneg K)

noncomputable def insideWeight (q a : ℕ) (k : ℕ) : ℝ :=
  if Nat.Prime (q*k+a) then Real.log ((q*k+a : ℕ) : ℝ) else 0

noncomputable def insideSum (q a M : ℕ) (t : ℝ) : ℂ :=
  GoldbachWindow.poly (M+1) (fun k => (insideWeight q a k : ℂ)) t

theorem actual_fourth_from_minor_sup {Q M q a N : ℕ} {K : ℝ} (hN : 2 ≤ N)
    (hend : q*M+a ≤ 2*N)
    (hsup : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ (majorArcs Q M)ᶜ → ‖insideSum q a M t‖ ≤ K) :
    (∫ t in (0 : ℝ)..1, (majorArcs Q M)ᶜ.indicator (fun x => ‖insideSum q a M x‖ ^ 4) t)
       ≤ K^2 * ((M+1 : ℕ) * Real.log ((2*N : ℕ) : ℝ)^2) := by
  apply fourth_prime_budget _ _ _ _ _ _ _ hN hend _ hsup
  · rw [show insideSum q a M = GoldbachWindow.poly (M+1)
             (fun k => (insideWeight q a k : ℂ)) from rfl,
        GoldbachWindow.parseval]
    apply Finset.sum_congr rfl
    intro k _
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rfl
  · unfold insideSum GoldbachWindow.poly GoldbachFourthMoment.phase
    fun_prop

end InsideProgression

end

section

open Finset

namespace InsideProgression

noncomputable def shiftedGeometric (a l : ℕ) (s : ℝ) : ℂ :=
  ∑ j ∈ range (l+1), GoldbachFourthMoment.phase (s * ((a+j : ℕ) : ℝ))

theorem shiftedGeometric_trivial (a l : ℕ) (s : ℝ) :
    ‖shiftedGeometric a l s‖ ≤ (l+1 : ℕ) := by
  unfold shiftedGeometric
  refine (norm_sum_le _ _).trans ?_
  have hn (x : ℝ) : ‖GoldbachFourthMoment.phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  simp [hn]

theorem shiftedGeometric_dirichlet (a l : ℕ) {s : ℝ} (hs : |s| < 1 / 2) (hz : s ≠ 0) :
    ‖shiftedGeometric a l s‖ ≤ 1 / (2 * |s|) := by
  have hr : round s = 0 := round_eq_zero_iff.mpr ⟨(abs_lt.mp hs).1.le, (abs_lt.mp hs).2⟩
  have hdist : |s-(round s : ℝ)| = |s| := by simp [hr]
  have h := goldbach_geometric_sum_le_inv_twice_round_distance s (l+1)
    (hdist.symm ▸ abs_pos.mpr hz)
  rw [hdist] at h
  have heq : shiftedGeometric a l s = GoldbachFourthMoment.phase (s*a) *
      (∑ j ∈ range (l+1), GoldbachFourthMoment.phase (j*s)) := by
    unfold shiftedGeometric
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← GoldbachFourthMoment.phase_add]
    congr 1
    push_cast
    ring
  rw [heq, norm_mul]
  have hu : ‖GoldbachFourthMoment.phase (s*a)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [hu, one_mul]
  simpa only [GoldbachFourthMoment.phase, mul_assoc] using h

theorem principal_budget {Q q M v : ℕ} (hq : 0 < q) (hM : 0 < M) (hv : 0 < v)
    (hQ : 0 < Q) {a : ℕ} {L β : ℝ} (hL : 1 ≤ L)
    (hqphi : (q : ℝ) ≤ (q.totient : ℝ)*L) (hvphi : (v : ℝ) ≤ (v.totient : ℝ)*L)
    (hsmall : |β / (q : ℝ)| < 1/2)
    (hminor : Q < v ∨ (Q : ℝ)/(M : ℝ) < |β|) :
    (1 / ((q.totient : ℝ) * (v.totient : ℝ))) *
      ‖shiftedGeometric a (q*M) (β/q)‖ ≤ 2*(M : ℝ)*L^2/(Q : ℝ) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hmr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hqph : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hvph : (1 : ℝ) ≤ v.totient := by exact_mod_cast Nat.totient_pos.mpr hv
  have hqm : (1 : ℝ) ≤ q*M := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hq) hmr
  have hL0 : 0 ≤ L := by linarith
  have h0 : (0 : ℝ) < q.totient * v.totient := mul_pos hqph (by linarith)
  rcases hminor with hd | hb
  · have hd' : (Q : ℝ) ≤ v := by exact_mod_cast hd.le
    have hmul := mul_le_mul hqphi hvphi hvr.le (by positivity)
    have hh : (q : ℝ) * Q ≤ ((q.totient : ℝ) * v.totient) * L^2 := by
      calc (q : ℝ)*Q ≤ (q : ℝ)*v := mul_le_mul_of_nonneg_left hd' hqr.le
           _ ≤ _ := by convert hmul using 1; ring
    have hs := shiftedGeometric_trivial a (q*M) (β/q)
    push_cast at hs
    have hbnd : ‖shiftedGeometric a (q*M) (β/q)‖ ≤ 2*((q : ℝ)*M) := by linarith
    rw [one_div_mul_eq_div, div_le_div_iff₀ h0 hQr]
    calc _ ≤ (2*((q : ℝ)*M)) * Q := mul_le_mul_of_nonneg_right hbnd hQr.le
         _ = (2*(M : ℝ))*((q : ℝ)*Q) := by ring
         _ ≤ (2*(M : ℝ))*(((q.totient : ℝ)*v.totient)*L^2) :=
              mul_le_mul_of_nonneg_left hh (by positivity)
         _ = _ := by ring
  · have hbpos : 0 < |β| := (div_pos hQr (by linarith : (0:ℝ)<M)).trans hb
    have hs := shiftedGeometric_dirichlet a (q*M) hsmall
      (div_ne_zero (abs_pos.mp hbpos) hqr.ne')
    have herr : 1/(2*|β/(q:ℝ)|) ≤ (q : ℝ)*M/Q := by
      rw [abs_div, abs_of_pos hqr]
      have hmpos : (0 : ℝ)<M := by linarith
      have hQQ := (div_lt_iff₀ hmpos).mp hb
      rw [div_le_div_iff₀ (mul_pos (by norm_num) (div_pos hbpos hqr)) hQr]
      field_simp
      nlinarith [mul_lt_mul_of_pos_right hQQ hqr, mul_pos hQr hqr]
    have hratio : (q : ℝ) ≤ ((q.totient : ℝ)*v.totient)*(2*L^2) := by
      have hh : L ≤ (v.totient : ℝ)*(2*L^2) := by
        calc L ≤ 2*L^2 := by nlinarith [sq_nonneg (L-1)]
             _ ≤ _ := le_mul_of_one_le_left (by positivity) hvph
      exact hqphi.trans (by convert (mul_le_mul_of_nonneg_left hh hqph.le) using 1; ring)
    have hmain := hs.trans herr
    rw [one_div_mul_eq_div, div_le_div_iff₀ h0 hQr]
    have htail := (le_div_iff₀ hQr).mp hmain
    calc _ ≤ (q : ℝ)*M := htail
         _ = (M : ℝ)*q := mul_comm _ _
         _ ≤ (M : ℝ)*(((q.totient : ℝ)*v.totient)*(2*L^2)) :=
              mul_le_mul_of_nonneg_left hratio (by positivity)
         _ = _ := by ring

end InsideProgression

end

section

namespace InsideProgression

theorem bound_principal_log {M L Q : ℝ} (hm : 0 ≤ M) (hl : 1 ≤ L)
    (hq : 0 < Q) (hwidth : (L/2)^12 ≤ Q) :
    2*M*(1+2*L)^2/Q ≤ 73728*M/L^4 := by
  have hlp : 0 < L := by linarith
  have hpow : L^6 ≤ 4096*Q := by
    calc L^6 ≤ L^12 := pow_le_pow_right₀ hl (by decide)
         _ = 4096*(L/2)^12 := by ring
         _ ≤ _ := by linarith
  have hsq : (1+2*L)^2 ≤ (3*L)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [div_le_div_iff₀ hq (pow_pos hlp _)]
  calc 2*M*(1+2*L)^2*L^4 ≤ 2*M*(3*L)^2*L^4 := by gcongr
       _ = (18*M)*L^6 := by ring
       _ ≤ (18*M)*(4096*Q) := mul_le_mul_of_nonneg_left hpow (by positivity)
       _ = _ := by ring

theorem bound_abel_log {M L v β C x y P : ℝ} (hM : 0 ≤ M) (hL : 1 ≤ L)
    (hC : 0 ≤ C) (hx : 0 ≤ x) (_hy : 0 ≤ y) (hP : 0 ≤ P) (hyx : y ≤ 2*x)
    (hPL : P ≤ 2*L)
    (hb : x*L^2*Real.sqrt v*(1+M*|β|) ≤ 4*M/L^6) :
    Real.sqrt v*(C*y*P^2)*(1+2*Real.pi*M*|β|) ≤ 256*C*M/L^4 := by
  have hpi : 2*Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
  have hsum : 1+2*Real.pi*M*|β| ≤ 8*(1+M*|β|) := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpi hM) (abs_nonneg β)
    linarith
  have hLpos : 0 < L := by linarith
  calc Real.sqrt v*(C*y*P^2)*(1+2*Real.pi*M*|β|)
       ≤ Real.sqrt v*(C*(2*x)*(2*L)^2)*(8*(1+M*|β|)) := by gcongr
       _ = (64*C)*(x*L^2*Real.sqrt v*(1+M*|β|)) := by ring
       _ ≤ (64*C)*(4*M/L^6) := mul_le_mul_of_nonneg_left hb (by positivity)
       _ = 256*C*M/L^6 := by ring
       _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos hLpos _) (pow_le_pow_right₀ hL (by decide))

theorem bound_omission_log {M L : ℝ} (hL : 1 ≤ L) (hm : L^5 ≤ 2*M) :
    2*L ≤ 4*M/L^4 := by
  apply (le_div_iff₀ (pow_pos (by linarith : 0 < L) 4)).mpr
  calc 2*L*L^4 = 2*L^5 := by ring
       _ ≤ _ := by linarith

end InsideProgression

end

section

namespace InsideProgression

open Finset ProgressionRationalPhase
open ProgressionCharacterAbel (phase)

/-- At a minor-arc frequency the true principal term from the sharp prime sum has
a saving of the major-arc parameter. -/
theorem actual_principal_minor {Q q M v h a T : ℕ}
    [NeZero (q*v)] [NeZero (q*(q*v))]
    {α β : ℝ} (hq : 3 ≤ q) (hM : 0 < M) (hv : 0 < v) (hT : 0 < T)
    (hQ : 0 < Q) (ha : a < q) (haq : a.Coprime q)
    (hh : h ≤ q*v) (hhv : h.Coprime v)
    (he : α = (h : ℝ) / ((q : ℝ) * v) + β)
    (hb : |β| ≤ 1 / ((q : ℝ) * v * T))
    (hm : ¬ ∃ d c : ℕ, 1 ≤ d ∧ d ≤ Q ∧ c ≤ d ∧ c.Coprime d ∧
              |α - (c : ℝ) / d| ≤ (Q : ℝ) / M)
    {L : ℝ} (hL : 1 ≤ L)
    (hqphi : (q : ℝ) ≤ q.totient * L) (hvphi : (v : ℝ) ≤ v.totient * L) :
    ‖coefficient q v a h 1‖ *
      ‖∑ j ∈ range (q*M+1), phase ((β/q)*((a+j:ℕ):ℝ))‖ ≤
      2*(M : ℝ)*L^2/(Q : ℝ) := by
  have hqp : 0 < q := by omega
  let : NeZero q := ⟨hqp.ne'⟩
  let : NeZero v := ⟨hv.ne'⟩
  by_cases hdiv : q ∣ h
  · obtain ⟨k, hk⟩ := hdiv
    have hkv : k.Coprime v := hhv.coprime_dvd_left ⟨q, hk.trans (Nat.mul_comm q k)⟩
    have hkle : k ≤ v := Nat.le_of_mul_le_mul_left (hk ▸ hh) hqp
    have hqr : (0 : ℝ) < q := by exact_mod_cast hqp
    have hvr : (0 : ℝ) < v := by exact_mod_cast hv
    have hTr : (0 : ℝ) < T := by exact_mod_cast hT
    have hf : (h : ℝ) / ((q : ℝ) * v) = (k : ℝ) / v := by
      rw [hk, Nat.cast_mul]
      field_simp
    have hb' : α - (k : ℝ) / v = β := by rw [he, hf]; ring
    have hcase : Q < v ∨ (Q : ℝ)/M < |β| := by
      by_contra! H
      exact hm ⟨v, k, hv, H.1, hkle, hkv, by simpa [hb'] using H.2⟩
    have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
    have h1v : (1 : ℝ) ≤ v := by exact_mod_cast hv
    have h1T : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have hprod : (3 : ℝ) ≤ q*v*T := hq3.trans
      ((le_mul_of_one_le_right hqr.le h1v).trans (le_mul_of_one_le_right (by positivity) h1T))
    have hsmall : |β| < 1/2 := (hb.trans (one_div_le_one_div_of_le (by norm_num) hprod)).trans_lt (by norm_num)
    have hs : |β/(q:ℝ)| < 1/2 := by
      rw [abs_div, abs_of_pos hqr]
      exact (div_le_self (abs_nonneg _) (by linarith)).trans_lt hsmall
    have bound := principal_budget hqp hM hv hQ (a := a) hL hqphi hvphi hs hcase
    have cb := principal_coefficient_bound q v a h ha haq hhv ⟨k, hk⟩
    exact (mul_le_mul_of_nonneg_right cb (norm_nonneg _)).trans bound
  · rw [principal_zero q v a h (by omega) hv ha haq hdiv, norm_zero, zero_mul]
    positivity


/-- The elementary totient lower bound used in the project's
`BeattyCommonExceptions` module, with an explicit real coercion. -/
private theorem model_totient_log {n : ℕ} (hn : 0 < n) :
    (n : ℝ) ≤ (n.totient : ℝ) * (2 * Real.log n + 1) := by
  open Finset Real Nat Nat.Prime in
    have A (S : Finset ℕ) : ∀ a, (∀ p ∈ S, a < p) →
        a / (a + #S) ≤ ∏ p ∈ S, (1 - (p : ℚ)⁻¹) :=
      S.induction_on_min (by simp; bound) fun b S m i a h ↦ by
      obtain ⟨_, rfl⟩ := (h b (by simp)).dest
      grw [Finset.prod_insert, ← i _ m] <;> simp [field, (m _).mt] <;> nlinarith
    grw [← (pow_card_le_prod _ _ 2 _).trans (le_of_dvd hn n.prod_primeFactors_dvd),
      ← Rat.cast_natCast (n.totient), totient_eq_mul_prod_factors, ← A _ 1] <;>
      simp +contextual [field, one_lt, two_le]
    nlinarith [log_two_gt_d9]

/-- The logarithmic form with no assumed totient estimates. -/
theorem actual_principal_minor_log {N Q q M v h a T : ℕ} [NeZero (q*v)] [NeZero (q*(q*v))]
    {α β : ℝ} (hq : 3 ≤ q) (hM : 0 < M) (hv : 0 < v) (hT : 0 < T)
    (hQ : 0 < Q) (ha : a < q) (haq : a.Coprime q) (hqN : q ≤ N) (hvN : v ≤ N)
    (hh : h ≤ q*v) (hhv : h.Coprime v)
    (he : α = (h : ℝ) / ((q : ℝ) * v) + β)
    (hb : |β| ≤ 1 / ((q : ℝ) * v * T))
    (hm : ¬ ∃ d c : ℕ, 1 ≤ d ∧ d ≤ Q ∧ c ≤ d ∧ c.Coprime d ∧
              |α - (c : ℝ) / d| ≤ (Q : ℝ) / M) :
    ‖coefficient q v a h 1‖ * ‖∑ j ∈ range (q*M+1), phase ((β/q)*((a+j:ℕ):ℝ))‖ ≤
      2*(M : ℝ)*(1+2*Real.log N)^2/(Q : ℝ) := by
  have ht (n : ℕ) (hn : 0 < n) (hnN : n ≤ N) :
      (n:ℝ) ≤ n.totient * (1 + 2 * Real.log N) := by
    apply (model_totient_log hn).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hc := Real.log_le_log (by exact_mod_cast hn : (0:ℝ)<n) (by exact_mod_cast hnN : (n:ℝ) ≤ N)
    linarith
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hnlog := Real.log_nonneg hn1
  exact actual_principal_minor hq hM hv hT hQ ha haq hh hhv he hb hm (by linarith)
    (ht q (by omega) hqN) (ht v hv hvN)

end InsideProgression

end

section

open MeasureTheory Set

namespace InsideProgression

/-- Uniform prime progression estimate on the complement of the rational major arcs. -/
def MinorSupInput : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ q : ℕ, 3 ≤ q →
    (q : ℝ) * Real.log (N : ℝ) ^ 48 ≤ Real.sqrt (N : ℝ) →
    ∀ a : ℕ, a < q → a.Coprime q → ∀ t ∈ Icc (0 : ℝ) 1,
      t ∈ (majorArcs ((Nat.log 2 (N + 2)) ^ 12) (N / q))ᶜ →
      ‖insideSum q a (N / q) t‖ ≤ K * ((N / q : ℕ) : ℝ) / Real.log (N : ℝ) ^ 4

/-- The frozen minor-arc fourth-moment statement, with an empty set of exceptions. -/
theorem frozen_fourth_from_uniform (hsup : MinorSupInput) :
      let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let S := fun (q a M : ℕ) (t : ℝ) =>
        ∑ k ∈ Finset.range (M + 1),
          ((if Nat.Prime (q * k + a) then Real.log ((q * k + a : ℕ) : ℝ) else 0 : ℝ) : ℂ) *
            E ((k : ℝ) * t)
      let maj := fun (Q M : ℕ) =>
        {t : ℝ | ∃ d c : ℕ, 1 ≤ d ∧ d ≤ Q ∧ c ≤ d ∧ Nat.Coprime c d ∧
          |t - (c : ℝ) / (d : ℝ)| ≤ (Q : ℝ) / (M : ℝ)}
      ∀ B : ℕ, ∃ C A : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ,
        ∀ N R : ℕ, N₀ ≤ N → 3 ≤ R → (R : ℝ) * (Real.log (N : ℝ)) ^ A ≤ Real.sqrt (N : ℝ) →
        ∃ T : Finset ℕ, T ⊆ Finset.Icc 3 R ∧ (T.card : ℝ) * (Real.log (N : ℝ)) ^ B ≤ (R : ℝ) ∧
        ∀ q ∈ Finset.Icc 3 R, q ∉ T → ∀ a : ℕ, a < q → Nat.Coprime a q →
          let M := N / q
          let Q := (Nat.log 2 (N + 2)) ^ C
          intervalIntegral (fun t => (maj Q M)ᶜ.indicator (fun u => ‖S q a M u‖ ^ 4) t)
            (0 : ℝ) 1 MeasureTheory.volume ≤ δ * (M : ℝ) ^ 3 := by
  classical
  rcases hsup with ⟨K, hK, N₁, hbound⟩
  dsimp only
  intro B
  refine ⟨12, 48, ?_⟩
  intro δ hδ
  let E := max 1 (8 * K ^ 2 / δ)
  refine ⟨max N₁ (max 2 ⌈Real.exp E⌉₊), ?_⟩
  intro N R hN₀ hR hRange
  have hN₁ := (le_max_left N₁ (max 2 ⌈Real.exp E⌉₊)).trans hN₀
  have hmax := (le_max_right N₁ (max 2 ⌈Real.exp E⌉₊)).trans hN₀
  have hN : 2 ≤ N := (le_max_left 2 ⌈Real.exp E⌉₊).trans hmax
  have hceil : ⌈Real.exp E⌉₊ ≤ N := (le_max_right 2 ⌈Real.exp E⌉₊).trans hmax
  have hexp : Real.exp E ≤ (N : ℝ) :=
    (Nat.le_ceil (Real.exp E)).trans (by exact_mod_cast hceil)
  have hE : E ≤ Real.log (N : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos E) hexp
  let L := Real.log (N : ℝ)
  have hL : 1 ≤ L := (le_max_left 1 _).trans hE
  have hKδ : 8 * K ^ 2 ≤ δ * L ^ 6 := by
    have hh : 8 * K ^ 2 / δ ≤ L := (le_max_right 1 _).trans hE
    calc 8 * K ^ 2 ≤ L * δ := (div_le_iff₀ hδ).mp hh
         _ = δ * L := mul_comm _ _
         _ ≤ δ * L ^ 6 := mul_le_mul_of_nonneg_left (le_self_pow₀ hL (by decide)) hδ.le
  refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
  · simp
  intro q hq _ a ha hcop
  obtain ⟨hq₀, hqR⟩ := Finset.mem_Icc.mp hq
  have hRangeq : (q : ℝ) * L ^ 48 ≤ Real.sqrt (N : ℝ) :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hqR) (by positivity)).trans hRange
  have hNreal : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNN : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [mul_nonneg (by linarith : 0 ≤ (N : ℝ) - 1) (Nat.cast_nonneg (α := ℝ) N)]
  have hqN : q ≤ N := by
    have hqle : (q : ℝ) ≤ (q : ℝ) * L^48 := by
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)
    exact_mod_cast hqle.trans (hRangeq.trans hNN)
  let M := N / q
  have hMpos : 0 < M := Nat.div_pos hqN (by omega)
  have hMreal : 1 ≤ (M : ℝ) := by exact_mod_cast hMpos
  have hend : q * M + a ≤ 2 * N := by
    have hp : q * M ≤ N := Nat.mul_div_le N q
    omega
  have hlog : Real.log ((2 * N : ℕ) : ℝ) ≤ 2 * L := by
    have h2le : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hNreal
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity)]
    change Real.log 2 + L ≤ 2 * L
    linarith
  have hlog₂ : 0 ≤ Real.log ((2 * N : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N))
  have hs := actual_fourth_from_minor_sup hN hend (hbound N hN₁ q hq₀ hRangeq a ha hcop)
  apply hs.trans
  calc (K * (M : ℝ) / L ^ 4) ^ 2 * ((M + 1 : ℕ) * Real.log ((2 * N : ℕ) : ℝ) ^ 2)
      ≤ (K * (M : ℝ) / L ^ 4) ^ 2 * (2 * (M : ℝ) * (2 * L) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        apply mul_le_mul _ (pow_le_pow_left₀ hlog₂ hlog 2) (sq_nonneg _) (by positivity)
        push_cast
        linarith
    _ = (8 * K ^ 2 / L ^ 6) * (M : ℝ) ^ 3 := by
        field_simp [show L ≠ 0 by linarith]
        ring
    _ ≤ δ * (M : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < L ^ 6)).mpr hKδ)
          (by positivity)

end InsideProgression


/-- The exact statement of the claimed leaf. -/
theorem InsideProgression.claimed_fourth_from_uniform (hsup : InsideProgression.MinorSupInput) : (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x2 x3 x4 : ℕ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x4 + (1 : ℕ)), ↑(if Nat.Prime (x2 * x6 + x3) then Real.log ↑(x2 * x6 + x3) else (0 : ℝ)) * x1 (↑x6 * x5); have x3 : ℕ → ℕ → Set ℝ := fun (x3 x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x3 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - ↑x7 / ↑x6| ≤ ↑x3 / ↑x4}; ∀ (x4 : ℕ),   ∃ (x5 : ℕ) (x6 : ℕ),     ∀ (x7 : ℝ),       (0 : ℝ) < x7 →         ∃ (x9 : ℕ),           ∀ (x10 x11 : ℕ),             x9 ≤ x10 →               (3 : ℕ) ≤ x11 →                 ↑x11 * Real.log ↑x10 ^ x6 ≤ √↑x10 →                   ∃ x15 ⊆ Finset.Icc (3 : ℕ) x11,                     ↑x15.card * Real.log ↑x10 ^ x4 ≤ ↑x11 ∧                       ∀ x16 ∈ Finset.Icc (3 : ℕ) x11,                         x16 ∉ x15 →                           ∀ x19 < x16,                             x19.Coprime x16 →                               have x22 : ℕ := x10 / x16;                               have x23 : ℕ := Nat.log (2 : ℕ) (x10 + (2 : ℕ)) ^ x5;                               ∫ (x24 : ℝ) in (0 : ℝ)..(1 : ℝ), (x3 x23 x22)ᶜ.indicator (fun (x25 : ℝ) => ‖x2 x16 x19 x22 x25‖ ^ (4 : ℕ)) x24 ≤ x7 * ↑x22 ^ (3 : ℕ)) := by
  exact InsideProgression.frozen_fourth_from_uniform hsup

end

section

open Finset Set

namespace InsideProgression

theorem uniform_of_grh (hGRH : Goldbach.GRH) : MinorSupInput := by
  classical
  obtain ⟨C, hC, H⟩ := ProgressionPrimeSum.actual_prime_sum hGRH
  refine ⟨73732 + 256*C, by positivity, 16, ?_⟩
  intro N hN q hq hs a ha hcop t ht hminor
  let L := Real.log (N:ℝ)
  let x := Real.sqrt (N:ℝ)
  let r := x/(q:ℝ)
  let M := N/q
  let Q := (Nat.log 2 (N+2))^12
  let T := ⌊r * L^8⌋₊
  have hn : 2 ≤ N := by omega
  have hnr : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hqr : (0:ℝ)<q := by exact_mod_cast (by omega : 0 < q)
  have hqpos : 0 < q := by omega
  have hL : 2 ≤ L := by
    have hv := Real.log_le_log (by norm_num : (0:ℝ)<(2:ℝ)^4)
      (show (2:ℝ)^4 ≤ (N:ℝ) by norm_num; exact_mod_cast hN)
    rw [Real.log_pow] at hv
    dsimp [L]
    norm_num at hv
    linarith [Real.log_two_gt_d9]
  have hLp : 1 ≤ L := by linarith
  have hxpos : 1 ≤ x := by
    calc (1:ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
         _ ≤ _ := Real.sqrt_le_sqrt hnr
  obtain ⟨hqN, hr, hcap⟩ := sqrt_scale hqpos hn hL hs
  change L^24 ≤ r at hr
  have hr1 : 1 ≤ r := (one_le_pow₀ hLp).trans hr
  have hx : x = (q:ℝ)*r := by dsimp [r]; field_simp
  obtain ⟨hM,hwidth⟩ := width_of_division hqpos hqN
  change x*r ≤ 2*(M:ℝ) at hwidth
  have hM' : (0:ℝ)<M := by exact_mod_cast hM
  have hL8 : 2 ≤ r*L^8 := by
    have hLL : L ≤ L^8 := by simpa only [pow_one] using (pow_le_pow_right₀ hLp (by decide : 1≤8))
    exact (hL.trans hLL).trans (le_mul_of_one_le_left (by positivity) hr1)
  obtain ⟨hT, hThi, hTlo⟩ := floor_parameter hL8
  change 1 ≤ T at hT
  change (T:ℝ) ≤ r*L^8 at hThi
  change r*L^8 ≤ 2*(T:ℝ) at hTlo
  obtain ⟨v,h,hv,hvT,hh,hhv,hnear⟩ :=
    ProgressionMinorArcs.exists_coprime_dilated_approximation ht.1 ht.2 hqpos hT
  let β := t - (h:ℝ)/((q:ℝ)*v)
  have hear : t = (h:ℝ)/((q:ℝ)*v) + β := by dsimp [β]; ring
  change |β| ≤ 1 / ((q:ℝ)*v*T) at hnear
  have hvR : (1:ℝ) ≤ v := by exact_mod_cast hv
  have htR : (0:ℝ) < T := by exact_mod_cast hT
  have hvTR : (v:ℝ) ≤ T := by exact_mod_cast hvT
  have hmod : q*(q*v) ≤ N := by
    have he : (q:ℝ)*((q:ℝ)*v) ≤ N := by
      calc (q:ℝ)*((q:ℝ)*v) = (q:ℝ)^2*v := by ring
           _ ≤ (q:ℝ)^2*(r*L^8) := mul_le_mul_of_nonneg_left (hvTR.trans hThi) (sq_nonneg _)
           _ ≤ _ := hcap
    exact_mod_cast he
  have hvN : v ≤ N := (Nat.le_mul_of_pos_left v hqpos).trans
    ((Nat.le_mul_of_pos_left (q*v) hqpos).trans hmod)
  have hend : a+q*M ≤ 2*N := by
    have he := ProgressionRationalPhase.sum_endpoint N q a ha
    dsimp [M]
    omega
  have hQsize := log_major_width N hn hL
  change (L/2)^12 ≤ (Q:ℝ) at hQsize
  have hQpos : (0:ℝ)<Q := lt_of_lt_of_le (pow_pos (by linarith : 0<L/2) _) hQsize
  have hQ : 0<Q := by exact_mod_cast hQpos
  let : NeZero (q*v) := ⟨(Nat.mul_pos hqpos hv).ne'⟩
  let : NeZero (q*(q*v)) := ⟨(Nat.mul_pos hqpos (Nat.mul_pos hqpos hv)).ne'⟩
  have model := actual_principal_minor_log hq hM hv hT hQ ha hcop hqN hvN hh hhv hear hnear hminor
  have hmain := model.trans (bound_principal_log hM'.le hLp hQpos hQsize)
  have hsum := H q v a h M (2*N) β ha hv (by omega) (by omega) hend
  have berr := (le_div_iff₀ (show 0 < (q:ℝ)*v*T by positivity)).mp hnear
  have hβ : (q:ℝ)*v*T*|β| ≤ 1 := by simpa only [mul_comm |β|] using berr
  have herr := approximation_error_budget hLp hqr hM'.le hr hx hwidth htR.le hTlo hThi hvR hvTR hβ
  have h2N : 0 < (N:ℝ) := by linarith
  have hlog : Real.log ((2*N : ℕ):ℝ) ≤ 2*L := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) h2N.ne']
    dsimp [L] at *
    linarith [Real.log_two_lt_d9]
  have hsqrt : Real.sqrt ((2*N : ℕ):ℝ) ≤ 2*x := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    exact mul_le_mul_of_nonneg_right (by norm_num : Real.sqrt (2:ℝ) ≤ 2) (Real.sqrt_nonneg _)
  have hA := bound_abel_log hM'.le hLp hC.le (by linarith :0≤x)
    (Real.sqrt_nonneg _) (Real.log_natCast_nonneg _) hsqrt hlog herr
  have hmlog : Real.log ((q*(q*v):ℕ):ℝ) ≤ 2*L :=
    (Real.log_le_log (by positivity) (by exact_mod_cast (show q*(q*v) ≤ 2*N by omega))).trans hlog
  have hsize : L^5 ≤ 2*(M:ℝ) :=
    ((pow_le_pow_right₀ hLp (by decide : 5≤24)).trans hr).trans
      ((le_mul_of_one_le_left (by linarith : 0≤r) hxpos).trans hwidth)
  have homit := hmlog.trans (bound_omission_log hLp hsize)
  have heq : insideSum q a M t =
      ∑ k ∈ range (M+1), (GoldbachFourthMoment.primeWeight (a+q*k) : ℂ) *
        ProgressionCharacterAbel.phase (((h:ℝ)/((q:ℝ)*v)+β)*k) := by
    rw [← hear]
    unfold insideSum GoldbachWindow.poly insideWeight GoldbachFourthMoment.primeWeight
    apply sum_congr rfl
    intro k _
    rw [Nat.add_comm a, mul_comm t]
    rfl
  rw [show insideSum q a (N/q) t = insideSum q a M t from rfl, heq]
  refine hsum.trans ((add_le_add (add_le_add hmain hA) homit).trans ?_)
  change 73728*(M:ℝ)/L^4 + 256*C*M/L^4 + 4*M/L^4 ≤ (73732+256*C)*M/L^4
  ring_nf
  exact le_rfl

end InsideProgression

end

theorem Conjectures.Cuts.Task83b0918ec06adfbe3b67046d : (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x2 x3 x4 : ℕ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x4 + (1 : ℕ)), ↑(if Nat.Prime (x2 * x6 + x3) then Real.log ↑(x2 * x6 + x3) else (0 : ℝ)) * x1 (↑x6 * x5); have x3 : ℕ → ℕ → Set ℝ := fun (x3 x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x3 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - ↑x7 / ↑x6| ≤ ↑x3 / ↑x4}; ∀ (x4 : ℕ),   ∃ (x5 : ℕ) (x6 : ℕ),     ∀ (x7 : ℝ),       (0 : ℝ) < x7 →         ∃ (x9 : ℕ),           ∀ (x10 x11 : ℕ),             x9 ≤ x10 →               (3 : ℕ) ≤ x11 →                 ↑x11 * Real.log ↑x10 ^ x6 ≤ √↑x10 →                   ∃ x15 ⊆ Finset.Icc (3 : ℕ) x11,                     ↑x15.card * Real.log ↑x10 ^ x4 ≤ ↑x11 ∧                       ∀ x16 ∈ Finset.Icc (3 : ℕ) x11,                         x16 ∉ x15 →                           ∀ x19 < x16,                             x19.Coprime x16 →                               have x22 : ℕ := x10 / x16;                               have x23 : ℕ := Nat.log (2 : ℕ) (x10 + (2 : ℕ)) ^ x5;                               ∫ (x24 : ℝ) in (0 : ℝ)..(1 : ℝ), (x3 x23 x22)ᶜ.indicator (fun (x25 : ℝ) => ‖x2 x16 x19 x22 x25‖ ^ (4 : ℕ)) x24 ≤ x7 * ↑x22 ^ (3 : ℕ)) := by
  exact InsideProgression.claimed_fourth_from_uniform (InsideProgression.uniform_of_grh LFunction_eq_zero_re)
