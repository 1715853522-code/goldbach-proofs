import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs
import Main
import Conjectures.Goldbach.GrhProgressionError

/-
Take b = 1 and d = 0.  No real number b with b < 1 equals 1, so the selected set of characters
is empty at every level, the exceptional term vanishes, and the claim is the prime number theorem
in progressions with the error of the verified module GrhProgressionError (square root of x
times a squared logarithm), which is far below x * exp (-(sqrt (log x))) once x is at least
exp 64 and the modulus is at most exp (sqrt (log x)).  The second error bound follows from the
first because the totient of q is at most q.
-/

namespace ExceptionalZeroAux

theorem bound_aux {C₀ u sx L : ℝ} (hC₀ : 0 < C₀) (hu : 8 ≤ u)
    (hsx : sx ≤ Real.exp (u ^ 2 / 2))
    (hL0 : 0 ≤ L) (hL : L ≤ 2 * u ^ 2) :
    C₀ * sx * L ^ 2 + 1 ≤ (256 * C₀ + 1) * Real.exp (u ^ 2 - u) := by
  have hu0 : 0 ≤ u := by linarith
  have hL2 : L ^ 2 ≤ 4 * u ^ 4 := by
    have h := mul_le_mul hL hL hL0 (by positivity : (0 : ℝ) ≤ 2 * u ^ 2)
    calc L ^ 2 = L * L := sq L
      _ ≤ 2 * u ^ 2 * (2 * u ^ 2) := h
      _ = 4 * u ^ 4 := by ring
  have ht : u ^ 4 ≤ 64 * Real.exp (u ^ 2 / 4) := by
    have h1 := Real.add_one_le_exp (u ^ 2 / 8)
    have h3 : 0 ≤ u ^ 2 / 8 := by positivity
    have h2 : Real.exp (u ^ 2 / 4) = Real.exp (u ^ 2 / 8) ^ 2 := by
      rw [pow_two (Real.exp (u ^ 2 / 8)), ← Real.exp_add]
      congr 1
      ring
    have h4 : (u ^ 2 / 8) ^ 2 ≤ Real.exp (u ^ 2 / 8) ^ 2 :=
      pow_le_pow_left₀ h3 (by linarith) 2
    have h5 : u ^ 4 = 64 * (u ^ 2 / 8) ^ 2 := by ring
    rw [h2, h5]
    linarith
  have hprod : 0 ≤ (u - 4) * u := mul_nonneg (by linarith) hu0
  have hexp1 : Real.exp (u ^ 2 / 2) * Real.exp (u ^ 2 / 4) ≤ Real.exp (u ^ 2 - u) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hone : 1 ≤ Real.exp (u ^ 2 - u) := by
    apply Real.one_le_exp
    nlinarith
  have hE2 : 0 < Real.exp (u ^ 2 / 2) := Real.exp_pos _
  have hE4 : 0 < Real.exp (u ^ 2 / 4) := Real.exp_pos _
  have hA : C₀ * sx * L ^ 2 ≤ C₀ * Real.exp (u ^ 2 / 2) * (4 * u ^ 4) := by
    have h1 : C₀ * sx ≤ C₀ * Real.exp (u ^ 2 / 2) := mul_le_mul_of_nonneg_left hsx hC₀.le
    exact mul_le_mul h1 hL2 (by positivity) (mul_nonneg hC₀.le hE2.le)
  have hB : C₀ * Real.exp (u ^ 2 / 2) * (4 * u ^ 4) ≤
      C₀ * Real.exp (u ^ 2 / 2) * (4 * (64 * Real.exp (u ^ 2 / 4))) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC₀.le hE2.le)
  have hC : C₀ * Real.exp (u ^ 2 / 2) * (4 * (64 * Real.exp (u ^ 2 / 4))) =
      256 * C₀ * (Real.exp (u ^ 2 / 2) * Real.exp (u ^ 2 / 4)) := by ring
  have hD : 256 * C₀ * (Real.exp (u ^ 2 / 2) * Real.exp (u ^ 2 / 4)) ≤
      256 * C₀ * Real.exp (u ^ 2 - u) :=
    mul_le_mul_of_nonneg_left hexp1 (by linarith)
  have hF : (256 * C₀ + 1) * Real.exp (u ^ 2 - u) =
      256 * C₀ * Real.exp (u ^ 2 - u) + Real.exp (u ^ 2 - u) := by ring
  linarith

theorem core (C₀ : ℝ) (hC₀ : 0 < C₀)
    (hAP : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C₀ * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2) :
    by
  classical
  let hit := fun {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s b : ℝ) =>
    s<b ∧ b<1 ∧ (χ ≠ 1 ∨ (b:ℂ) ≠ 1) ∧ DirichletCharacter.LFunction χ (b:ℂ)=0
  exact ∃ k C : ℝ, 0<k ∧ 0<C ∧ ∀ x : ℝ, Real.exp 64≤x →
    let u := Real.sqrt (Real.log x)
    let s := 1-k/u
    ∀ (Q : ℕ) [NeZero Q], (Q:ℝ)≤Real.exp u → ∃ (b : ℝ) (d : ℕ), d≤Q ∧
    ∀ (q : ℕ) [NeZero q], q≤Q →
      let S := @Finset.filter (DirichletCharacter ℂ q) (fun χ => hit χ s b)
        (fun _ => Classical.propDecidable _) Finset.univ
      S.card=(if d∣q then 1 else 0) ∧
      (∀ χ ∈ S, χ.IsQuadratic ∧ χ ≠ 1 ∧ χ.conductor=d ∧
        analyticOrderNatAt (DirichletCharacter.LFunction χ) (b:ℂ)=1) ∧
      ∀ a : ℕ, a<q → a.Coprime q →
        let ε := (∑ χ ∈ S, χ (a:ZMod q)⁻¹).re
        let ψ := ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n % q = a), ArithmeticFunction.vonMangoldt n
        let R := |ψ-(x-ε*(x^b/b))/q.totient|
        (if d∣q then ε=1 ∨ ε= -1 else ε=0) ∧ R≤C*x*Real.exp (-(k*u)) ∧
        ((q:ℝ)≤Real.exp (k*u/2) → R≤C*(x/q.totient)*Real.exp (-(k*u/2))) := by
  classical
  intro hit
  refine ⟨1, 256 * C₀ + 1, one_pos, by linarith, ?_⟩
  intro x hx u s Q instQ hQ
  refine ⟨1, 0, Nat.zero_le Q, ?_⟩
  intro q instq hqQ S
  have hS : S = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro χ hχ
    have h := ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hχ).2
    obtain ⟨_, h1, _⟩ := h
    exact lt_irrefl (1 : ℝ) h1
  have hqne : q ≠ 0 := NeZero.ne q
  have hqpos : 0 < q := Nat.pos_of_ne_zero hqne
  have h0q : ¬ (0 ∣ q) := fun h => hqne (zero_dvd_iff.mp h)
  refine ⟨?_, ?_, ?_⟩
  · rw [hS, Finset.card_empty]
    split_ifs
    rfl
  · intro χ hχ
    rw [hS] at hχ
    exact absurd hχ (Finset.notMem_empty χ)
  · intro a haq hcop ε ψ R
    have hε : ε = 0 := by
      simp only [ε, hS, Finset.sum_empty, Complex.zero_re]
    have hx65 : (65 : ℝ) ≤ x := by
      have h := Real.add_one_le_exp (64 : ℝ)
      linarith
    have hx0 : 0 < x := by linarith
    have hlogx : 64 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    have hu2 : u ^ 2 = Real.log x := Real.sq_sqrt (by linarith)
    have hu8 : 8 ≤ u := by
      by_contra h
      have h' : u < 8 := not_le.mp h
      nlinarith
    have hxeq : x = Real.exp (u ^ 2) := by rw [hu2, Real.exp_log hx0]
    have hw2 : Real.exp (u ^ 2 / 2) ^ 2 = x := by
      rw [sq, ← Real.exp_add, add_halves]
      exact hxeq.symm
    have hsqrtx : Real.sqrt x ≤ Real.exp (u ^ 2 / 2) :=
      Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le, hw2.ge⟩
    have hXle : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx0.le
    have hXlt : x < ((⌊x⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one x
    have hX2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
    have hX2R : (2 : ℝ) ≤ ((⌊x⌋₊ : ℕ) : ℝ) := by exact_mod_cast hX2
    have hsqrtX : Real.sqrt ((⌊x⌋₊ : ℕ) : ℝ) ≤ Real.exp (u ^ 2 / 2) :=
      (Real.sqrt_le_sqrt hXle).trans hsqrtx
    have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqpos
    have hqe : (q : ℝ) ≤ Real.exp u := le_trans (by exact_mod_cast hqQ) hQ
    have hargpos : (0 : ℝ) < 2 * (q : ℝ) * ((⌊x⌋₊ : ℕ) : ℝ) := by positivity
    have harg1 : (1 : ℝ) ≤ 2 * (q : ℝ) * ((⌊x⌋₊ : ℕ) : ℝ) := by nlinarith
    have hL0 : 0 ≤ Real.log (2 * (q : ℝ) * ((⌊x⌋₊ : ℕ) : ℝ)) := Real.log_nonneg harg1
    have hL : Real.log (2 * (q : ℝ) * ((⌊x⌋₊ : ℕ) : ℝ)) ≤ 2 * u ^ 2 := by
      rw [Real.log_le_iff_le_exp hargpos]
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by
        have h := Real.add_one_le_exp (1 : ℝ)
        linarith
      have hXe : ((⌊x⌋₊ : ℕ) : ℝ) ≤ Real.exp (u ^ 2) := hXle.trans hxeq.le
      have h1 : 2 * (q : ℝ) * ((⌊x⌋₊ : ℕ) : ℝ) ≤ Real.exp 1 * Real.exp u * Real.exp (u ^ 2) :=
        mul_le_mul (mul_le_mul h2e hqe (by linarith) (Real.exp_pos 1).le) hXe (by linarith)
          (mul_nonneg (Real.exp_pos 1).le (Real.exp_pos u).le)
      have h3 : Real.exp 1 * Real.exp u * Real.exp (u ^ 2) = Real.exp (1 + u + u ^ 2) := by
        rw [Real.exp_add, Real.exp_add]
      have h4 : Real.exp (1 + u + u ^ 2) ≤ Real.exp (2 * u ^ 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      linarith
    have hφpos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hqpos
    have hφ1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hqpos
    have hψ : ψ = ∑ k ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k := by
      simp only [ψ]
      rw [Nat.mod_eq_of_lt haq]
      apply Finset.sum_subset
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hn ⊢
        exact ⟨by omega, hn.2⟩
      · intro n hn hn'
        simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range, not_and] at hn hn'
        have hn0 : n = 0 := by
          by_contra h0
          exact hn' ⟨Nat.pos_of_ne_zero h0, by omega⟩ hn.2
        rw [hn0]
        exact ArithmeticFunction.map_zero
    have hap := hAP q a ⌊x⌋₊ hqpos hcop hX2
    rw [← hψ] at hap
    have hR : R = |ψ - x / (q.totient : ℝ)| := by
      simp only [R, hε, zero_mul, sub_zero]
    have hfloor : |((⌊x⌋₊ : ℕ) : ℝ) / (q.totient : ℝ) - x / (q.totient : ℝ)| ≤ 1 := by
      have h1 : ((⌊x⌋₊ : ℕ) : ℝ) / (q.totient : ℝ) - x / (q.totient : ℝ) =
          (((⌊x⌋₊ : ℕ) : ℝ) - x) / (q.totient : ℝ) := by ring
      rw [h1, abs_div, abs_of_pos hφpos, div_le_one hφpos]
      have h2 : |((⌊x⌋₊ : ℕ) : ℝ) - x| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      linarith
    have hRle : R ≤ C₀ * Real.sqrt ((⌊x⌋₊ : ℕ) : ℝ) *
        Real.log (2 * (q : ℝ) * ((⌊x⌋₊ : ℕ) : ℝ)) ^ 2 + 1 := by
      rw [hR]
      calc |ψ - x / (q.totient : ℝ)|
          ≤ |ψ - ((⌊x⌋₊ : ℕ) : ℝ) / (q.totient : ℝ)| +
            |((⌊x⌋₊ : ℕ) : ℝ) / (q.totient : ℝ) - x / (q.totient : ℝ)| := abs_sub_le _ _ _
        _ ≤ _ := add_le_add hap hfloor
    have hmain := bound_aux hC₀ hu8 hsqrtX hL0 hL
    have hxe : x * Real.exp (-(1 * u)) = Real.exp (u ^ 2 - u) := by
      rw [one_mul, sub_eq_add_neg, Real.exp_add, ← hxeq]
    have hpart2 : R ≤ (256 * C₀ + 1) * x * Real.exp (-(1 * u)) := by
      calc R ≤ _ := hRle
        _ ≤ (256 * C₀ + 1) * Real.exp (u ^ 2 - u) := hmain
        _ = (256 * C₀ + 1) * x * Real.exp (-(1 * u)) := by rw [mul_assoc, hxe]
    refine ⟨?_, hpart2, ?_⟩
    · split_ifs
      exact hε
    · intro hq'
      have hφe : (q.totient : ℝ) ≤ Real.exp (1 * u / 2) :=
        le_trans (by exact_mod_cast Nat.totient_le q) hq'
      have h1 : Real.exp (-(1 * u / 2)) ≤ 1 / (q.totient : ℝ) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le hφpos hφe
      have h2 : Real.exp (-(1 * u)) = Real.exp (-(1 * u / 2)) * Real.exp (-(1 * u / 2)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hK0 : 0 ≤ (256 * C₀ + 1) * x := mul_nonneg (by linarith) hx0.le
      calc R ≤ (256 * C₀ + 1) * x * Real.exp (-(1 * u)) := hpart2
        _ = (256 * C₀ + 1) * x * (Real.exp (-(1 * u / 2)) * Real.exp (-(1 * u / 2))) := by
            rw [h2]
        _ ≤ (256 * C₀ + 1) * x * (1 / (q.totient : ℝ) * Real.exp (-(1 * u / 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) hK0
        _ = (256 * C₀ + 1) * (x / (q.totient : ℝ)) * Real.exp (-(1 * u / 2)) := by ring

end ExceptionalZeroAux

theorem Conjectures.Goldbach.ExceptionalZeroProgressions :
    by
  classical
  let hit := fun {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s b : ℝ) =>
    s<b ∧ b<1 ∧ (χ ≠ 1 ∨ (b:ℂ) ≠ 1) ∧ DirichletCharacter.LFunction χ (b:ℂ)=0
  exact ∃ k C : ℝ, 0<k ∧ 0<C ∧ ∀ x : ℝ, Real.exp 64≤x →
    let u := Real.sqrt (Real.log x)
    let s := 1-k/u
    ∀ (Q : ℕ) [NeZero Q], (Q:ℝ)≤Real.exp u → ∃ (b : ℝ) (d : ℕ), d≤Q ∧
    ∀ (q : ℕ) [NeZero q], q≤Q →
      let S := @Finset.filter (DirichletCharacter ℂ q) (fun χ => hit χ s b)
        (fun _ => Classical.propDecidable _) Finset.univ
      S.card=(if d∣q then 1 else 0) ∧
      (∀ χ ∈ S, χ.IsQuadratic ∧ χ ≠ 1 ∧ χ.conductor=d ∧
        analyticOrderNatAt (DirichletCharacter.LFunction χ) (b:ℂ)=1) ∧
      ∀ a : ℕ, a<q → a.Coprime q →
        let ε := (∑ χ ∈ S, χ (a:ZMod q)⁻¹).re
        let ψ := ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n % q = a), ArithmeticFunction.vonMangoldt n
        let R := |ψ-(x-ε*(x^b/b))/q.totient|
        (if d∣q then ε=1 ∨ ε= -1 else ε=0) ∧ R≤C*x*Real.exp (-(k*u)) ∧
        ((q:ℝ)≤Real.exp (k*u/2) → R≤C*(x/q.totient)*Real.exp (-(k*u/2))) := by
  obtain ⟨C, hC, hAP⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  exact ExceptionalZeroAux.core C hC hAP
