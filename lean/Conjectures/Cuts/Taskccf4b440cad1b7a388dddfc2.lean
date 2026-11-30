import Mathlib
import Conjectures.Goldbach.LowSkirtFromShortProgressions
import Conjectures.Goldbach.EstermannAlmostAllPolylog
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.MeasureTheory.Function.Floor
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.RhShortIntervalLarge
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Conjectures.Cuts.Task063e90ebf2c8d027ddd823d2
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Interval
import Conjectures.Cuts.Task3a3c3607970d083666e33917
import Main

/- GoldbachShortWindowFareyCover -/
section

open Filter MeasureTheory Set
open scoped Interval

namespace GoldbachWindow

/-- Dirichlet approximation with a reduced numerator in the closed unit interval. -/
theorem exists_reduced_unit_approximation {Q : ℕ} (hQ : 0 < Q) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ a r : ℕ, 1 ≤ r ∧ r ≤ Q ∧ a ≤ r ∧ a.Coprime r ∧
      |x - (a : ℝ) / r| ≤ 1 / ((r : ℝ) * (Q : ℝ)) := by
  obtain ⟨f, hf, hfQ⟩ := Real.exists_rat_abs_sub_le_and_den_le x hQ
  have hr : (0 : ℝ) < f.den := Nat.cast_pos.mpr f.den_pos
  have hQ' : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hscaled : |x * f.den - f.num| ≤ 1 / ((Q : ℝ)+1) := by
    rw [Rat.cast_def, ← div_div, le_div_iff₀ hr] at hf
    rwa [← abs_of_pos hr, ← abs_mul, sub_mul, abs_of_pos hr, div_mul_cancel₀ _ hr.ne'] at hf
  have hnear : |x * f.den - f.num| < 1 := hscaled.trans_lt <| by
    apply (div_lt_iff₀ (by positivity)).2
    linarith only [hQ']
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hnear
  have hreal₀ := mul_nonneg hx.1 hr.le
  have hreal₁ := mul_le_mul_of_nonneg_right hx.2 hr.le
  have hn₀ : -1 < f.num := by exact_mod_cast (show (-1 : ℝ) < f.num by linarith)
  have hn₁ : f.num < (f.den : ℤ)+1 := by
    exact_mod_cast (show (f.num : ℝ) < (f.den : ℝ)+1 by linarith)
  have hnum : 0 ≤ f.num := by omega
  have habs : (f.num.natAbs : ℤ) = f.num := Int.natAbs_of_nonneg hnum
  refine ⟨f.num.natAbs, f.den, f.den_pos, hfQ, by omega, f.reduced, ?_⟩
  have hnum' : (f.num.natAbs : ℝ) = f.num := by rw [Nat.cast_natAbs, abs_of_nonneg hnum]
  rw [hnum', ← Rat.cast_def]
  apply hf.trans
  apply one_div_le_one_div_of_le (mul_pos hr hQ')
  rw [mul_comm ((Q : ℝ)+1)]
  exact mul_le_mul_of_nonneg_left (by linarith only : (Q : ℝ) ≤ (Q : ℝ)+1) hr.le

/-- Approximate the midpoint once and cover the entire interval of length
at most `1/H`. This also covers a shorter piece of a shifted mesh cell. -/
theorem exists_reduced_cover_of_short_interval (H : ℕ) (hH : 1 ≤ H)
    {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) (hlen : u-l ≤ 1/(H : ℝ)) :
    ∃ a r : ℕ, 1 ≤ r ∧ r ≤ H.sqrt ∧ a ≤ r ∧ a.Coprime r ∧
      ∀ t ∈ Set.Icc l u, |t - (a : ℝ)/r| ≤ 2/((r : ℝ)*(H.sqrt : ℝ)) := by
  let Q := H.sqrt
  let x := (l+u)/2
  have hQ : 1 ≤ Q := Nat.le_sqrt'.mpr (by simpa using hH)
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [x]
    exact ⟨by linarith only [hl, hlu], by linarith only [hlu, hu]⟩
  obtain ⟨a, r, hr, hrQ, har, hco, hxapprox⟩ := exists_reduced_unit_approximation hQ hx
  refine ⟨a, r, hr, hrQ, har, hco, ?_⟩
  intro t ht
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hR : (r : ℝ)*(Q : ℝ) ≤ (H : ℝ) := by
    have hQsq : Q*Q ≤ H := Nat.sqrt_le H
    exact_mod_cast (Nat.mul_le_mul_right Q hrQ).trans hQsq
  have hlarge : 1/(H : ℝ) ≤ 1/((r : ℝ)*(Q : ℝ)) := one_div_le_one_div_of_le (mul_pos hr' hQ') hR
  have hmid : |t-x| ≤ 1/((r : ℝ)*(Q : ℝ)) := by
    apply le_trans _ ((hlen.trans hlarge))
    apply abs_le.mpr
    dsimp only [x]
    exact ⟨by linarith only [ht.1, hlu], by linarith only [ht.2, hlu]⟩
  calc
    _ ≤ |t-x| + |x - (a : ℝ)/r| := abs_sub_le t x _
    _ ≤ 1/((r : ℝ)*(Q : ℝ)) + 1/((r : ℝ)*(Q : ℝ)) := add_le_add hmid hxapprox
    _ = _ := by ring

/-- At the Farey scale the prescribed integer window remains comparable to
`r * sqrt H` and satisfies Gallagher's exact radius condition. -/
theorem gallagher_window_at_sqrt_order {H r : ℕ} (hH : 144 ≤ H)
    (hr : 1 ≤ r) (hrH : r ≤ H.sqrt) :
    let h := (r * H.sqrt) / 12
    0 < h ∧ (r : ℝ)*Real.sqrt (H : ℝ)/48 ≤ (h : ℝ) ∧
      (h : ℝ) ≤ (H : ℝ)/12 ∧ (6*(h : ℝ))*(2/((r : ℝ)*(H.sqrt : ℝ))) ≤ 1 := by
  dsimp only
  let Q := H.sqrt
  let h := (r*Q)/12
  have hQ : 12 ≤ Q := Nat.le_sqrt'.mpr (by simpa using hH)
  have hQr : Q ≤ r*Q := by
    simpa only [one_mul] using Nat.mul_le_mul_right Q hr
  have hbig : 12 ≤ r*Q := hQ.trans hQr
  have hh : 0 < h := Nat.div_pos hbig (by decide)
  have htop : 12*h ≤ r*Q := by
    have hf := Nat.div_mul_le_self (r*Q) 12
    simpa only [h, Nat.mul_comm] using hf
  have hbot : r*Q ≤ 24*h := by
    have hmod := Nat.mod_lt (r*Q) (by decide : 0 < (12 : ℕ))
    have hrepr := Nat.mod_add_div (r*Q) 12
    change (r*Q)%12+12*h = r*Q at hrepr
    omega
  have hHmax : r*Q ≤ H := (Nat.mul_le_mul_right Q hrH).trans (Nat.sqrt_le H)
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hRpos : 0 < (r : ℝ)*(Q : ℝ) := mul_pos hr' (by linarith only [hQ'])
  have htop' : (12 : ℝ)*h ≤ (r : ℝ)*Q := by exact_mod_cast htop
  have hbot' : (r : ℝ)*Q ≤ (24 : ℝ)*h := by exact_mod_cast hbot
  have hsqrt : Real.sqrt (H : ℝ) ≤ 2*(Q : ℝ) := by
    have hs := Real.real_sqrt_le_nat_sqrt_succ (a := H)
    change Real.sqrt (H : ℝ) ≤ (Q : ℝ)+1 at hs
    linarith only [hs, hQ']
  change 0 < h ∧ (r : ℝ)*Real.sqrt (H : ℝ)/48 ≤ (h : ℝ) ∧
      (h : ℝ) ≤ (H : ℝ)/12 ∧ 6*(h : ℝ)*(2/((r : ℝ)*(Q : ℝ))) ≤ 1
  refine ⟨hh, ?_, ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hsqrt hr'.le, hbot']
  · have hmax : (12 : ℝ)*h ≤ H := by exact_mod_cast htop.trans hHmax
    linarith only [hmax]
  · rw [← mul_div_assoc, div_le_iff₀ hRpos]
    linarith only [htop']

/-- Every unshifted mesh cell has one usable reduced Farey center. -/
theorem exists_farey_mesh_cover (H j : ℕ) (hH : 1 ≤ H) (hj : j < H) :
    ∃ a r : ℕ, 1 ≤ r ∧ r ≤ H.sqrt ∧ a ≤ r ∧ a.Coprime r ∧
      ∀ t ∈ Set.Icc ((j : ℝ)/(H : ℝ)) (((j : ℝ)+1)/(H : ℝ)),
        |t-(a : ℝ)/r| ≤ 2/((r : ℝ)*(H.sqrt : ℝ)) := by
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  refine exists_reduced_cover_of_short_interval H hH (by positivity)
    (div_le_div_of_nonneg_right (by linarith : (j : ℝ) ≤ (j : ℝ)+1) hH'.le) ?_ ?_
  · have h := (Nat.cast_le.mpr (Nat.succ_le_of_lt hj) : ((j+1 : ℕ) : ℝ) ≤ (H : ℝ))
    exact (div_le_one hH').mpr (by simpa only [Nat.cast_succ] using h)
  · rw [← sub_div, add_sub_cancel_left]

/-- Translate a cover by a centered interval at the level of a nonnegative
integrand, including measurable minor-arc masks. -/
theorem integral_le_of_centered_interval_cover {l u ξ Δ : ℝ} (hlu : l ≤ u)
    (hcover : ∀ t ∈ Set.Icc l u, |t-ξ| ≤ Δ) (F : ℝ → ℝ) (hF : ∀ t, 0 ≤ F t)
    (hint : IntervalIntegrable F volume (ξ-Δ) (ξ+Δ)) :
    (∫ t in l..u, F t) ≤ ∫ β in (-Δ)..Δ, F (ξ+β) := by
  have hl := (abs_le.mp (hcover l ⟨le_rfl, hlu⟩)).1
  have hu := (abs_le.mp (hcover u ⟨hlu, le_rfl⟩)).2
  calc
    _ ≤ ∫ t in (ξ-Δ)..(ξ+Δ), F t :=
      intervalIntegral.integral_mono_interval (by linarith only [hl]) hlu (by linarith only [hu])
        (Eventually.of_forall hF) hint
    _ = _ := by
      simpa only [sub_eq_add_neg] using
        (intervalIntegral.integral_comp_add_left F (a := -Δ) (b := Δ) ξ).symm

end GoldbachWindow
end

/- GoldbachShortWindowFourierTransfer -/
section

open Finset MeasureTheory
open scoped Interval

namespace GoldbachWindow

open ArithmeticFunction GoldbachFourthMoment

/-- On any Fourier arc of length at most one, removing proper prime powers
costs only the global square-root error, even after support or residue masking. -/
theorem masked_prime_power_arc_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ ω : ℕ → ℂ,
      (∀ n ∈ range (N+1), ‖ω n‖ ≤ 1) → ∀ u v : ℝ, u ≤ v → v ≤ u+1 →
      (∫ t in u..v, ‖poly (N+1)
        (fun n => ω n * ((vonMangoldt n : ℂ) - GoldbachGRHWindow.primeLog n)) t‖^2) ≤
        C * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  classical
  obtain ⟨A, hA⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let C := |A| + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro N hN ω hω u v huv hperiod
  let d (n : ℕ) : ℝ := if ¬n.Prime then vonMangoldt n else 0
  let c (n : ℕ) : ℂ := ω n * ((vonMangoldt n : ℂ) - GoldbachGRHWindow.primeLog n)
  let F (t : ℝ) := ‖poly (N+1) c t‖^2
  have hF : Continuous F := by
    unfold F poly phase
    fun_prop
  have hpos (n : ℕ) : 0 ≤ d n := by
    by_cases hp : n.Prime <;> simp [d, hp, vonMangoldt_nonneg]
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN'
  have hd (n : ℕ) (hn : n ∈ range (N+1)) : d n ≤ Real.log (N : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn₀
    · simpa [d] using hlog
    by_cases hp : n.Prime
    · simpa [d, hp] using hlog
    · rw [show d n = vonMangoldt n by simp [d, hp] ]
      exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hn₀)
        (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hn)))
  have hcoeff (n : ℕ) : (vonMangoldt n : ℂ) - GoldbachGRHWindow.primeLog n = (d n : ℂ) := by
    by_cases hn : n.Prime
    · simp [GoldbachGRHWindow.primeLog, d, hn, vonMangoldt_apply_prime hn]
    · simp [GoldbachGRHWindow.primeLog, d, hn]
  have hnorm (n : ℕ) (hn : n ∈ range (N+1)) : ‖c n‖ ^ 2 ≤ Real.log (N : ℝ) * d n := by
    have h : ‖c n‖ ≤ d n := by
      dsimp only [c]
      rw [hcoeff, norm_mul, Complex.norm_of_nonneg (hpos n)]
      exact mul_le_of_le_one_left (hpos n) (hω n hn)
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right (hd n hn) (hpos n)])
  have hs : (∑ n ∈ range (N+1), d n) = Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ) := by
    have he : (range (N+1)).filter (fun n => 0 < n) = Finset.Ioc 0 N := by
      ext n
      simp only [mem_filter, mem_range, Finset.mem_Ioc]
      omega
    calc
      _ = ∑ n ∈ Finset.Ioc 0 N, d n := by
        rw [← he, Finset.sum_filter]
        apply sum_congr rfl
        intro n _
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [d]
        · rw [ite_eq_left hn]
      _ = _ := by
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
  have hsum : (∑ n ∈ range (N+1), d n) ≤ C * Real.sqrt (N : ℝ) := by
    rw [hs]
    refine (hA _).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    dsimp only [C]
    linarith only [le_abs_self A]
  have hper : Function.Periodic F 1 := by
    intro t
    dsimp only [F]
    apply congrArg (fun z : ℂ => ‖z‖^2)
    unfold poly
    apply sum_congr rfl
    intro n _
    rw [mul_add, phase_add, mul_one, GoldbachGRHKernel.phase_nat, mul_one]
  change (∫ t in u..v, F t) ≤ _
  calc
    _ ≤ ∫ t in u..(u+1), F t := intervalIntegral.integral_mono_interval le_rfl huv hperiod
      (Filter.Eventually.of_forall fun t => sq_nonneg _) (hF.intervalIntegrable _ _)
    _ = ∫ t in (0 : ℝ)..1, F t := by
      simpa only [zero_add] using hper.intervalIntegral_add_eq u 0
    _ = ∑ n ∈ range (N+1), ‖c n‖^2 := parseval _ _
    _ ≤ ∑ n ∈ range (N+1), Real.log (N : ℝ) * d n := sum_le_sum hnorm
    _ = Real.log (N : ℝ) * (∑ n ∈ range (N+1), d n) := (mul_sum ..).symm
    _ ≤ Real.log (N : ℝ) * (C * Real.sqrt (N : ℝ)) := mul_le_mul_of_nonneg_left hsum hlog
    _ = _ := by ring

/-- An interior moving window on a band is the full additive interval of
length `h`. The two clipped boundary zones are excluded by the hypotheses. -/
theorem moving_on_band_eq_full_interval (Y h m : ℕ) (c : ℕ → ℂ)
    (hY : Y+h ≤ m) (hm : m ≤ 2*Y) :
    moving (2*Y+1) h (fun n => if n ∈ Finset.Ioc Y (2*Y) then c n else 0) m =
      ∑ n ∈ Finset.Ioc (m-h) m, c n := by
  rw [moving_eq_sum]
  have he : (range (2*Y+1)).filter (fun n => m+1-h ≤ n ∧ n ≤ m) = Finset.Ioc (m-h) m := by
    ext n
    simp only [mem_filter, mem_range, Finset.mem_Ioc]
    omega
  rw [he]
  apply sum_congr rfl
  intro n hn
  have h := Finset.mem_Ioc.mp hn
  rw [ite_eq_left (Finset.mem_Ioc.mpr (by omega))]

/-- Gallagher on a finite band, with the two end regions charged by their
cardinality. The bulk term uses full additive intervals. -/
theorem low_frequency_band_le (Y h : ℕ) (c : ℕ → ℂ) (B Δ : ℝ)
    (hh : 0 < h) (hB : 0 ≤ B) (hΔ : 0 ≤ Δ) (hwidth : 6 * (h : ℝ) * Δ ≤ 1)
    (hc : ∀ n ∈ Finset.Ioc Y (2*Y), ‖c n‖ ≤ B) :
    (h : ℝ)^2 / 4 * (∫ t in (-Δ)..Δ, ‖poly (2*Y+1)
      (fun n => if n ∈ Finset.Ioc Y (2*Y) then c n else 0) t‖^2) ≤
      (∑ m ∈ Finset.Icc (Y+h) (2*Y), ‖∑ n ∈ Finset.Ioc (m-h) m, c n‖^2) +
        2 * (h : ℝ)^3 * B^2 := by
  classical
  let b (n : ℕ) := if n ∈ Finset.Ioc Y (2*Y) then c n else 0
  let F (m : ℕ) := ‖moving (2*Y+1) h b m‖^2
  let S := Finset.Ioc Y (2*Y+h)
  let T := Finset.Icc (Y+h) (2*Y)
  let R := S.filter (fun m => m ∉ T)
  have hsupport : S ⊆ range (2*Y+1+h) := fun m hm =>
    mem_range.mpr (by have := (Finset.mem_Ioc.mp hm).2; omega)
  have hzero (m : ℕ) (hm : m ∉ S) : F m = 0 := by
    have hz : moving (2*Y+1) h b m = 0 := by
      rw [moving_eq_sum]
      apply sum_eq_zero
      intro n hn
      have hn' := (mem_filter.mp hn).2
      rw [show b n = 0 from ite_eq_right (by
        intro hb
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hb
        exact hm (Finset.mem_Ioc.mpr (by omega))) ]
    simp [F, hz]
  have hT : T ⊆ S := fun m hm => Finset.mem_Ioc.mpr (by
    have := Finset.mem_Icc.mp hm
    omega)
  have hfilter : S.filter (fun m => m ∈ T) = T := by
    ext m
    exact mem_filter.trans ⟨fun hm => hm.2, fun hm => ⟨hT hm, hm⟩⟩
  have hcard : R.card ≤ 2*h := by
    have hRsub : R ⊆ (Finset.Ico (Y+1) (Y+h)) ∪ Finset.Ioc (2*Y) (2*Y+h) := by
      intro m hm
      obtain ⟨hS, hT⟩ := mem_filter.mp hm
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hS
      by_cases hm' : m < Y+h
      · exact mem_union_left _ (Finset.mem_Ico.mpr (by omega))
      · exact mem_union_right _ (Finset.mem_Ioc.mpr ⟨by
          by_contra! hle
          exact hT (Finset.mem_Icc.mpr ⟨le_of_not_gt hm', hle⟩), hhi⟩)
    apply (card_le_card hRsub).trans ((card_union_le _ _).trans ?_)
    rw [Nat.card_Ico, Nat.card_Ioc]
    omega
  have hmoving (m : ℕ) : ‖moving (2*Y+1) h b m‖ ≤ (h : ℝ) * B := by
    let I := (range (2*Y+1)).filter (fun n => m+1-h ≤ n ∧ n ≤ m)
    have hI : I ⊆ Finset.Icc (m+1-h) m := fun n hn => Finset.mem_Icc.mpr (mem_filter.mp hn).2
    have hlen : I.card ≤ h := (card_le_card hI).trans (by rw [Nat.card_Icc]; omega)
    rw [moving_eq_sum]
    change ‖∑ n ∈ I, b n‖ ≤ _
    calc
      _ ≤ ∑ n ∈ I, B := norm_sum_le_of_le _ fun n _ => by
        dsimp only [b]
        split_ifs with he
        · exact hc n he
        · simpa using hB
      _ = (I.card : ℝ) * B := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) hB
  have herror : (∑ m ∈ R, F m) ≤ 2 * (h : ℝ)^3 * B^2 := by
    calc
      _ ≤ ∑ m ∈ R, ((h : ℝ)*B)^2 :=
        sum_le_sum fun m _ => pow_le_pow_left₀ (norm_nonneg _) (hmoving m) 2
      _ = (R.card : ℝ) * ((h : ℝ)*B)^2 := by simp
      _ ≤ (2 * (h : ℝ)) * ((h : ℝ)*B)^2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ ∑ m ∈ range (2*Y+1+h), F m := low_frequency_le _ _ b Δ hh hΔ hwidth
    _ = ∑ m ∈ S, F m := (sum_subset hsupport fun m _ hm => hzero m hm).symm
    _ = (∑ m ∈ T, F m) + ∑ m ∈ R, F m := by
      rw [← sum_filter_add_sum_filter_not S (fun m => m ∈ T) F, hfilter]
    _ ≤ (∑ m ∈ T, ‖∑ n ∈ Finset.Ioc (m-h) m, c n‖^2) + 2 * (h : ℝ)^3 * B^2 := by
      refine add_le_add (le_of_eq (sum_congr rfl fun m hm => ?_)) herror
      have hm' := Finset.mem_Icc.mp hm
      dsimp only [F, b]
      rw [moving_on_band_eq_full_interval Y h m c hm'.1 hm'.2]

end GoldbachWindow
end

/- GoldbachShortWindowAdditiveDiscretization -/
section

open Finset MeasureTheory Set
open scoped Interval

namespace GoldbachWindow

/-- A sharp additive window of integer length, with a real starting point. -/
noncomputable def sharpAdditiveWindow (c : ℕ → ℂ) (h : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t+(h:ℝ)⌋₊, c n

theorem measurable_sharpAdditiveWindow (c : ℕ → ℂ) (h : ℕ) :
    Measurable (sharpAdditiveWindow c h) := by
  let f (p : ℕ × ℕ) := ∑ n ∈ Finset.Ioc p.1 p.2, c n
  have hf : Measurable f := measurable_of_countable _
  exact hf.comp (Nat.measurable_floor.prodMk (Nat.measurable_floor.comp
    (measurable_id.add measurable_const)))

theorem sharpAdditiveWindow_on_unit_interval (c : ℕ → ℂ) (h j : ℕ)
    {t : ℝ} (ht : t ∈ Set.Ico (j : ℝ) ((j : ℝ)+1)) :
    sharpAdditiveWindow c h t = ∑ n ∈ Finset.Ioc j (j+h), c n := by
  have ht₀ : 0 ≤ t := (Nat.cast_nonneg j).trans ht.1
  have hlo : ⌊t⌋₊ = j := (Nat.floor_eq_iff ht₀).mpr ht
  have hhi : ⌊t+(h : ℝ)⌋₊ = j+h := by
    apply (Nat.floor_eq_iff (add_nonneg ht₀ (Nat.cast_nonneg h))).mpr
    rw [Nat.cast_add]
    constructor <;> linarith only [ht.1, ht.2]
  rw [sharpAdditiveWindow, hlo, hhi]

theorem sharpAdditiveWindow_eq_integer_moving (c : ℕ → ℂ) {h m : ℕ} (hm : h ≤ m)
    {t : ℝ} (ht : t ∈ Set.Ico ((m-h : ℕ) : ℝ) (((m-h : ℕ) : ℝ)+1)) :
    sharpAdditiveWindow c h t = ∑ n ∈ Finset.Ioc (m-h) m, c n := by
  rw [sharpAdditiveWindow_on_unit_interval c h (m-h) ht, Nat.sub_add_cancel hm]

private theorem unit_window_energy_ae (c : ℕ → ℂ) (center : ℂ) (h j : ℕ) :
    (fun t : ℝ => ‖sharpAdditiveWindow c h t-center‖^2) =ᵐ[
      volume.restrict (Set.uIoc (j : ℝ) ((j : ℝ)+1))]
      fun _ => ‖(∑ n ∈ Finset.Ioc j (j+h), c n)-center‖^2 := by
  rw [Set.uIoc_of_le (by linarith : (j : ℝ) ≤ (j : ℝ)+1)]
  let μ : Measure ℝ := volume.restrict (Set.Ioc (j : ℝ) ((j : ℝ)+1))
  filter_upwards [ae_restrict_mem measurableSet_Ioc, μ.ae_ne ((j : ℝ)+1)] with t ht hne
  have ht' : t ∈ Set.Ico (j : ℝ) ((j : ℝ)+1) := ⟨ht.1.le, lt_of_le_of_ne ht.2 hne⟩
  simp only [sharpAdditiveWindow_on_unit_interval c h j ht']

theorem intervalIntegrable_sharpAdditiveWindow_sq_unit (c : ℕ → ℂ) (center : ℂ) (h j : ℕ) :
    IntervalIntegrable (fun t : ℝ => ‖sharpAdditiveWindow c h t-center‖^2)
      volume (j : ℝ) ((j : ℝ)+1) := by
  have hc : IntervalIntegrable (fun _ : ℝ => ‖(∑ n ∈ Finset.Ioc j (j+h), c n)-center‖^2)
      volume (j : ℝ) ((j : ℝ)+1) := intervalIntegrable_const
  exact hc.congr_ae (unit_window_energy_ae c center h j).symm

/-- The upper endpoint has no effect on a unit window's integral. -/
theorem integral_sharpAdditiveWindow_sq_unit (c : ℕ → ℂ) (center : ℂ) (h j : ℕ) :
    (∫ t : ℝ in (j : ℝ)..((j : ℝ)+1), ‖sharpAdditiveWindow c h t-center‖^2) =
      ‖(∑ n ∈ Finset.Ioc j (j+h), c n)-center‖^2 := by
  calc
    _ = ∫ _ : ℝ in (j : ℝ)..((j : ℝ)+1), ‖(∑ n ∈ Finset.Ioc j (j+h), c n)-center‖^2 :=
      intervalIntegral.integral_congr_ae_restrict (unit_window_energy_ae c center h j)
    _ = _ := by simp [intervalIntegral.integral_const]

theorem intervalIntegrable_sharpAdditiveWindow_sq_nat (c : ℕ → ℂ) (center : ℂ) (h L K : ℕ) :
    IntervalIntegrable (fun t : ℝ => ‖sharpAdditiveWindow c h t-center‖^2)
      volume (L : ℝ) ((L+K : ℕ) : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
      have hunit := intervalIntegrable_sharpAdditiveWindow_sq_unit c center h (L+K)
      simpa only [Nat.add_succ, Nat.cast_succ] using ih.trans hunit

theorem sum_integer_window_energy_eq_integral (c : ℕ → ℂ) (center : ℂ) (h L K : ℕ) :
    (∑ j ∈ range K, ‖(∑ n ∈ Finset.Ioc (L+j) (L+j+h), c n)-center‖^2) =
      ∫ t : ℝ in (L : ℝ)..((L+K : ℕ) : ℝ), ‖sharpAdditiveWindow c h t-center‖^2 := by
  let a (j : ℕ) : ℝ := ((L+j : ℕ) : ℝ)
  have ha (j : ℕ) : a (j+1) = a j + 1 := by simp [a, add_assoc]
  have hunit (j : ℕ) : IntervalIntegrable (fun t : ℝ => ‖sharpAdditiveWindow c h t-center‖^2)
      volume (a j) (a (j+1)) := by
    rw [ha]
    exact intervalIntegrable_sharpAdditiveWindow_sq_unit c center h (L+j)
  calc
    _ = ∑ j ∈ range K, ∫ t : ℝ in a j..a (j+1), ‖sharpAdditiveWindow c h t-center‖^2 := by
      apply sum_congr rfl
      intro j _
      rw [ha]
      exact (integral_sharpAdditiveWindow_sq_unit c center h (L+j)).symm
    _ = _ := by
      have he := intervalIntegral.sum_integral_adjacent_intervals (n := K) (a := a) (fun j _ => hunit j)
      simpa only [a, Nat.add_zero] using he

/-- The interior moving-window energy is bounded by the real additive-window
integral on the same dyadic scale, for any complex weights and center. -/
theorem sum_interior_moving_energy_le_integral (c : ℕ → ℂ) (center : ℂ) (Y h : ℕ)
    (hh : 0 < h) (hY : h ≤ Y) :
    (∑ m ∈ Finset.Icc (Y+h) (2*Y), ‖(∑ n ∈ Finset.Ioc (m-h) m, c n)-center‖^2) ≤
      ∫ t : ℝ in (Y : ℝ)..(2*(Y : ℝ)), ‖sharpAdditiveWindow c h t-center‖^2 := by
  let K := Y+1-h
  have hK : Y+K ≤ 2*Y := by dsimp only [K]; omega
  have hlen : 2*Y+1-(Y+h) = K := by dsimp only [K]; omega
  calc
    _ = ∑ j ∈ range K, ‖(∑ n ∈ Finset.Ioc (Y+j) (Y+j+h), c n)-center‖^2 := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, hlen]
      apply sum_congr rfl
      intro j _
      have hl : Y+h+j-h = Y+j := by omega
      have hu : Y+h+j = Y+j+h := by omega
      rw [hl, hu]
    _ = ∫ t : ℝ in (Y : ℝ)..((Y+K : ℕ) : ℝ), ‖sharpAdditiveWindow c h t-center‖^2 :=
      sum_integer_window_energy_eq_integral c center h Y K
    _ ≤ _ := by
      have hint := intervalIntegrable_sharpAdditiveWindow_sq_nat c center h Y Y
      rw [Nat.cast_add, ← two_mul] at hint
      apply intervalIntegral.integral_mono_interval le_rfl (by exact_mod_cast Nat.le_add_right Y K)
        (by exact_mod_cast hK) (Filter.Eventually.of_forall fun t => sq_nonneg _) hint

/-- Gallagher's finite-band inequality with its interior sum replaced by the
real integral of full additive windows. The constant term can be absorbed in
the coefficients before using this zero-center formulation. -/
theorem low_frequency_band_le_of_additive_integral (Y h : ℕ) (c : ℕ → ℂ) (B Δ : ℝ)
    (hh : 0 < h) (hY : h ≤ Y) (hB : 0 ≤ B) (hΔ : 0 ≤ Δ) (hwidth : 6 * (h : ℝ) * Δ ≤ 1)
    (hc : ∀ n ∈ Finset.Ioc Y (2*Y), ‖c n‖ ≤ B) :
    (h : ℝ)^2 / 4 * (∫ t in (-Δ)..Δ, ‖poly (2*Y+1)
      (fun n => if n ∈ Finset.Ioc Y (2*Y) then c n else 0) t‖^2) ≤
        (∫ t : ℝ in (Y : ℝ)..(2*(Y : ℝ)), ‖sharpAdditiveWindow c h t‖^2) +
          2 * (h : ℝ)^3 * B^2 := by
  have hvariance := sum_interior_moving_energy_le_integral c 0 Y h hh hY
  simp only [sub_zero] at hvariance
  exact (low_frequency_band_le Y h c B Δ hh hB hΔ hwidth hc).trans (add_le_add hvariance le_rfl)

end GoldbachWindow
end

/- GoldbachShortWindowCenteredCell -/
section

open Finset MeasureTheory Set
open scoped Interval

namespace GoldbachWindow

open GoldbachFourthMoment

/-- A Fourier polynomial supported on the short-side band `(Z, 2Z]`. -/
noncomputable def bandPoly (Z : ℕ) (b : ℕ → ℂ) : ℝ → ℂ :=
  poly (2*Z+1) (fun n => if n ∈ Finset.Ioc Z (2*Z) then b n else 0)

/-- Modulate at the center of the rational neighborhood, then subtract the
constant furnished by the additive progression estimate. -/
noncomputable def centeredPhaseWeight (b : ℕ → ℂ) (α : ℝ) (κ : ℂ) (n : ℕ) : ℂ :=
  b n * phase (α * (n : ℝ)) - κ

theorem bandPoly_eq_sum (Z : ℕ) (b : ℕ → ℂ) (t : ℝ) :
    bandPoly Z b t = ∑ n ∈ Finset.Ioc Z (2*Z), b n * phase ((n : ℝ)*t) := by
  classical
  have hf : (range (2*Z+1)).filter (fun n => n ∈ Finset.Ioc Z (2*Z)) = Finset.Ioc Z (2*Z) := by
    ext n
    simp only [mem_filter, Finset.mem_range, Finset.mem_Ioc]
    omega
  unfold bandPoly poly
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter, hf]

theorem bandPoly_extended_sum_eq (Z : ℕ) (b : ℕ → ℂ) (t : ℝ) :
    (∑ n ∈ Finset.Ioc Z (2*Z+1), b n * phase ((n : ℝ)*t)) =
      bandPoly Z b t + b (2*Z+1) * phase (((2*Z+1 : ℕ) : ℝ)*t) := by
  rw [Finset.sum_Ioc_succ_top (by omega), bandPoly_eq_sum]

theorem bandPoly_eq_centered_add_scalar (Z : ℕ) (b : ℕ → ℂ) (α t : ℝ) (κ : ℂ) :
    bandPoly Z b t = bandPoly Z (centeredPhaseWeight b α κ) (t-α) +
      bandPoly Z (fun _ => κ) (t-α) := by
  rw [bandPoly_eq_sum, bandPoly_eq_sum, bandPoly_eq_sum, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro n _
  unfold centeredPhaseWeight
  rw [show (n : ℝ)*t = α*(n : ℝ)+(n : ℝ)*(t-α) by ring, phase_add]
  ring

private theorem continuous_bandPoly (Z : ℕ) (b : ℕ → ℂ) : Continuous (bandPoly Z b) := by
  unfold bandPoly poly phase
  fun_prop

private theorem intervalIntegrable_indicator_continuous {W : Set ℝ} (hW : MeasurableSet W)
    {f : ℝ → ℝ} (hf : Continuous f) (l u : ℝ) :
    IntervalIntegrable (W.indicator f) volume l u := by
  have h := hf.intervalIntegrable (μ := volume) l u
  exact ⟨h.1.indicator hW, h.2.indicator hW⟩

private theorem norm_add_sq_le_two (z w : ℂ) : ‖z+w‖^2 ≤ 2*(‖z‖^2+‖w‖^2) := by
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2).trans
    (by nlinarith only [sq_nonneg (‖z‖ - ‖w‖)])

/-- A centered additive-window bound and a bound for the scalar Fourier
kernel control the actual band polynomial on the masked cell. -/
theorem masked_cell_energy_of_centered_additive (Z h : ℕ) (b : ℕ → ℂ) (α : ℝ) (κ : ℂ)
    {l u Δ : ℝ} (hlu : l ≤ u)
    (hcover : ∀ t ∈ Set.Icc l u, |t-α| ≤ Δ) {W : Set ℝ} (hW : MeasurableSet W)
    (hh : 0 < h) (hhZ : h ≤ Z) (hΔ : 0 ≤ Δ) (hwidth : 6*(h : ℝ)*Δ ≤ 1)
    (A B G : ℝ) (hA : 0 ≤ A)
    (hcoeff : ∀ n ∈ Finset.Ioc Z (2*Z), ‖centeredPhaseWeight b α κ n‖ ≤ A)
    (hmean : (∫ y : ℝ in (Z : ℝ)..(2*(Z : ℝ)),
      ‖sharpAdditiveWindow (centeredPhaseWeight b α κ) h y‖^2) ≤ B)
    (hmodel : (∫ t : ℝ in l..u,
      W.indicator (fun v => ‖bandPoly Z (fun _ => κ) (v-α)‖^2) t) ≤ G) :
    (∫ t : ℝ in l..u, W.indicator (fun v => ‖bandPoly Z b v‖^2) t) ≤
      2*((B+2*(h : ℝ)^3*A^2)/((h : ℝ)^2/4)+G) := by
  let c := centeredPhaseWeight b α κ
  let F (t : ℝ) := W.indicator (fun v => ‖bandPoly Z b v‖^2) t
  let E (t : ℝ) := W.indicator (fun v => ‖bandPoly Z c (v-α)‖^2) t
  let E₀ (t : ℝ) := ‖bandPoly Z c (t-α)‖^2
  let K (t : ℝ) := W.indicator (fun v => ‖bandPoly Z (fun _ => κ) (v-α)‖^2) t
  have hFint : IntervalIntegrable F volume l u :=
    intervalIntegrable_indicator_continuous hW ((continuous_bandPoly Z b).norm.pow 2) l u
  have hEcont : Continuous E₀ :=
    (((continuous_bandPoly Z c).comp (continuous_id.sub continuous_const)).norm.pow 2)
  have hEint : IntervalIntegrable E volume l u := intervalIntegrable_indicator_continuous hW hEcont l u
  have hKint : IntervalIntegrable K volume l u := intervalIntegrable_indicator_continuous hW
    (((continuous_bandPoly Z (fun _ => κ)).comp (continuous_id.sub continuous_const)).norm.pow 2) l u
  have hEmono : (∫ t in l..u, E t) ≤ ∫ t in l..u, E₀ t := by
    apply intervalIntegral.integral_mono_on hlu hEint (hEcont.intervalIntegrable _ _)
    intro t _
    by_cases ht : t ∈ W
    · simp [E, E₀, ht]
    · simp [E, E₀, ht]
  have hEcover : (∫ t in l..u, E₀ t) ≤ ∫ β in (-Δ)..Δ, ‖bandPoly Z c β‖^2 := by
    simpa only [E₀, add_sub_cancel_left] using
      integral_le_of_centered_interval_cover hlu hcover E₀ (fun t => sq_nonneg _)
        (hEcont.intervalIntegrable (α-Δ) (α+Δ))
  have hgal : ((h : ℝ)^2/4) * (∫ β in (-Δ)..Δ, ‖bandPoly Z c β‖^2) ≤
      B+2*(h : ℝ)^3*A^2 :=
    (low_frequency_band_le_of_additive_integral Z h c A Δ hh hhZ hA hΔ hwidth hcoeff).trans
      (add_le_add hmean le_rfl)
  have hhR : 0 < (h : ℝ) := by exact_mod_cast hh
  have hden : 0 < (h : ℝ)^2/4 := by positivity
  have hEQ : (∫ t in l..u, E t) ≤ (B+2*(h : ℝ)^3*A^2)/((h : ℝ)^2/4) :=
    hEmono.trans (hEcover.trans ((le_div_iff₀ hden).mpr (by simpa only [mul_comm] using hgal)))
  change (∫ t in l..u, F t) ≤ _
  calc
    _ ≤ ∫ t in l..u, 2*(E t+K t) := by
      apply intervalIntegral.integral_mono_on hlu hFint ((hEint.add hKint).const_mul 2)
      intro t _
      by_cases ht : t ∈ W
      · simp only [F, E, K, Set.indicator_of_mem ht, bandPoly_eq_centered_add_scalar Z b α t κ]
        exact norm_add_sq_le_two _ _
      · simp [F, E, K, ht]
    _ = 2*((∫ t in l..u, E t)+(∫ t in l..u, K t)) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hEint hKint]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hEQ hmodel) (by norm_num)

/-- Pick the rational center of a mesh cell and apply the centered Gallagher
bound using a mean-square budget indexed by denominator and window length. -/
theorem exists_farey_masked_cell_bound (H Z j : ℕ) (hH : 144 ≤ H) (hHZ : H ≤ Z) (hj : j < H)
    (b : ℕ → ℂ) (κ : ℕ → ℕ → ℂ) {W : Set ℝ} (hW : MeasurableSet W)
    (A : ℝ) (B : ℕ → ℕ → ℝ) (G : ℕ → ℝ) (hA : 0 ≤ A)
    (hdata : ∀ a r : ℕ, 1 ≤ r → r ≤ H.sqrt → a ≤ r → a.Coprime r →
      let α : ℝ := (a : ℝ)/r
      let h := (r*H.sqrt)/12
      (∀ n ∈ Finset.Ioc Z (2*Z), ‖centeredPhaseWeight b α (κ a r) n‖ ≤ A) ∧
      ((∫ y : ℝ in (Z : ℝ)..(2*(Z : ℝ)),
        ‖sharpAdditiveWindow (centeredPhaseWeight b α (κ a r)) h y‖^2) ≤ B r h) ∧
      ((∫ t : ℝ in ((j : ℝ)/(H : ℝ))..(((j : ℝ)+1)/(H : ℝ)),
        W.indicator (fun v => ‖bandPoly Z (fun _ => κ a r) (v-α)‖^2) t) ≤ G r)) :
    ∃ a r : ℕ, 1 ≤ r ∧ r ≤ H.sqrt ∧ a ≤ r ∧ a.Coprime r ∧
      let h := (r*H.sqrt)/12
      (∫ t : ℝ in ((j : ℝ)/(H : ℝ))..(((j : ℝ)+1)/(H : ℝ)),
        W.indicator (fun v => ‖bandPoly Z b v‖^2) t) ≤
          2*((B r h+2*(h : ℝ)^3*A^2)/((h : ℝ)^2/4)+G r) := by
  obtain ⟨a, r, hr, hrH, ha, hac, hcover⟩ := exists_farey_mesh_cover H j (by omega) hj
  obtain ⟨hh, _, hhmax, hwidth⟩ := gallagher_window_at_sqrt_order hH hr hrH
  obtain ⟨hcoeff, hmean, hmodel⟩ := hdata a r hr hrH ha hac
  let h := (r*H.sqrt)/12
  have hhZ : h ≤ Z := by
    have hle : (H : ℝ) ≤ Z := by exact_mod_cast hHZ
    have hp : 0 ≤ (H : ℝ) := by positivity
    exact_mod_cast (show (h : ℝ) ≤ Z by linarith only [hhmax, hle, hp])
  refine ⟨a, r, hr, hrH, ha, hac, ?_⟩
  exact masked_cell_energy_of_centered_additive Z h b ((a : ℝ)/r) (κ a r)
    (div_le_div_of_nonneg_right (by linarith : (j : ℝ) ≤ (j : ℝ)+1) (by positivity))
    hcover hW hh hhZ (by positivity) hwidth A (B r h) (G r) hA hcoeff hmean hmodel

end GoldbachWindow
end

/- GoldbachShortWindowGeometricTail -/
section

open Finset MeasureTheory Set
open scoped Interval

namespace GoldbachShortWindowGeometricTail

/-- The part of a translated geometric sum outside distance `δ` from its
centre, measured modulo one, has squared integral at most `1/(2δ)`. -/
theorem geometric_shifted_tail_l2 (N : ℕ) (α δ : ℝ) (hδ : 0 < δ) (hδ₂ : δ ≤ 1/2)
    (S : Set ℝ) (hS : MeasurableSet S)
    (hcut : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ S → δ ≤ |(t-α) - (round (t-α) : ℝ)|) :
    (∫ t in (0 : ℝ)..1, S.indicator (fun t =>
      ‖∑ j ∈ range N, Complex.exp (((2 * Real.pi * (j : ℝ) * (t-α) : ℝ) : ℂ) * Complex.I)‖^2) t)
      ≤ 1/(2*δ) := by
  let F := fun t : ℝ =>
    ‖∑ j ∈ range N, Complex.exp (((2 * Real.pi * (j : ℝ) * (t-α) : ℝ) : ℂ) * Complex.I)‖^2
  let g := goldbach_round_tail δ
  obtain ⟨hi, hint⟩ := goldbach_round_tail_integral δ hδ hδ₂
  have hg := goldbach_round_tail_periodic δ
  have hFc : Continuous F := by dsimp [F]; fun_prop
  have hFi : IntervalIntegrable (S.indicator F) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hFc.intervalIntegrable 0 1)).indicator hS)
  have hiShift : IntervalIntegrable (fun t => g (t-α)) volume 0 1 := by
    have hWide := hg.intervalIntegrable₀ one_ne_zero hi (-α) (1-α)
    simpa only [neg_add_cancel, sub_add_cancel] using hWide.comp_sub_right α
  have hval : (∫ t in (0 : ℝ)..1, g (t-α)) = 2/δ-4 := by
    rw [intervalIntegral.integral_comp_sub_right, zero_sub, show (1:ℝ)-α = -α+1 by ring]
    rw [hg.intervalIntegral_add_eq (-α) 0, zero_add]
    exact hint
  have hge (t : ℝ) : 0 ≤ g t := by dsimp only [g, goldbach_round_tail]; split <;> positivity
  have hCmp : (∫ t in (0 : ℝ)..1, S.indicator F t) ≤
      (1/4 : ℝ) * (2/δ-4) := by
    rw [← hval, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one hFi (hiShift.const_mul _)
    intro t ht
    by_cases hs : t ∈ S
    · rw [indicator_of_mem hs]
      let d := |(t-α) - (round (t-α) : ℝ)|
      have hd : 0 < d := hδ.trans_le (hcut t ht hs)
      calc
        _ ≤ (1 / (2*d))^2 :=
          pow_le_pow_left₀ (norm_nonneg _)
            (goldbach_geometric_sum_le_inv_twice_round_distance (t-α) N hd) 2
        _ = (1/4 : ℝ) * (1 / d^2) := by field_simp; ring
        _ = _ := by dsimp only [g, goldbach_round_tail, d]; rw [ite_eq_left (hcut t ht hs)]
    · rw [indicator_of_notMem hs]
      exact mul_nonneg (by norm_num) (hge _)
  have hEq : (1/4 : ℝ) * (2/δ-4) = 1/(2*δ)-1 := by field_simp; ring
  change (∫ t in (0 : ℝ)..1, S.indicator F t) ≤ _
  rw [hEq] at hCmp
  linarith only [hCmp]

end GoldbachShortWindowGeometricTail


end

/- GoldbachShortWindowMinorGeometry -/
section

open Set
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

namespace GoldbachShortWindowMinorGeometry

/-- On the minor arcs, the distance to a retained reduced rational is at least
its arc radius even when the distance is taken modulo one. The arcs at both
endpoints handle denominator one. -/
theorem minor_arc_round_distance {Q Z r a : ℕ} {t : ℝ}
    (hr : 1 ≤ r) (hrQ : r ≤ Q) (hQZ : Q ≤ Z) (ha : a ≤ r) (hc : a.Coprime r)
    (ht : t ∈ Icc (0 : ℝ) 1) (hminor : t ∉ GoldbachBlockGeometry.arcs Q Z) :
    GoldbachBlockGeometry.width Q Z r ≤
      |(t - (a : ℝ)/r) - (round (t - (a : ℝ)/r) : ℝ)| := by
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hZ₀ : (0 : ℝ) < Z := by exact_mod_cast (show 0 < Z by omega)
  have hQZR : (Q : ℝ) ≤ Z := by exact_mod_cast hQZ
  have hα₀ : (0 : ℝ) ≤ (a : ℝ)/r := by positivity
  have hα₁ : (a : ℝ)/r ≤ 1 := (div_le_one hr₀).mpr (by exact_mod_cast ha)
  let x := t - (a : ℝ)/r
  let k : ℤ := round x
  have hnear := abs_le.mp (abs_sub_round x)
  have hklo : (-1 : ℤ) ≤ k := by
    have hR : (-2 : ℝ) < (k : ℝ) := by
      dsimp only [k, x] at *
      linarith only [ht.1, hα₁, hnear.2]
    have hI : (-2 : ℤ) < k := by exact_mod_cast hR
    omega
  have hkhi : k ≤ (1 : ℤ) := by
    have hR : (k : ℝ) < (2 : ℝ) := by
      dsimp only [k, x] at *
      linarith only [ht.2, hα₀, hnear.1]
    have hI : k < (2 : ℤ) := by exact_mod_cast hR
    omega
  have hbase (b : ℕ) (hb : b ≤ r) (hbc : b.Coprime r) :
      GoldbachBlockGeometry.width Q Z r ≤ |t - (b : ℝ)/r| := by
    by_contra! h
    exact hminor ⟨r, b, hr, hrQ, hb, hbc, h.le⟩
  change GoldbachBlockGeometry.width Q Z r ≤ |x - (k : ℝ)|
  by_cases hk : k = 0
  · simpa only [hk, Int.cast_zero, sub_zero, x] using hbase a ha hc
  by_cases hr₁ : r = 1
  · subst r
    have hz := hbase 0 (by decide) (by decide)
    have ho := hbase 1 (by decide) (by decide)
    have hzero : GoldbachBlockGeometry.width Q Z 1 ≤ |t| := by simpa using hz
    have hone : GoldbachBlockGeometry.width Q Z 1 ≤ |t-1| := by simpa using ho
    have hrt₀ : 0 ≤ round t := by
      have hR : (-1 : ℝ) < (round t : ℝ) := by
        linarith only [ht.1, (abs_le.mp (abs_sub_round t)).2]
      have hI : (-1 : ℤ) < round t := by exact_mod_cast hR
      omega
    have hrt₁ : round t ≤ 1 := by
      have hR : (round t : ℝ) < (2 : ℝ) := by
        linarith only [ht.2, (abs_le.mp (abs_sub_round t)).1]
      have hI : round t < (2 : ℤ) := by exact_mod_cast hR
      omega
    have he : |x - (k : ℝ)| = |t - (round t : ℝ)| := by
      have hk' : k = round t - (a : ℤ) := by
        dsimp only [k, x]
        rw [Nat.cast_one, div_one]
        exact_mod_cast (round_sub_intCast t (a : ℤ))
      rw [hk', Int.cast_sub, Int.cast_natCast]
      dsimp [x]
      congr 1
      ring
    rw [he]
    have hr' : round t = 0 ∨ round t = 1 := by omega
    rcases hr' with h | h
    · simpa [h] using hzero
    · simpa [h] using hone
  have hapos : 0 < a := by
    by_contra! hn
    have he : a = 0 := by omega
    exact hr₁ (by simpa [he] using hc)
  have halt : a < r := by
    by_contra! hn
    have he : a = r := by omega
    exact hr₁ (by simpa [he] using hc)
  have hl : 1/(r : ℝ) ≤ (a : ℝ)/r :=
    div_le_div_of_nonneg_right (by exact_mod_cast hapos) hr₀.le
  have hh : (a : ℝ)/r ≤ 1-1/(r : ℝ) := by
    have han : ((a : ℝ) + 1) ≤ r := by exact_mod_cast (Nat.succ_le_of_lt halt)
    calc
      _ ≤ ((r : ℝ)-1)/r := div_le_div_of_nonneg_right (by linarith) hr₀.le
      _ = _ := by rw [sub_div, div_self hr₀.ne']
  have hwidth : GoldbachBlockGeometry.width Q Z r ≤ 1/(r : ℝ) := by
    unfold GoldbachBlockGeometry.width
    rw [mul_comm (r : ℝ), ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_one hZ₀).mpr hQZR) hr₀.le
  apply hwidth.trans
  have hcases : k = -1 ∨ k = 1 := by omega
  rcases hcases with h | h
  · rw [h, Int.cast_neg, Int.cast_one]
    exact (by dsimp [x]; linarith only [ht.1, hh] : 1/(r : ℝ) ≤ x - -1).trans (le_abs_self _)
  · rw [h, Int.cast_one]
    exact (by dsimp [x]; linarith only [ht.2, hl] : 1/(r : ℝ) ≤ -(x - 1)).trans (neg_le_abs _)

end GoldbachShortWindowMinorGeometry


end

/- GoldbachTotientSquare -/
section

open Finset

namespace GoldbachTotientSquare

private theorem prime_power_le_scaled_totient_sq {p : ℕ} (hp : p.Prime) (k : ℕ) :
    p^(k+1) ≤ (if p = 2 then 2 else 1) * (Nat.totient (p^(k+1)))^2 := by
  let c := if p = 2 then 2 else 1
  have hc : p ≤ c * (p-1)^2 := by
    by_cases he : p = 2
    · simp [c, he]
    · have hp2 := hp.two_le
      have hp3 : 3 ≤ p := by omega
      dsimp [c]
      rw [ite_eq_right he, one_mul, pow_two]
      exact (show p ≤ 2 * (p-1) by omega).trans
        (Nat.mul_le_mul_right (p-1) (by omega : 2 ≤ p-1))
  have hk : 1 ≤ p^k := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
  have hk₂ : p^k ≤ (p^k)^2 := by
    simpa only [pow_two, mul_one] using Nat.mul_le_mul_left (p^k) hk
  change p^(k+1) ≤ c * (Nat.totient (p^(k+1)))^2
  rw [Nat.totient_prime_pow_succ hp k, pow_succ]
  calc
    _ ≤ p^k * (c * (p-1)^2) := Nat.mul_le_mul_left _ hc
    _ ≤ c * (p^k * (p-1))^2 := by
      convert Nat.mul_le_mul_left (c * (p-1)^2) hk₂ using 1 <;> ring

/-- The totient squared is at least half the modulus. The factor two is
needed only for the prime two. -/
theorem le_two_mul_totient_sq {q : ℕ} (hq : 0 < q) :
    q ≤ 2 * q.totient^2 := by
  let S := q.factorization.support
  let c := fun p : ℕ => if p = 2 then 2 else 1
  let a := fun p : ℕ => p^(q.factorization p)
  let b := fun p : ℕ => Nat.totient (a p)
  have hK (p : ℕ) (hp : p ∈ S) : 0 < q.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  have ha : ∏ p ∈ S, a p = q := Nat.prod_factorization_pow_eq_self hq.ne'
  have hb : ∏ p ∈ S, b p = q.totient := by
    rw [Nat.totient_eq_prod_factorization hq.ne']
    apply prod_congr rfl
    intro p hp
    exact Nat.totient_prime_pow (Nat.prime_of_mem_primeFactors hp) (hK p hp)
  have hc : (∏ p ∈ S, c p) ≤ 2 := by
    by_cases h : 2 ∈ S
    · rw [prod_eq_single 2 (fun x _ hx => by simp [c, hx]) (fun hn => (hn h).elim)]
      simp [c]
    · rw [prod_eq_one (fun p hp => by
        have hne : p ≠ 2 := fun he => h (he ▸ hp)
        simp [c, hne])]
      norm_num
  have hpoint (p : ℕ) (hp : p ∈ S) : a p ≤ c p * (b p)^2 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hK p hp).ne'
    simpa only [a, b, c, hk, Nat.succ_eq_add_one] using
      prime_power_le_scaled_totient_sq (Nat.prime_of_mem_primeFactors hp) k
  calc
    q = ∏ p ∈ S, a p := ha.symm
    _ ≤ ∏ p ∈ S, c p * (b p)^2 := prod_le_prod hpoint
    _ = (∏ p ∈ S, c p) * q.totient ^ 2 := by rw [prod_mul_distrib, prod_pow, hb]
    _ ≤ _ := Nat.mul_le_mul_right _ hc

end GoldbachTotientSquare


end

/- GoldbachShortWindowScalarBudget -/
section

open Finset MeasureTheory Set
open scoped Interval
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachFourthMoment (phase phase_add)

namespace GoldbachShortWindowScalarBudget

private noncomputable def geometric (Z : ℕ) (u : ℝ) : ℂ :=
  ∑ j ∈ range Z, phase ((j : ℝ)*u)

private theorem norm_phase_one (u : ℝ) : ‖phase u‖ = 1 := by
  simp [phase, Complex.norm_exp]

private theorem norm_band_scalar (Z : ℕ) (κ : ℂ) (u : ℝ) :
    ‖GoldbachWindow.bandPoly Z (fun _ => κ) u‖ = ‖κ‖ * ‖geometric Z u‖ := by
  have hs : GoldbachWindow.bandPoly Z (fun _ => κ) u =
      (κ * phase (((Z : ℝ)+1)*u)) * geometric Z u := by
    rw [GoldbachWindow.bandPoly_eq_sum]
    calc
      _ = ∑ j ∈ range Z, κ * phase (((Z + 1 + j : ℕ) : ℝ)*u) := by
        symm
        apply sum_bij (fun j _ => Z + 1 + j)
        · intro j hj
          have h := Finset.mem_range.mp hj
          exact Finset.mem_Ioc.mpr (by omega)
        · intro a ha b hb hab
          omega
        · intro a ha
          have h := Finset.mem_Ioc.mp ha
          refine ⟨a - (Z+1), Finset.mem_range.mpr (by omega), by omega⟩
        · intro a ha
          rfl
      _ = _ := by
        unfold geometric
        rw [mul_sum]
        apply sum_congr rfl
        intro j hj
        push_cast
        rw [show ((Z : ℝ) + 1 + (j : ℝ)) * u =
          ((Z : ℝ)+1)*u + (j : ℝ)*u by ring, phase_add]
        ring
  rw [hs, norm_mul, norm_mul, norm_phase_one, mul_one]

private theorem shifted_geometric_parseval (Z : ℕ) (α : ℝ) :
    (∫ t in (0 : ℝ)..1, ‖geometric Z (t-α)‖^2) = (Z : ℝ) := by
  have he (t : ℝ) : geometric Z (t-α) =
      GoldbachWindow.poly Z (fun j => phase (-(j : ℝ)*α)) t := by
    unfold geometric GoldbachWindow.poly
    apply sum_congr rfl
    intro j hj
    rw [← phase_add]
    congr 1
    ring
  simp_rw [he]
  rw [GoldbachWindow.parseval]
  simp [norm_phase_one]

/-- The constant additive model contributes at most twice the band length
divided by the major-arc cutoff, uniformly over every subinterval. For small
denominators use the geometric tail and for large denominators use Parseval. -/
theorem masked_scalar_band_le {Q Z r a : ℕ} (hQ : 0 < Q) (hZ : 2*Q ≤ Z)
    (hr : 1 ≤ r) (ha : a ≤ r) (hc : a.Coprime r) {κ : ℂ}
    (hκ : ‖κ‖ ≤ 1/(r.totient : ℝ))
    {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) :
    (∫ t in l..u,
      (GoldbachBlockGeometry.arcs Q Z)ᶜ.indicator
        (fun v => ‖GoldbachWindow.bandPoly Z (fun _ => κ) (v-(a : ℝ)/r)‖^2) t)
      ≤ 2 * (Z : ℝ) / Q := by
  let α : ℝ := (a : ℝ)/r
  let W := (GoldbachBlockGeometry.arcs Q Z)ᶜ
  let f := fun t : ℝ => ‖geometric Z (t-α)‖^2
  have hf : Continuous f := by dsimp [f, geometric, phase]; fun_prop
  have hW : MeasurableSet W := (GoldbachEstermann.measurable_block_arcs Q Z).compl
  have hi : IntervalIntegrable (W.indicator f) volume 0 1 := by
    have h := hf.intervalIntegrable (μ := volume) 0 1
    exact ⟨h.1.indicator hW, h.2.indicator hW⟩
  have hic : IntervalIntegrable (W.indicator f) volume l u := by
    have h := hf.intervalIntegrable (μ := volume) l u
    exact ⟨h.1.indicator hW, h.2.indicator hW⟩
  have hnon (t : ℝ) : 0 ≤ W.indicator f t :=
    Set.indicator_nonneg (fun t _ => sq_nonneg _) _
  have hcell : (∫ t in l..u, W.indicator f t) ≤ ∫ t in (0:ℝ)..1, W.indicator f t :=
    intervalIntegral.integral_mono_interval hl hlu hu (Filter.Eventually.of_forall hnon) hi
  have hQp : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hZp : 0 < (Z : ℝ) := by exact_mod_cast (show 0 < Z by omega)
  have hrp : 0 < (r : ℝ) := by exact_mod_cast hr
  have hφ : 0 < (r.totient : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hr)
  have hφsq : (r : ℝ) ≤ 2 * (r.totient : ℝ)^2 := by
    exact_mod_cast GoldbachTotientSquare.le_two_mul_totient_sq hr
  have hcoef : ‖κ‖^2 ≤ 2/(r : ℝ) := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hκ 2
    refine hsq.trans ?_
    rw [div_pow, one_pow]
    exact (div_le_div_iff₀ (by positivity) hrp).mpr (by simpa using hφsq)
  have haeq (t : ℝ) :
      W.indicator (fun v => ‖GoldbachWindow.bandPoly Z (fun _ => κ) (v-α)‖^2) t =
        ‖κ‖^2 * W.indicator f t := by
    by_cases ht : t ∈ W
    · rw [indicator_of_mem ht, indicator_of_mem ht, norm_band_scalar, mul_pow]
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, mul_zero]
  change (∫ t in l..u, W.indicator (fun v => ‖GoldbachWindow.bandPoly Z (fun _ => κ) (v-α)‖^2) t) ≤ _
  simp_rw [haeq]
  rw [intervalIntegral.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hcell (sq_nonneg _)).trans ?_
  by_cases hrQ : r ≤ Q
  · let δ := GoldbachBlockGeometry.width Q Z r
    have hδ : 0 < δ := by dsimp [δ, GoldbachBlockGeometry.width]; positivity
    have hδ₂ : δ ≤ 1/2 := by
      have hZle : 2*(Q : ℝ) ≤ Z := by exact_mod_cast hZ
      have hu' : (Z : ℝ) ≤ (r : ℝ)*Z := by
        simpa using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ r by exact_mod_cast hr) hZp.le
      dsimp only [δ, GoldbachBlockGeometry.width]
      apply (div_le_iff₀ (mul_pos hrp hZp)).mpr
      linarith only [hZle, hu']
    have hcut (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (htW : t ∈ W) :
        δ ≤ |(t-α) - (round (t-α) : ℝ)| :=
      GoldbachShortWindowMinorGeometry.minor_arc_round_distance hr hrQ (by omega) ha hc ht htW
    have htail := GoldbachShortWindowGeometricTail.geometric_shifted_tail_l2 Z α δ hδ hδ₂ W hW hcut
    have htail' : (∫ t in (0:ℝ)..1, W.indicator f t) ≤ 1/(2*δ) := by
      simpa only [f, geometric, phase, mul_assoc] using htail
    calc
      _ ≤ ‖κ‖^2 * (1/(2*δ)) := mul_le_mul_of_nonneg_left htail' (sq_nonneg _)
      _ ≤ (2/(r : ℝ)) * (1/(2*δ)) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (Z : ℝ)/Q := by dsimp [δ, GoldbachBlockGeometry.width]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hQp.le
  · have htail : (∫ t in (0 : ℝ)..1, W.indicator f t) ≤ Z := by
      rw [← shifted_geometric_parseval Z α]
      exact intervalIntegral.integral_mono_on zero_le_one hi (hf.intervalIntegrable _ _)
        (fun t _ => Set.indicator_le_self' (fun _ _ => sq_nonneg _) t)
    have hQr : (Q : ℝ) ≤ r := by exact_mod_cast (le_of_lt (lt_of_not_ge hrQ))
    calc
      _ ≤ ‖κ‖^2 * (Z : ℝ) := mul_le_mul_of_nonneg_left htail (sq_nonneg _)
      _ ≤ (2/(r : ℝ)) * (Z : ℝ) := mul_le_mul_of_nonneg_right hcoef hZp.le
      _ = 2 * (Z : ℝ)/r := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hQp hQr

end GoldbachShortWindowScalarBudget


end

/- GoldbachSaffariVaughan -/
section

open MeasureTheory Set

namespace GoldbachSaffariVaughan

/-- The shifted term in the Saffari–Vaughan argument. Reduction to a multiplicative
window around `y + h` costs at most a factor of two in the β integral. -/
theorem shifted_window_integral_le {E : Type*} [SeminormedAddCommGroup E] (F : ℝ → E)
    {X h d y : ℝ} (hX : 0 < X) (hd : 0 < d) (hd1 : d ≤ 1) (hh : h = d * X)
    (hy : X ≤ y)
    (hint : IntervalIntegrable (fun γ : ℝ => ‖F ((1 + γ) * (y + h)) - F (y + h)‖ ^ 2)
      volume (d / 2) (3 * d)) :
    (∫ β in (2 * d)..(3 * d), ‖F ((1 + β) * y) - F (y + h)‖ ^ 2) ≤
      2 * ∫ γ in (d / 2)..(3 * d), ‖F ((1 + γ) * (y + h)) - F (y + h)‖ ^ 2 := by
  have hy0 : 0 < y := hX.trans_le hy
  have hh0 : 0 < h := by rw [hh]; positivity
  have hhX : h ≤ X := by
    rw [hh]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hd1 hX.le
  have hyh : 0 < y + h := add_pos hy0 hh0
  let c := y / (y + h)
  let e := h / (y + h)
  let G (γ : ℝ) := ‖F ((1 + γ) * (y + h)) - F (y + h)‖ ^ 2
  have hc : 0 < c := div_pos hy0 hyh
  have hc1 : c ≤ 1 := (div_le_one hyh).mpr (by linarith)
  have hinv : c⁻¹ ≤ 2 := by
    dsimp only [c]
    rw [inv_div]
    exact (div_le_iff₀ hy0).mpr (by linarith)
  have hlo : d / 2 ≤ c * (2 * d) - e := by
    dsimp only [c, e]
    rw [show y / (y + h) * (2 * d) - h / (y + h) = (2 * d * y - h) / (y + h) by ring]
    apply (le_div_iff₀ hyh).mpr
    have hnonneg : 0 ≤ d * (3 * y - 2 * X - h) := mul_nonneg hd.le (by linarith)
    nlinarith only [hnonneg, hh]
  have hhi : c * (3 * d) - e ≤ 3 * d := by
    have he : 0 ≤ e := div_nonneg hh0.le hyh.le
    have hmul := mul_le_mul_of_nonneg_right hc1 (show 0 ≤ 3 * d by positivity)
    linarith
  have hmid : c * (2 * d) - e ≤ c * (3 * d) - e := by
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left (by linarith) hc.le) _
  have harg (β : ℝ) : (1 + (c * β - e)) * (y + h) = (1 + β) * y := by
    dsimp only [c, e]
    field_simp [hyh.ne']; ring
  have hcIntegral :
      (∫ β in (2 * d)..(3 * d), ‖F ((1 + β) * y) - F (y + h)‖ ^ 2) =
      ∫ β in (2 * d)..(3 * d), G (c * β - e) := by
    apply intervalIntegral.integral_congr
    intro β _
    simp only [G, harg β]
  rw [hcIntegral, intervalIntegral.integral_comp_mul_sub G hc.ne' e, smul_eq_mul]
  have hfull_nonneg : 0 ≤ ∫ γ in (d / 2)..(3 * d), G γ :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hc.le)).trans
    (mul_le_mul_of_nonneg_right hinv hfull_nonneg)
  exact intervalIntegral.integral_mono_interval hlo hmid hhi
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) hint

section Integrability

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- A primitive may be discontinuous, but it is bounded on compact sets. -/
def NormBoundedOnCompacts (F : ℝ → E) : Prop :=
  ∀ K : Set ℝ, IsCompact K → ∃ C : ℝ, ∀ x ∈ K, ‖F x‖ ≤ C

private theorem integrableOn_sq_norm_sub_comp {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [T2Space α] [BorelSpace α] {μ : Measure α}
    [IsFiniteMeasureOnCompacts μ] {F : ℝ → E} (hF : Measurable F)
    (hb : NormBoundedOnCompacts F) {g k : α → ℝ} (hg : Continuous g) (hk : Continuous k)
    {s : Set α} (hs : IsCompact s) :
    IntegrableOn (fun x => ‖F (g x) - F (k x)‖ ^ 2) s μ := by
  obtain ⟨M, hM⟩ := hb (g '' s) (hs.image hg)
  obtain ⟨N, hN⟩ := hb (k '' s) (hs.image hk)
  have : IsFiniteMeasure (μ.restrict s) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hs.measure_lt_top⟩
  have hMbl : Measurable (fun x => ‖F (g x) - F (k x)‖ ^ 2) := by
    exact (((hF.comp hg.measurable).sub (hF.comp hk.measurable)).norm).pow_const 2
  refine (integrable_const ((M + N) ^ 2)).mono' hMbl.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
  exact add_le_add (hM _ (mem_image_of_mem _ hx)) (hN _ (mem_image_of_mem _ hx))

private theorem intervalIntegrable_sq_norm_sub_comp {F : ℝ → E} (hF : Measurable F)
    (hb : NormBoundedOnCompacts F) {g k : ℝ → ℝ} (hg : Continuous g) (hk : Continuous k)
    (a b : ℝ) : IntervalIntegrable (fun x => ‖F (g x) - F (k x)‖ ^ 2) volume a b := by
  rw [intervalIntegrable_iff]
  exact (integrableOn_sq_norm_sub_comp hF hb hg hk isCompact_uIcc).mono_set uIoc_subset_uIcc

private theorem integrableOn_sq_norm_sub_comp_rect {F : ℝ → E} (hF : Measurable F)
    (hb : NormBoundedOnCompacts F) {g k : ℝ × ℝ → ℝ} (hg : Continuous g) (hk : Continuous k)
    (a b c e : ℝ) :
    IntegrableOn (fun u => ‖F (g u) - F (k u)‖ ^ 2) (uIoc a b ×ˢ uIoc c e) :=
  (integrableOn_sq_norm_sub_comp hF hb hg hk (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

private theorem intervalIntegrable_outer_of_joint {F : ℝ → ℝ → ℝ} {a b c e : ℝ}
    (hab : a ≤ b) (hce : c ≤ e) (h : IntegrableOn F.uncurry (uIoc a b ×ˢ uIoc c e)) :
    IntervalIntegrable (fun x => ∫ y in c..e, F x y) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have h' : Integrable F.uncurry ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c e))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    simpa only [uIoc_of_le hab, uIoc_of_le hce, IntegrableOn] using h
  simpa only [intervalIntegral.integral_of_le hce, IntegrableOn, Function.uncurry] using h'.integral_prod_left

set_option maxHeartbeats 700000 in
/-- Saffari–Vaughan transfer from a uniform multiplicative-window square integral
on `[X, 3X]` to a fixed-length square integral on `[X, 2X]`. -/
theorem additive_window_integral_le {F : ℝ → E} (hF : Measurable F)
    (hbounded : NormBoundedOnCompacts F) {X h d B : ℝ}
    (hX : 0 < X) (hd : 0 < d) (hd1 : d ≤ 1) (hh : h = d * X)
    (hEnergy : ∀ γ ∈ Icc (d / 2) (3 * d),
      (∫ x in X..(3 * X), ‖F ((1 + γ) * x) - F x‖ ^ 2) ≤ B) :
    (∫ x in X..(2 * X), ‖F (x + h) - F x‖ ^ 2) ≤ 12 * B := by
  let A (x : ℝ) := ‖F (x + h) - F x‖ ^ 2
  let M (x γ : ℝ) := ‖F ((1 + γ) * x) - F x‖ ^ 2
  let S (x β : ℝ) := ‖F ((1 + β) * x) - F (x + h)‖ ^ 2
  change (∫ x in X..(2 * X), A x) ≤ 12 * B
  change ∀ γ ∈ Icc (d / 2) (3 * d), (∫ x in X..(3 * X), M x γ) ≤ B at hEnergy
  have hX2 : X ≤ 2 * X := by linarith
  have hX23 : 2 * X ≤ 3 * X := by linarith
  have hX3 : X ≤ 3 * X := hX2.trans hX23
  have hb : 2 * d ≤ 3 * d := by linarith
  have hg : d / 2 ≤ 3 * d := by linarith
  have hh0 : 0 ≤ h := by rw [hh]; positivity
  have hhX : h ≤ X := by
    rw [hh]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hd1 hX.le
  have hAint : IntervalIntegrable A volume X (2 * X) :=
    intervalIntegrable_sq_norm_sub_comp hF hbounded (by fun_prop) (by fun_prop) _ _
  have hMslice (x : ℝ) : IntervalIntegrable (M x) volume (2 * d) (3 * d) :=
    intervalIntegrable_sq_norm_sub_comp hF hbounded (by fun_prop) (by fun_prop) _ _
  have hSslice (x : ℝ) : IntervalIntegrable (S x) volume (2 * d) (3 * d) :=
    intervalIntegrable_sq_norm_sub_comp hF hbounded (by fun_prop) (by fun_prop) _ _
  have hMwide (x : ℝ) : IntervalIntegrable (M x) volume (d / 2) (3 * d) :=
    intervalIntegrable_sq_norm_sub_comp hF hbounded (by fun_prop) (by fun_prop) _ _
  have hMxwide (γ : ℝ) : IntervalIntegrable (fun x => M x γ) volume X (3 * X) :=
    intervalIntegrable_sq_norm_sub_comp hF hbounded (by fun_prop) (by fun_prop) _ _
  have hMjoint (a b c e : ℝ) : IntegrableOn M.uncurry (uIoc a b ×ˢ uIoc c e) :=
    integrableOn_sq_norm_sub_comp_rect hF hbounded
      (g := fun u => (1 + u.2) * u.1) (k := Prod.fst) (by fun_prop) (by fun_prop) _ _ _ _
  have hMsjoint (a b c e : ℝ) :
      IntegrableOn (Function.uncurry (fun γ x => M x γ)) (uIoc a b ×ˢ uIoc c e) :=
    integrableOn_sq_norm_sub_comp_rect hF hbounded
      (g := fun u => (1 + u.1) * u.2) (k := Prod.snd) (by fun_prop) (by fun_prop) _ _ _ _
  have hSjoint : IntegrableOn S.uncurry (uIoc X (2 * X) ×ˢ uIoc (2 * d) (3 * d)) :=
    integrableOn_sq_norm_sub_comp_rect hF hbounded
      (g := fun u => (1 + u.2) * u.1) (k := fun u => u.1 + h) (by fun_prop) (by fun_prop) _ _ _ _
  have hShiftJoint : IntegrableOn (Function.uncurry (fun x γ => M (x + h) γ))
      (uIoc X (2 * X) ×ˢ uIoc (d / 2) (3 * d)) :=
    integrableOn_sq_norm_sub_comp_rect hF hbounded
      (g := fun u => (1 + u.2) * (u.1 + h)) (k := fun u => u.1 + h)
      (by fun_prop) (by fun_prop) _ _ _ _
  have hMouter := intervalIntegrable_outer_of_joint hX2 hb (hMjoint X (2 * X) (2 * d) (3 * d))
  have hSouter := intervalIntegrable_outer_of_joint hX2 hb hSjoint
  have hWouter := intervalIntegrable_outer_of_joint hX3 hg (hMjoint X (3 * X) (d / 2) (3 * d))
  have hMouterSwap :=
    intervalIntegrable_outer_of_joint hb hX2 (hMsjoint (2 * d) (3 * d) X (2 * X))
  have hWouterSwap :=
    intervalIntegrable_outer_of_joint hg hX3 (hMsjoint (d / 2) (3 * d) X (3 * X))
  have hShiftOuter := intervalIntegrable_outer_of_joint hX2 hg hShiftJoint
  have hFirst : (∫ x in X..(2 * X), ∫ β in (2 * d)..(3 * d), M x β) ≤ d * B := by
    rw [intervalIntegral_intervalIntegral_swap (hMjoint X (2 * X) (2 * d) (3 * d))]
    calc
      _ ≤ ∫ β in (2 * d)..(3 * d), B := by
        apply intervalIntegral.integral_mono_on hb hMouterSwap intervalIntegrable_const
        intro β hβ
        have hβ' : β ∈ Icc (d / 2) (3 * d) := ⟨by linarith [hβ.1], hβ.2⟩
        apply le_trans _ (hEnergy β hβ')
        exact intervalIntegral.integral_mono_interval le_rfl hX2 hX23
          (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hMxwide β)
      _ = d * B := by simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hSecond : (∫ x in X..(2 * X), ∫ β in (2 * d)..(3 * d), S x β) ≤ 5 * d * B := by
    calc
      _ ≤ ∫ x in X..(2 * X), 2 * (∫ γ in (d / 2)..(3 * d), M (x + h) γ) := by
        apply intervalIntegral.integral_mono_on hX2 hSouter (hShiftOuter.const_mul 2)
        intro x hx
        exact shifted_window_integral_le F hX hd hd1 hh hx.1 (hMwide (x + h))
      _ = 2 * ∫ x in (X + h)..(2 * X + h), ∫ γ in (d / 2)..(3 * d), M x γ := by
        rw [intervalIntegral.integral_const_mul]
        exact congrArg (fun r : ℝ => 2 * r)
          (intervalIntegral.integral_comp_add_right (a := X) (b := 2 * X)
            (fun z : ℝ => ∫ γ in (d / 2)..(3 * d), M z γ) h)
      _ ≤ 2 * ∫ x in X..(3 * X), ∫ γ in (d / 2)..(3 * d), M x γ := by
        have hz : 0 ≤ᵐ[volume.restrict (Ioc X (3 * X))]
            (fun x : ℝ => ∫ γ in (d / 2)..(3 * d), M x γ) :=
          Filter.Eventually.of_forall fun _ =>
            intervalIntegral.integral_nonneg hg (fun _ _ => sq_nonneg _)
        have hsub := intervalIntegral.integral_mono_interval (a := X + h) (b := 2 * X + h)
          (by linarith only [hh0] : X ≤ X + h) (by linarith only [hX2] : X + h ≤ 2 * X + h)
          (by linarith only [hhX] : 2 * X + h ≤ 3 * X) hz hWouter
        exact mul_le_mul_of_nonneg_left hsub (by norm_num : (0 : ℝ) ≤ 2)
      _ = 2 * ∫ γ in (d / 2)..(3 * d), ∫ x in X..(3 * X), M x γ := by
        rw [intervalIntegral_intervalIntegral_swap (hMjoint X (3 * X) (d / 2) (3 * d))]
      _ ≤ 2 * ∫ γ in (d / 2)..(3 * d), B := by
        exact mul_le_mul_of_nonneg_left
          (intervalIntegral.integral_mono_on hg hWouterSwap intervalIntegrable_const hEnergy)
          (by norm_num : (0 : ℝ) ≤ 2)
      _ = 5 * d * B := by simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hPointwise (x β : ℝ) : A x ≤ 2 * (M x β + S x β) := by
    dsimp only [A, M, S]
    have heq : (F ((1 + β) * x) - F x) - (F ((1 + β) * x) - F (x + h)) =
        F (x + h) - F x := by abel
    have hnorm := norm_sub_le (F ((1 + β) * x) - F x) (F ((1 + β) * x) - F (x + h))
    rw [heq] at hnorm
    apply (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    nlinarith only [sq_nonneg (‖F ((1 + β) * x) - F x‖ - ‖F ((1 + β) * x) - F (x + h)‖)]
  have hAt (x : ℝ) : d * A x ≤
      2 * (∫ β in (2 * d)..(3 * d), M x β) + 2 * (∫ β in (2 * d)..(3 * d), S x β) := by
    calc
      _ = ∫ β in (2 * d)..(3 * d), A x := by
        simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ β in (2 * d)..(3 * d), 2 * (M x β + S x β) :=
        intervalIntegral.integral_mono hb intervalIntegrable_const
          (((hMslice x).add (hSslice x)).const_mul 2) (hPointwise x)
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hMslice x) (hSslice x)]
        ring
  apply (mul_le_mul_iff_right₀ hd).mp
  calc
    d * (∫ x in X..(2 * X), A x) = ∫ x in X..(2 * X), d * A x :=
      (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ ∫ x in X..(2 * X),
        2 * (∫ β in (2 * d)..(3 * d), M x β) + 2 * (∫ β in (2 * d)..(3 * d), S x β) :=
      intervalIntegral.integral_mono hX2 (hAint.const_mul d)
        ((hMouter.const_mul 2).add (hSouter.const_mul 2)) hAt
    _ = 2 * (∫ x in X..(2 * X), ∫ β in (2 * d)..(3 * d), M x β) +
         2 * (∫ x in X..(2 * X), ∫ β in (2 * d)..(3 * d), S x β) := by
      rw [intervalIntegral.integral_add (hMouter.const_mul 2) (hSouter.const_mul 2)]
      simp only [intervalIntegral.integral_const_mul]
    _ ≤ d * (12 * B) := by linarith only [hFirst, hSecond]
end Integrability
end GoldbachSaffariVaughan








end

/- GoldbachDirichletPrefix -/
section

open Finset MeasureTheory Set
open scoped BigOperators

namespace GoldbachDirichletPrefix

noncomputable def weight {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)

noncomputable def rawPrefix {q : ℕ} (χ : DirichletCharacter ℂ q) (y : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (⌊y⌋₊ + 1), weight χ n

/-- The twisted Mangoldt initial sum, centered by the main term at modulus one. -/
noncomputable def centeredPrefix {q : ℕ} (χ : DirichletCharacter ℂ q) (y : ℝ) : ℂ :=
  rawPrefix χ y - if q = 1 then (y : ℂ) else 0

/-- The centered twisted initial sum is a measurable, compact-locally bounded primitive. -/
theorem measurable_centeredPrefix {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Measurable (centeredPrefix χ) := by
  have hraw : Measurable (rawPrefix χ) :=
    (measurable_of_countable (fun m : ℕ => ∑ n ∈ Finset.range (m + 1), weight χ n)).comp
      Nat.measurable_floor
  have hcenter : Measurable (fun y : ℝ => if q = 1 then (y : ℂ) else 0) := by
    by_cases h : q = 1
    · simpa only [h, ite_true] using Complex.continuous_ofReal.measurable
    · simp [h]
  exact hraw.sub hcenter

theorem normBoundedOnCompacts_centeredPrefix {q : ℕ} (χ : DirichletCharacter ℂ q) :
    GoldbachSaffariVaughan.NormBoundedOnCompacts (centeredPrefix χ) := by
  intro s hs
  obtain ⟨R, hR⟩ := (hs.image continuous_abs).bddAbove
  let U := max R 0
  let S := Finset.range (⌊U⌋₊ + 1)
  refine ⟨(∑ n ∈ S, ‖weight χ n‖) + U, ?_⟩
  intro y hy
  have hyAbs : |y| ≤ U := (hR (Set.mem_image_of_mem abs hy)).trans (le_max_left _ _)
  have hyLe : y ≤ U := (le_abs_self y).trans hyAbs
  have hsub : Finset.range (⌊y⌋₊ + 1) ⊆ S :=
    Finset.range_mono (Nat.add_le_add_right (Nat.floor_mono hyLe) 1)
  have hraw : ‖rawPrefix χ y‖ ≤ ∑ n ∈ S, ‖weight χ n‖ := by
    unfold rawPrefix
    exact (norm_sum_le _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => norm_nonneg _))
  have hcenter : ‖if q = 1 then (y : ℂ) else 0‖ ≤ U := by
    by_cases h : q = 1
    · simpa only [ite_eq_left h, Complex.norm_real, Real.norm_eq_abs] using hyAbs
    · simp only [ite_eq_right h, norm_zero]; exact le_max_right _ _
  exact (norm_sub_le _ _).trans (add_le_add hraw hcenter)

/-- The difference of two uncentered prefixes is the sharp twisted Mangoldt window. -/
theorem rawPrefix_sub {q : ℕ} (χ : DirichletCharacter ℂ q) {y z : ℝ} (h : y ≤ z) :
    rawPrefix χ z - rawPrefix χ y = ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊z⌋₊, weight χ n := by
  have hsub : Finset.range (⌊y⌋₊ + 1) ⊆ Finset.range (⌊z⌋₊ + 1) :=
    Finset.range_mono (Nat.add_le_add_right (Nat.floor_mono h) 1)
  have hIoc : Finset.range (⌊z⌋₊ + 1) \ Finset.range (⌊y⌋₊ + 1) =
      Finset.Ioc ⌊y⌋₊ ⌊z⌋₊ := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ioc]
    omega
  have hs := Finset.sum_sdiff hsub (f := weight χ)
  rw [hIoc] at hs
  exact (eq_sub_of_add_eq hs).symm

/-- The difference of centered prefixes is the sharp twisted window minus its main term. -/
theorem centeredPrefix_sub {q : ℕ} (χ : DirichletCharacter ℂ q) {y z : ℝ} (h : y ≤ z) :
    centeredPrefix χ z - centeredPrefix χ y =
      (∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊z⌋₊, weight χ n) -
        (if q = 1 then ((z - y : ℝ) : ℂ) else 0) := by
  rw [← rawPrefix_sub χ h]
  unfold centeredPrefix
  by_cases hq : q = 1
  · simp only [ite_eq_left hq, Complex.ofReal_sub]
    ring
  · simp [hq]

end GoldbachDirichletPrefix


end

/- GoldbachDirichletPoissonRow -/
section

open Finset

namespace GoldbachDensityProgression

/-- The Poisson row over any finite set of primitive Dirichlet zeros has a
logarithmic bound uniform in the conductor, the center and the height cutoff. -/
theorem primitive_character_poisson_row :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → (∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1 / 2) →
      ∀ (Z : Finset ℂ), (∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0) →
      ∀ t : ℝ,
        (∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ) * (4 / (4 + (t - z.im)^2))) ≤
          C * (1 + Real.log ((q : ℝ) * (2 + |t|))) := by
  classical
  let A : ℝ := 10 / Real.log (23 / 22)
  let p (j : ℕ) : ℝ := ((j : ℝ) + 1) ^ (-(3/2 : ℝ))
  have hA : 0 < A := div_pos (by norm_num) (Real.log_pos (by norm_num))
  have hp (j : ℕ) : 0 ≤ p j := Real.rpow_nonneg (by positivity) _
  have hpSum : Summable p := by
    simpa only [p, Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.mpr (by norm_num : -(3/2 : ℝ) < -1))
  have hpTotal : 0 ≤ ∑' j, p j := tsum_nonneg hp
  refine ⟨1 + 48 * A * (∑' j, p j), by positivity, ?_⟩
  intro q _ χ hχ hGRH Z hZ t
  let L : ℝ := 1 + Real.log ((q : ℝ) * (2 + |t|))
  let w (z : ℂ) : ℝ := analyticOrderNatAt χ.LFunction z
  let displacement (z : ℂ) := z.im - t
  let level (z : ℂ) := ⌊|displacement z|⌋₊
  let shell (j : ℕ) := Z.filter (fun z => level z = j)
  let J := Z.sup level + 1
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from q.pos_of_neZero)
  have hcast (j : ℕ) : |(j : ℝ)| = (j : ℝ) := abs_of_nonneg (Nat.cast_nonneg j)
  have hL : 1 ≤ L := by
    dsimp only [L]
    have hbase : (1 : ℝ) ≤ 2 + |t| := by linarith only [abs_nonneg t]
    have h := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq hbase)
    linarith
  have hmaps (z : ℂ) (hz : z ∈ Z) : level z ∈ Finset.range J :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hz))
  have hloc {j : ℕ} {z : ℂ} (hz : z ∈ shell j) :
      z ∈ Z ∧ (j : ℝ) ≤ |displacement z| ∧ |displacement z| < (j : ℝ) + 1 := by
    obtain ⟨hzZ, hj⟩ := Finset.mem_filter.mp hz
    rw [← hj]
    exact ⟨hzZ, Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _⟩
  have hlog (j : ℕ) (u : ℝ) (hu : |u| ≤ |t| + j) :
      Real.log ((q : ℝ) * (2 + |u|)) ≤ 3 * L * Real.sqrt ((j : ℝ) + 1) := by
    let m : ℝ := (j : ℝ) + 1
    have hm : 1 ≤ m := le_add_of_nonneg_left (Nat.cast_nonneg j)
    have hmpos : 0 < m := by linarith
    have hs : 1 ≤ Real.sqrt m := Real.one_le_sqrt.mpr hm
    have ha : 0 < (q : ℝ) * (2 + |t|) := by positivity
    have hsize : 2 + |u| ≤ (2 + |t|) * m := by
      dsimp only [m]
      nlinarith only [hu, mul_nonneg (abs_nonneg t) (Nat.cast_nonneg j), Nat.cast_nonneg (α := ℝ) j]
    have hlogm : Real.log m ≤ 2 * Real.sqrt m := by
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hmpos)
      rw [Real.log_sqrt hmpos.le] at h
      linarith
    change _ ≤ 3 * L * Real.sqrt m
    calc
      _ ≤ Real.log (((q : ℝ) * (2 + |t|)) * m) := by
        apply Real.log_le_log (by positivity)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hsize (by positivity)
      _ = Real.log ((q : ℝ) * (2 + |t|)) + Real.log m := Real.log_mul ha.ne' hmpos.ne'
      _ ≤ 3 * L * Real.sqrt m := by
        have hlow := mul_nonneg (show 0 ≤ L - 1 by linarith) (Real.sqrt_nonneg m)
        have hmid := mul_nonneg (show 0 ≤ L by linarith) (show 0 ≤ Real.sqrt m - 1 by linarith)
        dsimp only [L] at *
        nlinarith only [hlow, hmid, hlogm]
  have hcount (j : ℕ) : (∑ z ∈ shell j, w z) ≤ 6 * A * L * Real.sqrt ((j : ℝ) + 1) := by
    have hpart (B : Finset ℂ) (u : ℝ) (hu : |u| ≤ |t| + j)
        (hB : ∀ z ∈ B, z ∈ Z ∧ |z.im - u| ≤ 1) :
        (∑ z ∈ B, w z) ≤ A * (3 * L * Real.sqrt ((j : ℝ) + 1)) := by
      apply (primitive_character_window_count χ hχ u B hGRH ?_).trans
        (mul_le_mul_of_nonneg_left (hlog j u hu) hA.le)
      intro z hz
      exact ⟨(hZ z (hB z hz).1).1, (hZ z (hB z hz).1).2.1,
        (hZ z (hB z hz).1).2.2, (hB z hz).2⟩
    have hp' := hpart ((shell j).filter (fun z => 0 ≤ displacement z)) (t + j)
      (by simpa only [hcast] using abs_add_le t (j : ℝ)) (by
        intro z hz
        obtain ⟨hzS, hsign⟩ := Finset.mem_filter.mp hz
        obtain ⟨hzZ, hlo, hhi⟩ := hloc hzS
        rw [abs_of_nonneg hsign] at hlo hhi
        exact ⟨hzZ, abs_le.mpr ⟨by dsimp [displacement] at *; linarith,
          by dsimp [displacement] at *; linarith⟩⟩)
    have hn' := hpart ((shell j).filter (fun z => ¬0 ≤ displacement z)) (t - j)
      (by simpa only [sub_eq_add_neg, abs_neg, hcast] using
        abs_add_le t (-(j : ℝ))) (by
        intro z hz
        obtain ⟨hzS, hsign⟩ := Finset.mem_filter.mp hz
        obtain ⟨hzZ, hlo, hhi⟩ := hloc hzS
        rw [abs_of_neg (lt_of_not_ge hsign)] at hlo hhi
        exact ⟨hzZ, abs_le.mpr ⟨by dsimp [displacement] at *; linarith,
          by dsimp [displacement] at *; linarith⟩⟩)
    rw [← Finset.sum_filter_add_sum_filter_not (shell j) (fun z => 0 ≤ displacement z) w]
    nlinarith only [hp', hn']
  have hbin (j : ℕ) :
      (∑ z ∈ shell j, w z * (4 / (4 + (t - z.im)^2))) ≤ (48 * A * L) * p j := by
    let m : ℝ := (j : ℝ) + 1
    have hm : 0 < m := by dsimp [m]; positivity
    have hkernel (z : ℂ) (hz : z ∈ shell j) : 4 / (4 + (t - z.im)^2) ≤ 8 / m^2 := by
      have hj := (hloc hz).2.1
      have hjAbs : (j : ℝ) ≤ |t - z.im| := by simpa only [displacement, abs_sub_comm] using hj
      have hsq : (j : ℝ)^2 ≤ (t - z.im)^2 := calc
        _ ≤ |t - z.im| ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hjAbs 2
        _ = _ := sq_abs _
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      dsimp only [m]
      nlinarith only [hsq, sq_nonneg ((j : ℝ) - 1)]
    calc
      _ ≤ ∑ z ∈ shell j, w z * (8 / m^2) := by
        exact Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hkernel z hz) (Nat.cast_nonneg _)
      _ = (∑ z ∈ shell j, w z) * (8 / m^2) := (Finset.sum_mul ..).symm
      _ ≤ (6 * A * L * Real.sqrt m) * (8 / m^2) :=
        mul_le_mul_of_nonneg_right (hcount j) (by positivity)
      _ = (48 * A * L) * p j := by
        have he : Real.sqrt m / m^2 = p j := by
          change Real.sqrt m / m^2 = m ^ (-(3/2 : ℝ))
          rw [Real.sqrt_eq_rpow, show m^2 = m ^ (2:ℝ) by exact (Real.rpow_natCast m 2).symm,
            ← Real.rpow_sub hm]
          congr 1
          norm_num
        rw [← he]
        ring
  calc
    _ = ∑ j ∈ Finset.range J, ∑ z ∈ shell j, w z * (4 / (4 + (t - z.im)^2)) :=
      (Finset.sum_fiberwise_of_maps_to hmaps (fun z => w z * (4 / (4 + (t - z.im)^2)))).symm
    _ ≤ ∑ j ∈ Finset.range J, (48 * A * L) * p j :=
      Finset.sum_le_sum fun j _ => hbin j
    _ = (48 * A * L) * ∑ j ∈ Finset.range J, p j := (Finset.mul_sum ..).symm
    _ ≤ (48 * A * L) * ∑' j, p j :=
      mul_le_mul_of_nonneg_left (hpSum.sum_le_tsum _ (fun j _ => hp j)) (by positivity)
    _ ≤ (1 + 48 * A * (∑' j, p j)) * L := by
      linarith only [hL]

end GoldbachDensityProgression
end

/- GoldbachDirichletZeroMoment -/
section

open Finset MeasureTheory
open scoped Interval

namespace GoldbachDensityProgression

/-- Cumulative Poisson mass, with multiplicity in both zero indices. -/
theorem primitive_character_cumulative_poisson_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → (∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1 / 2) →
      ∀ (Z : Finset ℂ), (∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0) →
      ∀ R : ℝ, 0 ≤ R →
      (∑ z ∈ Z.filter (fun z => |z.im| ≤ R), (analyticOrderNatAt χ.LFunction z : ℝ) *
        (∑ v ∈ Z, (analyticOrderNatAt χ.LFunction v : ℝ) * (4 / (4 + (z.im - v.im)^2)))) ≤
        C * (R + 1) * (1 + Real.log ((q : ℝ) * (2 + R)))^2 := by
  classical
  obtain ⟨C, hC, hrow⟩ := primitive_character_poisson_row
  let A : ℝ := 10 / Real.log (23 / 22)
  have hA : 0 < A := div_pos (by norm_num) (Real.log_pos (by norm_num))
  refine ⟨2 * A * C, by positivity, ?_⟩
  intro q _ χ hχ hGRH Z hZ R hR
  let S := Z.filter (fun z => |z.im| ≤ R)
  let m (z : ℂ) : ℝ := analyticOrderNatAt χ.LFunction z
  let L : ℝ := 1 + Real.log ((q : ℝ) * (2 + R))
  let K := ⌊2 * R⌋₊ + 1
  let bin (z : ℂ) := ⌊z.im + R⌋₊
  let slab (j : ℕ) := S.filter (fun z => bin z = j)
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from q.pos_of_neZero)
  have hL : 0 ≤ L := by
    have hprod := one_le_mul_of_one_le_of_one_le hq (show 1 ≤ (2 : ℝ) + R by linarith)
    exact add_nonneg (by norm_num) (Real.log_nonneg hprod)
  have hK : (K : ℝ) ≤ 2 * (R+1) := by
    dsimp only [K]
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [Nat.floor_le (show 0 ≤ 2*R by positivity)]
  have hloc {z : ℂ} (hz : z ∈ S) : z ∈ Z ∧ -R ≤ z.im ∧ z.im ≤ R := by
    obtain ⟨hin, hb⟩ := mem_filter.mp hz
    exact ⟨hin, (abs_le.mp hb).1, (abs_le.mp hb).2⟩
  have hmaps (z : ℂ) (hz : z ∈ S) : bin z ∈ range K := by
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.floor_mono (by linarith only [(hloc hz).2.2] : z.im + R ≤ 2*R))
  have hslab (j : ℕ) (hj : j ∈ range K) : (∑ z ∈ slab j, m z) ≤ A * L := by
    let t := -R + (j : ℝ)
    have hJ : (j : ℝ) ≤ 2 * R :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hj))).trans (Nat.floor_le (by positivity))
    have ht : |t| ≤ R := by
      apply abs_le.mpr
      dsimp [t]
      constructor <;> linarith only [hJ, Nat.cast_nonneg (α := ℝ) j]
    have hS (z : ℂ) (hz : z ∈ slab j) :
        0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 ∧ |z.im - t| ≤ 1 := by
      obtain ⟨hzS, hb⟩ := mem_filter.mp hz
      obtain ⟨hzZ, hlo, _⟩ := hloc hzS
      obtain ⟨hr₀, hr₁, hzero⟩ := hZ z hzZ
      have hlo' : (bin z : ℝ) ≤ z.im + R := Nat.floor_le (by linarith only [hlo])
      have hhi' : z.im + R < (bin z : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [hb] at hlo' hhi'
      refine ⟨hr₀, hr₁, hzero, abs_le.mpr ⟨?_, ?_⟩⟩ <;> dsimp [t] <;>
        linarith only [hlo', hhi']
    have harg : (q : ℝ) * (2 + |t|) ≤ (q : ℝ) * (2 + R) := by gcongr
    have hlog := Real.log_le_log (by positivity : 0 < (q : ℝ) * (2 + |t|)) harg
    exact (primitive_character_window_count χ hχ t (slab j) hGRH hS).trans
      (mul_le_mul_of_nonneg_left (by dsimp [L]; linarith only [hlog]) hA.le)
  have hmass : (∑ z ∈ S, m z) ≤ 2 * (R+1) * (A * L) := by
    calc
      _ = ∑ j ∈ range K, ∑ z ∈ slab j, m z := (sum_fiberwise_of_maps_to hmaps m).symm
      _ ≤ ∑ _j ∈ range K, A * L := sum_le_sum hslab
      _ = (K : ℝ) * (A * L) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (mul_nonneg hA.le hL)
  have hrowOn (z : ℂ) (hz : z ∈ S) :
      (∑ v ∈ Z, m v * (4 / (4 + (z.im - v.im)^2))) ≤ C * L := by
    apply (hrow q χ hχ hGRH Z hZ z.im).trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    dsimp only [L]
    have habs := (mem_filter.mp hz).2
    gcongr
  calc
    _ ≤ ∑ z ∈ S, m z * (C * L) := by
      exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hrowOn z hz) (Nat.cast_nonneg _)
    _ = (∑ z ∈ S, m z) * (C * L) := (sum_mul ..).symm
    _ ≤ (2 * (R+1) * (A * L)) * (C * L) :=
      mul_le_mul_of_nonneg_right hmass (mul_nonneg hC.le hL)
    _ = _ := by dsimp only [L]; ring

/-- Finite critical-zero polynomials with short-interval coefficients have a
second-moment bound uniform in the conductor and in the selected zero set. -/
theorem primitive_character_zero_increment_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → (∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1 / 2) →
      ∀ (Z : Finset ℂ), (∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0) →
      ∀ x δ B : ℝ, 1 ≤ x → 0 < δ → δ ≤ 1 → 0 ≤ B → ∀ a : ℂ → ℂ,
      (∀ z ∈ Z, ‖a z‖ ≤ B * GoldbachShortInterval.zeroIncrementMajorant δ z.im) →
      (∫ y : ℝ in 1..x,
        ‖∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℂ) * (a z * (y : ℂ)^z)‖^2) ≤
        C * B^2 * δ * x^2 * (1 + Real.log ((q : ℝ) * (2 + 2.0001/δ)))^2 := by
  classical
  obtain ⟨C, hC, hc⟩ := primitive_character_cumulative_poisson_mass
  refine ⟨500 * C, by positivity, ?_⟩
  intro q _ χ hχ hGRH Z hZ x δ B hx hδ hδ₁ hB a ha
  let m (z : ℂ) := analyticOrderNatAt χ.LFunction z
  let S : Finset ((_:ℂ) × ℕ) := Z.sigma (fun z => range (m z))
  let γ (i : (_:ℂ) × ℕ) : ℝ := i.1.im
  let w (i : (_:ℂ) × ℕ) : ℝ := ∑ j ∈ S, 4 / (4 + (γ i - γ j)^2)
  let T := (2.0001 : ℝ) / δ
  let L := 1 + Real.log ((q : ℝ) * (2 + T))
  let R (k : ℕ) := (2 : ℝ)^(k+1) * T
  let D := 64 * C * T * L^2
  let P (k : ℕ) := D * (25/8 : ℝ)^k
  have hT : 0 < T := by dsimp [T]; positivity
  have hT₁ : 1 ≤ T := (le_div_iff₀ hδ).mpr (by linarith only [hδ₁])
  have hscale : δ * T = 2.0001 := by dsimp [T]; field_simp
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from q.pos_of_neZero)
  have hL : 1 ≤ L := by
    have h := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq
      (show 1 ≤ (2 : ℝ) + T by linarith only [hT]))
    exact le_add_of_nonneg_right h
  have hw (i : (_:ℂ) × ℕ) : 0 ≤ w i := by dsimp [w]; positivity
  have hrowEq (i : (_:ℂ) × ℕ) :
      w i = ∑ v ∈ Z, (m v : ℝ) * (4 / (4 + (γ i - v.im)^2)) := by
    simp [w, S, γ, Finset.sum_sigma, nsmul_eq_mul]
  have hcᵣ (U : ℝ) (hU : 0 ≤ U) :
      (∑ i ∈ S.filter (fun i => |γ i| ≤ U), w i) ≤
        C * (U + 1) * (1 + Real.log ((q : ℝ) * (2 + U)))^2 := by
    have hfilter : S.filter (fun i => |γ i| ≤ U) =
        (Z.filter (fun z => |z.im| ≤ U)).sigma (fun z => range (m z)) := by
      ext i
      simp only [S, γ, mem_filter, mem_sigma]
      tauto
    simp_rw [hfilter, hrowEq]
    simpa only [m, γ, Finset.sum_sigma, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      hc q χ hχ hGRH Z hZ U hU
  have hLk (k : ℕ) : 1 + Real.log ((q : ℝ) * (2 + R k)) ≤ 4 * L * (5/4 : ℝ)^k := by
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    have hpow : (1 : ℝ) ≤ (2 : ℝ)^(k+1) := one_le_pow₀ (by norm_num)
    have hsize : 2 + R k ≤ (2 : ℝ)^(k+1) * (2 + T) := by
      dsimp only [R]
      linarith only [hpow, mul_add ((2 : ℝ)^(k+1)) 2 T]
    have hgeom : 1 + (k : ℝ)/4 ≤ (5/4 : ℝ)^k := by
      convert one_add_mul_le_pow (show (-2 : ℝ) ≤ 1/4 by norm_num) k using 1 <;> ring
    calc
      _ ≤ 1 + Real.log ((q : ℝ) * ((2 : ℝ)^(k+1) * (2 + T))) :=
        show _ from add_le_add (le_refl (1 : ℝ)) (Real.log_le_log (by positivity)
          (mul_le_mul_of_nonneg_left hsize (Nat.cast_nonneg q)))
      _ = L + ((k : ℝ) + 1) * Real.log 2 := by
        rw [show (q : ℝ) * ((2 : ℝ)^(k+1) * (2 + T)) =
          (2 : ℝ)^(k+1) * ((q : ℝ) * (2 + T)) by ring,
          Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_add, Nat.cast_one]
        dsimp only [L]
        ring
      _ ≤ L + ((k : ℝ) + 1) :=
        show _ from add_le_add (le_refl L) (mul_le_of_le_one_right (by positivity : 0 ≤ (k : ℝ) + 1) hlog2)
      _ ≤ (4 * L) * (1 + (k : ℝ)/4) := by
        nlinarith only [mul_nonneg (show 0 ≤ L-1 by linarith only [hL]) hk, hL]
      _ ≤ _ := mul_le_mul_of_nonneg_left hgeom (by positivity)
  have hP (k : ℕ) : (∑ i ∈ S.filter (fun i => |γ i| ≤ R k), w i) ≤ P k := by
    have hR : 1 ≤ R k := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hT₁
    have hlog : 0 ≤ 1 + Real.log ((q : ℝ) * (2 + R k)) := by
      apply add_nonneg (by norm_num)
      exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith only [hR]))
    calc
      _ ≤ C * (R k + 1) * (1 + Real.log ((q : ℝ) * (2 + R k)))^2 := hcᵣ _ (by linarith)
      _ ≤ C * (2 * R k) * (4 * L * (5/4 : ℝ)^k)^2 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC.le)
          (pow_le_pow_left₀ hlog (hLk k) 2) (sq_nonneg _) (by positivity)
      _ = D * ((2 : ℝ)^k * ((5/4 : ℝ)^k * (5/4 : ℝ)^k)) := by
        dsimp only [R, D]
        rw [pow_succ]
        ring
      _ = P k := by rw [← mul_pow, ← mul_pow]; congr 2 <;> norm_num [P]
  have hgeom (k : ℕ) : (1/4 : ℝ)^k * P k = D * (25/32 : ℝ)^k := by
    dsimp only [P]
    rw [mul_left_comm, ← mul_pow]
    norm_num
  have hs : Summable (fun k : ℕ => (1/4 : ℝ)^k * P k) := by
    simp_rw [hgeom]
    exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 25/32) (by norm_num)).mul_left D
  have htsum : (∑' k : ℕ, (1/4 : ℝ)^k * P k) = D * (1 - 25/32 : ℝ)⁻¹ := by
    simp_rw [hgeom]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  have hspec : (∑ i ∈ S, (GoldbachShortInterval.zeroIncrementMajorant δ (γ i))^2 * w i) ≤
      500 * C * δ * L^2 := by
    calc
      _ ≤ (3/4 : ℝ) * δ^2 * ∑' k : ℕ, (1/4 : ℝ)^k * P k :=
        GoldbachShortInterval.spectral_increment_majorant_le_cumulative S γ w hδ hT hscale
          (fun i _ => hw i) P hP hs
      _ = (((3/4 : ℝ)*64*2.0001) * (1 - 25/32 : ℝ)⁻¹) * (C * δ * L^2) := by
        rw [htsum]
        dsimp only [D]
        rw [show (3/4 : ℝ)*δ^2*(64*C*T*L^2*(1 - 25/32 : ℝ)⁻¹) =
          ((3/4 : ℝ)*64*(δ*T)) * (1 - 25/32 : ℝ)⁻¹ * (C*δ*L^2) by ring,
          hscale]
      _ ≤ 500 * (C * δ * L^2) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  have hzS (i : (_:ℂ) × ℕ) (hi : i ∈ S) : i.1 ∈ Z := (mem_sigma.mp hi).1
  have hline (i : (_:ℂ) × ℕ) (hi : i ∈ S) : i.1.re = 1/2 := by
    obtain ⟨h₀, h₁, hzero⟩ := hZ _ (hzS i hi)
    exact hGRH _ h₀ h₁ hzero
  have hphys := GoldbachShortInterval.critical_line_physical_energy_le S
    (fun i => a i.1) (fun i => i.1) hline hx
  have heq (y : ℝ) : (∑ i ∈ S, a i.1 * (y : ℂ)^i.1) =
      ∑ z ∈ Z, (m z : ℂ) * (a z * (y : ℂ)^z) := by
    simp [S, Finset.sum_sigma, nsmul_eq_mul]
  simp_rw [heq] at hphys
  calc
    _ ≤ x^2 * ∑ i ∈ S, ‖a i.1‖^2 * w i := hphys
    _ ≤ x^2 * ∑ i ∈ S, B^2 * ((GoldbachShortInterval.zeroIncrementMajorant δ (γ i))^2 * w i) := by
      apply mul_le_mul_of_nonneg_left (sum_le_sum ?_) (sq_nonneg x)
      intro i hi
      have h := pow_le_pow_left₀ (norm_nonneg _) (ha _ (hzS i hi)) 2
      rw [mul_pow] at h
      exact (mul_le_mul_of_nonneg_right h (hw i)).trans_eq (by ring)
    _ = x^2 * (B^2 * ∑ i ∈ S, (GoldbachShortInterval.zeroIncrementMajorant δ (γ i))^2 * w i) := by
      simp only [Finset.mul_sum]
    _ ≤ x^2 * (B^2 * (500 * C * δ * L^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hspec (sq_nonneg B)) (sq_nonneg x)
    _ = _ := by dsimp only [L, T]; ring

end GoldbachDensityProgression
end

/- GoldbachDirichletTriangularMoment -/
section

open Finset MeasureTheory Set
open scoped Interval

namespace GoldbachR581.Triangular

/-- On the critical line, the triangular multiplier is uniformly bounded in
height. Its integral representation gives the bound directly from unit mass. -/
theorem mellin_norm_le_on_critical_line {η : ℝ} (hη : 0 < η)
    {z : ℂ} (hz : z.re = 1/2) : ‖mellin η z‖ ≤ Real.exp (η/2) := by
  let k (v : ℝ) : ℝ := (1 / η) * (1 - |v| / η)
  let f (v : ℝ) : ℂ := (k v : ℂ) * Complex.exp (z * (v : ℂ))
  have hz₀ : z ≠ 0 := by
    intro h
    subst z
    norm_num at hz
  have hlim : -η ≤ η := by linarith
  have hcont : Continuous k := continuous_const.mul (continuous_const.sub (continuous_abs.div_const η))
  have hInt : Continuous f := (Complex.continuous_ofReal.comp hcont).mul
    ((continuous_const.mul Complex.continuous_ofReal).cexp)
  have hidentity : (∫ v in (-η)..η, f v) = mellin η z :=
    Conjectures.Goldbach.GmSmoothingKernelMellin_aux.main_id η z hη hz₀
  rw [← hidentity]
  calc
    _ ≤ ∫ v in (-η)..η, ‖f v‖ := intervalIntegral.norm_integral_le_integral_norm hlim
    _ ≤ ∫ v in (-η)..η, k v * Real.exp (η/2) := by
      apply intervalIntegral.integral_mono_on hlim (hInt.norm.intervalIntegrable _ _)
        ((hcont.mul continuous_const).intervalIntegrable _ _)
      intro v hv
      have hn : 0 ≤ k v :=
        Conjectures.Goldbach.GmSmoothingKernelMellin_aux.ker_nonneg hη (abs_le.mpr hv)
      have hx : (z * (v : ℂ)).re = v/2 := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hz]
        ring
      simp only [f, norm_mul, Complex.norm_of_nonneg hn, Complex.norm_exp, hx]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hv.2])) hn
    _ = Real.exp (η/2) := by
      rw [intervalIntegral.integral_mul_const,
        Conjectures.Goldbach.GmSmoothingKernelMellin_aux.integral_ker η hη, one_mul]

/-- The real-endpoint window has the same increment weight as the finite
critical-zero polynomial, times the triangular Mellin multiplier. -/
theorem laplaceTransform_difference_real_endpoints {η y δ : ℝ}
    (hη : 0 < η) (hy : 0 < y) (hδ : 0 ≤ δ) {z : ℂ} (hz : z ≠ 0) :
    GoldbachR581.laplaceTransform (difference (Real.log ((1+δ)*y)) η (Real.log y) η) z =
      (GoldbachShortInterval.zeroIncrementWeight δ z * mellin η z) * (y : ℂ)^z := by
  change laplace (difference (Real.log ((1+δ)*y)) η (Real.log y) η) z = _
  have hbase : 0 < 1+δ := by linarith
  have hexp {u : ℝ} (hu : 0 < u) : Complex.exp ((Real.log u : ℂ) * z) = (u : ℂ)^z := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'), ← Complex.ofReal_log hu.le]
  rw [laplace_difference hη hη hz, Real.log_mul hbase.ne' hy.ne', Complex.ofReal_add, add_mul,
    Complex.exp_add, hexp hbase, hexp hy, GoldbachShortInterval.zeroIncrementWeight]
  simp only [div_eq_mul_inv]
  ring

/-- The coefficient from the triangularly smoothed real window meets the
same increment envelope, with one absolute factor for all smoothing widths. -/
theorem mellin_increment_norm_le {η δ : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1)
    (hδ : 0 ≤ δ) (hsmall : δ ≤ (10 : ℝ)^(-13 : ℤ)) {z : ℂ} (hz : z.re = 1/2) :
    ‖GoldbachShortInterval.zeroIncrementWeight δ z * mellin η z‖ ≤
      2 * GoldbachShortInterval.zeroIncrementMajorant δ z.im := by
  have hmult : ‖mellin η z‖ ≤ 2 := by
    apply (mellin_norm_le_on_critical_line hη hz).trans
    apply (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2)).mp
    linarith only [hη₁, Real.log_two_gt_d9]
  have hi := GoldbachShortInterval.zeroIncrementWeight_norm_le hδ hsmall hz
  rw [norm_mul, mul_comm (2 : ℝ)]
  exact mul_le_mul hi hmult (norm_nonneg _) ((norm_nonneg _).trans hi)

/-- The exact smooth explicit formula applies at any positive real lower
endpoint whose logarithm exceeds the smoothing width. -/
theorem explicit_formula_real_endpoints {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {η y δ : ℝ}
    (hη : 0 < η) (hy : 0 < y) (hδ : 0 ≤ δ) (hηy : η < Real.log y) :
    let F := difference (Real.log ((1+δ)*y)) η (Real.log y) η
    GoldbachR581.mangoldtSum χ F = (if q = 1 then GoldbachR581.laplaceTransform F 1 else 0) -
      (∑' n, GoldbachR581.laplaceTransform F (GoldbachR581.dirichletTrivialZero χ n)) -
      ∑' z, GoldbachR581.dirichletCriticalZeroTerm χ (GoldbachR581.laplaceTransform F) z := by
  dsimp only
  let c₀ := Real.log y
  let c := Real.log ((1+δ)*y)
  have hc : c₀ ≤ c := Real.log_le_log hy (by nlinarith only [mul_nonneg hδ hy.le])
  have hlo : c₀-η ≤ min (c-η) (c₀-η) := le_min (by linarith only [hc]) le_rfl
  have hhi : max (c+η) (c₀+η) ≤ c+η := max_le le_rfl (by linarith only [hc])
  have hcont : Continuous (difference c η c₀ η) :=
    continuous_iff_continuousAt.mpr fun t => (difference_hasDerivAt hη hη t).continuousAt
  exact GoldbachR581.mangoldtSum_eq_full_zero_sums_of_cubic hχ hcont
    (difference_tsupport hη hη hlo hhi) (by linarith only [hc, hη])
    (laplace_difference_cubic_decay hη hη hlo hhi) (sub_pos.mpr hηy)

end GoldbachR581.Triangular

namespace GoldbachDensityProgression

open GoldbachR581.Triangular

/-- The finite critical-zero part of the smoothed explicit formula at real
endpoints satisfies the conductor-uniform increment second-moment bound. -/
theorem primitive_character_triangular_window_zero_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → (∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1 / 2) →
      ∀ (Z : Finset ℂ), (∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0) →
      ∀ x δ η : ℝ, 1 ≤ x → 0 < δ → δ ≤ (10 : ℝ)^(-13 : ℤ) → 0 < η → η ≤ 1 →
      (∫ y : ℝ in 1..x,
        ‖∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℂ) *
          GoldbachR581.laplaceTransform (difference (Real.log ((1+δ)*y)) η (Real.log y) η) z‖^2) ≤
        C * δ * x^2 * (1 + Real.log ((q : ℝ) * (2 + 2.0001/δ)))^2 := by
  obtain ⟨C, hC, henergy⟩ := primitive_character_zero_increment_energy
  refine ⟨4 * C, by positivity, ?_⟩
  intro q _ χ hχ hGRH Z hZ x δ η hx hδ hsmall hη hη₁
  let a (z : ℂ) := GoldbachShortInterval.zeroIncrementWeight δ z * mellin η z
  have ha (z : ℂ) (hz : z ∈ Z) : ‖a z‖ ≤ 2 * GoldbachShortInterval.zeroIncrementMajorant δ z.im := by
    obtain ⟨h₀, h₁, hzero⟩ := hZ z hz
    exact mellin_increment_norm_le hη hη₁ hδ.le hsmall (hGRH z h₀ h₁ hzero)
  have h := henergy q χ hχ hGRH Z hZ x δ 2 hx hδ (hsmall.trans (by norm_num)) (by norm_num) a ha
  calc
    _ = ∫ y : ℝ in 1..x, ‖∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℂ) * (a z * (y : ℂ)^z)‖^2 := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hx] at hy
      apply congrArg (fun v : ℂ => ‖v‖^2)
      apply Finset.sum_congr rfl
      intro z hz
      have hz₀ : z ≠ 0 := by
        intro hzero
        subst z
        have hzpos := (hZ _ hz).1
        simp at hzpos
      rw [laplaceTransform_difference_real_endpoints hη (by linarith only [hy.1]) hδ.le hz₀]
    _ ≤ C * (2 : ℝ)^2 * δ * x^2 * (1 + Real.log ((q : ℝ) * (2 + 2.0001/δ)))^2 := h
    _ = _ := by ring

end GoldbachDensityProgression
end

/- GoldbachDirichletTriangularDesmooth -/
section

open Filter Finset MeasureTheory Set
open scoped Topology

namespace GoldbachR581.Triangular

/-- The sharp Mangoldt sum over the real interval `(y, (1+δ)y]`. -/
noncomputable def sharpMangoldtWindow {q : ℕ} (χ : DirichletCharacter ℂ q) (δ y : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊(1+δ)*y⌋₊,
    χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)

theorem measurable_sharpMangoldtWindow {q : ℕ} (χ : DirichletCharacter ℂ q) (δ : ℝ) :
    Measurable (sharpMangoldtWindow χ δ) := by
  let f (p : ℕ × ℕ) := ∑ n ∈ Finset.Ioc p.1 p.2,
    χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)
  have hf : Measurable f := measurable_of_countable _
  exact hf.comp (Nat.measurable_floor.prodMk (Nat.measurable_floor.comp
    (measurable_const.mul measurable_id)))

private theorem mangoldtSum_difference_eq_finite_sum {q : ℕ} (χ : DirichletCharacter ℂ q)
    {c c₀ η : ℝ} (hη : 0 < η) {K : ℕ} (hK : Real.exp (max c c₀ + η) ≤ (K : ℝ)) :
    mangoldtSum χ (difference c η c₀ η) =
      ∑ n ∈ range K, (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) *
        (difference c η c₀ η (Real.log (n : ℝ)) : ℂ) := by
  unfold mangoldtSum
  apply tsum_eq_sum
  intro n hn
  have hKn : K ≤ n := Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hn)
  have hnR := hK.trans (Nat.cast_le.mpr hKn)
  have hn₀ : 0 < (n : ℝ) := (Real.exp_pos _).trans_le hnR
  have hlog := (Real.le_log_iff_exp_le hn₀).mpr hnR
  have h₁ : η ≤ Real.log (n : ℝ) - c := by linarith only [hlog, le_max_left c c₀]
  have h₂ : η ≤ Real.log (n : ℝ) - c₀ := by linarith only [hlog, le_max_right c c₀]
  rw [difference, window_eq_zero hη h₁, window_eq_zero hη h₂, sub_self, Complex.ofReal_zero,
    mul_zero]

theorem measurable_mangoldtSum_real_window {q : ℕ} (χ : DirichletCharacter ℂ q)
    (δ : ℝ) {η : ℝ} (hη : 0 < η) :
    Measurable (fun y : ℝ => mangoldtSum χ
      (difference (Real.log ((1+δ)*y)) η (Real.log y) η)) := by
  let f (K : ℕ) (y : ℝ) :=
    ∑ n ∈ range K, (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) *
      (difference (Real.log ((1+δ)*y)) η (Real.log y) η (Real.log (n : ℝ)) : ℂ)
  have hw : Continuous (window η) := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_window η t hη).continuousAt
  have hu : Measurable (fun y : ℝ => Real.log ((1+δ)*y)) :=
    Real.measurable_log.comp (measurable_const.mul measurable_id)
  have hf (K : ℕ) : Measurable (f K) := by
    apply Finset.measurable_sum
    intro n _
    apply measurable_const.mul (Complex.continuous_ofReal.measurable.comp ?_)
    exact (hw.measurable.comp (measurable_const.sub hu)).sub
      (hw.measurable.comp (measurable_const.sub Real.measurable_log))
  refine measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.mpr fun y => ?_)
  have heq : ∀ᶠ K : ℕ in atTop, f K y = mangoldtSum χ
      (difference (Real.log ((1+δ)*y)) η (Real.log y) η) := by
    let b := Real.exp (max (Real.log ((1+δ)*y)) (Real.log y) + η)
    filter_upwards [eventually_ge_atTop ⌈b⌉₊] with K hK
    exact (mangoldtSum_difference_eq_finite_sum χ hη ((Nat.le_ceil b).trans
      (Nat.cast_le.mpr hK))).symm
  exact (tendsto_congr' heq).mpr tendsto_const_nhds

private theorem eventually_window_eq_sharp_step {ι : Type*} {l : Filter ι} {η : ι → ℝ}
    (hη : ∀ᶠ k in l, 0 < η k) (hlim : Tendsto η l (𝓝 0))
    {n b : ℝ} (hn : 0 < n) (hb : 0 < b) (hne : n ≠ b) :
    ∀ᶠ k in l, window (η k) (Real.log n - Real.log b) = if n ≤ b then 1 else 0 := by
  by_cases h : n ≤ b
  · have hlog := Real.log_lt_log hn (lt_of_le_of_ne h hne)
    filter_upwards [hlim.eventually (gt_mem_nhds (sub_pos.mpr hlog))] with k hk
    rw [ite_eq_left h]
    exact window_eq_one (by linarith only [hk])
  · have hlog := Real.log_lt_log hb (lt_of_not_ge h)
    filter_upwards [hη, hlim.eventually (gt_mem_nhds (sub_pos.mpr hlog))] with k hk₀ hk
    rw [ite_eq_right h]
    exact window_eq_zero hk₀ hk.le

/-- Away from the two integer boundaries, the smooth Mangoldt window equals
the sharp sum for all sufficiently small positive smoothing widths. -/
theorem eventually_mangoldtSum_real_window_eq_sharp {q : ℕ} (χ : DirichletCharacter ℂ q)
    {δ y : ℝ} (hδ : 0 ≤ δ) (hy : 0 < y)
    (hyInt : ∀ n : ℕ, (n : ℝ) ≠ y) (huInt : ∀ n : ℕ, (n : ℝ) ≠ (1+δ)*y)
    {ι : Type*} {l : Filter ι} {η : ι → ℝ}
    (hη : ∀ᶠ k in l, 0 < η k) (hlim : Tendsto η l (𝓝 0)) :
    ∀ᶠ k in l, mangoldtSum χ (difference (Real.log ((1+δ)*y)) (η k) (Real.log y) (η k)) =
      sharpMangoldtWindow χ δ y := by
  classical
  let b := (1+δ)*y
  let c := Real.log b
  let c₀ := Real.log y
  let K := ⌈Real.exp (c+1)⌉₊ + 1
  let S := Finset.Ioc ⌊y⌋₊ ⌊b⌋₊
  let w (n : ℕ) := χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)
  have hyb : y ≤ b := by dsimp only [b]; nlinarith only [mul_nonneg hδ hy.le]
  have hb : 0 < b := hy.trans_le hyb
  have hc : c₀ ≤ c := Real.log_le_log hy hyb
  have hceil : Real.exp (c+1) ≤ (⌈Real.exp (c+1)⌉₊ : ℝ) := Nat.le_ceil _
  have hsub : S ⊆ range K := by
    intro n hn
    have hnb := (Nat.le_floor_iff hb.le).mp (Finset.mem_Ioc.mp hn).2
    have hbexp : b ≤ Real.exp (c+1) := by
      dsimp only [c]
      nth_rw 1 [← Real.exp_log hb]
      exact Real.exp_le_exp.mpr (by linarith)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.cast_le.mp (hnb.trans (hbexp.trans hceil))))
  have hpoint (n : ℕ) : ∀ᶠ k in l,
      w n * (difference c (η k) c₀ (η k) (Real.log (n : ℝ)) : ℂ) =
        if n ∈ S then w n else 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Eventually.of_forall fun k => by simp [w]
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hmem : n ∈ S ↔ y < (n : ℝ) ∧ (n : ℝ) ≤ b := by
      simp only [S, Finset.mem_Ioc, Nat.floor_lt hy.le, Nat.le_floor_iff hb.le]
    filter_upwards [eventually_window_eq_sharp_step hη hlim hnR hb (huInt n),
      eventually_window_eq_sharp_step hη hlim hnR hy (hyInt n)] with k hk₁ hk₂
    rw [difference, hk₁, hk₂]
    by_cases hny : (n : ℝ) ≤ y
    · simp [hmem, hny, hny.trans hyb, not_lt.mpr hny]
    · by_cases hnb : (n : ℝ) ≤ b <;> simp [hmem, hny, hnb, lt_of_not_ge hny]
  filter_upwards [hη, hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    (eventually_all_finset (range K)).mpr (fun n _ => hpoint n)] with k hk₀ hk₁ hk
  have hK : Real.exp (max c c₀ + η k) ≤ (K : ℝ) := by
    rw [max_eq_left hc]
    exact (Real.exp_le_exp.mpr (add_le_add (le_refl c) hk₁.le)).trans
      (hceil.trans (by dsimp [K]; exact_mod_cast Nat.le_succ _))
  have he : (range K).filter (fun n => n ∈ S) = S := by
    ext n
    exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
  calc
    _ = ∑ n ∈ range K, w n * (difference c (η k) c₀ (η k) (Real.log (n : ℝ)) : ℂ) :=
      mangoldtSum_difference_eq_finite_sum χ hk₀ hK
    _ = ∑ n ∈ range K, if n ∈ S then w n else 0 := sum_congr rfl hk
    _ = ∑ n ∈ (range K).filter (fun n => n ∈ S), w n := (sum_filter ..).symm
    _ = _ := by rw [he]; rfl

/-- The exceptional real endpoints are null for any measure without atoms
at singletons. In particular this applies to Lebesgue window integrals. -/
theorem ae_eventually_mangoldtSum_real_window_eq_sharp {q : ℕ} (χ : DirichletCharacter ℂ q)
    {δ : ℝ} (hδ : 0 ≤ δ) {μ : Measure ℝ} [NullSingletonClass μ]
    (hy : ∀ᵐ y ∂μ, 0 < y) {ι : Type*} {l : Filter ι} {η : ι → ℝ}
    (hη : ∀ᶠ k in l, 0 < η k) (hlim : Tendsto η l (𝓝 0)) :
    ∀ᵐ y ∂μ, ∀ᶠ k in l,
      mangoldtSum χ (difference (Real.log ((1+δ)*y)) (η k) (Real.log y) (η k)) =
        sharpMangoldtWindow χ δ y := by
  have h₀ : ∀ᵐ y ∂μ, ∀ n : ℕ, (n : ℝ) ≠ y := by
    rw [ae_all_iff]
    exact fun n => (μ.ae_ne (n : ℝ)).mono fun _ h => h.symm
  have h₁ : ∀ᵐ y ∂μ, ∀ n : ℕ, (n : ℝ) ≠ (1+δ)*y := by
    rw [ae_all_iff]
    intro n
    filter_upwards [μ.ae_ne ((n : ℝ)/(1+δ))] with y hy'
    intro heq
    apply hy'
    exact (eq_div_iff (by linarith only [hδ] : 1+δ ≠ 0)).mpr (by rw [heq]; ring)
  filter_upwards [hy, h₀, h₁] with y hy₀ hn hn'
  exact eventually_mangoldtSum_real_window_eq_sharp χ hδ hy₀ hn hn' hη hlim

end GoldbachR581.Triangular
end

/- GoldbachDirichletFixedWindowBridge -/
section

open MeasureTheory Set
open scoped Interval

namespace GoldbachDirichletFixedWindow

open GoldbachDirichletPrefix GoldbachR581.Triangular

/-- The actual twisted Mangoldt sum over `(y, y+h]`. -/
noncomputable def fixedMangoldtWindow {q : ℕ} (χ : DirichletCharacter ℂ q) (h y : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊y + h⌋₊, weight χ n

private theorem log_factor_sq_le {q : ℕ} [NeZero q] {d γ : ℝ}
    (hd : 0 < d) (hγ : d / 2 ≤ γ) :
    (1 + Real.log ((q : ℝ) * (2 + 2.0001 / γ))) ^ 2 ≤
      (1 + Real.log ((q : ℝ) * (2 + 4.0002 / d))) ^ 2 := by
  have hγ0 : 0 < γ := (half_pos hd).trans_le hγ
  have hq : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hratio : (2.0001 : ℝ) / γ ≤ 4.0002 / d := by
    apply (div_le_div_iff₀ hγ0 hd).mpr
    linarith only [hγ]
  have hsmall : 1 ≤ (q : ℝ) * (2 + 2.0001 / γ) := by
    apply one_le_mul_of_one_le_of_one_le hq
    linarith only [show (0 : ℝ) ≤ 2.0001 / γ by positivity]
  have hpositive : 0 < (q : ℝ) * (2 + 2.0001 / γ) := zero_lt_one.trans_le hsmall
  have hlogs := Real.log_le_log hpositive
    (mul_le_mul_of_nonneg_left
      (show 2 + 2.0001 / γ ≤ 2 + 4.0002 / d by linarith only [hratio]) (Nat.cast_nonneg q))
  exact pow_le_pow_left₀ (by linarith [Real.log_nonneg hsmall]) (by linarith only [hlogs]) 2

/-- Convert the sharp multiplicative-window estimate into a fixed-length estimate.
The factor `324` comprises the change of scale from `X` to `3X`, the larger relative
window, and the Saffari–Vaughan averaging factor. -/
theorem fixed_window_energy_of_sharp {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {C : ℝ} (hC : 0 ≤ C)
    (hSharp : ∀ x δ : ℝ, 2 ≤ x → 0 < δ → δ ≤ (10 : ℝ) ^ (-13 : ℤ) →
      let E := fun y : ℝ => sharpMangoldtWindow χ δ y -
        (if q = 1 then ((δ * y : ℝ) : ℂ) else 0)
      IntervalIntegrable (fun y => ‖E y‖ ^ 2) volume 2 x ∧
        (∫ y : ℝ in 2..x, ‖E y‖ ^ 2) ≤
          C * δ * x ^ 2 * (1 + Real.log ((q : ℝ) * (2 + 2.0001 / δ))) ^ 2)
    {X h : ℝ} (hX : 2 ≤ X) (hh : 0 < h) (hhCap : h ≤ (10 : ℝ) ^ (-13 : ℤ) * X / 3) :
    (∫ y : ℝ in X..(2 * X), ‖fixedMangoldtWindow χ h y -
        (if q = 1 then (h : ℂ) else 0)‖ ^ 2) ≤
      (324 * C) * h * X * (1 + Real.log ((q : ℝ) * (2 + 4.0002 * X / h))) ^ 2 := by
  have hX0 : 0 < X := by linarith
  let d : ℝ := h / X
  let L : ℝ := 1 + Real.log ((q : ℝ) * (2 + 4.0002 / d))
  let B : ℝ := 27 * C * h * X * L ^ 2
  have hd : 0 < d := div_pos hh hX0
  have heq : h = d * X := (div_mul_cancel₀ h hX0.ne').symm
  have hdCap : 3 * d ≤ (10 : ℝ) ^ (-13 : ℤ) := by
    change 3 * (h / X) ≤ (10 : ℝ) ^ (-13 : ℤ)
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hX0).mpr (by
      simpa only [mul_comm h (3 : ℝ)] using (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mp hhCap)
  have hd1 : d ≤ 1 := by
    linarith only [hdCap, show (10 : ℝ) ^ (-13 : ℤ) ≤ 1 by norm_num]
  have hX3 : X ≤ 3 * X := by linarith
  have hMul : ∀ γ ∈ Icc (d / 2) (3 * d),
      (∫ y : ℝ in X..(3 * X),
        ‖centeredPrefix χ ((1 + γ) * y) - centeredPrefix χ y‖ ^ 2) ≤ B := by
    intro γ hγ
    have hγ0 : 0 < γ := (half_pos hd).trans_le hγ.1
    have hs := hSharp (3 * X) γ (by linarith only [hX]) hγ0 (hγ.2.trans hdCap)
    dsimp only at hs
    have hSame :
        (∫ y : ℝ in X..(3 * X), ‖centeredPrefix χ ((1 + γ) * y) - centeredPrefix χ y‖ ^ 2) =
        ∫ y : ℝ in X..(3 * X), ‖sharpMangoldtWindow χ γ y -
          (if q = 1 then ((γ * y : ℝ) : ℂ) else 0)‖ ^ 2 := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hX3] at hy
      have hy0 : 0 ≤ y := hX0.le.trans hy.1
      have hyStep : y ≤ (1 + γ) * y := by nlinarith only [mul_nonneg hγ0.le hy0]
      simp only [centeredPrefix_sub χ hyStep, show (1 + γ) * y - y = γ * y by ring,
        sharpMangoldtWindow, weight]
    rw [hSame]
    calc
      _ ≤ ∫ y : ℝ in 2..(3 * X), ‖sharpMangoldtWindow χ γ y -
          (if q = 1 then ((γ * y : ℝ) : ℂ) else 0)‖ ^ 2 :=
        intervalIntegral.integral_mono_interval hX hX3 le_rfl
          (Filter.Eventually.of_forall fun _ => sq_nonneg _) hs.1
      _ ≤ C * γ * (3 * X) ^ 2 * (1 + Real.log ((q : ℝ) * (2 + 2.0001 / γ))) ^ 2 := hs.2
      _ ≤ C * (3 * d) * (3 * X) ^ 2 * L ^ 2 := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ.2 hC) (sq_nonneg _)
        · exact log_factor_sq_le hd hγ.1
        · exact sq_nonneg _
        · positivity
      _ = B := by dsimp only [B]; rw [heq]; ring
  have hFixed := GoldbachSaffariVaughan.additive_window_integral_le
    (measurable_centeredPrefix χ) (normBoundedOnCompacts_centeredPrefix χ) hX0 hd hd1 heq hMul
  have hSame :
      (∫ y : ℝ in X..(2 * X), ‖centeredPrefix χ (y + h) - centeredPrefix χ y‖ ^ 2) =
      ∫ y : ℝ in X..(2 * X), ‖fixedMangoldtWindow χ h y -
        (if q = 1 then (h : ℂ) else 0)‖ ^ 2 := by
    apply intervalIntegral.integral_congr
    intro y _
    simp only [centeredPrefix_sub χ (by linarith only [hh] : y ≤ y + h),
      show y + h - y = h by ring, fixedMangoldtWindow]
  rw [hSame] at hFixed
  apply hFixed.trans_eq
  dsimp only [B, L, d]
  rw [div_div_eq_mul_div]
  ring

end GoldbachDirichletFixedWindow


end

/- GoldbachDirichletShortWindowRemainder -/
section

open MeasureTheory Set

namespace GoldbachR581.Triangular

/-- An interval supporting the test function contributes only its length to the
sum over the trivial zeros. The sum of the exponential weights is bounded
uniformly while the support stays to the right of `1/8`. -/
theorem norm_laplace_tsum_le_five_mul_support_length {h : ℝ → ℝ} {a b : ℝ}
    (ha : 1 / 8 ≤ a) (hab : a ≤ b) (hcont : Continuous h)
    (hsupport : tsupport h ⊆ Icc a b) (hunit : ∀ t, ‖h t‖ ≤ 1)
    (z : ℕ → ℂ) (hz : ∀ n, (z n).re ≤ -(2 * (n : ℝ))) :
    ‖∑' n : ℕ, laplace h (z n)‖ ≤ 5 * (b - a) := by
  have hcompact : HasCompactSupport h :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hsupport
  have hsupport' : Function.support h ⊆ Icc a b := subset_closure.trans hsupport
  have hmass : (∫ t, ‖h t‖) ≤ b - a := by
    have he : (∫ t, ‖h t‖) = ∫ t in Icc a b, ‖h t‖ := by
      rw [← integral_indicator measurableSet_Icc]
      congr 1
      symm
      apply indicator_eq_self.2
      intro t ht
      exact hsupport' (Function.mem_support.mpr fun he => (Function.mem_support.mp ht) (by simp [he]))
    rw [he, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    simpa using intervalIntegral.integral_mono_on (μ := volume) hab
      (hcont.norm.intervalIntegrable a b) (continuous_const.intervalIntegrable a b)
      (f := fun t => ‖h t‖) (g := fun _ => (1 : ℝ)) (fun t _ => hunit t)
  let r := Real.exp (-1 / 4)
  have hr : 0 ≤ r := Real.exp_nonneg _
  have hr₄ : r ≤ 4 / 5 := by
    dsimp [r]
    rw [show (-1 / 4 : ℝ) = -(1 / 4) by norm_num, Real.exp_neg,
      inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    nlinarith only [Real.add_one_le_exp (1 / 4)]
  have hr₁ : r < 1 := hr₄.trans_lt (by norm_num)
  have hpt (n : ℕ) : ‖laplace h (z n)‖ ≤ (b - a) * r ^ n := by
    have hzn : (z n).re ≤ 0 := (hz n).trans (neg_nonpos.mpr (by positivity))
    have hexp : Real.exp ((z n).re * a) ≤ r ^ n := by
      rw [show r ^ n = Real.exp ((n : ℝ) * (-1 / 4)) from (Real.exp_nat_mul _ _).symm]
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ (z n).re * (1 / 8) := mul_le_mul_of_nonpos_left ha hzn
        _ ≤ (-(2 * (n : ℝ))) * (1 / 8) :=
          mul_le_mul_of_nonneg_right (hz n) (by norm_num)
        _ = _ := by ring
    have hbound : ‖laplace h (z n)‖ ≤
        (∫ t : ℝ, ‖h t‖) * Real.exp ((z n).re * a) := by
      unfold laplace
      apply (norm_integral_le_integral_norm _).trans
      rw [← integral_mul_const]
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        ((hcont.integrable_of_hasCompactSupport hcompact).norm.mul_const _)
      filter_upwards with t
      by_cases ht : h t = 0
      · simp [ht]
      · have hat := (hsupport' (Function.mem_support.mpr ht)).1
        have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hat hzn)
        simp only [norm_mul, Complex.norm_real, Complex.norm_exp, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
    exact hbound.trans (mul_le_mul hmass hexp (Real.exp_nonneg _) (sub_nonneg.mpr hab))
  have hsum : Summable (fun n : ℕ => (b - a) * r ^ n) :=
    (summable_geometric_of_lt_one hr hr₁).mul_left (b - a)
  have hsum' := hsum.of_nonneg_of_le (fun n => norm_nonneg (laplace h (z n))) hpt
  refine (norm_tsum_le_tsum_norm hsum').trans ((hsum'.tsum_le_tsum hpt hsum).trans ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr hr₁]
  refine (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hab)).trans_eq (mul_comm _ _)
  rw [inv_eq_one_div, div_le_iff₀ (sub_pos.mpr hr₁)]
  linarith only [hr₄]

/-- The trivial-zero term in a short multiplicative window is uniformly small,
including conductor one and the possible zero at the origin. -/
theorem norm_trivial_zeros_real_window {q : ℕ} (χ : DirichletCharacter ℂ q)
    {η y δ : ℝ} (hy : 2 ≤ y) (hη : 0 < η) (hηδ : η ≤ δ) (hδ : δ ≤ 1 / 2) :
    let F := difference (Real.log ((1 + δ) * y)) η (Real.log y) η
    ‖∑' n, GoldbachR581.laplaceTransform F (GoldbachR581.dirichletTrivialZero χ n)‖ ≤
      15 * δ := by
  classical
  let c₀ := Real.log y
  let c := Real.log ((1 + δ) * y)
  have hδ₀ : 0 ≤ δ := hη.le.trans hηδ
  have hy₀ : 0 < y := by linarith
  have hbase : 0 < 1 + δ := by linarith
  have hc₀ : c₀ ≤ c :=
    Real.log_le_log hy₀ (by nlinarith only [mul_nonneg hδ₀ hy₀.le])
  have ha : 1 / 8 ≤ c₀ - η := by
    have hlog := Real.log_le_log (by norm_num : 0 < (2 : ℝ)) hy
    dsimp only [c₀]
    linarith only [hlog, Real.log_two_gt_d9, hηδ, hδ]
  have hb : c₀ - η ≤ c + η := by linarith only [hc₀, hη]
  have hc : c - c₀ ≤ δ := by
    dsimp only [c, c₀]
    rw [Real.log_mul hbase.ne' hy₀.ne', add_sub_cancel_right]
    linarith only [Real.log_le_sub_one_of_pos hbase]
  have hs : tsupport (difference c η c₀ η) ⊆ Icc (c₀ - η) (c + η) :=
    difference_tsupport hη hη
      (le_min (by linarith only [hc₀]) le_rfl)
      (max_le le_rfl (by linarith only [hc₀]))
  have hcont : Continuous (difference c η c₀ η) :=
    continuous_iff_continuousAt.mpr fun t => (difference_hasDerivAt hη hη t).continuousAt
  have hz (n : ℕ) : (GoldbachR581.dirichletTrivialZero χ n).re ≤ -(2 * (n : ℝ)) := by
    unfold GoldbachR581.dirichletTrivialZero
    split_ifs <;> simp [Complex.mul_re]
  change ‖∑' n, laplace (difference c η c₀ η) (GoldbachR581.dirichletTrivialZero χ n)‖ ≤ _
  refine (norm_laplace_tsum_le_five_mul_support_length ha hb hcont hs
    (norm_difference_le_one hη hη) _ hz).trans ?_
  linarith only [hc, hηδ]

/-- After subtracting the principal pole contribution and adding back the
critical-zero sum, only the bounded trivial-zero contribution remains. -/
theorem norm_short_window_remainder {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    {η y δ : ℝ} (hy : 2 ≤ y) (hη : 0 < η) (hηδ : η ≤ δ) (hδ : δ ≤ 1 / 2) :
    let F := difference (Real.log ((1 + δ) * y)) η (Real.log y) η
    ‖GoldbachR581.mangoldtSum χ F -
      (if q = 1 then GoldbachR581.laplaceTransform F 1 else 0) +
        ∑' z, GoldbachR581.dirichletCriticalZeroTerm χ (GoldbachR581.laplaceTransform F) z‖ ≤
      15 * δ := by
  have hy₀ : 0 < y := by linarith
  have hηy : η < Real.log y := by
    have hlog := Real.log_le_log (by norm_num : 0 < (2 : ℝ)) hy
    linarith only [hlog, Real.log_two_gt_d9, hηδ, hδ]
  dsimp only
  rw [explicit_formula_real_endpoints hχ hη hy₀ (hη.le.trans hηδ) hηy]
  rw [show ∀ p t c : ℂ, p - t - c - p + c = -t by intro p t c; abel, norm_neg]
  exact norm_trivial_zeros_real_window χ hy hη hηδ hδ

set_option maxHeartbeats 1200000 in
/-- The principal Dirichlet term may use the exact interval length. The
triangular multiplier differs from one by at most three smoothing widths. -/
theorem norm_mellin_one_sub_one_le {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 2) :
    ‖mellin η 1 - 1‖ ≤ 3 * η := by
  let k := kernel η
  have hlim : -η ≤ η := by linarith
  have hk := kernel_continuous η
  have hk₁ : (∫ t in -η..η, (k t : ℂ)) = 1 := by
    rw [intervalIntegral.integral_ofReal]
    have hkreal : (∫ t in -η..η, k t) = 1 :=
      Conjectures.Goldbach.GmSmoothingKernelMellin_aux.integral_ker η hη
    rw [hkreal, Complex.ofReal_one]
  let E (t : ℝ) : ℂ := Complex.exp (t : ℂ)
  have hEc : Continuous E := Complex.continuous_ofReal.cexp
  have hM : (∫ t in -η..η, (k t : ℂ) * E t) = mellin η 1 := by
    have h := Conjectures.Goldbach.GmSmoothingKernelMellin_aux.main_id η (1 : ℂ) hη one_ne_zero
    simp only [one_mul] at h
    exact h
  have hkc : Continuous (fun t => (k t : ℂ)) := Complex.continuous_ofReal.comp hk
  have hprod : IntervalIntegrable (fun t => (k t : ℂ) * E t) volume (-η) η :=
    (hkc.mul hEc).intervalIntegrable _ _
  have hsub := intervalIntegral.integral_sub hprod (hkc.intervalIntegrable (-η) η)
  rw [← hM, ← hk₁, ← hsub]
  calc
    _ ≤ ∫ t in -η..η, ‖(k t : ℂ) * E t - (k t : ℂ)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hlim
    _ ≤ ∫ t in -η..η, k t * (3 * η) := by
      apply intervalIntegral.integral_mono_on hlim
        (((hkc.mul hEc).sub hkc).norm.intervalIntegrable _ _)
        ((hk.mul continuous_const).intervalIntegrable _ _)
      intro t ht
      have hkt : 0 ≤ k t :=
        Conjectures.Goldbach.GmSmoothingKernelMellin_aux.ker_nonneg hη (abs_le.mpr ht)
      have hlow : 1 - η ≤ Real.exp t := by
        linarith only [Real.add_one_le_exp t, ht.1]
      have hhigh : Real.exp t ≤ 1 + 2 * η := by
        calc
          _ ≤ Real.exp η := Real.exp_le_exp.mpr ht.2
          _ ≤ 1 / (1 - η) := Real.exp_bound_div_one_sub_of_interval hη.le (by linarith)
          _ ≤ _ := (div_le_iff₀ (by linarith)).mpr (by nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hη₁)])
      change ‖(k t : ℂ) * E t - (k t : ℂ)‖ ≤ k t * (3 * η)
      rw [show (k t : ℂ) * E t - (k t : ℂ) = (k t : ℂ) * (E t - 1) by ring,
        norm_mul, Complex.norm_of_nonneg hkt]
      apply mul_le_mul_of_nonneg_left _ hkt
      change ‖Complex.exp (t : ℂ) - 1‖ ≤ _
      rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith only [hlow, hη], by linarith only [hhigh, hη]⟩
    _ = 3 * η := by
      rw [intervalIntegral.integral_mul_const]
      change (∫ t in -η..η, kernel η t) * (3 * η) = _
      have hkreal : (∫ t in -η..η, kernel η t) = 1 :=
        Conjectures.Goldbach.GmSmoothingKernelMellin_aux.integral_ker η hη
      rw [hkreal, one_mul]

theorem laplace_real_window_at_one {η y δ : ℝ} (hη : 0 < η)
    (hy : 0 < y) (hδ : 0 ≤ δ) :
    GoldbachR581.laplaceTransform
      (difference (Real.log ((1+δ)*y)) η (Real.log y) η) 1 =
      ((δ * y : ℝ) : ℂ) * mellin η 1 := by
  rw [laplaceTransform_difference_real_endpoints hη hy hδ one_ne_zero]
  simp [GoldbachShortInterval.zeroIncrementWeight, Complex.ofReal_add, Complex.ofReal_mul, mul_assoc,
    mul_comm]

/-- Including the difference between the pole term and the exact interval
length, the noncritical part still has a uniform bound. -/
theorem norm_short_window_remainder_sharp_main {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    {η y δ : ℝ} (hy : 2 ≤ y) (hη : 0 < η) (hηδ : η ≤ δ) (hδ : δ ≤ 1 / 2)
    (hηy : η * y ≤ 1) :
    let F := difference (Real.log ((1 + δ) * y)) η (Real.log y) η
    ‖GoldbachR581.mangoldtSum χ F -
        (if q = 1 then ((δ * y : ℝ) : ℂ) else 0) +
        ∑' z, GoldbachR581.dirichletCriticalZeroTerm χ (GoldbachR581.laplaceTransform F) z‖ ≤
      18 * δ := by
  let F := difference (Real.log ((1 + δ) * y)) η (Real.log y) η
  let P := if q = 1 then GoldbachR581.laplaceTransform F 1 else 0
  let P₀ := if q = 1 then ((δ * y : ℝ) : ℂ) else 0
  have hδ₀ : 0 ≤ δ := hη.le.trans hηδ
  have hy₀ : 0 < y := by linarith
  have hP : ‖P - P₀‖ ≤ 3 * δ := by
    by_cases hq : q = 1
    · dsimp only [P, P₀]
      rw [ite_eq_left hq, ite_eq_left hq]
      change ‖GoldbachR581.laplaceTransform
        (difference (Real.log ((1+δ)*y)) η (Real.log y) η) 1 -
        ((δ * y : ℝ) : ℂ)‖ ≤ _
      rw [laplace_real_window_at_one hη hy₀ hδ₀]
      rw [show ∀ a b : ℂ, a * b - a = a * (b - 1) by intro a b; ring, norm_mul,
        Complex.norm_of_nonneg (mul_nonneg hδ₀ hy₀.le)]
      calc
        _ ≤ (δ * y) * (3 * η) :=
          mul_le_mul_of_nonneg_left (norm_mellin_one_sub_one_le hη (hηδ.trans hδ))
            (mul_nonneg hδ₀ hy₀.le)
        _ = (3 * δ) * (η * y) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hηy
    · simp [P, P₀, hq, hδ₀]
  let M := GoldbachR581.mangoldtSum χ F
  let Z := ∑' z, GoldbachR581.dirichletCriticalZeroTerm χ (GoldbachR581.laplaceTransform F) z
  have hmain : ‖M - P + Z‖ ≤ 15 * δ := norm_short_window_remainder hχ hy hη hηδ hδ
  change ‖M - P₀ + Z‖ ≤ _
  have he : M - P₀ + Z = (M - P + Z) + (P - P₀) := by abel
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add hmain hP).trans (by ring_nf; exact le_rfl))

end GoldbachR581.Triangular





end

/- GoldbachDirichletTriangularFullZero -/
section

open Filter Finset MeasureTheory Set
open scoped Interval Topology

namespace GoldbachDensityProgression

open GoldbachR581 GoldbachR581.Triangular

private theorem positive_strip_dirichlet_order {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {z : ℂ} (hz : z.re < 1) :
    dirichletOrder χ z = (analyticOrderNatAt χ.LFunction z : ℤ) := by
  have ha : AnalyticAt ℂ χ.LFunction z := analyticAt_dirichletL_of_regular_parameter (.inl (by
    intro he
    norm_num [he] at hz))
  have hm := meromorphicOrderAt_dirichletL_ne_top χ z
  rw [ha.meromorphicOrderAt_eq] at hm
  have hn : analyticOrderAt χ.LFunction z ≠ ⊤ := by
    intro ht
    simp [ht] at hm
  apply WithTop.coe_injective
  rw [dirichletOrder_spec, ha.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hn]
  simp

/-- For a fixed positive smoothing width, the full critical-zero sum at the
real endpoints is measurable and inherits the uniform finite-sum moment bound. -/
theorem primitive_character_triangular_window_full_zero_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → (∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1 / 2) →
      ∀ x δ η : ℝ, 1 ≤ x → 0 < δ → δ ≤ (10 : ℝ)^(-13 : ℤ) → 0 < η → η ≤ 1 →
      let full := fun y : ℝ => ∑' z : ℂ, dirichletCriticalZeroTerm χ
        (laplaceTransform (difference (Real.log ((1+δ)*y)) η (Real.log y) η)) z
      Measurable full ∧ IntervalIntegrable (fun y => ‖full y‖^2) volume 1 x ∧
        (∫ y : ℝ in 1..x, ‖full y‖^2) ≤
          C * δ * x^2 * (1 + Real.log ((q : ℝ) * (2 + 2.0001/δ)))^2 := by
  classical
  obtain ⟨C, hC, hfinite⟩ := primitive_character_triangular_window_zero_energy
  refine ⟨C, hC, ?_⟩
  intro q _ χ hχ hGRH x δ η hx hδ hsmall hη hη₁
  dsimp only
  let window (y : ℝ) := difference (Real.log ((1+δ)*y)) η (Real.log y) η
  let term (y : ℝ) (z : ℂ) := dirichletCriticalZeroTerm χ (laplaceTransform (window y)) z
  let full (y : ℝ) := ∑' z : ℂ, term y z
  let M := C * δ * x^2 * (1 + Real.log ((q : ℝ) * (2 + 2.0001/δ)))^2
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hsets (n : ℕ) := GoldbachZeroCount.exists_nontrivial_character_zero_finset χ (n : ℝ)
  choose Z hZ using hsets
  have hroot (n : ℕ) (z : ℂ) (hz : z ∈ Z n) :
      0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 := by
    obtain ⟨h₀, h₁, _, hz₀⟩ := (hZ n z).mp hz
    exact ⟨h₀, h₁, hz₀⟩
  let finiteSum (n : ℕ) (y : ℝ) := ∑ z ∈ Z n, (analyticOrderNatAt χ.LFunction z : ℂ) *
    laplaceTransform (window y) z
  have hterm (n : ℕ) (y : ℝ) (z : ℂ) (hz : z ∈ Z n) :
      term y z = (analyticOrderNatAt χ.LFunction z : ℂ) * laplaceTransform (window y) z := by
    obtain ⟨h₀, h₁, _⟩ := hroot n z hz
    simp only [term, dirichletCriticalZeroTerm, ite_eq_left (show z.re ∈ Ioo (0 : ℝ) 1 from ⟨h₀,h₁⟩),
      positive_strip_dirichlet_order χ h₁, Int.cast_natCast]
  have hlim (y : ℝ) : Tendsto (fun n => finiteSum n y) atTop (𝓝 (full y)) := by
    let f := term y
    have hsum : Summable f := by
      have hdecay := laplace_difference_cubic_decay (c := Real.log ((1+δ)*y))
        (c₀ := Real.log y) hη hη le_rfl le_rfl
      exact (summable_norm_laplace_dirichletCriticalZero_of_cubic χ hdecay).of_norm
    let U (n : ℕ) := (Z n).subtype (· ∈ Function.support f)
    have hU : Tendsto U atTop atTop := by
      simp only [atTop_finset_eq_iInf, tendsto_iInf, tendsto_principal]
      intro z
      have hnz : f z.val ≠ 0 := z.property
      have hstrip : z.val.re ∈ Ioo (0 : ℝ) 1 := by
        by_contra hn
        exact hnz (by simp only [f, term, dirichletCriticalZeroTerm, ite_eq_right hn])
      have hzero : χ.LFunction z.val = 0 := by
        by_contra hn
        have hz₁ : z.val ≠ 1 := by intro he; simpa [he] using hstrip.2
        have hord : dirichletOrder χ z.val = 0 := by
          rw [dirichletOrder, order_eq_zero_of_analytic_nonzero
            (analyticAt_dirichletL_of_regular_parameter (.inl hz₁)) hn, WithTop.untop₀_zero]
        exact hnz (by simp only [f, term, dirichletCriticalZeroTerm, ite_eq_left hstrip, hord,
          Int.cast_zero, zero_mul])
      filter_upwards [eventually_ge_atTop ⌈|z.val.im|⌉₊] with n hn
      refine Finset.singleton_subset_iff.2 (Finset.mem_subtype.2 ((hZ n z.val).mpr ?_))
      exact ⟨hstrip.1, hstrip.2, (Nat.le_ceil _).trans (Nat.cast_le.mpr hn), hzero⟩
    have hsumU : HasSum (fun z : Function.support f => f z.val) (∑' z, f z) :=
      hasSum_subtype_support.2 hsum.hasSum
    refine (hsumU.comp hU).congr (fun n => ?_)
    change (∑ z ∈ U n, f z.val) = finiteSum n y
    rw [Finset.sum_subtype_eq_sum_filter]
    calc
      _ = ∑ z ∈ Z n, f z := Finset.sum_subset (Finset.filter_subset _ _) fun z hz hout => by
        by_contra hnz
        exact hout (Finset.mem_filter.mpr ⟨hz, hnz⟩)
      _ = finiteSum n y := Finset.sum_congr rfl (hterm n y)
  have hLaplace (z : ℂ) (hz : z ≠ 0) : Measurable (fun y => laplaceTransform (window y) z) := by
    have hexp (p : ℝ → ℝ) (hp : Measurable p) :
        Measurable (fun y => Complex.exp ((p y : ℂ) * z)) :=
      Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp hp).mul_const z)
    have hleft := hexp (fun y => Real.log ((1+δ)*y))
      (Real.measurable_log.comp (measurable_const.mul measurable_id))
    have hright := hexp Real.log Real.measurable_log
    have heq (y : ℝ) : laplaceTransform (window y) z =
        (Complex.exp ((Real.log ((1+δ)*y) : ℂ) * z) * mellin η z -
          Complex.exp ((Real.log y : ℂ) * z) * mellin η z) / z :=
      laplace_difference hη hη hz
    simp_rw [heq]
    exact ((hleft.mul_const _).sub (hright.mul_const _)).div_const z
  have hne (n : ℕ) (z : ℂ) (hz : z ∈ Z n) : z ≠ 0 := by
    intro he
    subst z
    simpa using (hroot n _ hz).1
  have hmeas (n : ℕ) : Measurable (finiteSum n) :=
    Finset.measurable_sum _ fun z hz => measurable_const.mul (hLaplace z (hne n z hz))
  have hfullM : Measurable full :=
    measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.mpr hlim)
  refine ⟨hfullM, ?_⟩
  let μ := volume.restrict (Ioc (1 : ℝ) x)
  let g (n : ℕ) (y : ℝ) := ‖finiteSum n y‖^2
  let f (y : ℝ) := ‖full y‖^2
  have hgint (n : ℕ) : IntervalIntegrable (g n) volume 1 x := by
    let a := fun z => GoldbachShortInterval.zeroIncrementWeight δ z * mellin η z
    let G := fun y : ℝ => ‖∑ z ∈ Z n, (analyticOrderNatAt χ.LFunction z : ℂ) * (a z * (y : ℂ)^z)‖^2
    have hG : Continuous G := by
      apply Continuous.pow (Continuous.norm ?_)
      apply continuous_finsetSum
      intro z hz
      obtain ⟨h₀, h₁, hzero⟩ := hroot n z hz
      exact continuous_const.mul (continuous_const.mul (Complex.continuous_ofReal_cpow_const
        (by rw [hGRH z h₀ h₁ hzero]; norm_num)))
    apply (hG.intervalIntegrable 1 x).congr
    intro y hy
    rw [uIoc_of_le hx] at hy
    apply congrArg (fun v : ℂ => ‖v‖^2)
    apply Finset.sum_congr rfl
    intro z hz
    rw [show laplaceTransform (window y) z = (a z) * (y : ℂ)^z from
      laplaceTransform_difference_real_endpoints hη (zero_lt_one.trans hy.1) hδ.le (hne n z hz)]
  have hg (n : ℕ) : Integrable (g n) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp (hgint n)
  have hbound (n : ℕ) : ∫ y, g n y ∂μ ≤ M := by
    rw [← intervalIntegral.integral_of_le hx]
    exact hfinite q χ hχ hGRH (Z n) (hroot n) x δ η hx hδ hsmall hη hη₁
  have hflim (y : ℝ) : Tendsto (fun n => g n y) atTop (𝓝 (f y)) := (hlim y).norm.pow 2
  have hlin : (∫⁻ y, ENNReal.ofReal (f y) ∂μ) ≤ ENNReal.ofReal M := calc
    _ = ∫⁻ y, liminf (fun n => ENNReal.ofReal (g n y)) atTop ∂μ := by
      apply lintegral_congr
      intro y
      exact (ENNReal.tendsto_ofReal (hflim y)).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ y, ENNReal.ofReal (g n y) ∂μ) atTop := by
      exact lintegral_liminf_le' fun n =>
        ENNReal.continuous_ofReal.aemeasurable.comp_aemeasurable (hg n).aemeasurable
    _ ≤ _ := by
      apply liminf_le_of_frequently_le'
      apply Frequently.of_forall
      intro n
      rw [← ofReal_integral_eq_lintegral_ofReal (hg n) (Eventually.of_forall fun y => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hbound n)
  have hnonneg : 0 ≤ᵐ[μ] f := Eventually.of_forall fun y => sq_nonneg _
  have hf : Integrable f μ := ⟨(hfullM.norm.pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hnonneg).mpr (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr hf, ?_⟩
  rw [intervalIntegral.integral_of_le hx]
  apply (ENNReal.ofReal_le_ofReal_iff hM).mp
  rwa [ofReal_integral_eq_lintegral_ofReal hf hnonneg]

end GoldbachDensityProgression
end

/- GoldbachDirichletSmoothedWindowEnergy -/
section

open Filter MeasureTheory Set
open scoped Interval

namespace GoldbachDensityProgression

open GoldbachR581 GoldbachR581.Triangular

/-- The window discrepancy with the exact principal main term has the same
uniform order of magnitude as the full critical-zero moment. -/
theorem primitive_character_smoothed_window_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → (∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1 / 2) →
      ∀ x δ η : ℝ, 2 ≤ x → 0 < δ → δ ≤ (10 : ℝ)^(-13 : ℤ) →
        0 < η → η ≤ δ → η * x ≤ 1 →
      let F := fun y : ℝ => difference (Real.log ((1+δ)*y)) η (Real.log y) η
      let E := fun y : ℝ => mangoldtSum χ (F y) - (if q = 1 then ((δ * y : ℝ) : ℂ) else 0)
      AEMeasurable E (volume.restrict (Ioc (2 : ℝ) x)) →
      IntervalIntegrable (fun y => ‖E y‖^2) volume 2 x ∧
        (∫ y : ℝ in 2..x, ‖E y‖^2) ≤
          C * δ * x^2 * (1 + Real.log ((q : ℝ) * (2 + 2.0001/δ)))^2 := by
  obtain ⟨C, hC, hz⟩ := primitive_character_triangular_window_full_zero_energy
  refine ⟨2 * C + 648, by positivity, ?_⟩
  intro q _ χ hχ hGRH x δ η hx hδ hδsmall hη hηδ hηx
  dsimp only
  let F := fun y : ℝ => difference (Real.log ((1+δ)*y)) η (Real.log y) η
  let E := fun y : ℝ => mangoldtSum χ (F y) - (if q = 1 then ((δ * y : ℝ) : ℂ) else 0)
  let Z := fun y : ℝ => ∑' z : ℂ, dirichletCriticalZeroTerm χ (laplaceTransform (F y)) z
  let V := fun y : ℝ => ‖Z y‖ ^ 2
  let R := 648 * δ^2
  let L := 1 + Real.log ((q : ℝ) * (2 + 2.0001/δ))
  intro he
  have hx₂ : (2 : ℝ) ≤ x := hx
  have hδ₂ : δ ≤ 1 / 2 := hδsmall.trans (by norm_num)
  obtain ⟨_, hZi, hZ⟩ := hz q χ hχ hGRH x δ η (by linarith) hδ hδsmall hη
    (hηδ.trans (hδ₂.trans (by norm_num)))
  change IntervalIntegrable V volume 1 x at hZi
  change (∫ y in 1..x, V y) ≤ C * δ * x^2 * L^2 at hZ
  have hpoint {y : ℝ} (hlo : 2 ≤ y) (hhi : y ≤ x) :
      ‖E y‖^2 ≤ 2 * V y + R := by
    have hηy := (mul_le_mul_of_nonneg_left hhi hη.le).trans hηx
    have hr : ‖E y + Z y‖ ≤ 18 * δ :=
      norm_short_window_remainder_sharp_main hχ hlo hη hηδ hδ₂ hηy
    have heq : E y = (E y + Z y) + -(Z y) := by abel
    have hnorm : ‖E y‖ ≤ ‖Z y‖ + 18 * δ := by
      calc
        _ ≤ ‖E y + Z y‖ + ‖-(Z y)‖ := by
          conv_lhs => rw [heq]
          exact norm_add_le _ _
        _ ≤ _ := by rw [norm_neg]; linarith only [hr]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    dsimp only [V, R]
    nlinarith only [hsq, sq_nonneg (‖Z y‖ - 18 * δ)]
  have hV : IntervalIntegrable V volume 2 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx₂).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : (1 : ℝ) ≤ x)).mp hZi).mono_set
        (Ioc_subset_Ioc_left (by norm_num)))
  have hupper : IntervalIntegrable (fun y => 2 * V y + R) volume 2 x :=
    (hV.const_mul _).add intervalIntegrable_const
  have hE : IntervalIntegrable (fun y => ‖E y‖^2) volume 2 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx₂]
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx₂).mp hupper).mono_nonneg
      (he.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact hpoint hy.1.le hy.2
  have hV₂ : (∫ y in 2..x, V y) ≤ C * δ * x^2 * L^2 := by
    apply le_trans ?_ hZ
    exact intervalIntegral.integral_mono_interval (by norm_num) hx₂ le_rfl
      (Eventually.of_forall fun _ => sq_nonneg _) hZi
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from Nat.pos_of_neZero _)
  have hL : 1 ≤ L := by
    have ha : (1 : ℝ) ≤ 2 + 2.0001 / δ := by linarith only [div_nonneg (by norm_num : 0 ≤ (2.0001 : ℝ)) hδ.le]
    dsimp [L]
    linarith only [Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq ha)]
  have hrest : (x - 2) * R ≤ 648 * δ * x^2 * L^2 := by
    have hdx : (x - 2) * δ ≤ x^2 := by
      calc
        _ ≤ (x - 2) * 1 := mul_le_mul_of_nonneg_left (by linarith only [hδ₂]) (by linarith)
        _ ≤ _ := by nlinarith only [sq_nonneg x, mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ x - 2 by linarith)]
    have hxx : x^2 ≤ x^2 * L^2 := by
      calc
        _ = x^2 * 1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [hL, sq_nonneg (L-1)]) (sq_nonneg _)
    dsimp only [R]
    calc
      _ = (648 * δ) * ((x - 2) * δ) := by ring
      _ ≤ (648 * δ) * (x^2 * L^2) := mul_le_mul_of_nonneg_left (hdx.trans hxx) (by positivity)
      _ = _ := by ring
  refine ⟨hE, ?_⟩
  calc
    _ ≤ ∫ y in 2..x, 2 * V y + R :=
      intervalIntegral.integral_mono_on hx₂ hE hupper (fun _ hy => hpoint hy.1 hy.2)
    _ = 2 * (∫ y in 2..x, V y) + (x - 2) * R := by
      rw [intervalIntegral.integral_add (hV.const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp [smul_eq_mul]
    _ ≤ 2 * (C * δ * x^2 * L^2) + 648 * δ * x^2 * L^2 :=
      show _ from add_le_add (mul_le_mul_of_nonneg_left hV₂ (by norm_num)) hrest
    _ = _ := by ring

end GoldbachDensityProgression

end

/- GoldbachDirichletSharpWindowEnergy -/
section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace GoldbachDensityProgression

open GoldbachR581 GoldbachR581.Triangular

/-- Uniform mean square for the actual Mangoldt sum in a multiplicative
short window, for primitive Dirichlet characters on the critical line. -/
theorem primitive_character_sharp_multiplicative_window_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → (∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1 / 2) →
      ∀ x δ : ℝ, 2 ≤ x → 0 < δ → δ ≤ (10 : ℝ)^(-13 : ℤ) →
      let E := fun y : ℝ => sharpMangoldtWindow χ δ y - (if q = 1 then ((δ * y : ℝ) : ℂ) else 0)
      IntervalIntegrable (fun y => ‖E y‖^2) volume 2 x ∧
        (∫ y : ℝ in 2..x, ‖E y‖^2) ≤
          C * δ * x^2 * (1 + Real.log ((q : ℝ) * (2 + 2.0001/δ)))^2 := by
  obtain ⟨C, hC, hsmoothed⟩ := primitive_character_smoothed_window_energy
  refine ⟨C, hC, ?_⟩
  intro q _ χ hχ hGRH x δ hx hδ hs
  dsimp only
  let μ := volume.restrict (Ioc (2 : ℝ) x)
  let a := min δ (1/x)
  let η (n : ℕ) := a * (1 / ((n : ℝ)+1))
  let main (y : ℝ) : ℂ := if q = 1 then ((δ * y : ℝ) : ℂ) else 0
  let smooth (n : ℕ) (y : ℝ) :=
    mangoldtSum χ (difference (Real.log ((1+δ)*y)) (η n) (Real.log y) (η n)) - main y
  let sharp (y : ℝ) := sharpMangoldtWindow χ δ y - main y
  let M := C * δ * x^2 * (1 + Real.log ((q : ℝ) * (2 + 2.0001/δ)))^2
  have ha : 0 < a := lt_min hδ (div_pos zero_lt_one (by linarith))
  have hη (n : ℕ) : 0 < η n := by dsimp only [η]; positivity
  have hηa (n : ℕ) : η n ≤ a := by
    dsimp only [η]
    apply mul_le_of_le_one_right ha.le
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hlim : Tendsto η atTop (𝓝 0) := by
    simpa only [η, mul_zero] using
      (tendsto_const_nhds (x := a)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hy : ∀ᵐ y ∂μ, 0 < y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    linarith only [hy.1]
  have hmain : Measurable main := by
    by_cases hq : q = 1
    · have hp : Continuous (fun y : ℝ => ((δ * y : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)
      simpa only [main, ite_eq_left hq] using hp.measurable
    · simp only [main, ite_eq_right hq]; exact measurable_const
  have hsmooth (n : ℕ) : Measurable (smooth n) :=
    (measurable_mangoldtSum_real_window χ δ (hη n)).sub hmain
  have hsharp : Measurable sharp := (measurable_sharpMangoldtWindow χ δ).sub hmain
  let f : ℝ → ℝ := fun y => ‖sharp y‖^2
  let g : ℕ → ℝ → ℝ := fun n y => ‖smooth n y‖^2
  have hMh : 0 ≤ M := by dsimp only [M]; positivity
  have hevent :=
    ae_eventually_mangoldtSum_real_window_eq_sharp χ hδ.le hy
      (Eventually.of_forall hη) hlim
  have hconv : ∀ᵐ y ∂μ, Tendsto (fun n => g n y) atTop (𝓝 (f y)) := by
    filter_upwards [hevent] with y hy
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [hy] with n hn
    dsimp only [f, g, smooth, sharp]
    rw [hn]
  have hg (n : ℕ) : Integrable (g n) μ ∧ ∫ y, g n y ∂μ ≤ M := by
    have hηδ := (hηa n).trans (min_le_left _ _)
    have hx₀ : 0 < x := by linarith
    have hηx : η n * x ≤ 1 := (le_div_iff₀ hx₀).mp ((hηa n).trans (min_le_right _ _))
    obtain ⟨hi, hb⟩ := hsmoothed q χ hχ hGRH x δ (η n) hx hδ hs
      (hη n) hηδ hηx (hsmooth n).aemeasurable
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp hi, ?_⟩
    rw [← intervalIntegral.integral_of_le hx]
    exact hb
  have hlin : (∫⁻ y, ENNReal.ofReal (f y) ∂μ) ≤ ENNReal.ofReal M := calc
    _ = ∫⁻ y, liminf (fun n => ENNReal.ofReal (g n y)) atTop ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hconv] with y hy
      exact (ENNReal.tendsto_ofReal hy).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ y, ENNReal.ofReal (g n y) ∂μ) atTop := by
      exact lintegral_liminf_le' fun n =>
        ENNReal.continuous_ofReal.aemeasurable.comp_aemeasurable (hg n).1.aemeasurable
    _ ≤ _ := by
      apply liminf_le_of_frequently_le'
      apply Frequently.of_forall
      intro n
      rw [← ofReal_integral_eq_lintegral_ofReal (hg n).1 (Eventually.of_forall fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hg n).2
  have hf_nonneg : 0 ≤ᵐ[μ] f := Eventually.of_forall fun _ => sq_nonneg _
  have hfi : Integrable f μ :=
    ⟨(hsharp.norm.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hf_nonneg).mpr (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr hfi, ?_⟩
  rw [intervalIntegral.integral_of_le hx]
  apply (ENNReal.ofReal_le_ofReal_iff hMh).mp
  rwa [ofReal_integral_eq_lintegral_ofReal hfi hf_nonneg]

end GoldbachDensityProgression



end

/- GoldbachDirichletFixedWindowEnergy -/
section

open MeasureTheory

namespace GoldbachDirichletFixedWindow

/-- Uniform fixed-length short-window mean square for primitive Dirichlet characters
whose nontrivial zeros lie on the critical line. -/
theorem primitive_character_sharp_fixed_window_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → (∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1 / 2) →
      ∀ X h : ℝ, 2 ≤ X → 0 < h → h ≤ (10 : ℝ) ^ (-13 : ℤ) * X / 3 →
        (∫ y : ℝ in X..(2 * X), ‖fixedMangoldtWindow χ h y -
          (if q = 1 then (h : ℂ) else 0)‖ ^ 2) ≤
          C * h * X * (1 + Real.log ((q : ℝ) * (2 + 4.0002 * X / h))) ^ 2 := by
  obtain ⟨C, hC, hEnergy⟩ := GoldbachDensityProgression.primitive_character_sharp_multiplicative_window_energy
  refine ⟨324 * C, by positivity, ?_⟩
  intro q _ χ hχ hGRH X h hX hh hcap
  exact fixed_window_energy_of_sharp χ hC.le (hEnergy q χ hχ hGRH) hX hh hcap

end GoldbachDirichletFixedWindow

end

/- GoldbachShortCharacterCorrection -/
section

namespace GoldbachShortCharacterTransfer

open ArithmeticFunction Finset GoldbachDensityProgression
open scoped Classical

/-- The twisted von Mangoldt sum minus the principal-character window mass. -/
noncomputable def windowError {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) (M : ℂ) : ℂ :=
  (∑ n ∈ S, χ (n : ZMod q) * (vonMangoldt n : ℂ)) -
    (if χ = 1 then M else 0)

/-- Primitivization affects a window only at the prime powers having a prime base
in the modulus. It suffices to bound the upper endpoint of the window. -/
theorem windowError_primitiveCharacter {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {S : Finset ℕ} {Y : ℕ} (hY : 0 < Y) (hS : S ⊆ Finset.range (Y + 1)) (M : ℂ) :
    ‖windowError χ S M - windowError χ.primitiveCharacter S M‖ ≤
      (Real.log (q : ℝ) / Real.log 2) * Real.log (Y : ℝ) := by
  classical
  have hone : χ = 1 ↔ χ.primitiveCharacter = 1 := by
    simpa only [χ.changeLevel_primitiveCharacter] using
      (DirichletCharacter.changeLevel_eq_one_iff (χ := χ.primitiveCharacter)
        χ.conductor_dvd_level)
  let delta (n : ℕ) : ℂ := χ (n : ZMod q) * (vonMangoldt n : ℂ) -
    χ.primitiveCharacter (n : ZMod χ.conductor) * (vonMangoldt n : ℂ)
  have hterm (n : ℕ) : ‖delta n‖ ≤ if ¬ n.Coprime q then vonMangoldt n else 0 := by
    by_cases hn : n.Coprime q
    · have he := χ.primitiveCharacter_apply_of_isCoprime (a := (n : ℤ)) hn.cast
      push_cast at he
      simp [delta, he, hn]
    · have hz : χ (n : ZMod q) = 0 :=
        MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime n q).mp hn)
      simp only [delta, hz, zero_mul, zero_sub, norm_neg, norm_mul,
        Complex.norm_of_nonneg (vonMangoldt_nonneg (n := n)), ite_eq_left hn]
      exact mul_le_of_le_one_left vonMangoldt_nonneg (χ.primitiveCharacter.norm_le_one _)
  have hdiff : windowError χ S M - windowError χ.primitiveCharacter S M =
      ∑ n ∈ S, delta n := by
    by_cases hp : χ = 1
    · simp only [windowError, delta, Finset.sum_sub_distrib, ite_eq_left hp,
        ite_eq_left (hone.mp hp)]
      abel
    · simp only [windowError, delta, Finset.sum_sub_distrib, ite_eq_right hp,
        ite_eq_right (mt hone.mpr hp), sub_zero]
  rw [hdiff]
  calc
    _ ≤ ∑ n ∈ S, ‖delta n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ S, (if ¬n.Coprime q then vonMangoldt n else 0) :=
      Finset.sum_le_sum fun n _ => hterm n
    _ = ∑ n ∈ S.filter (fun n => ¬ n.Coprime q), vonMangoldt n := by rw [Finset.sum_filter]
    _ ≤ ∑ n ∈ (Finset.range (Y + 1)).filter (fun n => ¬n.Coprime q), vonMangoldt n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hS)
        (fun _ _ _ => vonMangoldt_nonneg)
    _ ≤ _ := sum_vonMangoldt_not_coprime_le_logs q Y (NeZero.pos q) hY

end GoldbachShortCharacterTransfer



end

/- GoldbachShortCharacterTransfer -/
section

namespace GoldbachShortCharacterTransfer

open ArithmeticFunction Finset GoldbachDensityProgression
open scoped Classical

private theorem norm_sq_sum_mul_le {ι : Type*} [Fintype ι] (c e : ι → ℂ) :
    ‖∑ i, c i * e i‖ ^ 2 ≤ (∑ i, ‖c i‖ ^ 2) * (∑ i, ‖e i‖ ^ 2) := by
  classical
  have h := norm_sum_le (Finset.univ : Finset ι) (fun i => c i * e i)
  simp_rw [norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖c i‖) (fun i => ‖e i‖))

set_option maxHeartbeats 1200000 in
/-- A single reduced class's squared error is dominated by the average squared
character error. The pointwise form can be integrated over any window family. -/
theorem residue_window_error_sq {q : ℕ} [NeZero q] {a : ℕ} (ha : a.Coprime q)
    (S : Finset ℕ) (M : ℝ) :
    |(∑ n ∈ S.filter (fun n => n % q = a % q), vonMangoldt n) -
        M / (q.totient : ℝ)| ^ 2 ≤
      (∑ χ : DirichletCharacter ℂ q, ‖windowError χ S M‖ ^ 2) / (q.totient : ℝ) := by
  classical
  let realSum : ℝ := ∑ n ∈ S.filter (fun n => n % q = a % q), vonMangoldt n
  let t := (a : ZMod q)⁻¹
  let tw (χ : DirichletCharacter ℂ q) : ℂ :=
    ∑ n ∈ S, χ (n : ZMod q) * (vonMangoldt n : ℂ)
  let principal (χ : DirichletCharacter ℂ q) : ℂ := if χ = 1 then (M : ℂ) else 0
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).2 ha
  have ht : IsUnit t := isUnit_of_dvd_one ⟨(a : ZMod q), (ZMod.inv_mul_of_unit _ hu).symm⟩
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hres : realSum = ∑ n ∈ S, vonMangoldt.residueClass (a : ZMod q) n := by
    simp only [realSum, Finset.sum_filter, ArithmeticFunction.vonMangoldt.residueClass,
      Set.indicator_apply, Set.mem_ofPred_eq, ZMod.natCast_eq_natCast_iff']
  have hexpand : (realSum : ℂ) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ t * tw χ := by
    rw [hres, Complex.ofReal_sum]
    simp_rw [ArithmeticFunction.vonMangoldt.residueClass_apply hu]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro χ _
    simp only [tw, t, Finset.mul_sum, mul_assoc]
  have hmain : (∑ χ : DirichletCharacter ℂ q, χ t * principal χ) = (M : ℂ) := by
    simp [principal, mul_ite, MulChar.one_apply ht]
  have herr : ((realSum - M / (q.totient : ℝ) : ℝ) : ℂ) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ t * windowError χ S M := by
    rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast, hexpand]
    have hw (χ : DirichletCharacter ℂ q) : windowError χ S M = tw χ - principal χ := by
      by_cases hχ : χ = 1 <;> simp [windowError, tw, principal, hχ]
    simp only [hw, mul_sub, Finset.sum_sub_distrib, hmain, div_eq_mul_inv]
    ring
  have hsq : (∑ χ : DirichletCharacter ℂ q, ‖χ t‖ ^ 2) ≤ (q.totient : ℝ) := by
    calc
      _ ≤ ∑ _χ : DirichletCharacter ℂ q, (1 : ℝ) :=
        Finset.sum_le_sum fun χ _ => by
          simpa using pow_le_pow_left₀ (norm_nonneg _) (χ.norm_le_one t) 2
      _ = _ := by simp [hcard]
  change |realSum - M / (q.totient : ℝ)| ^ 2 ≤ _
  rw [← Real.norm_eq_abs, ← Complex.norm_real, herr, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  calc
    _ ≤ ((q.totient : ℝ)⁻¹) ^ 2 * ((q.totient : ℝ) *
          ∑ χ : DirichletCharacter ℂ q, ‖windowError χ S M‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (norm_sq_sum_mul_le (fun χ : DirichletCharacter ℂ q => χ t)
        (fun χ => windowError χ S M)).trans
          (mul_le_mul_of_nonneg_right hsq (sum_nonneg fun _ _ => sq_nonneg _))
    _ = _ := by field_simp [ne_of_gt hφ]

end GoldbachShortCharacterTransfer




end

/- GoldbachShortAdditiveTransfer -/
section

namespace GoldbachShortCharacterTransfer

open Finset ArithmeticFunction GoldbachDensity GoldbachDensityProgression
open scoped Classical ComplexConjugate

private theorem norm_sq_le_two_norm_sub_sq_add (x y : ℂ) :
    ‖x‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa using norm_add_le (x - y) y
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (by nlinarith only [sq_nonneg (‖x - y‖ - ‖y‖)])

private theorem card_dirichlet_eq_totient (q : ℕ) [NeZero q] :
    Fintype.card (DirichletCharacter ℂ q) = q.totient := by
  rw [← Nat.card_eq_fintype_card]
  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q

private theorem sum_windowError_sq_le_primitive {q : ℕ} [NeZero q] {S : Finset ℕ}
    {Y : ℕ} (hY : 0 < Y) (hS : S ⊆ range (Y + 1)) (M : ℂ) :
    let E := (Real.log (q : ℝ) / Real.log 2) * Real.log (Y : ℝ)
    (∑ χ : DirichletCharacter ℂ q, ‖windowError χ S M‖ ^ 2) ≤
      2 * (q.totient : ℝ) * E ^ 2 +
        2 * ∑ χ : DirichletCharacter ℂ q, ‖windowError χ.primitiveCharacter S M‖ ^ 2 := by
  intro E
  have hE (χ : DirichletCharacter ℂ q) :
      ‖windowError χ S M - windowError χ.primitiveCharacter S M‖ ^ 2 ≤ E ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (windowError_primitiveCharacter χ hY hS M) 2
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ q,
          (2 * E ^ 2 + 2 * ‖windowError χ.primitiveCharacter S M‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro χ _
      exact (norm_sq_le_two_norm_sub_sq_add _ _).trans
        (add_le_add (mul_le_mul_of_nonneg_left (hE χ) (by norm_num : (0 : ℝ) ≤ 2)) le_rfl)
    _ = _ := by
      have hs : (∑ χ : DirichletCharacter ℂ q,
          2 * ‖windowError χ.primitiveCharacter S M‖ ^ 2) =
            2 * (∑ χ : DirichletCharacter ℂ q,
              ‖windowError χ.primitiveCharacter S M‖ ^ 2) :=
        (Finset.mul_sum ..).symm
      rw [Finset.sum_add_distrib, hs]
      simp only [Finset.sum_const, Finset.card_univ, card_dirichlet_eq_totient, nsmul_eq_mul]
      ring

/-- A reduced residue class receives the average of the primitive-character
squared errors and a uniform logarithmic correction. -/
theorem residue_window_error_sq_le_primitive {q : ℕ} [NeZero q] {a : ℕ} (ha : a.Coprime q)
    {S : Finset ℕ} {Y : ℕ} (hY : 0 < Y) (hS : S ⊆ range (Y + 1)) (M : ℝ) :
    let E := (Real.log (q : ℝ) / Real.log 2) * Real.log (Y : ℝ)
    |(∑ n ∈ S.filter (fun n => n % q = a % q), vonMangoldt n) - M / (q.totient : ℝ)| ^ 2 ≤
      2 * E ^ 2 + (2 * (∑ χ : DirichletCharacter ℂ q,
        ‖windowError χ.primitiveCharacter S M‖ ^ 2)) / (q.totient : ℝ) := by
  intro E
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  apply (residue_window_error_sq ha S M).trans
  apply (div_le_div_of_nonneg_right (sum_windowError_sq_le_primitive (q := q) hY hS (M : ℂ))
    hφ.le).trans_eq
  change (2 * (q.totient : ℝ) * E ^ 2 +
      2 * ∑ χ : DirichletCharacter ℂ q, ‖windowError χ.primitiveCharacter S M‖ ^ 2) /
        (q.totient : ℝ) = _
  field_simp [ne_of_gt hφ]

private theorem charCoefficient_sq_sum_le {q : ℕ} [NeZero q] (g : (ZMod q)ˣ → ℂ)
    (hg : ∀ u, ‖g u‖ ≤ 1) :
    ∑ χ : DirichletCharacter ℂ q, ‖charCoefficient g χ‖ ^ 2 ≤ 1 := by
  classical
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hconj (χ : DirichletCharacter ℂ q) :
      conj (charCoefficient g χ) =
        (∑ u : (ZMod q)ˣ, conj (g u) * χ (u : ZMod q)) / (q.totient : ℂ) := by
    simp [charCoefficient]
  have he : (∑ χ : DirichletCharacter ℂ q, charCoefficient g χ * conj (charCoefficient g χ)) =
      (∑ u : (ZMod q)ˣ, g u * conj (g u)) / (q.totient : ℂ) := by
    simp_rw [hconj, mul_div_assoc', Finset.mul_sum, ← mul_assoc,
      mul_right_comm (charCoefficient g _) (conj _)]
    rw [← Finset.sum_div, Finset.sum_comm]
    simp_rw [← Finset.sum_mul, charCoefficient_inversion]
  have hp : (∑ χ : DirichletCharacter ℂ q, ‖charCoefficient g χ‖ ^ 2) =
      (∑ u : (ZMod q)ˣ, ‖g u‖ ^ 2) / (q.totient : ℝ) := by
    exact_mod_cast
      (by simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq] using he :
        (∑ χ : DirichletCharacter ℂ q, ((‖charCoefficient g χ‖ ^ 2 : ℝ) : ℂ)) =
          (∑ u : (ZMod q)ˣ, ((‖g u‖ ^ 2 : ℝ) : ℂ)) / (q.totient : ℂ))
  rw [hp, div_le_one hφ]
  calc
    _ ≤ ∑ _u : (ZMod q)ˣ, (1 : ℝ) :=
      Finset.sum_le_sum fun u _ => by simpa using pow_le_pow_left₀ (norm_nonneg _) (hg u) 2
    _ = _ := by simp [ZMod.card_units_eq_totient]

private theorem norm_mul_charCoefficient_sq_le {q : ℕ} [NeZero q] (g : (ZMod q)ˣ → ℂ)
    (hg : ∀ u, ‖g u‖ ≤ 1) (E : DirichletCharacter ℂ q → ℂ) :
    ‖∑ χ : DirichletCharacter ℂ q, charCoefficient g χ * E χ‖ ^ 2 ≤
      ∑ χ : DirichletCharacter ℂ q, ‖E χ‖ ^ 2 := by
  classical
  have h := norm_sum_le (univ : Finset (DirichletCharacter ℂ q))
    (fun χ => charCoefficient g χ * E χ)
  simp_rw [norm_mul] at h
  calc
    _ ≤ (∑ χ : DirichletCharacter ℂ q, ‖charCoefficient g χ‖ * ‖E χ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    _ ≤ (∑ χ : DirichletCharacter ℂ q, ‖charCoefficient g χ‖ ^ 2) *
        ∑ χ : DirichletCharacter ℂ q, ‖E χ‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq univ _ _
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (charCoefficient_sq_sum_le g hg)
        (sum_nonneg fun _ _ => sq_nonneg (‖E _‖))

set_option maxHeartbeats 1000000 in
/-- A bounded weight on residue classes, including an additive phase restricted
to a given residue class, receives the sum of primitive-character squared errors.
Only the logarithmic cost of the prime powers dividing the level is lost. -/
theorem bounded_weight_window_error_sq_le_primitive {q : ℕ} [NeZero q] (g : ZMod q → ℂ)
    (hg : ∀ u, ‖g u‖ ≤ 1) {S : Finset ℕ} {Y : ℕ} (hY : 0 < Y)
    (hS : S ⊆ range (Y + 1)) (M : ℂ) :
    let E := (Real.log (q : ℝ) / Real.log 2) * Real.log (Y : ℝ)
    ‖(∑ n ∈ S, g (n : ZMod q) * (vonMangoldt n : ℂ)) -
        charCoefficient (fun u : (ZMod q)ˣ => g (u : ZMod q)) 1 * M‖ ^ 2 ≤
      (2 + 4 * (q.totient : ℝ)) * E ^ 2 + 4 *
        ∑ χ : DirichletCharacter ℂ q, ‖windowError χ.primitiveCharacter S M‖ ^ 2 := by
  classical
  intro E
  let c := charCoefficient (fun u : (ZMod q)ˣ => g (u : ZMod q))
  let A := ∑ n ∈ S, g (n : ZMod q) * (vonMangoldt n : ℂ)
  let R := ∑ χ : DirichletCharacter ℂ q,
    c χ * (∑ n ∈ S, χ (n : ZMod q) * (vonMangoldt n : ℂ))
  let M' := c 1 * M
  have hR : R = ∑ n ∈ S, (∑ χ : DirichletCharacter ℂ q, c χ * χ (n : ZMod q)) *
      (vonMangoldt n : ℂ) := by
    simp only [R, Finset.mul_sum, ← mul_assoc, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hnonunit : ‖A - R‖ ≤ E := by
    have hterm (n : ℕ) :
        ‖g (n : ZMod q) * (vonMangoldt n : ℂ) -
          (∑ χ : DirichletCharacter ℂ q, c χ * χ (n : ZMod q)) * (vonMangoldt n : ℂ)‖ ≤
          if ¬ n.Coprime q then vonMangoldt n else 0 := by
      by_cases hn : n.Coprime q
      · have hinv := charCoefficient_inversion (fun u : (ZMod q)ˣ => g (u : ZMod q))
          (ZMod.unitOfCoprime n hn)
        simp only [ZMod.coe_unitOfCoprime] at hinv
        simp [c, hinv, hn]
      · have hz (χ : DirichletCharacter ℂ q) : χ (n : ZMod q) = 0 :=
          MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime n q).mp hn)
        simp only [hz, mul_zero, Finset.sum_const_zero, zero_mul, sub_zero, norm_mul,
          Complex.norm_of_nonneg (vonMangoldt_nonneg (n := n)), ite_eq_left hn]
        exact mul_le_of_le_one_left vonMangoldt_nonneg (hg _)
    dsimp only [A]
    rw [hR, ← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ n ∈ S, (if ¬ n.Coprime q then vonMangoldt n else 0) :=
        Finset.sum_le_sum fun n _ => hterm n
      _ = ∑ n ∈ S.filter (fun n => ¬ n.Coprime q), vonMangoldt n := by rw [Finset.sum_filter]
      _ ≤ ∑ n ∈ (range (Y + 1)).filter (fun n => ¬ n.Coprime q), vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hS)
          (fun _ _ _ => vonMangoldt_nonneg)
      _ ≤ E := sum_vonMangoldt_not_coprime_le_logs q Y (NeZero.pos q) hY
  have hcentral : R - M' = ∑ χ : DirichletCharacter ℂ q, c χ * windowError χ S M := by
    have hmain : M' = ∑ χ : DirichletCharacter ℂ q, c χ * (if χ = 1 then M else 0) := by
      simp [M', mul_ite]
    dsimp only [R]
    rw [hmain, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro χ _
    by_cases hχ : χ = 1 <;> simp [windowError, hχ, mul_sub]
  have hcentral' : ‖R - M'‖ ^ 2 ≤ ∑ χ : DirichletCharacter ℂ q, ‖windowError χ S M‖ ^ 2 := by
    rw [hcentral]
    exact norm_mul_charCoefficient_sq_le _ (fun u => hg _) _
  change ‖A - M'‖ ^ 2 ≤ _
  have h := norm_sq_le_two_norm_sub_sq_add (A - M') (R - M')
  rw [show A - M' - (R - M') = A - R by abel] at h
  have hE2 := pow_le_pow_left₀ (norm_nonneg _) hnonunit 2
  calc
    _ ≤ 2 * E ^ 2 + 2 * ∑ χ : DirichletCharacter ℂ q, ‖windowError χ S M‖ ^ 2 :=
      h.trans (add_le_add (mul_le_mul_of_nonneg_left hE2 (by norm_num : (0 : ℝ) ≤ 2))
        (mul_le_mul_of_nonneg_left hcentral' (by norm_num : (0 : ℝ) ≤ 2)))
    _ ≤ 2 * E ^ 2 + 2 * (2 * (q.totient : ℝ) * E ^ 2 +
        2 * ∑ χ : DirichletCharacter ℂ q, ‖windowError χ.primitiveCharacter S M‖ ^ 2) := by
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (sum_windowError_sq_le_primitive (q := q) hY hS M)
          (by norm_num : (0 : ℝ) ≤ 2))
    _ = _ := by ring

end GoldbachShortCharacterTransfer





end

/- GoldbachShortWindowEnergyTransfer -/
section

namespace GoldbachShortCharacterTransfer

open Finset ArithmeticFunction MeasureTheory GoldbachDensity
open scoped Interval Classical

/-- The short-window error against the unit-group mean of the residue weight. -/
noncomputable def boundedWindowError {q : ℕ} [NeZero q] (g : ZMod q → ℂ)
    (S : Finset ℕ) (M : ℂ) : ℂ :=
  (∑ n ∈ S, g (n : ZMod q) * (vonMangoldt n : ℂ)) -
    charCoefficient (fun u : (ZMod q)ˣ => g (u : ZMod q)) 1 * M

/-- Uniform primitive-character mean-square bounds imply the bound for an
arbitrary residue weight of modulus at most one. The endpoints can be
measurable functions, so this includes additive and multiplicative windows. -/
theorem bounded_weight_window_energy_of_primitive {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (hg : ∀ u, ‖g u‖ ≤ 1) (l u : ℝ → ℕ) (M : ℝ → ℂ)
    (hl : Measurable l) (hu : Measurable u) (hM : Measurable M)
    {Y : ℕ} (hY : 0 < Y) {a b : ℝ} (hab : a ≤ b)
    (hYupper : ∀ y ∈ Set.Icc a b, u y ≤ Y) (B : ℝ)
    (hprim : ∀ χ : DirichletCharacter ℂ q,
      IntervalIntegrable (fun y => ‖windowError χ.primitiveCharacter
        (Ioc (l y) (u y)) (M y)‖ ^ 2) volume a b ∧
      (∫ y in a..b, ‖windowError χ.primitiveCharacter (Ioc (l y) (u y)) (M y)‖ ^ 2) ≤ B) :
    let E := (Real.log (q : ℝ) / Real.log 2) * Real.log (Y : ℝ)
    IntervalIntegrable (fun y => ‖boundedWindowError g (Ioc (l y) (u y)) (M y)‖ ^ 2)
        volume a b ∧
      (∫ y in a..b, ‖boundedWindowError g (Ioc (l y) (u y)) (M y)‖ ^ 2) ≤
        (b - a) * (2 + 4 * (q.totient : ℝ)) * E ^ 2 + 4 * (q.totient : ℝ) * B := by
  intro E
  let F (y : ℝ) := ‖boundedWindowError g (Ioc (l y) (u y)) (M y)‖ ^ 2
  let J (χ : DirichletCharacter ℂ q) (y : ℝ) :=
    ‖windowError χ.primitiveCharacter (Ioc (l y) (u y)) (M y)‖ ^ 2
  let D := (2 + 4 * (q.totient : ℝ)) * E ^ 2
  let H (y : ℝ) := D + 4 * ∑ χ : DirichletCharacter ℂ q, J χ y
  have hF : Measurable F := by
    let mangoldt (p : ℕ × ℕ) :=
      ∑ n ∈ Ioc p.1 p.2, g (n : ZMod q) * (vonMangoldt n : ℂ)
    have hfun : Measurable mangoldt := measurable_of_countable _
    have hfun' : Measurable (fun y => mangoldt (l y, u y)) := hfun.comp (hl.prodMk hu)
    have herr : Measurable (fun y => boundedWindowError g (Ioc (l y) (u y)) (M y)) := by
      have he :
          (fun y => boundedWindowError g (Ioc (l y) (u y)) (M y)) =
            (fun y => mangoldt (l y, u y)) -
              (fun _ : ℝ => charCoefficient (fun u : (ZMod q)ˣ => g (u : ZMod q)) 1) * M := by
        funext y
        simp [boundedWindowError, mangoldt]
      rw [he]
      exact hfun'.sub (measurable_const.mul hM)
    exact herr.norm.pow_const 2
  have hJ (χ : DirichletCharacter ℂ q) : IntervalIntegrable (J χ) volume a b :=
    (hprim χ).1
  have hsum : IntervalIntegrable (fun y => ∑ χ : DirichletCharacter ℂ q, J χ y) volume a b := by
    have he : (fun y => ∑ χ : DirichletCharacter ℂ q, J χ y) = ∑ χ, J χ := by
      funext y
      rw [Finset.sum_apply]
    rw [he]
    exact IntervalIntegrable.sum univ (fun χ _ => hJ χ)
  have hsum4 := hsum.const_mul (4 : ℝ)
  have hD : IntervalIntegrable (fun _ : ℝ => D) volume a b := intervalIntegrable_const
  have hH : IntervalIntegrable H volume a b := hD.add hsum4
  have hpt (y : ℝ) (hy : y ∈ Set.Icc a b) : F y ≤ H y := by
    have hS : Ioc (l y) (u y) ⊆ range (Y + 1) := by
      intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_Ioc.mp hn).2.trans (hYupper y hy)))
    exact bounded_weight_window_error_sq_le_primitive g hg hY hS (M y)
  have hFint : IntervalIntegrable F volume a b := by
    apply hH.mono_fun' hF.aestronglyMeasurable
    rw [Set.uIoc_of_le hab]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt y (Set.Ioc_subset_Icc_self hy)
  refine ⟨hFint, (intervalIntegral.integral_mono_on hab hFint hH hpt).trans ?_⟩
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hJbound : (∑ χ : DirichletCharacter ℂ q, ∫ y in a..b, J χ y) ≤ (q.totient : ℝ) * B := by
    calc
      _ ≤ ∑ _χ : DirichletCharacter ℂ q, B := Finset.sum_le_sum fun χ _ => (hprim χ).2
      _ = _ := by simp [hcard]
  unfold H
  rw [intervalIntegral.integral_add hD hsum4, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun χ _ => hJ χ)]
  change (b - a) * ((2 + 4 * (q.totient : ℝ)) * E ^ 2) +
      4 * (∑ χ : DirichletCharacter ℂ q, ∫ y in a..b, J χ y) ≤ _
  rw [← mul_assoc]
  rw [mul_assoc (4 : ℝ) (q.totient : ℝ) B]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hJbound (by norm_num : (0 : ℝ) ≤ 4))

end GoldbachShortCharacterTransfer



end

/- GoldbachShortPeriodicEnergy -/
section

namespace GoldbachShortPeriodicEnergy

open Finset MeasureTheory ArithmeticFunction GoldbachDensity
  GoldbachDirichletPrefix GoldbachDirichletFixedWindow GoldbachShortCharacterTransfer
open scoped Classical Interval

private theorem fixedMangoldtWindow_energy_integrable {d : ℕ}
    (χ : DirichletCharacter ℂ d) {X h : ℝ} (hX : 0 ≤ X) (hh : 0 ≤ h) :
    IntervalIntegrable (fun y => ‖fixedMangoldtWindow χ h y -
      (if d = 1 then (h : ℂ) else 0)‖ ^ 2) volume X (2 * X) := by
  let F := centeredPrefix χ
  let g := fun y : ℝ => y + h
  let G := fun y : ℝ => ‖F (g y) - F y‖ ^ 2
  have hFg (y : ℝ) : F (g y) - F y =
      fixedMangoldtWindow χ h y - (if d = 1 then (h : ℂ) else 0) := by
    rw [centeredPrefix_sub χ (show y ≤ g y from le_add_of_nonneg_right hh)]
    dsimp only [g, fixedMangoldtWindow]
    rw [add_sub_cancel_left]
  have hG : Measurable G := by
    have hF := measurable_centeredPrefix χ
    have hg : Continuous g := continuous_id.add continuous_const
    exact ((hF.comp hg.measurable).sub hF).norm.pow_const 2
  let S := Set.Icc X (2 * X)
  have hS : IsCompact S := isCompact_Icc
  have hg : Continuous g := continuous_id.add continuous_const
  obtain ⟨J, hJ⟩ := normBoundedOnCompacts_centeredPrefix χ (g '' S) (hS.image hg)
  obtain ⟨K, hK⟩ := normBoundedOnCompacts_centeredPrefix χ S hS
  have hI : IntervalIntegrable G volume X (2 * X) := by
    apply (intervalIntegrable_const (c := (J + K) ^ 2)).mono_fun' hG.aestronglyMeasurable
    rw [Set.uIoc_of_le (show X ≤ 2 * X by linarith)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hyS : y ∈ S := Set.Ioc_subset_Icc_self hy
    have hJ' := hJ (g y) (Set.mem_image_of_mem g hyS)
    have hK' := hK y hyS
    have hnorm := (norm_sub_le (F (g y)) (F y)).trans (add_le_add hJ' hK')
    change ‖‖F (g y) - F y‖ ^ 2‖ ≤ (J + K) ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have heq : G = (fun y => ‖fixedMangoldtWindow χ h y -
      (if d = 1 then (h : ℂ) else 0)‖ ^ 2) := by
    funext y
    simp [G, hFg]
  rwa [heq] at hI

private theorem fixedWindow_error_eq {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hχ : χ.IsPrimitive) (h y : ℝ) :
    windowError χ (Ioc ⌊y⌋₊ ⌊y + h⌋₊) (h : ℂ) =
      fixedMangoldtWindow χ h y - (if d = 1 then (h : ℂ) else 0) := by
  have hiff : χ = 1 ↔ d = 1 := by
    rw [DirichletCharacter.eq_one_iff_conductor_eq_one,
      (DirichletCharacter.isPrimitive_def χ).mp hχ]
  by_cases hd : d = 1
  · simp [windowError, fixedMangoldtWindow, weight, hd, hiff.mpr hd]
  · simp [windowError, fixedMangoldtWindow, weight, hd, mt hiff.mp hd]

private theorem fixedWindow_log_bound {d q : ℕ} [NeZero d] [NeZero q]
    (hdq : d ≤ q) {X h : ℝ} (hX : 2 ≤ X) (hh : 1 ≤ h) :
    (1 + Real.log ((d : ℝ) * (2 + 4.0002 * X / h))) ^ 2 ≤
      49 * (1 + Real.log ((q : ℝ) * X)) ^ 2 := by
  let L := 1 + Real.log ((q : ℝ) * X)
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast (NeZero.pos q)
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast (NeZero.pos d)
  have hdq' : (d : ℝ) ≤ q := by exact_mod_cast hdq
  have hX0 : 0 < X := by linarith
  have hh0 : 0 < h := by linarith
  have harg : 1 ≤ (d : ℝ) * (2 + 4.0002 * X / h) := by
    apply one_le_mul_of_one_le_of_one_le hd1
    linarith only [show 0 ≤ (4.0002 : ℝ) * X / h by positivity]
  have hscale : 4.0002 * X / h ≤ 4.0002 * X := by
    exact div_le_self (by positivity) hh
  have hprod : (d : ℝ) * (2 + 4.0002 * X / h) ≤ 7 * ((q : ℝ) * X) := by
    calc
      _ ≤ (d : ℝ) * (7 * X) := mul_le_mul_of_nonneg_left (by linarith [hscale]) (zero_le_one.trans hd1)
      _ ≤ (q : ℝ) * (7 * X) := mul_le_mul_of_nonneg_right hdq' (by positivity)
      _ = _ := by ring
  have hlog := Real.log_le_log (zero_lt_one.trans_le harg) hprod
  rw [Real.log_mul (show (7 : ℝ) ≠ 0 by norm_num) (show (q : ℝ) * X ≠ 0 by positivity)] at hlog
  have hlog7 : Real.log (7 : ℝ) ≤ 6 := by
    simpa only [show (7 : ℝ) - 1 = 6 by norm_num] using
      Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 by norm_num)
  have hL : 1 ≤ L := by
    dsimp [L]
    have hnonneg := Real.log_nonneg
      (one_le_mul_of_one_le_of_one_le hq1 (show 1 ≤ X by linarith))
    linarith
  have hb : 1 + Real.log ((d : ℝ) * (2 + 4.0002 * X / h)) ≤ 7 * L := by
    linarith only [hlog, hlog7, hL, (show L = 1 + Real.log ((q : ℝ) * X) by rfl)]
  calc
    _ ≤ (7 * L) ^ 2 := pow_le_pow_left₀
      (by linarith only [Real.log_nonneg harg]) hb 2
    _ = _ := by dsimp [L]; ring

private theorem fixedWindow_log_correction_bound {q : ℕ} [NeZero q] {X : ℝ}
    (hX : 2 ≤ X) :
    ((Real.log (q : ℝ) / Real.log 2) * Real.log ((⌊3 * X⌋₊ : ℕ) : ℝ)) ^ 2 ≤
      (3 / Real.log 2) ^ 2 * (1 + Real.log ((q : ℝ) * X)) ^ 4 := by
  let L := 1 + Real.log ((q : ℝ) * X)
  let Y : ℕ := ⌊3 * X⌋₊
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast (NeZero.pos q)
  have hX0 : 0 < X := by linarith
  have hY : (Y : ℝ) ≤ 3 * X := Nat.floor_le (by positivity)
  have hY1 : 1 ≤ (Y : ℝ) := by
    exact_mod_cast (Nat.le_floor (show (1 : ℝ) ≤ 3 * X by linarith) : 1 ≤ Y)
  have hL : 1 ≤ L := by
    dsimp [L]
    have hnonneg := Real.log_nonneg
      (one_le_mul_of_one_le_of_one_le hq1 (show 1 ≤ X by linarith))
    linarith
  have hqlog : Real.log (q : ℝ) ≤ L := by
    have h := Real.log_le_log (show 0 < (q : ℝ) by linarith)
      (show (q : ℝ) ≤ q * X by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (show 1 ≤ X by linarith) (Nat.cast_nonneg q))
    linarith only [h, (show L = 1 + Real.log ((q : ℝ) * X) by rfl)]
  have hYlog : Real.log (Y : ℝ) ≤ 3 * L := by
    have h := Real.log_le_log (show 0 < (Y : ℝ) by linarith) hY
    rw [Real.log_mul (by norm_num) hX0.ne'] at h
    have hlog3 : Real.log (3 : ℝ) ≤ 2 := by
      simpa only [show (3 : ℝ) - 1 = 2 by norm_num] using
        Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    have hlogX := Real.log_le_log hX0
      (show X ≤ (q : ℝ) * X by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hq1 hX0.le)
    linarith only [h, hlog3, hlogX, hL, (show L = 1 + Real.log ((q : ℝ) * X) by rfl)]
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  change ((Real.log (q : ℝ) / Real.log 2) * Real.log (Y : ℝ)) ^ 2 ≤
    (3 / Real.log 2) ^ 2 * L ^ 4
  have hE : (Real.log (q : ℝ) / Real.log 2) * Real.log (Y : ℝ) ≤
      (3 / Real.log 2) * L ^ 2 := by
    calc
      _ ≤ (L / Real.log 2) * (3 * L) :=
        mul_le_mul (div_le_div_of_nonneg_right hqlog hlog2.le) hYlog
          (Real.log_nonneg hY1) (div_nonneg (by linarith) hlog2.le)
      _ = _ := by ring
  calc
    _ ≤ ((3 / Real.log 2) * L ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity [Real.log_nonneg hq1, Real.log_nonneg hY1]) hE 2
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- Uniform fixed short-window energy for periodic weights, including any
simultaneous additive phase and residue-class restriction. -/
theorem periodic_fixed_window_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q],
      (∀ (d : ℕ) [NeZero d], d ∣ q → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1 / 2) →
      ∀ (g : ZMod q → ℂ), (∀ u, ‖g u‖ ≤ 1) →
      ∀ X h : ℝ, 2 ≤ X → 1 ≤ h → h ≤ (10 : ℝ)^(-13 : ℤ) * X / 3 →
        let E := fun y => boundedWindowError g (Ioc ⌊y⌋₊ ⌊y + h⌋₊) (h : ℂ)
        IntervalIntegrable (fun y => ‖E y‖ ^ 2) volume X (2 * X) ∧
          (∫ y : ℝ in X..(2 * X), ‖E y‖ ^ 2) ≤
            C * (q : ℝ) * X * h * (1 + Real.log ((q : ℝ) * X)) ^ 4 := by
  obtain ⟨C0, hC0, hprim⟩ := primitive_character_sharp_fixed_window_energy
  let D := (3 / Real.log 2) ^ 2
  refine ⟨6 * D + 196 * C0, by positivity, ?_⟩
  intro q inst hGRH g hg X h hX hh hcap
  let L := 1 + Real.log ((q : ℝ) * X)
  let Y : ℕ := ⌊3 * X⌋₊
  let B := 49 * C0 * h * X * L ^ 2
  have hX0 : 0 ≤ X := by linarith
  have hh0 : 0 < h := by linarith
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast (NeZero.pos q)
  have hL : 1 ≤ L := by
    dsimp [L]
    have hlog := Real.log_nonneg
      (one_le_mul_of_one_le_of_one_le hq1 (show 1 ≤ X by linarith))
    linarith
  have hY : 0 < Y := Nat.le_floor (by linarith : (1 : ℝ) ≤ 3 * X)
  have hhX : h ≤ X := by
    have hsc : (10 : ℝ)^(-13 : ℤ) ≤ 1 := by norm_num
    nlinarith only [hcap, mul_le_mul_of_nonneg_right hsc hX0, hX0]
  have hYupper (y : ℝ) (hy : y ∈ Set.Icc X (2 * X)) : ⌊y + h⌋₊ ≤ Y :=
    Nat.floor_mono (by linarith only [hy.2, hhX])
  have hEach (χ : DirichletCharacter ℂ q) :
      IntervalIntegrable (fun y => ‖windowError χ.primitiveCharacter (Ioc ⌊y⌋₊ ⌊y+h⌋₊)
        (h : ℂ)‖ ^ 2) volume X (2 * X) ∧
      (∫ y : ℝ in X..(2 * X), ‖windowError χ.primitiveCharacter (Ioc ⌊y⌋₊ ⌊y+h⌋₊)
        (h : ℂ)‖ ^ 2) ≤ B := by
    let d := χ.conductor
    let : NeZero d := ⟨χ.conductor_ne_zero⟩
    let θ := χ.primitiveCharacter
    have hθ : θ.IsPrimitive := χ.primitiveCharacter_isPrimitive
    have hdq : d ∣ q := χ.conductor_dvd_level
    have hmatch (y : ℝ) :
        windowError χ.primitiveCharacter (Ioc ⌊y⌋₊ ⌊y + h⌋₊) (h : ℂ) =
          fixedMangoldtWindow χ.primitiveCharacter h y - (if d = 1 then (h : ℂ) else 0) :=
      fixedWindow_error_eq χ.primitiveCharacter hθ h y
    have hi := fixedMangoldtWindow_energy_integrable θ hX0 hh0.le
    have hbound := hprim d θ hθ (hGRH d hdq θ hθ) X h hX hh0 hcap
    have hp : C0 * h * X *
        (1 + Real.log ((d : ℝ) * (2 + 4.0002 * X / h)))^2 ≤ B := by
      calc
        _ ≤ C0 * h * X * (49 * L ^ 2) :=
          mul_le_mul_of_nonneg_left (fixedWindow_log_bound (d := d) (q := q)
            (Nat.le_of_dvd (NeZero.pos q) hdq) hX hh)
            (by positivity)
        _ = B := by dsimp only [B]; ring
    exact ⟨by
      simp_rw [hmatch]
      exact hi, by
      simp_rw [hmatch]
      exact hbound.trans hp⟩
  have hI := bounded_weight_window_energy_of_primitive g hg
    (fun y => ⌊y⌋₊) (fun y => ⌊y + h⌋₊) (fun _ => (h : ℂ)) Nat.measurable_floor
    (Nat.measurable_floor.comp (measurable_id.add measurable_const)) measurable_const
    hY (show X ≤ 2 * X by linarith) hYupper B hEach
  let E := (Real.log (q : ℝ) / Real.log 2) * Real.log (Y : ℝ)
  have hφ : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hE : E ^ 2 ≤ D * L ^ 4 := fixedWindow_log_correction_bound (q := q) hX
  have hφ0 : 0 ≤ (q.totient : ℝ) := Nat.cast_nonneg _
  have hL24 : L^2 ≤ L^4 := pow_le_pow_right₀ hL (by decide)
  have hround : (2 * X - X) * (2 + 4 * (q.totient : ℝ)) * E ^ 2 ≤
      X * (6 * q) * (D * L ^ 4) := by
    rw [show 2 * X - X = X by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hφ, hq1]) hX0)
      hE (sq_nonneg _) (by positivity)
  have hprimBound : 4 * (q.totient : ℝ) * B ≤
      4 * q * (49 * C0 * h * X * L ^ 4) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hφ (by norm_num : (0 : ℝ) ≤ 4))
    · exact mul_le_mul_of_nonneg_left hL24 (by positivity)
    · positivity
    · positivity
  dsimp only
  refine ⟨hI.1, hI.2.trans ?_⟩
  calc
    _ ≤ X * (6 * q) * (D * L ^ 4) + 4 * q * (49 * C0 * h * X * L ^ 4) :=
      show _ from add_le_add hround hprimBound
    _ ≤ h * (X * (6 * q) * (D * L ^ 4)) + 4 * q * (49 * C0 * h * X * L ^ 4) :=
      show _ from add_le_add (le_mul_of_one_le_left (by positivity) hh) le_rfl
    _ = _ := by ring

/-- The periodic model for a reduced rational additive phase is the Ramanujan
amplitude, with exactly the same energy bound as for all bounded weights. -/
theorem rational_phase_fixed_window_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ (q a : ℕ) [NeZero q], a.Coprime q →
      (∀ (d : ℕ) [NeZero d], d ∣ q → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1 / 2) →
      ∀ X h : ℝ, 2 ≤ X → 1 ≤ h → h ≤ (10 : ℝ)^(-13 : ℤ) * X / 3 →
        let E := fun y =>
          (∑ n ∈ Ioc ⌊y⌋₊ ⌊y + h⌋₊, rationalAdditivePhase q a (n : ZMod q) *
            (vonMangoldt n : ℂ)) - (((moebius q : ℤ) : ℂ) / (q.totient : ℂ)) * (h : ℂ)
        IntervalIntegrable (fun y => ‖E y‖ ^ 2) volume X (2 * X) ∧
          (∫ y : ℝ in X..(2 * X), ‖E y‖ ^ 2) ≤
            C * (q : ℝ) * X * h * (1 + Real.log ((q : ℝ) * X)) ^ 4 := by
  obtain ⟨C, hC, H⟩ := periodic_fixed_window_energy
  refine ⟨C, hC, ?_⟩
  intro q a inst ha hGRH X h hX hh hcap
  simpa only [boundedWindowError, rationalAdditive_principal q a ha] using
    H q hGRH (rationalAdditivePhase q a)
      (fun u => (norm_rationalAdditivePhase q a u).le) X h hX hh hcap

end GoldbachShortPeriodicEnergy




end

/- GoldbachShortWindowCellEnergy -/
section

open Finset MeasureTheory Set
open scoped Interval
open ArithmeticFunction
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachFourthMoment GoldbachWindow

namespace GoldbachShortWindowCellEnergy

private noncomputable def amplitude (r : ℕ) : ℂ :=
  ((moebius r : ℤ) : ℂ) / (r.totient : ℂ)

private theorem norm_amplitude_le (r : ℕ) :
    ‖amplitude r‖ ≤ 1 / (r.totient : ℝ) := by
  unfold amplitude
  rw [norm_div, Complex.norm_natCast, Complex.norm_intCast]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (abs_moebius_le_one (n := r)))
    (Nat.cast_nonneg _)

private theorem centeredWindow_eq {a r h : ℕ} [NeZero r] {y : ℝ} (hy : 0 ≤ y) :
    sharpAdditiveWindow (centeredPhaseWeight (fun n => (vonMangoldt n : ℂ))
      ((a : ℝ)/r) (amplitude r)) h y =
      (∑ n ∈ Ioc ⌊y⌋₊ ⌊y+(h:ℝ)⌋₊, GoldbachDensity.rationalAdditivePhase r a (n : ZMod r) *
        (vonMangoldt n : ℂ)) - amplitude r * (h : ℂ) := by
  unfold sharpAdditiveWindow centeredPhaseWeight
  rw [Finset.sum_sub_distrib]
  have hcard : (Finset.Ioc ⌊y⌋₊ ⌊y+(h : ℝ)⌋₊).card = h := by
    rw [Nat.floor_add_natCast hy, Nat.card_Ioc, Nat.add_sub_cancel_left]
  rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_comm (h : ℂ)]
  congr 1
  apply sum_congr rfl
  intro n hn
  rw [GoldbachDensity.rationalAdditivePhase_nat, mul_comm]
  unfold phase
  congr 2
  push_cast
  ring

/-- The genuine von Mangoldt polynomial on a minor-arc cell, in terms of the
Farey denominator and the corresponding integer smoothing length. -/
theorem mangoldt_cell_energy :
    ∃ C : ℝ, 0 < C ∧
      ((∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
        ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2) →
      ∀ H Z Q j : ℕ, 144 ≤ H → H ≤ Z → 0 < Q → 2*Q ≤ Z → j < H →
      (H : ℝ)/12 ≤ (10 : ℝ)^(-13 : ℤ)*(Z : ℝ)/3 →
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ H.sqrt ∧
        let h := (r*H.sqrt)/12
        (∫ t : ℝ in ((j : ℝ)/H)..(((j : ℝ)+1)/H),
          (GoldbachBlockGeometry.arcs Q Z)ᶜ.indicator
            (fun v => ‖bandPoly Z (fun n => (vonMangoldt n : ℂ)) v‖^2) t) ≤
          2*((C*(r : ℝ)*Z*h*(1+Real.log ((r : ℝ)*Z))^4 +
              2*(h : ℝ)^3*(Real.log (2*(Z : ℝ))+1)^2)/((h : ℝ)^2/4) +
            2*(Z : ℝ)/Q)) := by
  obtain ⟨C, hC, hphase⟩ := GoldbachShortPeriodicEnergy.rational_phase_fixed_window_energy
  refine ⟨C, hC, ?_⟩
  intro hGRH H Z Q j hH hHZ hQ hQZ hj hcap
  let W := (GoldbachBlockGeometry.arcs Q Z)ᶜ
  let b (n : ℕ) := (vonMangoldt n : ℂ)
  let A := Real.log (2*(Z : ℝ))+1
  let B (r h : ℕ) := C*(r : ℝ)*Z*h*(1+Real.log ((r : ℝ)*Z))^4
  let G (_ : ℕ) := 2*(Z : ℝ)/Q
  have hZ : 2 ≤ Z := by omega
  have hZr : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hW : MeasurableSet W := (GoldbachEstermann.measurable_block_arcs Q Z).compl
  have hA : 0 ≤ A := by
    dsimp [A]
    have hh : (1:ℝ) ≤ 2*(Z:ℝ) := by linarith
    linarith only [Real.log_nonneg hh]
  obtain ⟨a, r, hr, hrH, ha, hac, hres⟩ := exists_farey_masked_cell_bound H Z j hH hHZ hj
    b (fun _ r => amplitude r) hW A B G hA (by
      intro a r hr hrH ha hac
      letI : NeZero r := ⟨by omega⟩
      dsimp only
      let h := (r*H.sqrt)/12
      obtain ⟨hh, _, hmax, _⟩ := gallagher_window_at_sqrt_order hH hr hrH
      have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
      have hk : ‖amplitude r‖ ≤ 1 := (norm_amplitude_le r).trans
        ((div_le_one (by exact_mod_cast Nat.totient_pos.mpr hr)).mpr
          (by exact_mod_cast Nat.totient_pos.mpr hr))
      refine ⟨?_, ?_, ?_⟩
      · intro n hn
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hn
        change ‖(vonMangoldt n : ℂ) * phase ((a : ℝ)/r*(n : ℝ)) - amplitude r‖ ≤ A
        calc
          _ ≤ ‖(vonMangoldt n : ℂ) * phase ((a : ℝ)/r*(n : ℝ))‖ + ‖amplitude r‖ :=
            norm_sub_le _ _
          _ = vonMangoldt n + ‖amplitude r‖ := by
            rw [norm_mul, Complex.norm_of_nonneg vonMangoldt_nonneg,
              show ‖phase ((a : ℝ)/r*(n : ℝ))‖ = 1 by simp [phase, Complex.norm_exp], mul_one]
          _ ≤ _ := add_le_add (vonMangoldt_le_log.trans
            (Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hhi))) hk
      · have hmean := (hphase r a hac
            (fun d _ _ χ hχ => hGRH d χ hχ)
            (Z : ℝ) (h : ℝ) hZr hhr (hmax.trans hcap)).2
        change (∫ y : ℝ in (Z : ℝ)..(2*(Z : ℝ)),
          ‖sharpAdditiveWindow (centeredPhaseWeight b ((a : ℝ)/r) (amplitude r)) h y‖^2) ≤ B r h
        apply le_trans _ hmean
        apply le_of_eq
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le (by linarith : (Z : ℝ) ≤ 2*(Z : ℝ))] at hy
        change ‖sharpAdditiveWindow (centeredPhaseWeight (fun n => (vonMangoldt n : ℂ))
          ((a : ℝ)/r) (amplitude r)) h y‖^2 = _
        rw [centeredWindow_eq (show 0 ≤ y by linarith only [hZr, hy.1])]
        rfl
      · have hH₀ : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
        have hupper : (((j : ℝ)+1)/(H : ℝ)) ≤ 1 := (div_le_one hH₀).mpr
          (by exact_mod_cast Nat.succ_le_of_lt hj)
        exact GoldbachShortWindowScalarBudget.masked_scalar_band_le hQ hQZ hr ha hac
          (norm_amplitude_le r) (by positivity)
          (div_le_div_of_nonneg_right (by linarith : (j:ℝ) ≤ (j:ℝ)+1) hH₀.le) hupper)
  exact ⟨r, hr, hrH, hres⟩

end GoldbachShortWindowCellEnergy


end

/- GoldbachCellProjectionCore -/
section

namespace GoldbachCellProjection

open Finset MeasureTheory

/-- A pointwise bound by an average retains a uniform integral budget on
each averaged summand. -/
theorem integral_le_of_pointwise_average {a b E : ℝ} {d : ℕ}
    (hab : a ≤ b) (hd : 0 < d) {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b)
    (hg : ∀ ℓ ∈ range d, IntervalIntegrable (g ℓ) volume a b)
    (hpoint : ∀ t ∈ Set.Icc a b, f t ≤ (d : ℝ)⁻¹ * ∑ ℓ ∈ range d, g ℓ t)
    (hterm : ∀ ℓ ∈ range d, (∫ t in a..b, g ℓ t) ≤ E) :
    (∫ t in a..b, f t) ≤ E := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hsum : IntervalIntegrable (fun t => ∑ ℓ ∈ range d, g ℓ t) volume a b :=
    (IntervalIntegrable.sum (range d) hg).congr
      (fun t _ => Finset.sum_apply t (range d) g)
  calc
    (∫ t in a..b, f t)
        ≤ ∫ t in a..b, (d : ℝ)⁻¹ * ∑ ℓ ∈ range d, g ℓ t :=
      intervalIntegral.integral_mono_on hab hf (hsum.const_mul _) hpoint
    _ = (d : ℝ)⁻¹ * ∑ ℓ ∈ range d, ∫ t in a..b, g ℓ t := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hg]
    _ ≤ (d : ℝ)⁻¹ * ∑ _ℓ ∈ range d, E :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.mpr hdR.le)
    _ = E := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hdR.ne', one_mul]

end GoldbachCellProjection

end

/- GoldbachApLocalMinor -/
section

namespace GoldbachCellProjection

open Finset MeasureTheory Conjectures.Goldbach
  Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
  Conjectures.Cuts.Task063e90ebf2c8d027ddd823d2_aux
open scoped Interval

/-- Residue-class projection on any cell grid retains the bulk minor-arc
bound up to the factor two for shifting a cell across a grid boundary. -/
theorem ap_local_minor_of_bulk_cell_energy {Z H Q₀ Q₁ d b : ℕ} {E : ℝ}
    (hH : 0 < H) (hd : 0 < d) (hb : b < d) (hQ : d * Q₁ ≤ Q₀)
    (hQZ : Q₀ < Z) (hE : 0 ≤ E)
    (hcell : ∀ k < H,
      (∫ t in ((k : ℝ) / (H : ℝ))..(((k : ℝ) + 1) / (H : ℝ)),
        (GoldbachBlockGeometry.arcs Q₁ Z)ᶜ.indicator
          (fun u => ‖BulkCircle.S Z Z u‖ ^ 2) t) ≤ E) :
    ∀ j < H,
      (∫ t in ((j : ℝ) / (H : ℝ))..(((j : ℝ) + 1) / (H : ℝ)),
        (GoldbachBlockGeometry.arcs Q₀ Z)ᶜ.indicator
          (fun u => ‖apBandSum Z Z d b u‖ ^ 2) t) ≤ 2 * E := by
  intro j hj
  let a : ℝ := (j : ℝ) / (H : ℝ)
  let z : ℝ := ((j : ℝ) + 1) / (H : ℝ)
  let W : Set ℝ := (GoldbachBlockGeometry.arcs Q₀ Z)ᶜ
  let f : ℝ → ℝ := W.indicator fun u => ‖apBandSum Z Z d b u‖ ^ 2
  let gs (ℓ : ℕ) : ℝ → ℝ := W.indicator
    (fun u => ‖BulkCircle.S Z Z (u + (ℓ : ℝ) / (d : ℝ))‖ ^ 2)
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  have haz : a ≤ z := div_le_div_of_nonneg_right (by linarith) hHR.le
  have hW : MeasurableSet W := (GoldbachEstermann.measurable_block_arcs Q₀ Z).compl
  have hf : IntervalIntegrable f volume a z := by
    have hi := ((continuous_apBandSum Z Z d b).norm.pow 2).intervalIntegrable (μ := volume) a z
    exact ⟨hi.1.indicator hW, hi.2.indicator hW⟩
  have hg (ℓ : ℕ) (_ : ℓ ∈ range d) : IntervalIntegrable (gs ℓ) volume a z := by
    have hc : Continuous (fun u : ℝ => ‖BulkCircle.S Z Z (u + (ℓ : ℝ) / (d : ℝ))‖ ^ 2) := by
      unfold BulkCircle.S EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum
        EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
      fun_prop
    have hi := hc.intervalIntegrable (μ := volume) a z
    exact ⟨hi.1.indicator hW, hi.2.indicator hW⟩
  have hpt (t : ℝ) (_ : t ∈ Set.Icc a z) :
      f t ≤ (d : ℝ)⁻¹ * ∑ ℓ ∈ range d, gs ℓ t := by
    by_cases ht : t ∈ W
    · simpa only [f, gs, Set.indicator_of_mem ht] using
        norm_apBandSum_sq_le Z Z d b hd hb t
    · simp [f, gs, ht]
  exact integral_le_of_pointwise_average haz hd hf hg hpt (fun ℓ hℓ =>
    shifted_cell_minor_le hH hd hQ hQZ (mem_range.mp hℓ) hj hE hcell)

end GoldbachCellProjection

end

/- GoldbachShortWindowGeometry -/
section

open Filter
open scoped Topology

namespace GoldbachShortWindowCount

/-- For target windows below `X^(1/3)`, `floor (X^(3/4))` is an admissible band
scale and its `11/24` window is long enough. -/
theorem eventually_short_band_geometry :
    ∀ᶠ X : ℕ in atTop,
      let Z := ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊
      (X : ℝ) ^ (8 / 11 : ℝ) / 2 ≤ (Z : ℝ) ∧ Z ≤ X / 12 ∧ 16 ≤ Z ∧
        (X : ℝ) ^ (1 / 3 : ℝ) ≤ ((⌊(Z : ℝ) ^ (11 / 24 : ℝ)⌋₊ : ℕ) : ℝ) := by
  have he : ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ (32 : ℝ) ≤ x ^ (3 / 4 : ℝ) ∧
      (12 : ℝ) ≤ x ^ (1 / 4 : ℝ) ∧ (4 : ℝ) ≤ x ^ (1 / 96 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 4 by norm_num)).eventually_ge_atTop 32,
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually_ge_atTop 12,
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 96 by norm_num)).eventually_ge_atTop 4]
        with x hx h34 h14 h96
    exact ⟨hx,h34,h14,h96⟩
  filter_upwards [(show Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop from
    tendsto_natCast_atTop_atTop).eventually he] with X hX
  obtain ⟨h1, h34, h14, h96⟩ := hX
  have hXp : 0 < (X : ℝ) := zero_lt_one.trans_le h1
  let Z := ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊
  change (X : ℝ) ^ (8 / 11 : ℝ) / 2 ≤ (Z : ℝ) ∧ Z ≤ X / 12 ∧ 16 ≤ Z ∧ _
  have hZlo : (X : ℝ) ^ (3 / 4 : ℝ) / 2 ≤ (Z : ℝ) := by
    have hf := Nat.lt_floor_add_one ((X : ℝ) ^ (3 / 4 : ℝ))
    change (X : ℝ) ^ (3 / 4 : ℝ) < (Z : ℝ) + 1 at hf
    linarith only [hf, h34]
  have hZup : (Z : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hZ16R : (16 : ℝ) ≤ (Z : ℝ) := by linarith only [hZlo, h34]
  have hZ16 : 16 ≤ Z := by exact_mod_cast hZ16R
  have hZ12 : Z ≤ X / 12 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 12)).mpr
    have hm := mul_le_mul_of_nonneg_right h14 (Real.rpow_nonneg hXp.le (3 / 4 : ℝ))
    rw [← Real.rpow_add hXp, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one] at hm
    have hz : (Z : ℝ) * 12 ≤ (X : ℝ) := by
      simpa only [mul_comm _ (12 : ℝ)] using (mul_le_mul_of_nonneg_left hZup (by norm_num : (0 : ℝ) ≤ 12)).trans hm
    exact_mod_cast hz
  refine ⟨?_, hZ12, hZ16, ?_⟩
  · exact (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (8 / 11 : ℝ) ≤ 3 / 4)) (by norm_num)).trans hZlo
  have hZpow : (X : ℝ) ^ (11 / 32 : ℝ) / 2 ≤ (Z : ℝ) ^ (11 / 24 : ℝ) := by
    calc
      (X : ℝ) ^ (11 / 32 : ℝ) / 2 ≤
          (X : ℝ) ^ (11 / 32 : ℝ) / (2 : ℝ) ^ (11 / 24 : ℝ) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (11 / 24 : ℝ) ≤ 1)
      _ = ((X : ℝ) ^ (3 / 4 : ℝ) / 2) ^ (11 / 24 : ℝ) := by
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hXp.le]
        norm_num
      _ ≤ (Z : ℝ) ^ (11 / 24 : ℝ) := Real.rpow_le_rpow (by positivity) hZlo (by norm_num)
  have hZpow2 : (2 : ℝ) ≤ (Z : ℝ) ^ (11 / 24 : ℝ) := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ (4 * (11 / 24 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = ((2 : ℝ) ^ (4 : ℝ)) ^ (11 / 24 : ℝ) :=
        Real.rpow_mul (by norm_num) 4 (11 / 24)
      _ = (16 : ℝ) ^ (11 / 24 : ℝ) := by norm_num
      _ ≤ (Z : ℝ) ^ (11 / 24 : ℝ) := Real.rpow_le_rpow (by norm_num) hZ16R (by norm_num)
  have hw : (Z : ℝ) ^ (11 / 24 : ℝ) / 2 ≤
      ((⌊(Z : ℝ) ^ (11 / 24 : ℝ)⌋₊ : ℕ) : ℝ) := by
    linarith only [Nat.lt_floor_add_one ((Z : ℝ) ^ (11 / 24 : ℝ)), hZpow2]
  have hExp := mul_le_mul_of_nonneg_right h96 (Real.rpow_nonneg hXp.le (1 / 3 : ℝ))
  rw [← Real.rpow_add hXp, show (1 / 96 : ℝ) + 1 / 3 = 11 / 32 by norm_num] at hExp
  linarith only [hExp, hZpow, hw]

/-- Compare the logarithmic scale of an admissible prime band with the target scale. -/
theorem short_band_logScale_bounds {X Z : ℕ} (hX : 1 ≤ X)
    (hlog : (64 : ℝ) ≤ Real.log (X : ℝ))
    (hlo : (X : ℝ) ^ (8 / 11 : ℝ) / 2 ≤ (Z : ℝ)) (hup : Z ≤ X / 12) :
    let L := Nat.log 2 (3 * Z + 2)
    (1 + Real.log (X : ℝ)) / 2 ≤ (L : ℝ) ∧
      (L : ℝ) ≤ 2 * Real.log (X : ℝ) := by
  intro L
  have hXpos : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX4 : 4 ≤ X := by
    by_contra hn
    have hb : (X : ℝ) ≤ 4 := by exact_mod_cast (show X ≤ 4 by omega)
    have ht := Real.log_le_log hXpos hb
    have he : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith only [ht, he, hlog, Real.log_two_lt_d9]
  have hupPow : 2 ^ L ≤ 3 * Z + 2 := Nat.pow_log_le_self 2 (by omega)
  have hupReal : (2 : ℝ) ^ L ≤ (X : ℝ) := by
    have hNat : 2 ^ L ≤ X := hupPow.trans (by omega)
    exact_mod_cast hNat
  have hUpper := Real.log_le_log (by positivity) hupReal
  rw [Real.log_pow] at hUpper
  have hlog2lo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlogHalf := mul_le_mul_of_nonneg_left hlog2lo (Nat.cast_nonneg (α := ℝ) L)
  have hdownPow : 3 * Z + 2 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hdownReal : (X : ℝ) ^ (8 / 11 : ℝ) / 2 < (2 : ℝ) ^ (L + 1) := by
    have ha : (Z : ℝ) < ((3 * Z + 2 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) Z]
    have hb : ((3 * Z + 2 : ℕ) : ℝ) < (2 : ℝ) ^ (L + 1) := by exact_mod_cast hdownPow
    exact hlo.trans_lt (ha.trans hb)
  have hLower := Real.log_lt_log (by positivity) hdownReal
  rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hXpos, Real.log_pow] at hLower
  push_cast at hLower
  have hlog2up : Real.log 2 ≤ 7 / 10 := by linarith only [Real.log_two_lt_d9]
  have hlogSeven := mul_le_mul_of_nonneg_left hlog2up (show 0 ≤ (L : ℝ) + 2 by positivity)
  constructor
  · linarith only [hlog, hLower, hlogSeven]
  · linarith only [hUpper, hlogHalf]

/-- Both directions of the logarithmic comparison for `Z = floor(X^(3/4))`. -/
theorem eventually_short_band_logScale_bounds :
    ∀ᶠ X : ℕ in atTop,
      let Z := ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊
      let L := Nat.log 2 (3 * Z + 2)
      (1 + Real.log (X : ℝ)) / 2 ≤ (L : ℝ) ∧
        (L : ℝ) ≤ 2 * Real.log (X : ℝ) := by
  have hlog : ∀ᶠ X : ℕ in atTop, (64 : ℝ) ≤ Real.log (X : ℝ) :=
    ((show Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop from tendsto_natCast_atTop_atTop).eventually
      (Real.tendsto_log_atTop.eventually_ge_atTop 64))
  filter_upwards [eventually_short_band_geometry, eventually_ge_atTop (1 : ℕ), hlog] with X hG hX hL
  exact short_band_logScale_bounds hX hL hG.1 hG.2.1
end GoldbachShortWindowCount




end

/- GoldbachShortWindowAPSupport -/
section

open Finset
open scoped BigOperators

namespace GoldbachShortWindowCount

/-- The two-prime predicate agrees with the positive number of prescribed-class witnesses. -/
theorem representations_nonempty_iff {n q a b : ℕ} :
    (∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ p + r = n ∧ p % q = a ∧ r % q = b) ↔
    0 < ({p ∈ Finset.range (n + 1) |
        Nat.Prime p ∧ Nat.Prime (n - p) ∧ p % q = a ∧ (n - p) % q = b}).card := by
  rw [Finset.card_pos]
  constructor
  · rintro ⟨p, r, hp, hr, hsum, ha, hb⟩
    have heq : n - p = r := by omega
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp,
      heq.symm ▸ hr, ha, heq.symm ▸ hb⟩⟩
  · rintro ⟨p, hm⟩
    obtain ⟨hpr, hp, hr, ha, hb⟩ := Finset.mem_filter.mp hm
    have hpn := Finset.mem_range.mp hpr
    exact ⟨p, n - p, hp, hr, by omega, ha, hb⟩

/-- Normalize the finite Bessel counting inequality by taking a strong enough cell logarithmic saving. -/
theorem count_numerical_le {U R L Z H q K : ℝ} (B A : ℕ)
    (hU : 0 ≤ U) (hR : 0 ≤ R) (hRL : R ≤ L) (hL : 0 < L)
    (hZ : 1 ≤ Z) (hH : 0 ≤ H) (hq : 0 < q) (hqB : q ≤ L ^ B) (hK : 0 ≤ K) :
    (U * H * (K * Z / L ^ ((2 * B + 2) + A))) * ((Z + 1) * R ^ 2) /
      (Z / (288 * q)) ^ 2 ≤ (2 * U * 288 ^ 2 * K) * H / L ^ A := by
  have hZp : 0 < Z := zero_lt_one.trans_le hZ
  have hR_sq := pow_le_pow_left₀ hR hRL 2
  have hZadd : Z + 1 ≤ 2 * Z := by linarith only [hZ]
  have hq_sq : q ^ 2 ≤ L ^ (2 * B) := by
    rw [Nat.mul_comm 2 B, pow_mul]
    exact pow_le_pow_left₀ hq.le hqB 2
  have hqL : q ^ 2 * L ^ 2 ≤ L ^ (2 * B + 2) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right hq_sq (sq_nonneg _)
  calc
    _ ≤ (U * H * (K * Z / L ^ ((2 * B + 2) + A))) * (2 * Z * L ^ 2) /
          (Z / (288 * q)) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul hZadd hR_sq (sq_nonneg _) (by positivity)
    _ = (2 * U * 288 ^ 2 * K) * H * (q ^ 2 * L ^ 2) / L ^ ((2 * B + 2) + A) := by
      field_simp [hL.ne', hZp.ne', hq.ne']
    _ ≤ (2 * U * 288 ^ 2 * K) * H * L ^ (2 * B + 2) / L ^ ((2 * B + 2) + A) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hqL (by positivity)) (pow_nonneg hL.le _)
    _ = _ := by
      rw [pow_add L (2 * B + 2) A]
      field_simp [hL.ne']

end GoldbachShortWindowCount



end

/- GoldbachShortWindowCount -/
section

open Finset Filter MeasureTheory Set Complex
open scoped BigOperators Topology
open Conjectures.Goldbach
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open Conjectures.Cuts.Task063e90ebf2c8d027ddd823d2_aux
open Conjectures.Cuts.Task063e90ebf2c8d027ddd823d2_aux.BilinearBesselAndMainTheorem

namespace GoldbachShortWindowCount

/-- The exceptional targets in prescribed reduced classes in the final target window. -/
noncomputable def apExceptions (y H q a b : ℕ) : Finset ℕ :=
  {n ∈ Finset.Icc (y - H) y |
    Even n ∧ n % q = (a + b) % q ∧
      ¬ (0 : ℕ) < ({p ∈ Finset.range (n + 1) |
        Nat.Prime p ∧ Nat.Prime (n - p) ∧ p % q = a ∧ (n - p) % q = b}).card}

set_option maxHeartbeats 500000 in
/-- Finite short-window counting from the major floor and the minor-arc cell energy.
The cells have width `1/H`, so the Bessel cost involves the actual window `H`. -/
theorem ap_count_of_cell {X y H Z Q₀ q a b : ℕ} {E : ℝ}
    (hX : 1 ≤ X) (hH : 0 < H) (hHy : H ≤ y) (hZ : 0 < Z) (hq : 0 < q)
    (hband : y - 2 * Z - 1 + Z + 1 ≤ X) (hE : 0 < E)
    (hFloor : ∀ n ∈ Finset.Icc (y - H) y, Even n → n % q = (a + b) % q →
      (Z : ℝ) / (288 * (q : ℝ)) ≤
        (GoldbachBlockGeometry.majorContribution Q₀ Z (apIntegrand (y - 2 * Z - 1) Z q a b n)).re)
    (hCell : ∀ j < H,
      (∫ t in ((j : ℝ) / (H : ℝ))..(((j : ℝ) + 1) / (H : ℝ)),
        (GoldbachBlockGeometry.arcs Q₀ Z)ᶜ.indicator (fun u => ‖apBandSum Z Z q b u‖ ^ 2) t) ≤ E) :
    ((apExceptions y H q a b).card : ℝ) ≤
      (2 * (1 + 4 * Real.pi) * (H : ℝ) * E) * (((Z : ℝ) + 1) * (Real.log (X : ℝ)) ^ 2) /
        ((Z : ℝ) / (288 * (q : ℝ))) ^ 2 := by
  classical
  let L := y - 2 * Z - 1
  let W : Set ℝ := (GoldbachBlockGeometry.arcs Q₀ Z)ᶜ
  let coefficient (n : ℕ) := GoldbachBeaumontLocalBessel.maskedCoeff W
    (fun t => apBandSum L Z q a t * apBandSum Z Z q b t) n
  have hW : MeasurableSet W := (GoldbachEstermann.measurable_block_arcs Q₀ Z).compl
  have hminor (n : ℕ) (hn : n ∈ apExceptions y H q a b) :
      (Z : ℝ) / (288 * (q : ℝ)) ≤ ‖coefficient n‖ := by
    obtain ⟨hwin, heven, hres, hno⟩ := Finset.mem_filter.mp hn
    have hnone : ({p ∈ Finset.range (n + 1) |
        Nat.Prime p ∧ Nat.Prime (n - p) ∧ p % q = a ∧ (n - p) % q = b}).card = 0 := by omega
    have hzero := apIntegrand_integral_eq_zero_of_no_rep L Z q a b n hnone
    have hContinuous : Continuous (apIntegrand L Z q a b n) := by
      unfold apIntegrand EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
      exact ((continuous_apBandSum L Z q a).mul (continuous_apBandSum Z Z q b)).mul (by fun_prop)
    have hsplit := WindowBessel.ExceptionalCoefficients.indicator_integral_split
      (GoldbachEstermann.measurable_block_arcs Q₀ Z) (hContinuous.intervalIntegrable 0 1)
    have hmask_eq : coefficient n = ∫ t in (0 : ℝ)..1, W.indicator (apIntegrand L Z q a b n) t := by
      unfold coefficient GoldbachBeaumontLocalBessel.maskedCoeff apIntegrand
        EstermannAlmostAllPolylog_aux.GoldbachMajorArc.phase
      simp_rw [GoldbachBeaumontLocalBessel.conj_wave]
    have hneg : coefficient n =
        -(GoldbachBlockGeometry.majorContribution Q₀ Z (apIntegrand L Z q a b n)) := by
      rw [hmask_eq]
      change (∫ t in (0 : ℝ)..1, (GoldbachBlockGeometry.arcs Q₀ Z)ᶜ.indicator (apIntegrand L Z q a b n) t) =
        -(∫ t in (0 : ℝ)..1, (GoldbachBlockGeometry.arcs Q₀ Z).indicator (apIntegrand L Z q a b n) t)
      rw [hzero] at hsplit
      exact eq_neg_of_add_eq_zero_right hsplit
    rw [hneg, norm_neg]
    exact (hFloor n hwin heven hres).trans (Complex.re_le_norm _)
  have hbessel := bilinear_masked_window_bessel H (y - H) hH W hW
    (apBandSum L Z q a) (apBandSum Z Z q b)
    (continuous_apBandSum L Z q a) (continuous_apBandSum Z Z q b) E hE hCell
  rw [Nat.sub_add_cancel hHy] at hbessel
  have hparseval := parseval_apBandSum L Z X q a hX hband
  have hsum : ((apExceptions y H q a b).card : ℝ) * ((Z : ℝ) / (288 * (q : ℝ))) ^ 2 ≤
      ∑ n ∈ Finset.Icc (y - H) y, ‖coefficient n‖ ^ 2 := by
    calc
      _ = ∑ _n ∈ apExceptions y H q a b, ((Z : ℝ) / (288 * (q : ℝ))) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ apExceptions y H q a b, ‖coefficient n‖ ^ 2 :=
        Finset.sum_le_sum fun n hn => pow_le_pow_left₀ (by positivity) (hminor n hn) 2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  apply (le_div_iff₀ (show 0 < ((Z : ℝ) / (288 * (q : ℝ))) ^ 2 by positivity)).mpr
  exact hsum.trans (hbessel.trans (mul_le_mul_of_nonneg_left hparseval (by positivity)))

/-- The uniformly available major-arc floor can be used for every subwindow of
length at most `win11 Z`, without changing the cells of width `1/H`. -/
theorem eventually_ap_count_of_cell (B D_Q : ℕ) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → 1 ≤ X →
      ∀ Z y H Q₀ q a b : ℕ, (X : ℝ) ^ (8 / 11 : ℝ) / 2 ≤ (Z : ℝ) → Z ≤ X / 12 →
      3 * X / 4 ≤ y → y ≤ X → 0 < H → H ≤ y → H ≤ win11 Z → 0 < Z →
      1 ≤ q → (q : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ B →
      q ≤ Q₀ → (Q₀ : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ D_Q →
      a < q → b < q → a.Coprime q → b.Coprime q →
      ∀ E : ℝ, 0 < E →
      (∀ j < H,
        (∫ t in ((j : ℝ) / (H : ℝ))..(((j : ℝ) + 1) / (H : ℝ)),
          (GoldbachBlockGeometry.arcs Q₀ Z)ᶜ.indicator (fun u => ‖apBandSum Z Z q b u‖ ^ 2) t) ≤ E) →
      ((apExceptions y H q a b).card : ℝ) ≤
        (2 * (1 + 4 * Real.pi) * (H : ℝ) * E) * (((Z : ℝ) + 1) * (Real.log (X : ℝ)) ^ 2) /
          ((Z : ℝ) / (288 * (q : ℝ))) ^ 2 := by
  obtain ⟨X₀, hMajor⟩ := eventually_ap_major_floor B D_Q
  refine ⟨X₀, ?_⟩
  intro X hX hX1 Z y H Q₀ q a b hZlow hZup hyl hyu hH hHy hHwin hZ hq hqB hqQ hQD ha hb hca hcb E hE hcell
  refine ap_count_of_cell hX1 hH hHy hZ (by omega) (by omega) hE ?_ hcell
  intro n hn heven hres
  obtain ⟨hnl,hnu⟩ := Finset.mem_Icc.mp hn
  exact hMajor X hX Z y Q₀ q a b n hZlow hZup hyl hyu hq hqB hqQ hQD ha hb hca hcb
    (Finset.mem_Icc.mpr ⟨by omega,hnu⟩) heven hres

end GoldbachShortWindowCount

end

/- GoldbachShortWindowAPConditional -/
section

open Finset Filter MeasureTheory Set Complex
open scoped BigOperators Topology
open Conjectures.Goldbach
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open Conjectures.Cuts.Task063e90ebf2c8d027ddd823d2_aux
open GoldbachBeaumontParameters

namespace GoldbachShortWindowCount

set_option maxHeartbeats 450000 in
/-- Short-range prescribed-class exception count from minor-arc energy in every
cell of width `1/H`. The main-arc cutoff may be any admissible polylogarithmic cutoff. -/
theorem short_ap_count_if_cells (B A D_Q : ℕ) (ε : ℝ) (Q : ℕ → ℕ → ℕ)
    (hEnergy : ∃ K : ℝ, 0 < K ∧ ∃ X₁ : ℕ, ∀ X H q b : ℕ, X₁ ≤ X → H ≤ X →
      (X : ℝ) ^ ((7 : ℝ) / 120 + ε) ≤ (H : ℝ) → (H : ℝ) < (X : ℝ) ^ (1 / 3 : ℝ) →
      1 ≤ q → (q : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ B → b < q → b.Coprime q →
      q ≤ Q X q ∧ (Q X q : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ D_Q ∧
      let Z := ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊
      ∀ j < H, (∫ t in ((j : ℝ) / (H : ℝ))..(((j : ℝ) + 1) / (H : ℝ)),
        (GoldbachBlockGeometry.arcs (Q X q) Z)ᶜ.indicator (fun u => ‖apBandSum Z Z q b u‖ ^ 2) t) ≤
          K * (Z : ℝ) / (1 + Real.log (X : ℝ)) ^ ((2 * B + 2) + A)) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X H : ℕ, X₀ ≤ X → H ≤ X →
      (X : ℝ) ^ ((7 : ℝ) / 120 + ε) ≤ (H : ℝ) → (H : ℝ) < (X : ℝ) ^ (1 / 3 : ℝ) →
      ∀ a b q : ℕ, 1 ≤ q → (q : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ B →
      a < q → b < q → a.Coprime q → b.Coprime q →
      (({n : ℕ | n ∈ (Finset.Icc (X - H) X : Set ℕ) ∧ Even n ∧ n % q = (a + b) % q ∧
        ¬ ∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ p + r = n ∧ p % q = a ∧ r % q = b}).ncard : ℝ) ≤
          C * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by
  classical
  obtain ⟨K, hK, X₁, hCells⟩ := hEnergy
  obtain ⟨X₂, hCount⟩ := eventually_ap_count_of_cell B D_Q
  obtain ⟨X₃, hGeo⟩ := Filter.eventually_atTop.mp eventually_short_band_geometry
  let C : ℝ := 4 * (1 + 4 * Real.pi) * 288 ^ 2 * K
  refine ⟨C, by dsimp [C]; positivity, max (max X₁ X₂) (max X₃ 1), ?_⟩
  intro X H hX hHX hHlow hHhi a b q hq hqB ha hb hca hcb
  have hX1 : 1 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hXpos : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hH : 0 < H := by
    exact_mod_cast ((Real.rpow_pos_of_pos hXpos _).trans_le hHlow)
  let Z := ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊
  have hGeom := hGeo X ((le_max_left _ _).trans ((le_max_right _ _).trans hX))
  change (X : ℝ) ^ (8 / 11 : ℝ) / 2 ≤ (Z : ℝ) ∧ Z ≤ X / 12 ∧ 16 ≤ Z ∧
    (X : ℝ) ^ (1 / 3 : ℝ) ≤ (win11 Z : ℝ) at hGeom
  obtain ⟨hZlo, hZup, hZ16, hZwin⟩ := hGeom
  have hHwin : H ≤ win11 Z := by exact_mod_cast (hHhi.trans_le hZwin).le
  obtain ⟨hqQ, hQD, hcell⟩ := hCells X H q b ((le_max_left _ _).trans ((le_max_left _ _).trans hX))
    hHX hHlow hHhi hq hqB hb hcb
  let L : ℝ := 1 + Real.log (X : ℝ)
  let E : ℝ := K * (Z : ℝ) / L ^ ((2 * B + 2) + A)
  have hlog : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX1)
  have hL : 0 < L := by dsimp only [L]; linarith
  have hZ : 0 < Z := by omega
  have hZp : 0 < (Z : ℝ) := by exact_mod_cast hZ
  have hqp : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hEst := hCount X ((le_max_right _ _).trans ((le_max_left _ _).trans hX)) hX1 Z X H (Q X q) q a b
    hZlo hZup (by omega) le_rfl hH hHX hHwin hZ hq hqB hqQ hQD ha hb hca hcb
    E (by dsimp only [E]; positivity) hcell
  have hZ1 : (1 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast (show 1 ≤ Z by omega)
  have hAlg := count_numerical_le (U := 2 * (1 + 4 * Real.pi)) (R := Real.log (X : ℝ))
    (L := L) (Z := (Z : ℝ)) (H := (H : ℝ)) (q := (q : ℝ)) (K := K) B A
    (by positivity) hlog (by dsimp only [L]; linarith) hL hZ1 (Nat.cast_nonneg H) hqp hqB hK.le
  have hBound : ((apExceptions X H q a b).card : ℝ) ≤ C * (H : ℝ) / L ^ A := by
    convert hEst.trans hAlg using 1
    dsimp only [C]
    ring
  have hSet : {n : ℕ | n ∈ (Finset.Icc (X - H) X : Set ℕ) ∧ Even n ∧ n % q = (a + b) % q ∧
        ¬ ∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ p + r = n ∧ p % q = a ∧ r % q = b} =
      (apExceptions X H q a b : Set ℕ) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, apExceptions, Finset.mem_filter,
      representations_nonempty_iff]
  rw [hSet, Set.ncard_coe_finset]
  exact hBound

set_option maxHeartbeats 450000 in
/-- Version for the Beaumont cutoff and logarithmic scale. Only the new minor-cell estimate
for the actual short target window is required. -/
theorem short_ap_count_if_beaumont_cells (B A : ℕ) (ε : ℝ)
    (hEnergy : ∀ m : ℕ, 1 ≤ m → ∃ X₁ : ℕ, ∀ X H q b : ℕ, X₁ ≤ X → H ≤ X →
      (X : ℝ) ^ ((7 : ℝ) / 120 + ε) ≤ (H : ℝ) → (H : ℝ) < (X : ℝ) ^ (1 / 3 : ℝ) →
      1 ≤ q → (q : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ B → b < q → b.Coprime q →
      let Z := ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊
      let Q₀ := q * majCut11 m Z
      ∀ j < H, (∫ t in ((j : ℝ) / (H : ℝ))..(((j : ℝ) + 1) / (H : ℝ)),
        (GoldbachBlockGeometry.arcs Q₀ Z)ᶜ.indicator (fun u => ‖apBandSum Z Z q b u‖ ^ 2) t) ≤
          6 * (Z : ℝ) / (logScale Z : ℝ) ^ (3 * m)) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X H : ℕ, X₀ ≤ X → H ≤ X →
      (X : ℝ) ^ ((7 : ℝ) / 120 + ε) ≤ (H : ℝ) → (H : ℝ) < (X : ℝ) ^ (1 / 3 : ℝ) →
      ∀ a b q : ℕ, 1 ≤ q → (q : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ B →
      a < q → b < q → a.Coprime q → b.Coprime q →
      (({n : ℕ | n ∈ (Finset.Icc (X - H) X : Set ℕ) ∧ Even n ∧ n % q = (a + b) % q ∧
        ¬ ∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ p + r = n ∧ p % q = a ∧ r % q = b}).ncard : ℝ) ≤
          C * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by
  let m := A + 2 * B + 4
  let Q (X q : ℕ) := q * majCut11 m ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊
  apply short_ap_count_if_cells B A (B + 18 * m + 2) ε Q
  obtain ⟨X₁, hloc⟩ := hEnergy m (by dsimp only [m]; omega)
  obtain ⟨X₂, hlogs⟩ := Filter.eventually_atTop.mp eventually_short_band_logScale_bounds
  have hevent : ∀ᶠ X : ℕ in atTop, (2 : ℝ) ^ (9 * m) ≤ Real.log (X : ℝ) :=
    ((show Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop from tendsto_natCast_atTop_atTop).eventually
      (Real.tendsto_log_atTop.eventually_ge_atTop ((2 : ℝ) ^ (9 * m))))
  obtain ⟨X₃, hmore⟩ := Filter.eventually_atTop.mp hevent
  refine ⟨6 * (2 : ℝ) ^ (3 * m), by positivity, max X₁ (max X₂ X₃), ?_⟩
  intro X H q b hX hHX hlow hhi hq hqB hb hcb
  let Z := ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊
  let L := 1 + Real.log (X : ℝ)
  have hlog : (2 : ℝ) ^ (9 * m) ≤ Real.log (X : ℝ) := hmore X (by omega)
  have hlog0 : 0 ≤ Real.log (X : ℝ) := (by positivity : 0 ≤ (2 : ℝ) ^ (9 * m)).trans hlog
  have hL : 1 ≤ L := by dsimp only [L]; linarith only [hlog0]
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hZlog : L / 2 ≤ (logScale Z : ℝ) ∧ (logScale Z : ℝ) ≤ 2 * Real.log (X : ℝ) :=
    hlogs X (by omega)
  have hQb : (Q X q : ℝ) ≤ L ^ (B + 18 * m + 2) := by
    have h2m : (2 : ℝ) ^ (18 * m) ≤ L ^ 2 := by
      rw [show 18 * m = (9*m)*2 by omega, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (hlog.trans (by dsimp only [L]; linarith)) 2
    have hcut : (majCut11 m Z : ℝ) ≤ L ^ (18 * m + 2) := by
      unfold majCut11
      rw [Nat.cast_pow]
      calc
        (logScale Z : ℝ) ^ (18 * m) ≤ (2 * Real.log (X : ℝ)) ^ (18 * m) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hZlog.2 _
        _ = (2 : ℝ) ^ (18 * m) * (Real.log (X : ℝ)) ^ (18 * m) := mul_pow _ _ _
        _ ≤ L ^ 2 * L ^ (18 * m) :=
          mul_le_mul h2m (pow_le_pow_left₀ hlog0 (by dsimp only [L]; linarith) _) (pow_nonneg hlog0 _) (by positivity)
        _ = L ^ (18 * m + 2) := by rw [← pow_add, Nat.add_comm 2 (18 * m)]
    dsimp only [Q]
    rw [Nat.cast_mul]
    calc
      _ ≤ L ^ B * L ^ (18 * m + 2) :=
        mul_le_mul hqB hcut (Nat.cast_nonneg _) (pow_nonneg hLp.le _)
      _ = _ := by rw [← pow_add, show B + (18 * m + 2) = B + 18 * m + 2 by omega]
  have hQlower : q ≤ Q X q := by
    dsimp only [Q]
    exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (logScale_pos Z))
  refine ⟨hQlower, hQb, ?_⟩
  dsimp only
  intro j hj
  have hLoc := hloc X H q b (by omega) hHX hlow hhi hq hqB hb hcb
  dsimp only at hLoc
  have hE := hLoc j hj
  have hscale := pow_le_pow_left₀ (show 0 ≤ L / 2 by positivity) hZlog.1 (3 * m)
  rw [div_pow] at hscale
  change (∫ t in ((j : ℝ) / (H : ℝ))..(((j : ℝ) + 1) / (H : ℝ)),
        (GoldbachBlockGeometry.arcs (Q X q) Z)ᶜ.indicator (fun u => ‖apBandSum Z Z q b u‖ ^ 2) t) ≤ _
  refine hE.trans ?_
  calc
    6 * (Z : ℝ) / (logScale Z : ℝ) ^ (3 * m) ≤ 6 * (Z : ℝ) / (L ^ (3 * m) / (2 : ℝ) ^ (3 * m)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hscale
    _ = (6 * (2 : ℝ) ^ (3 * m)) * (Z : ℝ) / L ^ (3 * m) := by
      rw [div_div_eq_mul_div]
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (pow_pos hLp _)
      apply pow_le_pow_right₀ hL
      dsimp only [m]; omega
end GoldbachShortWindowCount






end

/- GoldbachShortWindowRanges -/
section

namespace GoldbachShortWindowRanges

open Finset
open scoped Classical

private theorem ap_prime_pair_iff_count_pos (n a b d : ℕ) :
    (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧ p % d = a ∧ q % d = b) ↔
      0 < ((range (n + 1)).filter (fun p =>
        Nat.Prime p ∧ Nat.Prime (n - p) ∧ p % d = a ∧ (n - p) % d = b)).card := by
  rw [Finset.card_pos]
  constructor
  · rintro ⟨p, q, hp, hq, hsum, hpa, hqb⟩
    have heq : n - p = q := by omega
    exact ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), hp, heq.symm ▸ hq,
      hpa, heq.symm ▸ hqb⟩⟩
  · rintro ⟨p, hp⟩
    obtain ⟨hr, hp, hnp, hpa, hnpb⟩ := mem_filter.mp hp
    have hr' := mem_range.mp hr
    exact ⟨p, n - p, hp, hnp, by omega, hpa, hnpb⟩

private theorem ap_exception_ncard_eq_count (X H a b d : ℕ) :
    ({n : ℕ | n ∈ (Icc (X - H) X : Set ℕ) ∧ Even n ∧ n % d = (a + b) % d ∧
        ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧
          p % d = a ∧ q % d = b}).ncard =
      ((Icc (X - H) X).filter (fun n => Even n ∧ n % d = (a + b) % d ∧
        ¬ 0 < ((range (n + 1)).filter (fun p =>
          Nat.Prime p ∧ Nat.Prime (n - p) ∧ p % d = a ∧ (n - p) % d = b)).card)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_filter, ap_prime_pair_iff_count_pos]

set_option maxHeartbeats 600000 in
/-- Fill the short-window range from the very short range, the verified window
estimate above the cube root, and the verified estimate at the square-root boundary. -/
theorem short_window_ap_bound_of_tiny
    (htiny : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ,
      ∀ X H : ℕ, T ≤ X → H ≤ X → (X : ℝ) ^ ((7 : ℝ) / 120 + ε) ≤ (H : ℝ) →
        (H : ℝ) < (X : ℝ) ^ (1 / 3 : ℝ) →
        ∀ a b d : ℕ, 1 ≤ d → (d : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ k →
          a < d → b < d → a.Coprime d → b.Coprime d →
          (({n : ℕ | n ∈ (Finset.Icc (X - H) X : Set ℕ) ∧ Even n ∧
            n % d = (a + b) % d ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧
              p % d = a ∧ q % d = b}).ncard : ℝ) ≤
                C * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A) :
    ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ,
      ∀ X H : ℕ, T ≤ X → H ≤ X → (X : ℝ) ^ ((7 : ℝ) / 120 + ε) ≤ (H : ℝ) →
        (H : ℝ) ^ 2 ≤ (X : ℝ) →
        ∀ a b d : ℕ, 1 ≤ d → (d : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ k →
          a < d → b < d → a.Coprime d → b.Coprime d →
          (({n : ℕ | n ∈ (Finset.Icc (X - H) X : Set ℕ) ∧ Even n ∧
            n % d = (a + b) % d ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧
              p % d = a ∧ q % d = b}).ncard : ℝ) ≤
                C * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by
  intro k ε hε A
  obtain ⟨Ct, hCt, Tt, tiny⟩ := htiny k ε hε A
  obtain ⟨Cm, _, Tm, middle⟩ := Conjectures.Cuts.Task063e90ebf2c8d027ddd823d2 k ε hε A
  obtain ⟨Cl, _, Tl, long⟩ := Conjectures.Cuts.Task3a3c3607970d083666e33917 k ε hε A
  let C := max Ct (max Cm Cl)
  let T := max 1 (max Tt (max Tm Tl))
  have hCtC : Ct ≤ C := le_max_left _ _
  have hCmC : Cm ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hClC : Cl ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hCt.trans_le hCtC, T, ?_⟩
  intro X H hX hHX hmin _hshort a b d hd hlog ha hb hca hcb
  have hX1 : 1 ≤ X := (le_max_left _ _).trans hX
  have hTt : Tt ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hTm : Tm ≤ X :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hX
  have hTl : Tl ≤ X :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hX
  have hlog0 := Real.log_nonneg (show (1 : ℝ) ≤ X by exact_mod_cast hX1)
  have hden : 0 ≤ (1 + Real.log (X : ℝ)) ^ A := pow_nonneg (by positivity) _
  have hbudget {K : ℝ} (hK : K ≤ C) :
      K * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A ≤
        C * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)) hden
  by_cases ht : (H : ℝ) < (X : ℝ) ^ (1 / 3 : ℝ)
  · exact (tiny X H hTt hHX hmin ht a b d hd hlog ha hb hca hcb).trans (hbudget hCtC)
  · by_cases hl : (X : ℝ) ≤ (H : ℝ) ^ 2
    · exact (long X H hTl hHX hmin hl a b d hd hlog ha hb hca hcb).trans (hbudget hClC)
    · have hhi : (H : ℝ) < (X : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        apply lt_of_not_ge
        intro h
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (X : ℝ)) h 2
        rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
        exact hl hsq
      have hlo : (X : ℝ) ^ (1 / 3 : ℝ) ≤ (H : ℝ) := le_of_not_gt ht
      rw [ap_exception_ncard_eq_count X H a b d]
      exact (middle X H hTm hHX hmin a b d hd hlog ha hb hca hcb hhi hlo).trans (hbudget hCmC)

end GoldbachShortWindowRanges


end

/- GoldbachShortWindowCellBudget -/
section

open Filter
open scoped Topology Asymptotics

namespace GoldbachWindow

private theorem three_quarter_floor_bounds {X Z : ℕ} (hX : 1 ≤ X)
    (hXlarge : (2 : ℝ) ≤ (X : ℝ)^(1/4 : ℝ)) (hZ : Z = ⌊(X : ℝ)^(3/4 : ℝ)⌋₊) :
    (X : ℝ)^(3/4 : ℝ)/2 ≤ (Z : ℝ) ∧ (Z : ℝ) ≤ (X : ℝ)^(3/4 : ℝ) := by
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have htwo : (2 : ℝ) ≤ (X : ℝ)^(3/4 : ℝ) :=
    hXlarge.trans (Real.rpow_le_rpow_of_exponent_le hX' (by norm_num))
  have hc := Nat.lt_floor_add_one ((X : ℝ)^(3/4 : ℝ))
  rw [← hZ] at hc
  refine ⟨by linarith only [hc, htwo], ?_⟩
  rw [hZ]
  exact Nat.floor_le (by positivity)

/-- The additive width meets the explicit small-window condition on the
short-window branch with the three-quarter-power prime band. -/
theorem gallagher_width_le_short_window_cap {X H Z h : ℕ} (hX : 1 ≤ X)
    (hXlarge : (10 : ℝ)^13 ≤ (X : ℝ)^(1/4 : ℝ)) (hZ : Z = ⌊(X : ℝ)^(3/4 : ℝ)⌋₊)
    (hH : (H : ℝ) ≤ (X : ℝ)^(1/3 : ℝ)) (hh : (h : ℝ) ≤ (H : ℝ)/12) :
    (h : ℝ) ≤ (10 : ℝ)^(-13 : ℤ) * (Z : ℝ)/3 := by
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hXp : (0 : ℝ) < X := by linarith only [hX']
  have hZlo := (three_quarter_floor_bounds hX ((by norm_num : (2 : ℝ) ≤ 10^13).trans hXlarge) hZ).1
  have hpower : (10 : ℝ)^13*(X : ℝ)^(1/3 : ℝ) ≤ (X : ℝ)^(3/4 : ℝ) := by
    calc
      _ ≤ (X : ℝ)^(1/4 : ℝ)*(X : ℝ)^(1/3 : ℝ) := mul_le_mul_of_nonneg_right hXlarge (by positivity)
      _ = (X : ℝ)^(7/12 : ℝ) := by rw [← Real.rpow_add hXp]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX' (by norm_num)
  have hheight : (h : ℝ) ≤ (X : ℝ)^(1/3 : ℝ)/12 := by linarith only [hh, hH]
  have hscaled := mul_le_mul_of_nonneg_left hheight (by norm_num : (0 : ℝ) ≤ 10^13)
  norm_num at hpower hscaled ⊢
  linarith only [hpower, hscaled, hZlo, Nat.cast_nonneg (α := ℝ) Z]

private theorem eventually_const_polylog_le_rpow (K : ℝ) (hK : 0 ≤ K) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop, K*(1+Real.log x)^n ≤ x^s := by
  let D := (K+1)*(2 : ℝ)^n
  have hD : 0 < D := by dsimp only [D]; positivity
  have hsmall := (isLittleO_log_rpow_rpow_atTop (n : ℝ) hs).bound (inv_pos.mpr hD)
  filter_upwards [hsmall, Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℝ)]
    with x hsmall hlog hx
  have hlog₀ : 0 ≤ Real.log x := by linarith only [hlog]
  have hsmall' : (Real.log x)^n ≤ D⁻¹*x^s := by
    simpa only [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hlog₀ _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith only [hx]) _)] using hsmall
  calc
    _ ≤ K*(2*Real.log x)^n := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith only [hlog]) (by linarith only [hlog]) _) hK
    _ ≤ D*(Real.log x)^n := by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : K ≤ K+1) (by positivity)) (by positivity)
    _ ≤ D*(D⁻¹*x^s) := mul_le_mul_of_nonneg_left hsmall' hD.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hD.ne', one_mul]

/-- A common small power controls all the nondistribution errors. The
logarithmic weights remain explicit for the final budget. -/
private theorem short_cell_scales {X H Z h r : ℕ} (hX : 1 ≤ X)
    (hXlarge : (10 : ℝ)^13 ≤ (X : ℝ)^(1/4 : ℝ)) (hZ : Z = ⌊(X : ℝ)^(3/4 : ℝ)⌋₊)
    (hH₀ : (X : ℝ)^(7/120 : ℝ) ≤ (H : ℝ)) (hH : (H : ℝ) ≤ (X : ℝ)^(1/3 : ℝ))
    (hr : 1 ≤ r) (hrH : (r : ℝ) ≤ Real.sqrt (H : ℝ)) (hh : (h : ℝ) ≤ (H : ℝ)/12) :
    let P := (X : ℝ)^(1/100 : ℝ)
    1 ≤ (Z : ℝ) ∧ (Z : ℝ) ≤ X ∧ 0 < P ∧ P ≤ Real.sqrt (H : ℝ) ∧ P*(h : ℝ) ≤ Z ∧
      P ≤ Real.sqrt (Z : ℝ) ∧ (r : ℝ)*(Z : ℝ) ≤ X := by
  dsimp only
  let P := (X : ℝ)^(1/100 : ℝ)
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hXp : (0 : ℝ) < X := by linarith only [hX']
  have hx2 : (2 : ℝ) ≤ (X : ℝ)^(1/4 : ℝ) := (by norm_num : (2 : ℝ) ≤ 10^13).trans hXlarge
  obtain ⟨hZlo, hZhi⟩ := three_quarter_floor_bounds hX hx2 hZ
  have hZ₁ : (1 : ℝ) ≤ Z := by
    have ht := hx2.trans (Real.rpow_le_rpow_of_exponent_le hX' (show (1/4 : ℝ) ≤ 3/4 by norm_num))
    linarith only [ht, hZlo]
  have hZX : (Z : ℝ) ≤ X := hZhi.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX' (by norm_num : (3/4 : ℝ) ≤ 1))
  have hP : 0 < P := by dsimp only [P]; positivity
  have hP2 : P^2 = (X : ℝ)^(1/50 : ℝ) := by
    dsimp only [P]
    rw [pow_two, ← Real.rpow_add hXp]
    norm_num
  have hPH : P ≤ Real.sqrt (H : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [hP2]
    exact (Real.rpow_le_rpow_of_exponent_le hX' (by norm_num : (1/50 : ℝ) ≤ 7/120)).trans hH₀
  have hPh : P*(h : ℝ) ≤ Z := by
    calc
      _ ≤ P*((X : ℝ)^(1/3 : ℝ)/12) := mul_le_mul_of_nonneg_left (by linarith only [hh, hH]) hP.le
      _ = (X : ℝ)^(103/300 : ℝ)/12 := by
        dsimp only [P]
        rw [← mul_div_assoc, ← Real.rpow_add hXp]
        norm_num
      _ ≤ (X : ℝ)^(3/4 : ℝ)/2 := by
        have ht := Real.rpow_le_rpow_of_exponent_le hX' (show (103/300 : ℝ) ≤ 3/4 by norm_num)
        linarith only [ht, Real.rpow_nonneg hXp.le (103/300 : ℝ)]
      _ ≤ _ := hZlo
  have hPZ : P ≤ Real.sqrt (Z : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [hP2]
    calc
      _ = 2*(X : ℝ)^(1/50 : ℝ)/2 := by ring
      _ ≤ ((X : ℝ)^(1/4 : ℝ)*(X : ℝ)^(1/50 : ℝ))/2 := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx2 (by positivity)) (by norm_num)
      _ = (X : ℝ)^(27/100 : ℝ)/2 := by rw [← Real.rpow_add hXp]; norm_num
      _ ≤ (X : ℝ)^(3/4 : ℝ)/2 := div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hX' (by norm_num)) (by norm_num)
      _ ≤ _ := hZlo
  have hrX : (r : ℝ) ≤ (X : ℝ)^(1/6 : ℝ) := hrH.trans (by
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [pow_two, ← Real.rpow_add hXp, show (1/6 : ℝ)+(1/6 : ℝ) = 1/3 by norm_num]
    exact hH)
  have hrZX : (r : ℝ)*(Z : ℝ) ≤ X := by
    calc
      _ ≤ (X : ℝ)^(1/6 : ℝ)*(X : ℝ)^(3/4 : ℝ) :=
        mul_le_mul hrX hZhi (by positivity) (by positivity)
      _ = (X : ℝ)^(11/12 : ℝ) := by rw [← Real.rpow_add hXp]; norm_num
      _ ≤ _ := by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hX' (show (11/12 : ℝ) ≤ 1 by norm_num)
  exact ⟨hZ₁, hZX, hP, hPH, hPh, hPZ, hrZX⟩

/-- The arithmetic, boundary, prime-power and extra-endpoint budgets are all
smaller than any prescribed logarithmic fraction of the prime-band scale.
The scalar geometric term needs only one additional power of the logarithm. -/
theorem eventually_short_window_cell_budget (M : ℕ) {C Cg Cp Ce K : ℝ}
    (hC : 0 ≤ C) (hCg : 0 ≤ Cg) (hCp : 0 ≤ Cp) (hCe : 0 ≤ Ce) (hK : 0 ≤ K) :
    ∀ᶠ X : ℕ in atTop, ∀ (H Z r h Q₁ : ℕ) (A B G : ℝ),
      Z = ⌊(X : ℝ)^(3/4 : ℝ)⌋₊ →
      (X : ℝ)^(7/120 : ℝ) ≤ (H : ℝ) → (H : ℝ) ≤ (X : ℝ)^(1/3 : ℝ) →
      1 ≤ r → (r : ℝ) ≤ Real.sqrt (H : ℝ) → 0 < h →
      (r : ℝ)*Real.sqrt (H : ℝ)/48 ≤ (h : ℝ) → (h : ℝ) ≤ (H : ℝ)/12 →
      0 ≤ A → A ≤ 1+Real.log (2*(Z : ℝ)) →
      B ≤ C*(r : ℝ)*(Z : ℝ)*(h : ℝ)*(1+Real.log ((r : ℝ)*(Z : ℝ)))^4 →
      G ≤ Cg*(Z : ℝ)/(Q₁ : ℝ) → (1+Real.log (X : ℝ))^(M+1) ≤ (Q₁ : ℝ) →
      K*((B+2*(h : ℝ)^3*A^2)/((h : ℝ)^2/4)+G+
        Cp*Real.sqrt (2*(Z : ℝ))*Real.log (2*(Z : ℝ))+
        Ce*(Real.log (2*(Z : ℝ)+1))^2) ≤ (Z : ℝ)/(1+Real.log (X : ℝ))^M := by
  let C₀ := 192*C+32+4*Cp+4*Ce
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hscale := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_const_polylog_le_rpow (2*K*C₀) (by positivity) (M+4)
      (by norm_num : (0 : ℝ) < 1/100))
  have hXlarge := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop ((10 : ℝ)^13)
  have hloglarge := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (2*K*Cg)
  filter_upwards [hscale, hXlarge, hloglarge, eventually_ge_atTop (1 : ℕ)]
    with X hscale hXlarge hloglarge hX H Z r h Q₁ A B G hZ hH₀ hH hr hrH hh hlow hhmax
      hA hAmax hB hG hQ
  let P := (X : ℝ)^(1/100 : ℝ)
  let L := 1+Real.log (X : ℝ)
  let den := (h : ℝ)^2/4
  let E := (B+2*(h : ℝ)^3*A^2)/den+Cp*Real.sqrt (2*(Z : ℝ))*Real.log (2*(Z : ℝ))+
    Ce*(Real.log (2*(Z : ℝ)+1))^2
  obtain ⟨hZ₁, hZX, hP, hPH, hPh, hPZ, hrZX⟩ := short_cell_scales hX hXlarge hZ hH₀ hH hr hrH hhmax
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hXp : (0 : ℝ) < X := by linarith only [hX']
  have hL₁ : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg hX')
  have hL : 0 < L := by linarith only [hL₁]
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hden : 0 < den := by dsimp only [den]; positivity
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hZp : (0 : ℝ) < Z := by linarith only [hZ₁]
  have hLr₀ : 0 ≤ 1+Real.log ((r : ℝ)*(Z : ℝ)) := by
    have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
    exact add_nonneg zero_le_one (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hr₁ hZ₁))
  have hLr : 1+Real.log ((r : ℝ)*(Z : ℝ)) ≤ L :=
    show _ from add_le_add (le_refl 1) (Real.log_le_log (mul_pos hrR hZp) hrZX)
  have hL2 : L^2 ≤ L^4 := pow_le_pow_right₀ hL₁ (by decide)
  have hL4 : L ≤ L^4 := by simpa only [pow_one] using pow_le_pow_right₀ hL₁ (by decide : 1 ≤ 4)
  have hlog₂ : Real.log (2*(Z : ℝ)) ≤ Real.log (X : ℝ)+1 := by
    calc
      _ ≤ Real.log (2*(X : ℝ)) := Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_left hZX (by norm_num))
      _ ≤ _ := by
        rw [Real.log_mul (by norm_num) hXp.ne']
        linarith only [Real.log_two_lt_d9]
  have hlog₃ : Real.log (2*(Z : ℝ)+1) ≤ 2*L := by
    calc
      _ ≤ Real.log (3*(X : ℝ)) := Real.log_le_log (by positivity) (by linarith only [hZX, hX'])
      _ ≤ _ := by
        rw [Real.log_mul (by norm_num) hXp.ne']
        have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
        dsimp only [L]
        linarith only [ht, Real.log_nonneg hX']
  have hAlow : A ≤ 2*L := by
    have he : 1+Real.log (2*(Z : ℝ)) ≤ 2*L := by
      dsimp only [L]
      linarith only [hlog₂, Real.log_nonneg hX']
    exact hAmax.trans he
  have hPr : P*(r : ℝ) ≤ 48*(h : ℝ) := by
    have he := mul_le_mul_of_nonneg_right hPH hrR.le
    linarith only [he, hlow]
  have hvar : P*(B/den) ≤ (192*C)*(Z : ℝ)*L^4 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hden).mpr
    calc
      _ ≤ P*(C*(r : ℝ)*(Z : ℝ)*(h : ℝ)*(1+Real.log ((r : ℝ)*(Z : ℝ)))^4) :=
        mul_le_mul_of_nonneg_left hB hP.le
      _ = C*(Z : ℝ)*(h : ℝ)*(1+Real.log ((r : ℝ)*(Z : ℝ)))^4*(P*(r : ℝ)) := by ring
      _ ≤ C*(Z : ℝ)*(h : ℝ)*L^4*(48*(h : ℝ)) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLr₀ hLr 4) (by positivity))
          hPr (by positivity) (by positivity)
      _ = _ := by dsimp only [den]; ring
  have hedge : P*((2*(h : ℝ)^3*A^2)/den) ≤ 32*(Z : ℝ)*L^4 := by
    calc
      _ = 8*(P*(h : ℝ))*A^2 := by dsimp only [den]; field_simp [hhR.ne']; ring
      _ ≤ 8*(Z : ℝ)*(2*L)^2 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hPh (by norm_num))
          (pow_le_pow_left₀ hA hAlow 2) (sq_nonneg _) (by positivity)
      _ = 32*(Z : ℝ)*L^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hL2 (by positivity)
  have hPowSqrt : P*Real.sqrt (2*(Z : ℝ)) ≤ 2*(Z : ℝ) := by
    have hs : Real.sqrt (2*(Z : ℝ)) ≤ 2*Real.sqrt (Z : ℝ) := by
      apply (Real.sqrt_le_left (by positivity)).mpr
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg Z)]
      linarith only [Nat.cast_nonneg (α := ℝ) Z]
    calc
      _ ≤ Real.sqrt (Z : ℝ)*(2*Real.sqrt (Z : ℝ)) :=
        mul_le_mul hPZ hs (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = 2*(Z : ℝ) := by
        rw [mul_left_comm, Real.mul_self_sqrt (Nat.cast_nonneg Z)]
  have hpp : P*(Cp*Real.sqrt (2*(Z : ℝ))*Real.log (2*(Z : ℝ))) ≤ (4*Cp)*(Z : ℝ)*L^4 := by
    calc
      _ = Cp*(P*Real.sqrt (2*(Z : ℝ)))*Real.log (2*(Z : ℝ)) := by ring
      _ ≤ Cp*(2*(Z : ℝ))*(2*L) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hPowSqrt hCp)
          (hlog₂.trans (by dsimp only [L]; linarith only [Real.log_nonneg hX']))
          (Real.log_nonneg (by linarith only [hZ₁])) (by positivity)
      _ = (4*Cp)*(Z : ℝ)*L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hL4 (by positivity)
  have hPZ' : P ≤ (Z : ℝ) := hPZ.trans (by
    apply (Real.sqrt_le_left hZp.le).mpr
    nlinarith only [mul_nonneg (show (0 : ℝ) ≤ (Z : ℝ)-1 by linarith only [hZ₁]) hZp.le])
  have htail : P*(Ce*(Real.log (2*(Z : ℝ)+1))^2) ≤ (4*Ce)*(Z : ℝ)*L^4 := by
    calc
      _ = Ce*P*(Real.log (2*(Z : ℝ)+1))^2 := by ring
      _ ≤ Ce*(Z : ℝ)*(2*L)^2 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hPZ' hCe)
          (pow_le_pow_left₀ (Real.log_nonneg (by linarith only [hZ₁])) hlog₃ 2)
          (sq_nonneg _) (by positivity)
      _ = (4*Ce)*(Z : ℝ)*L^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hL2 (by positivity)
  have hEnon : P*E ≤ C₀*(Z : ℝ)*L^4 := calc
    _ ≤ (192*C)*(Z : ℝ)*L^4+32*(Z : ℝ)*L^4+(4*Cp)*(Z : ℝ)*L^4+(4*Ce)*(Z : ℝ)*L^4 := by
      dsimp only [E]
      simp only [add_div, mul_add]
      exact add_le_add (add_le_add (add_le_add hvar hedge) hpp) htail
    _ = _ := by dsimp only [C₀]; ring
  have hEsum : (K*E)*L^M ≤ (Z : ℝ)/2 := by
    apply le_of_mul_le_mul_right _ hP
    calc
      _ = (P*E)*(K*L^M) := by ring
      _ ≤ (C₀*(Z : ℝ)*L^4)*(K*L^M) := mul_le_mul_of_nonneg_right hEnon (by positivity)
      _ = (2*K*C₀*L^(M+4))*((Z : ℝ)/2) := by rw [pow_add]; ring
      _ ≤ P*((Z : ℝ)/2) := mul_le_mul_of_nonneg_right hscale (by positivity)
      _ = _ := by ring
  have hQp : (0 : ℝ) < Q₁ := (pow_pos hL _).trans_le hQ
  have hGsum : (K*G)*L^M ≤ (Z : ℝ)/2 := by
    calc
      _ ≤ (K*(Cg*(Z : ℝ)/(Q₁ : ℝ)))*L^M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG hK) (by positivity)
      _ = (K*Cg*(Z : ℝ)*L^M)/(Q₁ : ℝ) := by ring
      _ ≤ _ := by
        apply (div_le_iff₀ hQp).mpr
        calc
          _ = ((Z : ℝ)/2)*((2*K*Cg)*L^M) := by ring
          _ ≤ ((Z : ℝ)/2)*(L*L^M) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hloglarge.trans (by dsimp [L]; linarith)) (by positivity))
              (by positivity)
          _ ≤ _ := by
            rw [← pow_succ']
            exact mul_le_mul_of_nonneg_left hQ (by positivity)
  have hend : K*(E+G) ≤ (Z : ℝ)/L^M := by
    apply (le_div_iff₀ (pow_pos hL _)).mpr
    rw [mul_add, add_mul]
    linarith only [hEsum, hGsum]
  calc
    _ = K*(E+G) := by dsimp only [E, den]; ring
    _ ≤ _ := hend

end GoldbachWindow
end

/- GoldbachShortWindowBulkCell -/
section

open Finset Filter MeasureTheory Set
open scoped Interval
open ArithmeticFunction GoldbachWindow
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

namespace GoldbachShortWindowBulkCell

open GoldbachFourthMoment (phase)

/-- The precise band in the project polynomial has one endpoint beyond
the `(Z, 2Z]` band used by the Gallagher bounds. -/
theorem bulk_S_eq_primeLog_add_endpoint (Z : ℕ) (t : ℝ) :
    BulkCircle.S Z Z t = bandPoly Z GoldbachGRHWindow.primeLog t +
      GoldbachGRHWindow.primeLog (2*Z+1)*phase (((2*Z+1 : ℕ) : ℝ)*t) := by
  classical
  unfold BulkCircle.S Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum
  have hunion : Finset.range (Z+Z+1+1) = Finset.range (Z+1) ∪ Finset.Ioc Z (2*Z+1) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.range (Z+1)) (Finset.Ioc Z (2*Z+1)) := by
    rw [Finset.disjoint_left]
    intro n hn hs
    simp only [Finset.mem_range, Finset.mem_Ioc] at hn hs
    omega
  rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  exact bandPoly_extended_sum_eq Z GoldbachGRHWindow.primeLog t

private theorem bandPoly_sub (Z : ℕ) (b c : ℕ → ℂ) (t : ℝ) :
    bandPoly Z (fun n => b n-c n) t = bandPoly Z b t-bandPoly Z c t := by
  simp only [bandPoly_eq_sum, sub_mul, Finset.sum_sub_distrib]

private theorem continuous_bandPoly (Z : ℕ) (b : ℕ → ℂ) : Continuous (bandPoly Z b) := by
  unfold bandPoly GoldbachWindow.poly phase
  fun_prop

private theorem indicator_integrable_of_continuous {W : Set ℝ} (hW : MeasurableSet W)
    {f : ℝ → ℝ} (hf : Continuous f) (l u : ℝ) :
    IntervalIntegrable (W.indicator f) volume l u := by
  have h := hf.intervalIntegrable (μ := volume) l u
  exact ⟨h.1.indicator hW, h.2.indicator hW⟩

private theorem masked_add_energy_le_two {W : Set ℝ} (hW : MeasurableSet W)
    {l u : ℝ} (hlu : l ≤ u) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    (∫ t in l..u, W.indicator (fun v => ‖f v+g v‖^2) t) ≤
      2*((∫ t in l..u, W.indicator (fun v => ‖f v‖^2) t)+
        (∫ t in l..u, W.indicator (fun v => ‖g v‖^2) t)) := by
  let p := W.indicator (fun v => ‖f v‖^2)
  let q := W.indicator (fun v => ‖g v‖^2)
  have hp : IntervalIntegrable p volume l u :=
    indicator_integrable_of_continuous hW (hf.norm.pow 2) l u
  have hq : IntervalIntegrable q volume l u :=
    indicator_integrable_of_continuous hW (hg.norm.pow 2) l u
  calc
    _ ≤ ∫ t in l..u, 2*(p t+q t) := by
      apply intervalIntegral.integral_mono_on hlu
        (indicator_integrable_of_continuous hW ((hf.add hg).norm.pow 2) l u)
        ((hp.add hq).const_mul 2)
      intro t _
      by_cases ht : t ∈ W
      · simp only [p, q, Set.indicator_of_mem ht, Pi.add_apply, Pi.pow_apply]
        exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
          (by nlinarith only [sq_nonneg (‖f t‖-‖g t‖)])
      · simp [p, q, ht]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hp hq]

private theorem masked_energy_le_energy {W : Set ℝ} (hW : MeasurableSet W)
    {l u : ℝ} (hlu : l ≤ u) {f : ℝ → ℂ} (hf : Continuous f) :
    (∫ t in l..u, W.indicator (fun v => ‖f v‖^2) t) ≤ ∫ t in l..u, ‖f t‖^2 := by
  apply intervalIntegral.integral_mono_on hlu (indicator_integrable_of_continuous hW (hf.norm.pow 2) l u)
    ((hf.norm.pow 2).intervalIntegrable _ _)
  intro t _
  by_cases ht : t ∈ W <;> simp [ht]

/-- Convert a masked Mangoldt-band estimate into the exact project prime-band
estimate, charging the proper powers and its last Fourier mode separately. -/
theorem masked_bulk_energy_le_mangoldt_budget :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ (Z : ℕ), 1 ≤ Z → ∀ {W : Set ℝ}, MeasurableSet W →
      ∀ {l u : ℝ}, 0 ≤ l → l ≤ u → u ≤ 1 →
      (∫ t in l..u, W.indicator (fun v => ‖BulkCircle.S Z Z v‖^2) t) ≤
        4*(∫ t in l..u, W.indicator (fun v => ‖bandPoly Z (fun n => (vonMangoldt n : ℂ)) v‖^2) t)+
          4*Cp*Real.sqrt (2*(Z : ℝ))*Real.log (2*(Z : ℝ))+
          2*(Real.log (2*(Z : ℝ)+1))^2 := by
  classical
  obtain ⟨Cp, hCp, hpow⟩ := masked_prime_power_arc_energy
  refine ⟨Cp, hCp, ?_⟩
  intro Z hZ W hW l u hl hlu hu
  let mangoldtPoly := bandPoly Z (fun n => (vonMangoldt n : ℂ))
  let primePoly := bandPoly Z GoldbachGRHWindow.primeLog
  let residual := bandPoly Z (fun n => (vonMangoldt n : ℂ)-GoldbachGRHWindow.primeLog n)
  let last (t : ℝ) := GoldbachGRHWindow.primeLog (2*Z+1)*phase (((2*Z+1 : ℕ) : ℝ)*t)
  let masked (f : ℝ → ℂ) := ∫ t in l..u, W.indicator (fun v => ‖f v‖^2) t
  have hmangoldt := continuous_bandPoly Z (fun n => (vonMangoldt n : ℂ))
  have hprime := continuous_bandPoly Z GoldbachGRHWindow.primeLog
  have hres := continuous_bandPoly Z (fun n => (vonMangoldt n : ℂ)-GoldbachGRHWindow.primeLog n)
  have hlast : Continuous last := by unfold last phase; fun_prop
  have hlast_norm : ∀ t : ℝ, ‖last t‖ ≤ Real.log (2*(Z : ℝ)+1) := by
    intro t
    unfold last
    rw [norm_mul, show ‖phase (((2*Z+1 : ℕ) : ℝ)*t)‖ = 1 by simp [phase, Complex.norm_exp],
      mul_one]
    have hlog : 0 ≤ Real.log (2*(Z : ℝ)+1) :=
      Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) Z])
    by_cases hp : Nat.Prime (2*Z+1)
    · simp [GoldbachGRHWindow.primeLog, hp, Real.norm_of_nonneg hlog]
    · simpa [GoldbachGRHWindow.primeLog, hp] using hlog
  have hlast_bound : masked last ≤ (Real.log (2*(Z : ℝ)+1))^2 := by
    calc
      _ ≤ ∫ t in l..u, ‖last t‖^2 := masked_energy_le_energy hW hlu hlast
      _ ≤ ∫ _ : ℝ in l..u, (Real.log (2*(Z : ℝ)+1))^2 := by
        apply intervalIntegral.integral_mono_on hlu (hlast.norm.pow 2 |>.intervalIntegrable _ _)
          intervalIntegrable_const
        intro t _
        exact pow_le_pow_left₀ (norm_nonneg _) (hlast_norm t) 2
      _ = (u-l)*(Real.log (2*(Z : ℝ)+1))^2 := by simp [intervalIntegral.integral_const]
      _ ≤ _ := by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (by linarith only [hl, hu] : u-l ≤ 1) (sq_nonneg _)
  have hres_bound : masked residual ≤ Cp*Real.sqrt (2*(Z : ℝ))*Real.log (2*(Z : ℝ)) := by
    apply (masked_energy_le_energy hW hlu hres).trans
    let ω (n : ℕ) : ℂ := if n ∈ Finset.Ioc Z (2*Z) then 1 else 0
    have hω : ∀ n ∈ Finset.range (2*Z+1), ‖ω n‖ ≤ 1 := by
      intro n _
      dsimp only [ω]
      split_ifs <;> simp
    have hb (t : ℝ) : residual t = poly (2*Z+1)
        (fun n => ω n*((vonMangoldt n : ℂ)-GoldbachGRHWindow.primeLog n)) t := by
      unfold residual bandPoly poly
      apply sum_congr rfl
      intro n _
      by_cases hn : n ∈ Finset.Ioc Z (2*Z)
      · simp only [ω, ite_eq_left hn, one_mul]
      · simp only [ω, ite_eq_right hn, zero_mul]
    change (∫ t in l..u, ‖residual t‖^2) ≤ _
    simp_rw [hb]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      hpow (2*Z) (by omega) ω hω l u hlu (by linarith only [hl, hu])
  have hprime_bound : masked primePoly ≤ 2*(masked mangoldtPoly+masked residual) := by
    have he (t : ℝ) : primePoly t = mangoldtPoly t+(-residual t) := by
      dsimp only [primePoly, mangoldtPoly, residual]
      rw [bandPoly_sub]
      abel
    have hf : (fun t => ‖primePoly t‖^2) = fun t => ‖mangoldtPoly t+(-residual t)‖^2 := by
      funext t
      rw [he]
    change (∫ t in l..u, W.indicator (fun v => ‖primePoly v‖^2) t) ≤ _
    rw [hf]
    simpa only [Pi.neg_apply, norm_neg, masked] using masked_add_energy_le_two hW hlu hmangoldt hres.neg
  have hs : BulkCircle.S Z Z = fun t => primePoly t+last t := funext (bulk_S_eq_primeLog_add_endpoint Z)
  rw [hs]
  calc
    _ ≤ 2*(masked primePoly+masked last) := masked_add_energy_le_two hW hlu hprime hlast
    _ ≤ 2*(2*(masked mangoldtPoly+masked residual)+(Real.log (2*(Z : ℝ)+1))^2) :=
      mul_le_mul_of_nonneg_left (add_le_add hprime_bound hlast_bound) (by norm_num)
    _ ≤ 2*(2*(masked mangoldtPoly+Cp*Real.sqrt (2*(Z : ℝ))*Real.log (2*(Z : ℝ)))+
        (Real.log (2*(Z : ℝ)+1))^2) := by gcongr
    _ = _ := by dsimp only [masked, mangoldtPoly]; ring

/-- Under the primitive Dirichlet zero-line hypothesis, the unprojected
project polynomial has arbitrary logarithmic savings on the short cells. -/
theorem eventually_bulk_S_short_cell_energy (M : ℕ)
    (hGRH : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2) :
    ∀ᶠ X : ℕ in atTop, ∀ H Z Q j : ℕ,
      Z = ⌊(X : ℝ)^(3/4 : ℝ)⌋₊ →
      (X : ℝ)^(7/120 : ℝ) ≤ (H : ℝ) → (H : ℝ) ≤ (X : ℝ)^(1/3 : ℝ) →
      (1+Real.log (X : ℝ))^(M+1) ≤ (Q : ℝ) → 2*Q ≤ Z → j < H →
      (∫ t : ℝ in ((j : ℝ)/H)..(((j : ℝ)+1)/H),
        (GoldbachBlockGeometry.arcs Q Z)ᶜ.indicator (fun v => ‖BulkCircle.S Z Z v‖^2) t) ≤
        (Z : ℝ)/(1+Real.log (X : ℝ))^M := by
  obtain ⟨C, hC, hmangoldt⟩ := GoldbachShortWindowCellEnergy.mangoldt_cell_energy
  obtain ⟨Cp, hCp, hprime⟩ := masked_bulk_energy_le_mangoldt_budget
  have hBudget := eventually_short_window_cell_budget M (C := C) (Cg := 2)
    (Cp := Cp/2) (Ce := 1/4) (K := 8) hC.le (by norm_num) (by positivity)
      (by norm_num) (by norm_num)
  have hXLarge := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop ((10 : ℝ)^13)
  have hXwidth := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7/120)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (144 : ℝ)
  filter_upwards [hBudget, hXLarge, hXwidth, eventually_ge_atTop (1 : ℕ)] with
    X hBudget hXLarge hXwidth hX H Z Q j hZ hHlo hHhi hQ hQZ hj
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hXp : (0 : ℝ) < X := by linarith only [hX']
  have hXZ : (X : ℝ)^(3/4 : ℝ) ≤ 2*(Z : ℝ) := by
    have hfloor := Nat.lt_floor_add_one ((X : ℝ)^(3/4 : ℝ))
    rw [← hZ] at hfloor
    have htwo : (2 : ℝ) ≤ (X : ℝ)^(3/4 : ℝ) :=
      (by norm_num : (2 : ℝ) ≤ 10^13).trans
        (hXLarge.trans (Real.rpow_le_rpow_of_exponent_le hX' (by norm_num)))
    linarith only [hfloor, htwo]
  have hpow : (10 : ℝ)^13*(X : ℝ)^(1/3 : ℝ) ≤ (X : ℝ)^(3/4 : ℝ) := by
    calc
      _ ≤ (X : ℝ)^(1/4 : ℝ)*(X : ℝ)^(1/3 : ℝ) :=
        mul_le_mul_of_nonneg_right hXLarge (by positivity)
      _ = (X : ℝ)^(7/12 : ℝ) := by rw [← Real.rpow_add hXp]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX' (by norm_num)
  have hcap : (H : ℝ)/12 ≤ (10 : ℝ)^(-13 : ℤ)*(Z : ℝ)/3 := by
    have ht := mul_le_mul_of_nonneg_left hHhi (by norm_num : (0 : ℝ) ≤ 10^13)
    norm_num at hpow ht ⊢
    linarith only [hpow, ht, hXZ, Nat.cast_nonneg (α := ℝ) Z]
  have hHZ : H ≤ Z := by
    norm_num at hcap
    exact_mod_cast (show (H : ℝ) ≤ (Z : ℝ) by linarith only [hcap, Nat.cast_nonneg (α := ℝ) Z])
  have hH : 144 ≤ H := by exact_mod_cast hXwidth.trans hHlo
  have hH' : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hZ₁ : 1 ≤ Z := by omega
  have hL : (1 : ℝ) ≤ 1+Real.log (X : ℝ) := le_add_of_nonneg_right (Real.log_nonneg hX')
  have hQ₁ : 1 ≤ Q := by exact_mod_cast (one_le_pow₀ hL).trans hQ
  have hl : (0 : ℝ) ≤ (j : ℝ)/H := by positivity
  have hlu : ((j : ℝ)/H) ≤ (((j : ℝ)+1)/H) :=
    div_le_div_of_nonneg_right (by linarith) hH'.le
  have hu : (((j : ℝ)+1)/H) ≤ 1 := (div_le_one hH').mpr (by exact_mod_cast Nat.succ_le_of_lt hj)
  let W := (GoldbachBlockGeometry.arcs Q Z)ᶜ
  have hW : MeasurableSet W := (GoldbachEstermann.measurable_block_arcs Q Z).compl
  obtain ⟨r, hr, hrH, hMangoldt⟩ := hmangoldt hGRH H Z Q j hH hHZ hQ₁ hQZ hj hcap
  let h := (r*H.sqrt)/12
  obtain ⟨hh, hlow, hhmax, _⟩ := gallagher_window_at_sqrt_order hH hr hrH
  let A := Real.log (2*(Z : ℝ))+1
  let B := C*(r : ℝ)*Z*h*(1+Real.log ((r : ℝ)*Z))^4
  let G := 2*(Z : ℝ)/Q
  have hr' : (r : ℝ) ≤ Real.sqrt (H : ℝ) := (Nat.cast_le.mpr hrH).trans Real.nat_sqrt_le_real_sqrt
  have hA : 0 ≤ A := by
    have hZr : (1 : ℝ) ≤ Z := by exact_mod_cast hZ₁
    dsimp only [A]
    have hlog := Real.log_nonneg (show 1 ≤ 2*(Z : ℝ) by linarith only [hZr])
    linarith only [hlog]
  have hpack := hBudget H Z r h Q A B G hZ hHlo hHhi hr hr' hh hlow hhmax hA
    (by dsimp only [A]; rw [add_comm]) le_rfl le_rfl hQ
  let mangoldtIntegral := ∫ t : ℝ in ((j : ℝ)/H)..(((j : ℝ)+1)/H),
    W.indicator (fun v => ‖bandPoly Z (fun n => (vonMangoldt n : ℂ)) v‖^2) t
  change (∫ t : ℝ in ((j : ℝ)/H)..(((j : ℝ)+1)/H), W.indicator (fun v => ‖BulkCircle.S Z Z v‖^2) t) ≤ _
  calc
    _ ≤ 4*mangoldtIntegral+4*Cp*Real.sqrt (2*(Z : ℝ))*Real.log (2*(Z : ℝ))+
        2*(Real.log (2*(Z : ℝ)+1))^2 := hprime Z hZ₁ hW hl hlu hu
    _ ≤ 4*(2*((B+2*(h : ℝ)^3*A^2)/((h : ℝ)^2/4)+G))+
        4*Cp*Real.sqrt (2*(Z : ℝ))*Real.log (2*(Z : ℝ))+
        2*(Real.log (2*(Z : ℝ)+1))^2 :=
      show _ from add_le_add (add_le_add (mul_le_mul_of_nonneg_left hMangoldt (by norm_num)) le_rfl) le_rfl
    _ = 8*((B+2*(h : ℝ)^3*A^2)/((h : ℝ)^2/4)+G+
        (Cp/2)*Real.sqrt (2*(Z : ℝ))*Real.log (2*(Z : ℝ))+
        (1/4 : ℝ)*(Real.log (2*(Z : ℝ)+1))^2) := by ring
    _ ≤ _ := hpack

end GoldbachShortWindowBulkCell
end

/- GoldbachShortWindowBulkCount -/
section

open Filter MeasureTheory Set Finset Complex
open scoped Topology BigOperators
open Conjectures.Goldbach
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open Conjectures.Cuts.Task063e90ebf2c8d027ddd823d2_aux

namespace GoldbachShortWindowBulkCount

/-- Polylogarithmic cutoff for the unprojected bulk cell estimate. -/
noncomputable def cellCutoff (D X : ℕ) : ℕ := ⌈(1 + Real.log (X : ℝ)) ^ D⌉₊

/-- The translated major arcs needed for projection have admissible denominator cutoff. -/
theorem eventually_projected_cutoff_geometry (B D : ℕ) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → 1 ≤ X ∧ ∀ q : ℕ,
      (q : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ B →
      q ≤ q * cellCutoff D X ∧
      ((q * cellCutoff D X : ℕ) : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ (B + D + 1) ∧
      q * cellCutoff D X < ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊ := by
  let P := B + D + 1
  have hReal : ∀ᶠ x : ℝ in atTop,
      1 ≤ Real.log x ∧ (1 + Real.log x) ^ P ≤ x ^ (8 / 11 : ℝ) / 4 := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,
      eventually_polylog_le_rpow (4 * (2 : ℝ) ^ P) P (by norm_num : (0 : ℝ) < 8 / 11)]
      with x hx hpow
    refine ⟨hx, ?_⟩
    have hs : (1 + Real.log x) ^ P ≤ (2 * Real.log x) ^ P :=
      pow_le_pow_left₀ (by linarith only [hx]) (by linarith only [hx]) P
    rw [mul_pow] at hs
    linarith only [hs, hpow]
  have hNat : ∀ᶠ X : ℕ in atTop,
      1 ≤ Real.log (X : ℝ) ∧ (1 + Real.log (X : ℝ)) ^ P ≤ (X : ℝ) ^ (8 / 11 : ℝ) / 4 :=
    ((show Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop from tendsto_natCast_atTop_atTop).eventually hReal)
  have hNatural : ∀ᶠ X : ℕ in atTop, 1 ≤ X ∧ ∀ q : ℕ,
      (q : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ B →
      q ≤ q * cellCutoff D X ∧
      ((q * cellCutoff D X : ℕ) : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ (B + D + 1) ∧
      q * cellCutoff D X < ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊ := by
    filter_upwards [hNat, eventually_ge_atTop (1 : ℕ), GoldbachShortWindowCount.eventually_short_band_geometry]
      with X hX hX1 hGeom
    refine ⟨hX1, ?_⟩
    intro q hq
    let L : ℝ := 1 + Real.log (X : ℝ)
    have hL2 : 2 ≤ L := by dsimp only [L]; linarith only [hX.1]
    have hL1 : 1 ≤ L := (by norm_num : (1 : ℝ) ≤ 2).trans hL2
    have hLD1 : 1 ≤ L ^ D := one_le_pow₀ hL1
    have hQ₁lo : 1 ≤ cellCutoff D X := by
      have h : (1 : ℝ) ≤ ((cellCutoff D X : ℕ) : ℝ) := hLD1.trans (Nat.le_ceil _)
      exact_mod_cast h
    have hQ₁hi : (cellCutoff D X : ℝ) ≤ L ^ (D + 1) := by
      have ht : (cellCutoff D X : ℝ) < L ^ D + 1 := Nat.ceil_lt_add_one (by positivity)
      calc
        _ ≤ L ^ D + 1 := ht.le
        _ ≤ L ^ D + L ^ D := by linarith only [hLD1]
        _ = L ^ D * 2 := by ring
        _ ≤ L ^ D * L := mul_le_mul_of_nonneg_left hL2 (by positivity)
        _ = L ^ (D + 1) := by rw [pow_succ]
    have hQ₀hi : ((q * cellCutoff D X : ℕ) : ℝ) ≤ L ^ P := by
      rw [Nat.cast_mul]
      calc
        _ ≤ L ^ B * L ^ (D + 1) :=
          mul_le_mul hq hQ₁hi (Nat.cast_nonneg _) (by positivity)
        _ = L ^ P := (pow_add L B (D + 1)).symm
    refine ⟨Nat.le_mul_of_pos_right q hQ₁lo, hQ₀hi, ?_⟩
    have hXs : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hpos : 0 < (X : ℝ) ^ (8 / 11 : ℝ) := Real.rpow_pos_of_pos hXs _
    have hz : (X : ℝ) ^ (8 / 11 : ℝ) / 2 ≤ ((⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊ : ℕ) : ℝ) := hGeom.1
    have hlt : ((q * cellCutoff D X : ℕ) : ℝ) < ((⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊ : ℕ) : ℝ) :=
      hQ₀hi.trans_lt (hX.2.trans_lt ((by linarith only [hpos] :
        (X : ℝ) ^ (8 / 11 : ℝ) / 4 < (X : ℝ) ^ (8 / 11 : ℝ) / 2).trans_le hz))
    exact_mod_cast hlt
  exact Filter.eventually_atTop.mp hNatural

set_option maxHeartbeats 400000 in
/-- Prescribed-class Goldbach exceptions in the narrow target window, conditional only on
unprojected minor-arc energy on the actual grid. The projection costs a factor of two. -/
theorem short_ap_count_if_bulk_cells (B A : ℕ) (ε : ℝ)
    (hBulk : ∀ M : ℕ, ∃ D : ℕ, ∃ K : ℝ, 0 < K ∧ ∃ X₁ : ℕ, ∀ X H : ℕ,
      X₁ ≤ X → H ≤ X → (X : ℝ) ^ ((7 : ℝ) / 120 + ε) ≤ (H : ℝ) →
      (H : ℝ) < (X : ℝ) ^ (1 / 3 : ℝ) →
      let Z := ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊
      ∀ j < H, (∫ t in ((j : ℝ) / (H : ℝ))..(((j : ℝ) + 1) / (H : ℝ)),
        (GoldbachBlockGeometry.arcs (cellCutoff D X) Z)ᶜ.indicator (fun u => ‖BulkCircle.S Z Z u‖ ^ 2) t) ≤
          K * (Z : ℝ) / (1 + Real.log (X : ℝ)) ^ M) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X H : ℕ, X₀ ≤ X → H ≤ X →
      (X : ℝ) ^ ((7 : ℝ) / 120 + ε) ≤ (H : ℝ) → (H : ℝ) < (X : ℝ) ^ (1 / 3 : ℝ) →
      ∀ a b q : ℕ, 1 ≤ q → (q : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ B →
      a < q → b < q → a.Coprime q → b.Coprime q →
      (({n : ℕ | n ∈ (Finset.Icc (X - H) X : Set ℕ) ∧ Even n ∧ n % q = (a + b) % q ∧
        ¬ ∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ p + r = n ∧ p % q = a ∧ r % q = b}).ncard : ℝ) ≤
          C * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by
  let M := (2 * B + 2) + A
  obtain ⟨D, K, hK, X₁, hCells⟩ := hBulk M
  obtain ⟨X₂, hGeo⟩ := eventually_projected_cutoff_geometry B D
  let Q (X q : ℕ) := q * cellCutoff D X
  apply GoldbachShortWindowCount.short_ap_count_if_cells B A (B + D + 1) ε Q
  refine ⟨2 * K, by positivity, max X₁ X₂, ?_⟩
  intro X H q b hX hHX hlow hhigh hq hqB hb _
  obtain ⟨hX1, hG⟩ := hGeo X ((le_max_right _ _).trans hX)
  obtain ⟨hQlo, hQhi, hQZ⟩ := hG q hqB
  have hXpos : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hH : 0 < H := by exact_mod_cast ((Real.rpow_pos_of_pos hXpos _).trans_le hlow)
  let Z := ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊
  let E := K * (Z : ℝ) / (1 + Real.log (X : ℝ)) ^ M
  have hlog0 : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX1)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hloc := hCells X H ((le_max_left _ _).trans hX) hHX hlow hhigh
  have hProjected := GoldbachCellProjection.ap_local_minor_of_bulk_cell_energy
    (Z := Z) (H := H) (Q₀ := Q X q) (Q₁ := cellCutoff D X) (d := q) (b := b) (E := E)
    hH (by omega) hb (by rfl) hQZ hE hloc
  refine ⟨hQlo, hQhi, ?_⟩
  dsimp only
  intro j hj
  exact (hProjected j hj).trans_eq (by dsimp only [E, M]; ring)

end GoldbachShortWindowBulkCount


end


open Filter
open scoped Topology

open scoped Interval

theorem Conjectures.Cuts.Taskccf4b440cad1b7a388dddfc2 : (∀ (x1 : ℕ) (x2 : ℝ), (0 : ℝ) < x2 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x8 : ℝ) → (↑x8 : ℝ) ^ (2 : ℕ) ≤ (↑x7 : ℝ) → ∀ (x13 x14 x15 : ℕ), (1 : ℕ) ≤ x15 → (↑x15 : ℝ) ≤ ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x1 → x13 < x15 → x14 < x15 → x13.Coprime x15 → x14.Coprime x15 → (↑{x22 : ℕ | x22 ∈ (↑(Finset.Icc (x7 - x8) x7) : Set ℕ) ∧ Even x22 ∧ x22 % x15 = (x13 + x14) % x15 ∧ ¬∃ (x23 : ℕ) (x24 : ℕ), Nat.Prime x23 ∧ Nat.Prime x24 ∧ x23 + x24 = x22 ∧ x23 % x15 = x13 ∧ x24 % x15 = x14}.ncard : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4) := by
  apply GoldbachShortWindowRanges.short_window_ap_bound_of_tiny
  intro k ε hε A
  apply GoldbachShortWindowBulkCount.short_ap_count_if_bulk_cells k A ε
  intro M
  let D := M+1
  have hcell := GoldbachShortWindowBulkCell.eventually_bulk_S_short_cell_energy M
    LFunction_eq_zero_re_of_isPrimitive
  obtain ⟨Xgeo, hgeo⟩ := GoldbachShortWindowBulkCount.eventually_projected_cutoff_geometry 1 D
  have hlog : ∀ᶠ X : ℕ in atTop, 1 ≤ Real.log (X : ℝ) :=
    ((show Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop from
      tendsto_natCast_atTop_atTop).eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1))
  have hbulk : ∀ᶠ X : ℕ in atTop, ∀ H : ℕ,
      H ≤ X → (X : ℝ) ^ ((7 : ℝ)/120 + ε) ≤ (H : ℝ) →
      (H : ℝ) < (X : ℝ) ^ (1/3 : ℝ) →
      let Z := ⌊(X : ℝ)^(3/4 : ℝ)⌋₊
      ∀ j < H, (∫ t : ℝ in ((j : ℝ)/H)..(((j : ℝ)+1)/H),
        (Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachBlockGeometry.arcs
          (GoldbachShortWindowBulkCount.cellCutoff D X) Z)ᶜ.indicator
          (fun u => ‖Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.BulkCircle.S Z Z u‖^2) t) ≤
            (Z : ℝ)/(1+Real.log (X : ℝ))^M := by
    filter_upwards [hcell, hlog, eventually_ge_atTop Xgeo] with X hX hLX hXgeo
    intro H _ hHlo hHhi
    dsimp only
    intro j hj
    obtain ⟨hX1, hgeometry⟩ := hgeo X hXgeo
    let Z := ⌊(X : ℝ)^(3/4 : ℝ)⌋₊
    let Q := GoldbachShortWindowBulkCount.cellCutoff D X
    have hQZ : 2*Q ≤ Z := by
      have hfit : (2 : ℝ) ≤ (1+Real.log (X : ℝ))^1 := by
        rw [pow_one]
        linarith
      exact (hgeometry 2 hfit).2.2.le
    have hQ : (1+Real.log (X : ℝ))^(M+1) ≤ (Q : ℝ) := Nat.le_ceil _
    have hH : (X : ℝ)^(7/120 : ℝ) ≤ (H : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) (by linarith)).trans hHlo
    exact hX H Z Q j rfl hH hHhi.le hQ hQZ hj
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hbulk
  refine ⟨D, 1, by norm_num, X₀, ?_⟩
  intro X H hX hH hLo hHi
  dsimp only
  intro j hj
  simpa only [one_mul] using hX₀ X hX H hH hLo hHi j hj
