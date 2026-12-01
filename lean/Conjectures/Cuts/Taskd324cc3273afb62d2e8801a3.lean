import Mathlib
import Main
import Conjectures.Goldbach.FrontierSqrtModulusArcBand
import Conjectures.Cuts.Task0b1b6b5438d48e6ec02b6121
import Conjectures.Cuts.Task588ec683a63e78fb23171be6
import Conjectures.Cuts.Cutdce85b4395ecd2b9a464076f
import Conjectures.Cuts.Cutd1a0fb33e23a2abcea5421a2
import Conjectures.Cuts.Taskc4409f40917c72cfa746baa6

namespace ShortLagC

-- Source: module Conjectures.Cuts.Taskc47543a5f4a9f338db5e8f4e (desk author ShuoSachiko, original proof by Li2O0577); the text between the two QuarterPacket lines is copied unchanged.
namespace QuarterPacket
noncomputable section
open Real Finset
private theorem pairHalves (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (0:ℝ)..1, f t) = ∫ t in (0:ℝ)..(1/2), f t + f (t+1/2) := by
  have hs : Continuous (fun t : ℝ => f (t+1/2)) := hf.comp (continuous_id.add continuous_const)
  rw [intervalIntegral.integral_add (hf.intervalIntegrable ..) (hs.intervalIntegrable ..),
    intervalIntegral.integral_comp_add_right]
  norm_num only [zero_add, show (1/2:ℝ)+1/2 = 1 by norm_num]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable ..) (hf.intervalIntegrable ..)).symm

private theorem scaleHalf (g : ℝ → ℝ) :
    (∫ t in (0:ℝ)..(1/2), g (2*t)) = (1/2) * ∫ t in (0:ℝ)..1, g t := by
  rw [intervalIntegral.integral_comp_mul_left g (by norm_num : (2:ℝ) ≠ 0)]
  norm_num

private theorem doublePeriod (g : ℝ → ℝ) (hc : Continuous g) (hp : Function.Periodic g 1) :
    (∫ t in (0:ℝ)..1, g (2*t)) = ∫ t in (0:ℝ)..1, g t := by
  have hd : Continuous (fun t : ℝ => g (2*t)) := hc.comp (continuous_const.mul continuous_id)
  rw [pairHalves _ hd]
  simp only [show ∀ t : ℝ, 2*(t+1/2) = 2*t+1 by intro t; ring, show ∀ y : ℝ, g (y+1) = g y from hp]
  rw [intervalIntegral.integral_add (hd.intervalIntegrable ..) (hd.intervalIntegrable ..), scaleHalf]
  ring

private def series (m : ℕ) (t : ℝ) := ∑ j ∈ Finset.range m, Real.cos (2*Real.pi*(2:ℝ)^j*t)
private def packet (m : ℕ) (t : ℝ) := ∑ j ∈ Finset.range m, Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t)

private theorem periodSeries (m : ℕ) : Function.Periodic (series m) 1 := by
  intro t
  unfold series
  apply Finset.sum_congr rfl
  intro j _
  have heq : 2*Real.pi*(2:ℝ)^j*(t+1) = 2*Real.pi*(2:ℝ)^j*t + ((2^j:ℕ):ℝ)*(2*Real.pi) := by
    push_cast
    ring
  rw [heq, Real.cos_add_nat_mul_two_pi]

private theorem seriesSucc (m : ℕ) (t : ℝ) :
    series (m+1) t = Real.cos (2*Real.pi*t) + series m (2*t) := by
  unfold series
  rw [Finset.sum_range_succ']
  simp only [pow_zero, mul_one]
  rw [add_comm (∑ j ∈ Finset.range m, _) _]
  apply congrArg (fun u : ℝ => Real.cos (2*Real.pi*t) + u)
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [pow_succ]
  ring

private def wave (t : ℝ) := cos (2*Real.pi*t)
private def bal (t : ℝ) := exp ((2/19)*wave t)
private def a : ℝ := log 2 - 2/19
private def rate : ℝ := (19/16)*exp (-(1/19))

private theorem cosh_chord_sq {u : ℝ} (hu : |u| ≤ 1) :
    cosh (log 2*u) ≤ 1 + u^2/4 := by
  let b := log 2
  let f := fun (x : ℝ) (n : ℕ) => x^(2*n)/(↑((2*n).factorial):ℝ)
  have h₃ : ∀ x : ℝ, Summable (f x) := fun x => (Real.hasSum_cosh x).summable
  have hS (x : ℝ) : cosh x = 1 + ∑' n, f x (n+1) := by
    rw [Real.cosh_eq_tsum]
    change (∑' n, f x n) = _
    rw [← (h₃ x).sum_add_tsum_nat_add 1]
    simp [f]
  have hN : ∀ n : ℕ, f (b*u) (n+1) ≤ u^2 * f b (n+1) := by
    intro n
    have hu' : |u|^(2*n) ≤ 1 := pow_le_one₀ (abs_nonneg u) hu
    have hh : u^(2*(n+1)) ≤ u^2 := by
      calc
        _ = u^2 * (|u|^(2*n)) := by rw [show 2*(n+1)=2+2*n by omega,pow_add, (even_two_mul n).pow_abs]
        _ ≤ u^2*1 := mul_le_mul_of_nonneg_left hu' (sq_nonneg u)
        _ = _ := mul_one _
    unfold f
    rw [mul_pow, ← mul_div_assoc, mul_comm (u^2) (b^_)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by dsimp [b]; positivity)) (by positivity)
  have h := (summable_nat_add_iff 1).mpr (h₃ (b*u))
  have hh := h.tsum_le_tsum hN (((summable_nat_add_iff 1).mpr (h₃ b)).mul_left (u^2))
  rw [tsum_mul_left] at hh
  have hb : cosh b = 5/4 := by rw [Real.cosh_eq,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]; norm_num
  rw [hS b] at hb
  change cosh (b*u) ≤ _
  rw [hS]
  nlinarith only [hh,hb,mul_eq_zero_of_left (show (∑' n, f b (n+1))-1/4=0 by linarith) (u^2)]

private theorem tilt (t : ℝ) : cosh (log 2*wave t) ≤ rate*bal (2*t) := by
  have hc := cosh_chord_sq (u := wave t) (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
  have hd : wave (2*t) = 2*(wave t)^2-1 := by
    unfold wave
    rw [show 2*Real.pi*(2*t)=2*(2*Real.pi*t) by ring,Real.cos_two_mul]
  have he := Real.add_one_le_exp ((4/19)*((wave t)^2-3/4))
  have hs : -(1/19:ℝ)+(2/19)*wave (2*t) = (4/19)*((wave t)^2-3/4) := by rw [hd]; ring
  unfold rate bal
  rw [mul_assoc,←Real.exp_add,hs]
  linarith only [hc,he]

private theorem transfer (g : ℝ → ℝ) (hg : Continuous g) (hp : Function.Periodic g 1)
    (hn : ∀ t, 0 ≤ g t) :
    (∫ t in (0:ℝ)..1, exp (a*wave t)*bal t*g (2*t)) ≤
      rate*(∫ t in (0:ℝ)..1, bal t*g t) := by
  let f := fun t : ℝ => exp (log 2*wave t)*g (2*t)
  have hf : Continuous f := by dsimp [f,wave]; fun_prop
  have hs : Continuous (fun t : ℝ => f (t+1/2)) := hf.comp (continuous_id.add continuous_const)
  have hb : Continuous bal := by unfold bal wave; fun_prop
  have hr : Continuous (fun t : ℝ => 2*rate*(bal (2*t)*g (2*t))) := by fun_prop
  have eq (t : ℝ) : exp (a*wave t)*bal t*g (2*t)=f t := by
    dsimp [f,bal,a]; rw [←Real.exp_add]; congr 2; ring
  simp only [eq]
  rw [pairHalves f hf]
  calc
    _ ≤ ∫ t in (0:ℝ)..(1/2), 2*rate*(bal (2*t)*g (2*t)) := by
      apply intervalIntegral.integral_mono_on (by norm_num) ((hf.add hs).intervalIntegrable ..) (hr.intervalIntegrable ..)
      intro t _
      have flip : wave (t+1/2) = -wave t := by
        unfold wave; rw [show 2*Real.pi*(t+1/2)=2*Real.pi*t+Real.pi by ring,Real.cos_add_pi]
      change exp (log 2*wave t)*g (2*t)+exp (log 2*wave (t+1/2))*g (2*(t+1/2)) ≤ _
      rw [flip,show 2*(t+1/2)=2*t+1 by ring,hp (2*t),mul_neg,←add_mul]
      have h := tilt t
      rw [Real.cosh_eq] at h
      have h' : (exp (log 2 * wave t) + exp (-(log 2 * wave t))) ≤ 2*(rate*bal (2*t)) := by linarith
      exact (mul_le_mul_of_nonneg_right h' (hn _)).trans_eq (by ring)
    _ = _ := by rw [intervalIntegral.integral_const_mul,scaleHalf (fun t => bal t*g t)]; ring

private theorem bal_bound (t : ℝ) : exp (-(2/19)) ≤ bal t ∧ bal t ≤ exp (2/19) := by
  unfold bal
  have h := Real.neg_one_le_cos (2*Real.pi*t)
  have h' := Real.cos_le_one (2*Real.pi*t)
  unfold wave
  constructor <;> apply Real.exp_le_exp.mpr <;> linarith

private theorem moment (m : ℕ) :
    (∫ t in (0:ℝ)..1, exp (a*packet m t)) ≤ exp (4/19)*rate^m := by
  have hc (k : ℕ) : Continuous (fun t => exp (a*series k t)) := by unfold series; fun_prop
  have hb : Continuous bal := by unfold bal wave; fun_prop
  have hp (k : ℕ) : Function.Periodic (fun t => exp (a*series k t)) 1 :=
    fun t => congrArg (fun u : ℝ => exp (a*u)) (periodSeries k t)
  have h (k : ℕ) : (∫ t in (0:ℝ)..1, bal t * exp (a*series k t)) ≤ rate^k*exp (2/19) := by
    induction k with
    | zero =>
      simp only [series,Finset.range_zero,Finset.sum_empty,mul_zero,Real.exp_zero,mul_one,pow_zero,one_mul]
      calc
        _ ≤ ∫ _t in (0:ℝ)..1, exp (2/19) := intervalIntegral.integral_mono_on (by norm_num)
          (hb.intervalIntegrable ..) intervalIntegrable_const (fun t _ => (bal_bound t).2)
        _ = _ := by simp
    | succ k ih =>
      simp only [seriesSucc,mul_add,Real.exp_add]
      have z := transfer _ (hc k) (hp k) (fun t => (Real.exp_pos _).le)
      change (∫ t in (0:ℝ)..1, exp (a*Real.cos (2*Real.pi*t))*bal t*exp (a*series k (2*t))) ≤ _ at z
      simp_rw [show ∀ x y z : ℝ, x*(y*z)=y*x*z by intros; ring]
      exact z.trans ((mul_le_mul_of_nonneg_left ih (by dsimp [rate]; positivity)).trans_eq (by rw [pow_succ]; ring))
  have sh (t : ℝ) : packet m t = series m (2*t) := by
    unfold packet series; apply Finset.sum_congr rfl; intro j _; congr 1; rw [pow_succ]; ring
  simp only [sh]
  rw [doublePeriod _ (hc m) (hp m)]
  have hl (t : ℝ) : 1 ≤ exp (2/19)*bal t := by
    have z := mul_le_mul_of_nonneg_left (bal_bound t).1 (Real.exp_pos (2/19)).le
    rwa [←Real.exp_add,add_neg_cancel, Real.exp_zero] at z
  calc
    _ ≤ ∫ t in (0:ℝ)..1, exp (2/19)*(bal t*exp (a*series m t)) := by
      apply intervalIntegral.integral_mono_on (by norm_num) ((hc m).intervalIntegrable ..)
        ((continuous_const.mul (hb.mul (hc m))).intervalIntegrable ..)
      intro t _
      change exp (a*series m t) ≤ exp (2/19)*(bal t*exp (a*series m t))
      simpa only [one_mul,mul_assoc] using mul_le_mul_of_nonneg_right (hl t) (Real.exp_pos (a*series m t)).le
    _ ≤ exp (2/19)*(rate^m*exp (2/19)) := by
      rw [intervalIntegral.integral_const_mul]; exact mul_le_mul_of_nonneg_left (h m) (Real.exp_pos _).le
    _ = _ := by rw [show (4/19:ℝ)=2/19+2/19 by norm_num, Real.exp_add]; ring

theorem quarterTail (m : ℕ) :
    (∫ t in (0:ℝ)..1, if (m:ℝ)/2 < packet m t then (1:ℝ) else 0) ≤ 2*(21/25:ℝ)^m := by
  let A := {t : ℝ | (m:ℝ)/2 < packet m t}
  have hc : Continuous (packet m) := by unfold packet; fun_prop
  have hA : MeasurableSet A := (isOpen_lt (continuous_const : Continuous (fun _ : ℝ => (m:ℝ)/2)) hc).measurableSet
  have hi : IntervalIntegrable (A.indicator (fun _ => (1:ℝ))) MeasureTheory.volume (0:ℝ) 1 :=
    ⟨intervalIntegrable_const.1.indicator hA,intervalIntegrable_const.2.indicator hA⟩
  have ha : 0 < a := by unfold a; linarith [Real.log_two_gt_d9]
  have he : Continuous (fun t => exp (-a*(m:ℝ)/2) * exp (a*packet m t)) := by fun_prop
  change (∫ t in (0:ℝ)..1, A.indicator (fun _ => (1:ℝ)) t) ≤ _
  have compare : exp (-(log 2)/2) * (19/16:ℝ) ≤ 21/25 := by
    have hh : (exp (-(log 2)/2))^2 = 1/2 := by
      rw [sq, ←Real.exp_add,show -(log 2)/2 + -(log 2)/2 = -(log 2) by ring,
        Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]; norm_num
    nlinarith [sq_nonneg (exp (-(log 2)/2)-336/475)]
  have hC : exp (4/19) ≤ 2 := by
    rw [←Real.exp_log (by norm_num : (0:ℝ)<2)]
    apply Real.exp_le_exp.mpr; linarith [Real.log_two_gt_d9]
  calc
    _ ≤ ∫ t in (0:ℝ)..1, exp (-a*(m:ℝ)/2) * exp (a*packet m t) := by
      apply intervalIntegral.integral_mono_on (by norm_num) hi (he.intervalIntegrable ..)
      intro t _
      by_cases h : t ∈ A
      · rw [Set.indicator_of_mem h,←Real.exp_add]
        apply Real.one_le_exp_iff.mpr
        change (m:ℝ)/2 < packet m t at h
        nlinarith only [mul_pos ha (sub_pos.mpr h)]
      · rw [Set.indicator_of_notMem h]; positivity
    _ ≤ exp (-a*(m:ℝ)/2) * (exp (4/19)*rate^m) := by
      rw [intervalIntegral.integral_const_mul]; exact mul_le_mul_of_nonneg_left (moment m) (Real.exp_pos _).le
    _ = exp (4/19)*(exp (-(log 2)/2)*(19/16))^m := by
      have hh : exp (-a/2)*rate = exp (-(log 2)/2)*(19/16) := by
        unfold a rate
        rw [mul_left_comm,←Real.exp_add,show -(log 2-2/19)/2 + -(1/19) = -(log 2)/2 by ring,mul_comm]
      rw [←hh,mul_pow,←Real.exp_nat_mul,show (m:ℝ)*(-a/2) = -a*(m:ℝ)/2 by ring]; ring
    _ ≤ _ := mul_le_mul hC (pow_le_pow_left₀ (by positivity) compare m) (by positivity) (by norm_num)

end
end QuarterPacket

end ShortLagC

namespace ShortLagC

noncomputable section

/-! ### Definitions for the short lags

Two verified worlds are used by their full names:
`LongLag0b` (module Task0b1b6b54: `w`, `spec`, `kern`, `mdl`, `A`, `high`, the GRH arc energies) and
`Conjectures.Cuts.Task588ec683a63e78fb23171be6_aux` (the mask side: `L`, `B`, `Aset`, `V`, `R`, `avgV`,
`M`, `W`, `T`, `packet`, `FJ`). -/

/-- Squared Moebius function over squared totient: the weight of a denominator. -/
def cf (q : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2

/-- Reduced residues below `q` (for `q = 1` the residue `0`). -/
def red (q : ℕ) : Finset ℕ := (Finset.range q).filter (fun a => a.Coprime q)

/-- Ramanujan sum in cosine form. -/
def ram (q h : ℕ) : ℝ :=
  ∑ a ∈ red q, Real.cos (2 * Real.pi * (h : ℝ) * ((a : ℝ) / (q : ℝ)))

/-- The singular series in Ramanujan form, denominators up to `Rt`. -/
def SR (Rt h : ℕ) : ℝ := ∑ q ∈ Finset.Icc 1 Rt, cf q * ram q h

/-- The model density: the squared local models of all fractions with denominator up to `Rt`. -/
def Mden (n Rt : ℕ) (t : ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Rt, ∑ a ∈ red q, ‖LongLag0b.mdl n q a t‖ ^ 2

/-- Prime energy minus model density. -/
def Fd (n Rt : ℕ) (t : ℝ) : ℝ := ‖LongLag0b.spec n LongLag0b.w t‖ ^ 2 - Mden n Rt t

/-- Lag error of the prime pair correlation against the Ramanujan model. -/
def ER (n Rt h : ℕ) : ℝ :=
  LongLag0b.A n h LongLag0b.w - ((n + 1 - h : ℕ) : ℝ) * SR Rt h

/-- Fejer kernel of order `N`. -/
def fej (N : ℕ) (x : ℝ) : ℝ := ‖LongLag0b.kern (N - 1) x‖ ^ 2 / (N : ℝ)

/-- The largest lag of the statement: the fourth root. -/
def HH (n : ℕ) : ℕ := n.sqrt.sqrt

/-- Order of the Fejer kernel. -/
def NN (n : ℕ) : ℕ := 2 * HH n

/-- Dirichlet order and truncation of the Ramanujan model. -/
def Rr (n : ℕ) : ℕ := Nat.sqrt (NN n)

theorem red_mem {q a : ℕ} : a ∈ red q ↔ a < q ∧ a.Coprime q := by
  unfold red
  rw [Finset.mem_filter, Finset.mem_range]

end

end ShortLagC

namespace ShortLagC
noncomputable section
open LongLag0b

theorem Mden_continuous (n Rt : ℕ) : Continuous (Mden n Rt) := by
  unfold Mden
  exact continuous_finsetSum _ (fun q _ => continuous_finsetSum _ (fun a _ =>
    ((mdl_continuous n q a).norm).pow 2))

theorem Fd_continuous (n Rt : ℕ) : Continuous (Fd n Rt) := by
  unfold Fd
  exact (((spec_continuous n w).norm).pow 2).sub (Mden_continuous n Rt)

theorem Mden_nonneg (n Rt : ℕ) (t : ℝ) : 0 ≤ Mden n Rt t := by
  unfold Mden
  exact Finset.sum_nonneg (fun q _ => Finset.sum_nonneg (fun a _ => sq_nonneg _))

theorem Fd_periodic (n Rt : ℕ) (t : ℝ) : Fd n Rt (t + 1) = Fd n Rt t := by
  have hM : Mden n Rt (t + 1) = Mden n Rt t := by
    unfold Mden
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro a _
    rw [le_mdl_periodic]
  unfold Fd
  rw [le_spec_periodic, hM]

end
end ShortLagC

namespace ShortLagC
noncomputable section
open LongLag0b

/-- A quarter period of the wave of frequency `h` turns the sine into the cosine. -/
theorem cl_quarter (h : ℕ) (hh : 1 ≤ h) (y : ℝ) :
    Real.sin (2 * Real.pi * (h : ℝ) * (y + 1 / (4 * (h : ℝ)))) =
      Real.cos (2 * Real.pi * (h : ℝ) * y) := by
  have hpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hq : (h : ℝ) * (1 / (4 * (h : ℝ))) = 1 / 4 := by
    field_simp
  have e : 2 * Real.pi * (h : ℝ) * (y + 1 / (4 * (h : ℝ))) =
      2 * Real.pi * (h : ℝ) * y + Real.pi / 2 := by
    calc 2 * Real.pi * (h : ℝ) * (y + 1 / (4 * (h : ℝ)))
        = 2 * Real.pi * (h : ℝ) * y + 2 * Real.pi * ((h : ℝ) * (1 / (4 * (h : ℝ)))) := by ring
      _ = 2 * Real.pi * (h : ℝ) * y + Real.pi / 2 := by
          rw [hq]
          ring
  rw [e, Real.sin_add_pi_div_two]

/-- The lag `h >= 1` of the squared modulus of an exponential sum with real coefficients,
tested against a shifted cosine. -/
theorem cos_lag (n h : ℕ) (hh : 1 ≤ h) (f : ℕ → ℝ) (x : ℝ) :
    (∫ t in (0 : ℝ)..1, ‖spec n f t‖ ^ 2 * Real.cos (2 * Real.pi * (h : ℝ) * (x - t))) =
      A n h f * Real.cos (2 * Real.pi * (h : ℝ) * x) := by
  have key := lag_identity n h hh f (x + 1 / (4 * (h : ℝ)))
  rw [cl_quarter h hh x] at key
  rw [← key]
  apply intervalIntegral.integral_congr
  intro t _
  show ‖spec n f t‖ ^ 2 * Real.cos (2 * Real.pi * (h : ℝ) * (x - t)) =
    ‖spec n f t‖ ^ 2 * Real.sin (2 * Real.pi * (h : ℝ) * (x + 1 / (4 * (h : ℝ)) - t))
  have e : x + 1 / (4 * (h : ℝ)) - t = (x - t) + 1 / (4 * (h : ℝ)) := by ring
  rw [e, cl_quarter h hh (x - t)]

end
end ShortLagC

namespace ShortLagC
noncomputable section
open LongLag0b

/-- The lag `h >= 1` of the squared Dirichlet kernel tested against a shifted cosine. -/
theorem ml_kern_lag (n h : ℕ) (hh : 1 ≤ h) (y : ℝ) :
    (∫ u in (0 : ℝ)..1, ‖kern n u‖ ^ 2 * Real.cos (2 * Real.pi * (h : ℝ) * (y - u))) =
      ((n + 1 - h : ℕ) : ℝ) * Real.cos (2 * Real.pi * (h : ℝ) * y) := by
  have e1 : (∫ u in (0 : ℝ)..1, ‖kern n u‖ ^ 2 * Real.cos (2 * Real.pi * (h : ℝ) * (y - u))) =
      ∫ u in (0 : ℝ)..1,
        ‖spec n (fun _ => (1 : ℝ)) u‖ ^ 2 * Real.cos (2 * Real.pi * (h : ℝ) * (y - u)) := by
    apply intervalIntegral.integral_congr
    intro u _
    show ‖kern n u‖ ^ 2 * Real.cos (2 * Real.pi * (h : ℝ) * (y - u)) =
      ‖spec n (fun _ => (1 : ℝ)) u‖ ^ 2 * Real.cos (2 * Real.pi * (h : ℝ) * (y - u))
    rw [mt_kern_spec]
  rw [e1, cos_lag n h hh (fun _ => (1 : ℝ)) y, mt_A_one]

/-- The cosine wave of an integer frequency has period one in the subtracted variable. -/
theorem ml_cos_shift (h : ℕ) (y u : ℝ) :
    Real.cos (2 * Real.pi * (h : ℝ) * (y - (u + 1))) =
      Real.cos (2 * Real.pi * (h : ℝ) * (y - u)) := by
  have e : 2 * Real.pi * (h : ℝ) * (y - (u + 1)) =
      2 * Real.pi * (h : ℝ) * (y - u) - (h : ℝ) * (2 * Real.pi) := by ring
  rw [e, Real.cos_sub_nat_mul_two_pi]

/-- The lag `h >= 1` of the squared local model at `a / q`. -/
theorem mdl_lag (n q a h : ℕ) (hh : 1 ≤ h) (x : ℝ) :
    (∫ t in (0 : ℝ)..1, ‖mdl n q a t‖ ^ 2 * Real.cos (2 * Real.pi * (h : ℝ) * (x - t))) =
      cf q * ((n + 1 - h : ℕ) : ℝ) *
        Real.cos (2 * Real.pi * (h : ℝ) * (x - (a : ℝ) / (q : ℝ))) := by
  have hp : Function.Periodic (fun u : ℝ => ‖kern n u‖ ^ 2 *
      Real.cos (2 * Real.pi * (h : ℝ) * (x - (a : ℝ) / (q : ℝ) - u))) 1 := by
    intro u
    show ‖kern n (u + 1)‖ ^ 2 *
        Real.cos (2 * Real.pi * (h : ℝ) * (x - (a : ℝ) / (q : ℝ) - (u + 1))) =
      ‖kern n u‖ ^ 2 * Real.cos (2 * Real.pi * (h : ℝ) * (x - (a : ℝ) / (q : ℝ) - u))
    rw [le_kern_periodic, ml_cos_shift]
  have e1 : (∫ t in (0 : ℝ)..1,
        ‖mdl n q a t‖ ^ 2 * Real.cos (2 * Real.pi * (h : ℝ) * (x - t))) =
      ∫ t in (0 : ℝ)..1, cf q *
        ((fun u : ℝ => ‖kern n u‖ ^ 2 *
          Real.cos (2 * Real.pi * (h : ℝ) * (x - (a : ℝ) / (q : ℝ) - u)))
            (t - (a : ℝ) / (q : ℝ))) := by
    apply intervalIntegral.integral_congr
    intro t _
    show ‖mdl n q a t‖ ^ 2 * Real.cos (2 * Real.pi * (h : ℝ) * (x - t)) =
      cf q * (‖kern n (t - (a : ℝ) / (q : ℝ))‖ ^ 2 *
        Real.cos (2 * Real.pi * (h : ℝ) *
          (x - (a : ℝ) / (q : ℝ) - (t - (a : ℝ) / (q : ℝ)))))
    have e : x - (a : ℝ) / (q : ℝ) - (t - (a : ℝ) / (q : ℝ)) = x - t := by ring
    have hcf : cf q =
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 := rfl
    rw [hcf, e, ml_mdl_sq, mul_assoc]
  have e2 : (∫ t in (0 : ℝ)..1,
        (fun u : ℝ => ‖kern n u‖ ^ 2 *
          Real.cos (2 * Real.pi * (h : ℝ) * (x - (a : ℝ) / (q : ℝ) - u)))
            (t - (a : ℝ) / (q : ℝ))) =
      ∫ u in (0 - (a : ℝ) / (q : ℝ))..(1 - (a : ℝ) / (q : ℝ)),
        (fun u : ℝ => ‖kern n u‖ ^ 2 *
          Real.cos (2 * Real.pi * (h : ℝ) * (x - (a : ℝ) / (q : ℝ) - u))) u :=
    intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => ‖kern n u‖ ^ 2 *
        Real.cos (2 * Real.pi * (h : ℝ) * (x - (a : ℝ) / (q : ℝ) - u))) ((a : ℝ) / (q : ℝ))
  have e3 := hp.intervalIntegral_add_eq (0 - (a : ℝ) / (q : ℝ)) 0
  have e4 : (0 : ℝ) - (a : ℝ) / (q : ℝ) + 1 = 1 - (a : ℝ) / (q : ℝ) := by ring
  rw [zero_add, e4] at e3
  have e5 : (∫ u in (0 : ℝ)..1,
        (fun u : ℝ => ‖kern n u‖ ^ 2 *
          Real.cos (2 * Real.pi * (h : ℝ) * (x - (a : ℝ) / (q : ℝ) - u))) u) =
      ((n + 1 - h : ℕ) : ℝ) * Real.cos (2 * Real.pi * (h : ℝ) * (x - (a : ℝ) / (q : ℝ))) :=
    ml_kern_lag n h hh (x - (a : ℝ) / (q : ℝ))
  rw [e1, intervalIntegral.integral_const_mul, e2, e3, e5]
  ring

end
end ShortLagC

namespace ShortLagC
noncomputable section

/-- The reflection `a -> q - a` maps the reduced residues of `q >= 2` to themselves. -/
theorem rs_flip_mem (q a : ℕ) (hq : 2 ≤ q) (ha : a ∈ red q) : q - a ∈ red q := by
  rw [red_mem] at ha ⊢
  have ha0 : a ≠ 0 := by
    intro h0
    have h1 : Nat.Coprime 0 q := by
      rw [← h0]
      exact ha.2
    rw [Nat.coprime_zero_left] at h1
    omega
  have h2 : q - a < q := by omega
  exact ⟨h2, (Nat.coprime_self_sub_left ha.1.le).mpr ha.2⟩

/-- The sine at the reflected residue. -/
theorem rs_flip_sin (q h a : ℕ) (hq : 1 ≤ q) (ha : a ≤ q) :
    Real.sin (2 * Real.pi * (h : ℝ) * (((q - a : ℕ) : ℝ) / (q : ℝ))) =
      -Real.sin (2 * Real.pi * (h : ℝ) * ((a : ℝ) / (q : ℝ))) := by
  have hq0 : (q : ℝ) ≠ 0 := by
    have hpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    exact ne_of_gt hpos
  have e1 : ((q - a : ℕ) : ℝ) = (q : ℝ) - (a : ℝ) := Nat.cast_sub ha
  have e2 : ((q : ℝ) - (a : ℝ)) / (q : ℝ) = 1 - (a : ℝ) / (q : ℝ) := by
    rw [sub_div, div_self hq0]
  have e3 : 2 * Real.pi * (h : ℝ) * (1 - (a : ℝ) / (q : ℝ)) =
      (h : ℝ) * (2 * Real.pi) - 2 * Real.pi * (h : ℝ) * ((a : ℝ) / (q : ℝ)) := by ring
  rw [e1, e2, e3, Real.sin_nat_mul_two_pi_sub]

/-- The sine sum over the reduced residues vanishes. -/
theorem ram_sin (q h : ℕ) :
    (∑ a ∈ red q, Real.sin (2 * Real.pi * (h : ℝ) * ((a : ℝ) / (q : ℝ)))) = 0 := by
  by_cases hq2 : 2 ≤ q
  · have hflip : (∑ a ∈ red q,
          Real.sin (2 * Real.pi * (h : ℝ) * (((q - a : ℕ) : ℝ) / (q : ℝ)))) =
        ∑ a ∈ red q, Real.sin (2 * Real.pi * (h : ℝ) * ((a : ℝ) / (q : ℝ))) := by
      apply Finset.sum_nbij' (fun a : ℕ => q - a) (fun a : ℕ => q - a)
      · intro a ha
        exact rs_flip_mem q a hq2 ha
      · intro a ha
        exact rs_flip_mem q a hq2 ha
      · intro a ha
        have h1 := (red_mem.mp ha).1
        show q - (q - a) = a
        omega
      · intro a ha
        have h1 := (red_mem.mp ha).1
        show q - (q - a) = a
        omega
      · intro a _
        rfl
    have hneg : (∑ a ∈ red q,
          Real.sin (2 * Real.pi * (h : ℝ) * (((q - a : ℕ) : ℝ) / (q : ℝ)))) =
        -∑ a ∈ red q, Real.sin (2 * Real.pi * (h : ℝ) * ((a : ℝ) / (q : ℝ))) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      exact rs_flip_sin q h a (by omega) (red_mem.mp ha).1.le
    linarith
  · apply Finset.sum_eq_zero
    intro a ha
    have h1 := (red_mem.mp ha).1
    have ha0 : a = 0 := by omega
    rw [ha0, Nat.cast_zero, zero_div, mul_zero, Real.sin_zero]

end
end ShortLagC

namespace ShortLagC
noncomputable section
open LongLag0b

/-- The cosine weight is continuous in the variable of integration. -/
theorem fc_cos_cont (h : ℕ) (x : ℝ) :
    Continuous (fun t : ℝ => Real.cos (2 * Real.pi * (h : ℝ) * (x - t))) :=
  Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub continuous_id))

/-- The shifted cosine summed over the reduced residues: the sine part vanishes. -/
theorem fc_res_sum (q h : ℕ) (x : ℝ) :
    (∑ a ∈ red q, Real.cos (2 * Real.pi * (h : ℝ) * (x - (a : ℝ) / (q : ℝ)))) =
      ram q h * Real.cos (2 * Real.pi * (h : ℝ) * x) := by
  have e : ∀ a : ℕ, Real.cos (2 * Real.pi * (h : ℝ) * (x - (a : ℝ) / (q : ℝ))) =
      Real.cos (2 * Real.pi * (h : ℝ) * x) *
          Real.cos (2 * Real.pi * (h : ℝ) * ((a : ℝ) / (q : ℝ))) +
        Real.sin (2 * Real.pi * (h : ℝ) * x) *
          Real.sin (2 * Real.pi * (h : ℝ) * ((a : ℝ) / (q : ℝ))) := by
    intro a
    have e1 : 2 * Real.pi * (h : ℝ) * (x - (a : ℝ) / (q : ℝ)) =
        2 * Real.pi * (h : ℝ) * x - 2 * Real.pi * (h : ℝ) * ((a : ℝ) / (q : ℝ)) := by ring
    rw [e1, Real.cos_sub]
  have e2 : (∑ a ∈ red q, Real.cos (2 * Real.pi * (h : ℝ) * (x - (a : ℝ) / (q : ℝ)))) =
      ∑ a ∈ red q, (Real.cos (2 * Real.pi * (h : ℝ) * x) *
          Real.cos (2 * Real.pi * (h : ℝ) * ((a : ℝ) / (q : ℝ))) +
        Real.sin (2 * Real.pi * (h : ℝ) * x) *
          Real.sin (2 * Real.pi * (h : ℝ) * ((a : ℝ) / (q : ℝ)))) :=
    Finset.sum_congr rfl (fun a _ => e a)
  rw [e2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ram_sin,
    mul_zero, add_zero]
  unfold ram
  exact mul_comm _ _

/-- The lag `h >= 1` of the model density. -/
theorem fc_mden (n Rt h : ℕ) (hh : 1 ≤ h) (x : ℝ) :
    (∫ t in (0 : ℝ)..1, Mden n Rt t * Real.cos (2 * Real.pi * (h : ℝ) * (x - t))) =
      ((n + 1 - h : ℕ) : ℝ) * SR Rt h * Real.cos (2 * Real.pi * (h : ℝ) * x) := by
  have hcont : ∀ q a : ℕ, Continuous (fun t : ℝ =>
      ‖mdl n q a t‖ ^ 2 * Real.cos (2 * Real.pi * (h : ℝ) * (x - t))) := by
    intro q a
    exact (((mdl_continuous n q a).norm).pow 2).mul (fc_cos_cont h x)
  have e1 : (∫ t in (0 : ℝ)..1, Mden n Rt t * Real.cos (2 * Real.pi * (h : ℝ) * (x - t))) =
      ∫ t in (0 : ℝ)..1, ∑ q ∈ Finset.Icc 1 Rt, ∑ a ∈ red q,
        ‖mdl n q a t‖ ^ 2 * Real.cos (2 * Real.pi * (h : ℝ) * (x - t)) := by
    apply intervalIntegral.integral_congr
    intro t _
    show Mden n Rt t * Real.cos (2 * Real.pi * (h : ℝ) * (x - t)) =
      ∑ q ∈ Finset.Icc 1 Rt, ∑ a ∈ red q,
        ‖mdl n q a t‖ ^ 2 * Real.cos (2 * Real.pi * (h : ℝ) * (x - t))
    unfold Mden
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.sum_mul]
  have hq : ∀ q ∈ Finset.Icc 1 Rt, IntervalIntegrable (fun t : ℝ => ∑ a ∈ red q,
      ‖mdl n q a t‖ ^ 2 * Real.cos (2 * Real.pi * (h : ℝ) * (x - t)))
      MeasureTheory.volume 0 1 := by
    intro q _
    exact (continuous_finsetSum _ (fun a _ => hcont q a)).intervalIntegrable 0 1
  have e2 : ∀ q ∈ Finset.Icc 1 Rt, (∫ t in (0 : ℝ)..1, ∑ a ∈ red q,
        ‖mdl n q a t‖ ^ 2 * Real.cos (2 * Real.pi * (h : ℝ) * (x - t))) =
      ((n + 1 - h : ℕ) : ℝ) * Real.cos (2 * Real.pi * (h : ℝ) * x) * (cf q * ram q h) := by
    intro q _
    have ha : ∀ a ∈ red q, IntervalIntegrable (fun t : ℝ =>
        ‖mdl n q a t‖ ^ 2 * Real.cos (2 * Real.pi * (h : ℝ) * (x - t)))
        MeasureTheory.volume 0 1 := by
      intro a _
      exact (hcont q a).intervalIntegrable 0 1
    have e3 : (∑ a ∈ red q, ∫ t in (0 : ℝ)..1,
          ‖mdl n q a t‖ ^ 2 * Real.cos (2 * Real.pi * (h : ℝ) * (x - t))) =
        ∑ a ∈ red q, cf q * ((n + 1 - h : ℕ) : ℝ) *
          Real.cos (2 * Real.pi * (h : ℝ) * (x - (a : ℝ) / (q : ℝ))) :=
      Finset.sum_congr rfl (fun a _ => mdl_lag n q a h hh x)
    rw [intervalIntegral.integral_finsetSum ha, e3, ← Finset.mul_sum, fc_res_sum]
    ring
  have e4 : (∑ q ∈ Finset.Icc 1 Rt, ∫ t in (0 : ℝ)..1, ∑ a ∈ red q,
        ‖mdl n q a t‖ ^ 2 * Real.cos (2 * Real.pi * (h : ℝ) * (x - t))) =
      ∑ q ∈ Finset.Icc 1 Rt,
        ((n + 1 - h : ℕ) : ℝ) * Real.cos (2 * Real.pi * (h : ℝ) * x) * (cf q * ram q h) :=
    Finset.sum_congr rfl e2
  rw [e1, intervalIntegral.integral_finsetSum hq, e4, ← Finset.mul_sum]
  unfold SR
  ring

/-- The lag `h >= 1` of the density difference is the lag error against the Ramanujan model. -/
theorem fd_coeff (n Rt h : ℕ) (hh : 1 ≤ h) (x : ℝ) :
    (∫ t in (0 : ℝ)..1, Fd n Rt t * Real.cos (2 * Real.pi * (h : ℝ) * (x - t))) =
      ER n Rt h * Real.cos (2 * Real.pi * (h : ℝ) * x) := by
  have hS : Continuous (fun t : ℝ =>
      ‖spec n w t‖ ^ 2 * Real.cos (2 * Real.pi * (h : ℝ) * (x - t))) :=
    (((spec_continuous n w).norm).pow 2).mul (fc_cos_cont h x)
  have hM : Continuous (fun t : ℝ =>
      Mden n Rt t * Real.cos (2 * Real.pi * (h : ℝ) * (x - t))) :=
    (Mden_continuous n Rt).mul (fc_cos_cont h x)
  have e1 : (∫ t in (0 : ℝ)..1, Fd n Rt t * Real.cos (2 * Real.pi * (h : ℝ) * (x - t))) =
      (∫ t in (0 : ℝ)..1, ‖spec n w t‖ ^ 2 * Real.cos (2 * Real.pi * (h : ℝ) * (x - t))) -
        ∫ t in (0 : ℝ)..1, Mden n Rt t * Real.cos (2 * Real.pi * (h : ℝ) * (x - t)) := by
    rw [← intervalIntegral.integral_sub (hS.intervalIntegrable 0 1) (hM.intervalIntegrable 0 1)]
    apply intervalIntegral.integral_congr
    intro t _
    show Fd n Rt t * Real.cos (2 * Real.pi * (h : ℝ) * (x - t)) =
      ‖spec n w t‖ ^ 2 * Real.cos (2 * Real.pi * (h : ℝ) * (x - t)) -
        Mden n Rt t * Real.cos (2 * Real.pi * (h : ℝ) * (x - t))
    unfold Fd
    rw [sub_mul]
  rw [e1, cos_lag n h hh w x, fc_mden n Rt h hh x]
  unfold ER
  ring

end
end ShortLagC

namespace ShortLagC
noncomputable section
open LongLag0b

/-! The Fejer kernel: sign, regularity, period, symmetry, the two size bounds, the mass and
the cosine polynomial. -/

/-- Real part of the additive character. -/
theorem ff_ph_re (x : ℝ) : (ph x).re = Real.cos (2 * Real.pi * x) := by
  unfold ph
  exact Complex.exp_ofReal_mul_I_re _

/-- The additive character has modulus one. -/
theorem ff_ph_norm (x : ℝ) : ‖ph x‖ = 1 := by
  unfold ph
  exact Complex.norm_exp_ofReal_mul_I _

/-- The order of the kernel as a real number. -/
theorem ff_cast (N : ℕ) (hN : 1 ≤ N) : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
  rw [Nat.cast_sub hN, Nat.cast_one, sub_add_cancel]

/-- Reflection conjugates the Dirichlet kernel. -/
theorem ff_kern_neg (n : ℕ) (x : ℝ) : kern n (-x) = (starRingEnd ℂ) (kern n x) := by
  unfold kern
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [li_ph_conj]
  congr 1
  ring

/-- One more term of the Dirichlet kernel. -/
theorem ff_kern_succ (n : ℕ) (y : ℝ) :
    kern (n + 1) y = kern n y + ph (((n + 1 : ℕ) : ℝ) * y) := by
  unfold kern
  rw [Finset.sum_range_succ]

/-- The cross term of the Dirichlet kernel with one character. -/
theorem ff_cross (n : ℕ) (y c : ℝ) :
    (kern n y * (starRingEnd ℂ) (ph (c * y))).re =
      ∑ k ∈ Finset.range (n + 1), Real.cos (2 * Real.pi * (c - (k : ℝ)) * y) := by
  unfold kern
  rw [Finset.sum_mul, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [li_ph_conj, ← li_ph_add, ff_ph_re]
  have e : 2 * Real.pi * ((k : ℝ) * y + -(c * y)) = -(2 * Real.pi * (c - (k : ℝ)) * y) := by
    ring
  rw [e, Real.cos_neg]

/-- Reflection of the summation index. -/
theorem ff_reindex (n : ℕ) (g : ℝ → ℝ) :
    (∑ k ∈ Finset.range (n + 1), g (((n + 1 : ℕ) : ℝ) - (k : ℝ))) =
      ∑ h ∈ Finset.Icc 1 (n + 1), g (h : ℝ) := by
  apply Finset.sum_nbij' (fun k : ℕ => n + 1 - k) (fun h : ℕ => n + 1 - h)
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro h hh
    rw [Finset.mem_Icc] at hh
    rw [Finset.mem_range]
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    show n + 1 - (n + 1 - k) = k
    omega
  · intro h hh
    rw [Finset.mem_Icc] at hh
    show n + 1 - (n + 1 - h) = h
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    show g (((n + 1 : ℕ) : ℝ) - (k : ℝ)) = g ((n + 1 - k : ℕ) : ℝ)
    rw [Nat.cast_sub (by omega : k ≤ n + 1)]

/-- The squared modulus of the Dirichlet kernel gains one row and one column. -/
theorem ff_step (n : ℕ) (y : ℝ) :
    ‖kern (n + 1) y‖ ^ 2 = ‖kern n y‖ ^ 2 + 1 +
      2 * ∑ h ∈ Finset.Icc 1 (n + 1), Real.cos (2 * Real.pi * (h : ℝ) * y) := by
  rw [ff_kern_succ, Complex.sq_norm, Complex.normSq_add, ← Complex.sq_norm, ← Complex.sq_norm,
    ff_ph_norm, one_pow, ff_cross,
    ff_reindex n (fun u : ℝ => Real.cos (2 * Real.pi * u * y))]

/-- The squared modulus of the Dirichlet kernel as a cosine polynomial. -/
theorem ff_kern_sq (n : ℕ) (y : ℝ) :
    ‖kern n y‖ ^ 2 = ((n : ℝ) + 1) + 2 * ∑ h ∈ Finset.Icc 1 n,
      ((n : ℝ) + 1 - (h : ℝ)) * Real.cos (2 * Real.pi * (h : ℝ) * y) := by
  induction n with
  | zero =>
    have e1 : kern 0 y = ph (((0 : ℕ) : ℝ) * y) := by
      unfold kern
      rw [zero_add, Finset.sum_range_one]
    have e2 : Finset.Icc 1 0 = (∅ : Finset ℕ) := Finset.Icc_eq_empty (by omega)
    rw [e1, ff_ph_norm, e2, Finset.sum_empty, Nat.cast_zero]
    norm_num
  | succ n ih =>
    have hs : (∑ h ∈ Finset.Icc 1 n,
        (((n + 1 : ℕ) : ℝ) + 1 - (h : ℝ)) * Real.cos (2 * Real.pi * (h : ℝ) * y)) =
        (∑ h ∈ Finset.Icc 1 n,
          ((n : ℝ) + 1 - (h : ℝ)) * Real.cos (2 * Real.pi * (h : ℝ) * y)) +
          ∑ h ∈ Finset.Icc 1 n, Real.cos (2 * Real.pi * (h : ℝ) * y) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro h _
      push_cast
      ring
    rw [ff_step, ih, Finset.sum_Icc_succ_top (show 1 ≤ n + 1 by omega),
      Finset.sum_Icc_succ_top (show 1 ≤ n + 1 by omega), hs]
    push_cast
    ring

theorem fej_nonneg (N : ℕ) (x : ℝ) : 0 ≤ fej N x := by
  unfold fej
  positivity

theorem fej_continuous (N : ℕ) : Continuous (fej N) := by
  unfold fej
  exact (((kern_continuous (N - 1)).norm).pow 2).div_const _

theorem fej_periodic (N : ℕ) (x : ℝ) : fej N (x + 1) = fej N x := by
  unfold fej
  rw [le_kern_periodic]

theorem fej_neg (N : ℕ) (x : ℝ) : fej N (-x) = fej N x := by
  unfold fej
  rw [ff_kern_neg, Complex.norm_conj]

theorem fej_le (N : ℕ) (hN : 1 ≤ N) (x : ℝ) : fej N x ≤ (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1 : ‖kern (N - 1) x‖ ≤ (N : ℝ) := by
    have h := mg_kern_le (N - 1) x
    rw [ff_cast N hN] at h
    exact h
  have h2 : ‖kern (N - 1) x‖ ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  unfold fej
  rw [div_le_iff₀ hNpos]
  calc ‖kern (N - 1) x‖ ^ 2 ≤ (N : ℝ) ^ 2 := h2
    _ = (N : ℝ) * (N : ℝ) := by ring

theorem fej_decay (N : ℕ) (hN : 1 ≤ N) (x : ℝ) (h0 : 0 < |x|) (h1 : |x| ≤ 1 / 2) :
    fej N x ≤ 1 / (4 * (N : ℝ) * x ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hk : ‖kern (N - 1) x‖ ≤ 1 / (2 * |x|) := mg_kern_inv (N - 1) x h0 h1
  have hk2 : ‖kern (N - 1) x‖ ^ 2 ≤ (1 / (2 * |x|)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hk 2
  have e : (1 / (2 * |x|)) ^ 2 = 1 / (4 * x ^ 2) := by
    rw [div_pow, one_pow, mul_pow, sq_abs]
    norm_num
  rw [e] at hk2
  unfold fej
  calc ‖kern (N - 1) x‖ ^ 2 / (N : ℝ) ≤ (1 / (4 * x ^ 2)) / (N : ℝ) :=
        div_le_div_of_nonneg_right hk2 hNpos.le
    _ = 1 / (4 * (N : ℝ) * x ^ 2) := by
        rw [div_div]
        congr 1
        ring

theorem fej_integral (N : ℕ) (hN : 1 ≤ N) (c : ℝ) : (∫ t in c..(c + 1), fej N t) = 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hp : Function.Periodic (fej N) 1 := fun x => fej_periodic N x
  have e1 : (∫ t in c..(c + 1), fej N t) = ∫ t in (0 : ℝ)..1, fej N t := by
    have h := hp.intervalIntegral_add_eq c 0
    rw [zero_add] at h
    exact h
  have e2 : (∫ t in (0 : ℝ)..1, fej N t) =
      (∫ t in (0 : ℝ)..1, ‖spec (N - 1) (fun _ => (1 : ℝ)) t‖ ^ 2) / (N : ℝ) := by
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro t _
    show fej N t = ‖spec (N - 1) (fun _ => (1 : ℝ)) t‖ ^ 2 / (N : ℝ)
    unfold fej
    rw [mt_kern_spec]
  have e3 : (∑ k ∈ Finset.range (N - 1 + 1), (fun _ : ℕ => (1 : ℝ)) k ^ 2) = (N : ℝ) := by
    have e4 : ∀ k ∈ Finset.range (N - 1 + 1), (fun _ : ℕ => (1 : ℝ)) k ^ 2 = (1 : ℝ) := by
      intro k _
      show (1 : ℝ) ^ 2 = 1
      exact one_pow 2
    rw [Finset.sum_congr rfl e4, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Nat.sub_add_cancel hN]
  rw [e1, e2, parseval_spec (N - 1) (fun _ => (1 : ℝ)), e3]
  exact div_self hNpos.ne'

/-- The Fejer kernel as a cosine polynomial. -/
theorem fej_expand (N : ℕ) (hN : 1 ≤ N) (y : ℝ) :
    fej N y = 1 + 2 * ∑ h ∈ Finset.Icc 1 (N - 1),
      (1 - (h : ℝ) / (N : ℝ)) * Real.cos (2 * Real.pi * (h : ℝ) * y) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hc : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := ff_cast N hN
  have hsum : (∑ h ∈ Finset.Icc 1 (N - 1),
        ((N : ℝ) - (h : ℝ)) * Real.cos (2 * Real.pi * (h : ℝ) * y)) / (N : ℝ) =
      ∑ h ∈ Finset.Icc 1 (N - 1),
        (1 - (h : ℝ) / (N : ℝ)) * Real.cos (2 * Real.pi * (h : ℝ) * y) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro h _
    have e : ((N : ℝ) - (h : ℝ)) / (N : ℝ) = 1 - (h : ℝ) / (N : ℝ) := by
      rw [sub_div, div_self hNpos.ne']
    rw [← e]
    ring
  unfold fej
  rw [ff_kern_sq (N - 1) y, hc, add_div, div_self hNpos.ne', mul_div_assoc, hsum]

end
end ShortLagC

namespace ShortLagC
noncomputable section
open LongLag0b

/-- The Fejer mean of the density difference is the Fejer sum of the lag errors. -/
theorem conv_expand (n Rt N : ℕ) (hN : 1 ≤ N) (x : ℝ) :
    (∫ t in (0 : ℝ)..1, Fd n Rt t * fej N (x - t)) =
      (∫ t in (0 : ℝ)..1, Fd n Rt t) +
        2 * ∑ h ∈ Finset.Icc 1 (N - 1), (1 - (h : ℝ) / (N : ℝ)) *
          (ER n Rt h * Real.cos (2 * Real.pi * (h : ℝ) * x)) := by
  have hF : Continuous (Fd n Rt) := Fd_continuous n Rt
  have hcos : ∀ h : ℕ, Continuous
      (fun t : ℝ => Fd n Rt t * Real.cos (2 * Real.pi * (h : ℝ) * (x - t))) := by
    intro h
    exact hF.mul (Real.continuous_cos.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))
  have e1 : (∫ t in (0 : ℝ)..1, Fd n Rt t * fej N (x - t)) =
      ∫ t in (0 : ℝ)..1, (Fd n Rt t + 2 * ∑ h ∈ Finset.Icc 1 (N - 1),
        (1 - (h : ℝ) / (N : ℝ)) *
          (Fd n Rt t * Real.cos (2 * Real.pi * (h : ℝ) * (x - t)))) := by
    apply intervalIntegral.integral_congr
    intro t _
    show Fd n Rt t * fej N (x - t) = Fd n Rt t + 2 * ∑ h ∈ Finset.Icc 1 (N - 1),
        (1 - (h : ℝ) / (N : ℝ)) * (Fd n Rt t * Real.cos (2 * Real.pi * (h : ℝ) * (x - t)))
    have e : ∀ h ∈ Finset.Icc 1 (N - 1),
        Fd n Rt t * ((1 - (h : ℝ) / (N : ℝ)) * Real.cos (2 * Real.pi * (h : ℝ) * (x - t))) =
          (1 - (h : ℝ) / (N : ℝ)) *
            (Fd n Rt t * Real.cos (2 * Real.pi * (h : ℝ) * (x - t))) :=
      fun h _ => mul_left_comm _ _ _
    rw [fej_expand N hN (x - t), mul_add, mul_one, mul_left_comm, Finset.mul_sum,
      Finset.sum_congr rfl e]
  have hi1 : IntervalIntegrable (fun t : ℝ => Fd n Rt t) MeasureTheory.volume 0 1 :=
    hF.intervalIntegrable 0 1
  have hsc : Continuous (fun t : ℝ => ∑ h ∈ Finset.Icc 1 (N - 1),
      (1 - (h : ℝ) / (N : ℝ)) *
        (Fd n Rt t * Real.cos (2 * Real.pi * (h : ℝ) * (x - t)))) := by
    apply continuous_finsetSum
    intro h _
    exact continuous_const.mul (hcos h)
  have hi2 : IntervalIntegrable (fun t : ℝ => 2 * ∑ h ∈ Finset.Icc 1 (N - 1),
      (1 - (h : ℝ) / (N : ℝ)) * (Fd n Rt t * Real.cos (2 * Real.pi * (h : ℝ) * (x - t))))
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul hsc).intervalIntegrable 0 1
  have hsumc : ∀ h ∈ Finset.Icc 1 (N - 1), IntervalIntegrable (fun t : ℝ =>
      (1 - (h : ℝ) / (N : ℝ)) * (Fd n Rt t * Real.cos (2 * Real.pi * (h : ℝ) * (x - t))))
      MeasureTheory.volume 0 1 := by
    intro h _
    exact (continuous_const.mul (hcos h)).intervalIntegrable 0 1
  have hterm : ∀ h ∈ Finset.Icc 1 (N - 1),
      (∫ t in (0 : ℝ)..1, (1 - (h : ℝ) / (N : ℝ)) *
        (Fd n Rt t * Real.cos (2 * Real.pi * (h : ℝ) * (x - t)))) =
      (1 - (h : ℝ) / (N : ℝ)) * (ER n Rt h * Real.cos (2 * Real.pi * (h : ℝ) * x)) := by
    intro h hh
    rw [intervalIntegral.integral_const_mul, fd_coeff n Rt h (Finset.mem_Icc.mp hh).1 x]
  rw [e1, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum hsumc, Finset.sum_congr rfl hterm]

end
end ShortLagC

namespace ShortLagC
noncomputable section
open LongLag0b

/-- Distribution of one factor over a constant plus a weighted sum of products. -/
theorem vd_alg (s : Finset ℕ) (f F0 : ℝ) (a e c : ℕ → ℝ) :
    f * (F0 + 2 * ∑ h ∈ s, a h * (e h * c h)) =
      F0 * f + 2 * ∑ h ∈ s, (a h * e h) * (f * c h) := by
  have h1 : (∑ h ∈ s, (a h * e h) * (f * c h)) = f * ∑ h ∈ s, a h * (e h * c h) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    ring
  rw [h1]
  ring

/-- The lag `h >= 1` of the density difference against the plain cosine. -/
theorem vd_coef (n Rt h : ℕ) (hh : 1 ≤ h) :
    (∫ x in (0 : ℝ)..1, Fd n Rt x * Real.cos (2 * Real.pi * (h : ℝ) * x)) = ER n Rt h := by
  have e := fd_coeff n Rt h hh 0
  rw [mul_zero, Real.cos_zero, mul_one] at e
  rw [← e]
  apply intervalIntegral.integral_congr
  intro t _
  show Fd n Rt t * Real.cos (2 * Real.pi * (h : ℝ) * t) =
    Fd n Rt t * Real.cos (2 * Real.pi * (h : ℝ) * (0 - t))
  have e2 : 2 * Real.pi * (h : ℝ) * (0 - t) = -(2 * Real.pi * (h : ℝ) * t) := by ring
  rw [e2, Real.cos_neg]

/-- The energy of the density difference against its Fejer mean, in the lag errors. -/
theorem vd_energy (n Rt N : ℕ) (hN : 1 ≤ N) :
    (∫ x in (0 : ℝ)..1, Fd n Rt x * (∫ t in (0 : ℝ)..1, Fd n Rt t * fej N (x - t))) =
      (∫ t in (0 : ℝ)..1, Fd n Rt t) * (∫ t in (0 : ℝ)..1, Fd n Rt t) +
        2 * ∑ h ∈ Finset.Icc 1 (N - 1), (1 - (h : ℝ) / (N : ℝ)) * ER n Rt h ^ 2 := by
  have hF : Continuous (Fd n Rt) := Fd_continuous n Rt
  have hcos : ∀ h : ℕ, Continuous
      (fun x : ℝ => Fd n Rt x * Real.cos (2 * Real.pi * (h : ℝ) * x)) := by
    intro h
    exact hF.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have e1 : (∫ x in (0 : ℝ)..1,
        Fd n Rt x * (∫ t in (0 : ℝ)..1, Fd n Rt t * fej N (x - t))) =
      ∫ x in (0 : ℝ)..1, ((∫ t in (0 : ℝ)..1, Fd n Rt t) * Fd n Rt x +
        2 * ∑ h ∈ Finset.Icc 1 (N - 1), ((1 - (h : ℝ) / (N : ℝ)) * ER n Rt h) *
          (Fd n Rt x * Real.cos (2 * Real.pi * (h : ℝ) * x))) := by
    apply intervalIntegral.integral_congr
    intro x _
    show Fd n Rt x * (∫ t in (0 : ℝ)..1, Fd n Rt t * fej N (x - t)) =
      (∫ t in (0 : ℝ)..1, Fd n Rt t) * Fd n Rt x +
        2 * ∑ h ∈ Finset.Icc 1 (N - 1), ((1 - (h : ℝ) / (N : ℝ)) * ER n Rt h) *
          (Fd n Rt x * Real.cos (2 * Real.pi * (h : ℝ) * x))
    rw [conv_expand n Rt N hN x]
    exact vd_alg (Finset.Icc 1 (N - 1)) (Fd n Rt x) (∫ t in (0 : ℝ)..1, Fd n Rt t)
      (fun h : ℕ => 1 - (h : ℝ) / (N : ℝ)) (fun h : ℕ => ER n Rt h)
      (fun h : ℕ => Real.cos (2 * Real.pi * (h : ℝ) * x))
  have hi1 : IntervalIntegrable
      (fun x : ℝ => (∫ t in (0 : ℝ)..1, Fd n Rt t) * Fd n Rt x) MeasureTheory.volume 0 1 :=
    (continuous_const.mul hF).intervalIntegrable 0 1
  have hsc : Continuous (fun x : ℝ => ∑ h ∈ Finset.Icc 1 (N - 1),
      ((1 - (h : ℝ) / (N : ℝ)) * ER n Rt h) *
        (Fd n Rt x * Real.cos (2 * Real.pi * (h : ℝ) * x))) := by
    apply continuous_finsetSum
    intro h _
    exact continuous_const.mul (hcos h)
  have hi2 : IntervalIntegrable (fun x : ℝ => 2 * ∑ h ∈ Finset.Icc 1 (N - 1),
      ((1 - (h : ℝ) / (N : ℝ)) * ER n Rt h) *
        (Fd n Rt x * Real.cos (2 * Real.pi * (h : ℝ) * x))) MeasureTheory.volume 0 1 :=
    (continuous_const.mul hsc).intervalIntegrable 0 1
  have hsumc : ∀ h ∈ Finset.Icc 1 (N - 1), IntervalIntegrable (fun x : ℝ =>
      ((1 - (h : ℝ) / (N : ℝ)) * ER n Rt h) *
        (Fd n Rt x * Real.cos (2 * Real.pi * (h : ℝ) * x))) MeasureTheory.volume 0 1 := by
    intro h _
    exact (continuous_const.mul (hcos h)).intervalIntegrable 0 1
  have hterm : ∀ h ∈ Finset.Icc 1 (N - 1),
      (∫ x in (0 : ℝ)..1, ((1 - (h : ℝ) / (N : ℝ)) * ER n Rt h) *
        (Fd n Rt x * Real.cos (2 * Real.pi * (h : ℝ) * x))) =
      (1 - (h : ℝ) / (N : ℝ)) * ER n Rt h ^ 2 := by
    intro h hh
    rw [intervalIntegral.integral_const_mul, vd_coef n Rt h (Finset.mem_Icc.mp hh).1]
    ring
  rw [e1, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hsumc,
    Finset.sum_congr rfl hterm]

/-- The lag variance is at most the energy of the density difference against its Fejer mean. -/
theorem variance_dual (n Rt H : ℕ) (hH : 1 ≤ H) :
    (∑ h ∈ Finset.Icc 1 H, ER n Rt h ^ 2) ≤
      ∫ x in (0 : ℝ)..1, Fd n Rt x * (∫ t in (0 : ℝ)..1, Fd n Rt t * fej (2 * H) (x - t)) := by
  have hN : 1 ≤ 2 * H := by omega
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hcast : ((2 * H : ℕ) : ℝ) = 2 * (H : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
  have hNpos : (0 : ℝ) < ((2 * H : ℕ) : ℝ) := by
    rw [hcast]
    linarith
  have hsub : Finset.Icc 1 H ⊆ Finset.Icc 1 (2 * H - 1) := by
    intro h hh
    rw [Finset.mem_Icc] at hh ⊢
    omega
  have hnn : ∀ h ∈ Finset.Icc 1 (2 * H - 1),
      0 ≤ 2 * ((1 - (h : ℝ) / ((2 * H : ℕ) : ℝ)) * ER n Rt h ^ 2) := by
    intro h hh
    rw [Finset.mem_Icc] at hh
    have h1 : (h : ℝ) ≤ ((2 * H : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    have h2 : (h : ℝ) / ((2 * H : ℕ) : ℝ) ≤ 1 := (div_le_one hNpos).mpr h1
    have h3 : 0 ≤ ER n Rt h ^ 2 := sq_nonneg _
    have h4 : 0 ≤ 1 - (h : ℝ) / ((2 * H : ℕ) : ℝ) := by linarith
    exact mul_nonneg (by norm_num) (mul_nonneg h4 h3)
  have hge : ∀ h ∈ Finset.Icc 1 H,
      ER n Rt h ^ 2 ≤ 2 * ((1 - (h : ℝ) / ((2 * H : ℕ) : ℝ)) * ER n Rt h ^ 2) := by
    intro h hh
    rw [Finset.mem_Icc] at hh
    have h1 : (h : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr hh.2
    have h2 : (h : ℝ) / ((2 * H : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hNpos, hcast]
      linarith
    have h3 : 0 ≤ ER n Rt h ^ 2 := sq_nonneg _
    have h4 : 0 ≤ (1 - 2 * ((h : ℝ) / ((2 * H : ℕ) : ℝ))) * ER n Rt h ^ 2 :=
      mul_nonneg (by linarith) h3
    linarith
  rw [vd_energy n Rt (2 * H) hN]
  calc (∑ h ∈ Finset.Icc 1 H, ER n Rt h ^ 2)
      ≤ ∑ h ∈ Finset.Icc 1 H, 2 * ((1 - (h : ℝ) / ((2 * H : ℕ) : ℝ)) * ER n Rt h ^ 2) :=
        Finset.sum_le_sum hge
    _ ≤ ∑ h ∈ Finset.Icc 1 (2 * H - 1),
          2 * ((1 - (h : ℝ) / ((2 * H : ℕ) : ℝ)) * ER n Rt h ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun h hh _ => hnn h hh)
    _ = 2 * ∑ h ∈ Finset.Icc 1 (2 * H - 1),
          (1 - (h : ℝ) / ((2 * H : ℕ) : ℝ)) * ER n Rt h ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ (∫ t in (0 : ℝ)..1, Fd n Rt t) * (∫ t in (0 : ℝ)..1, Fd n Rt t) +
          2 * ∑ h ∈ Finset.Icc 1 (2 * H - 1),
            (1 - (h : ℝ) / ((2 * H : ℕ) : ℝ)) * ER n Rt h ^ 2 :=
        le_add_of_nonneg_left (mul_self_nonneg _)

end
end ShortLagC

namespace ShortLagC
noncomputable section
open LongLag0b

/-- The number of reduced residues is the totient. -/
theorem f1_card (q : ℕ) : (red q).card = q.totient := by
  have e : red q = (Finset.range q).filter (fun a => q.Coprime a) := by
    unfold red
    exact Finset.filter_congr (fun a _ => Nat.coprime_comm)
  rw [e]
  exact (Nat.totient_eq_card_coprime q).symm

/-- The weight of a denominator is nonnegative. -/
theorem f1_cf_nonneg (q : ℕ) : 0 ≤ cf q := by
  unfold cf
  positivity

/-- The weight of a denominator times the number of its reduced residues. -/
theorem f1_weight (q : ℕ) (hq : 1 ≤ q) :
    ((red q).card : ℝ) * cf q ≤ (((Nat.log 2 q : ℕ) : ℝ) + 1) / (q : ℝ) := by
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  have hφ : (0 : ℝ) < ((q.totient : ℕ) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
  have hμ1 : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 ≤ 1 := by
    have h := ArithmeticFunction.abs_moebius_le_one (n := q)
    have h' : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast h
    exact (sq_le_one_iff_abs_le_one _).mpr h'
  have ht := PacketAllMassRemainingSupport.GB4Bad.totientLogLower q hq0
  have e : ((q.totient : ℕ) : ℝ) *
      (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2) =
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 *
        (((q : ℝ) / ((q.totient : ℕ) : ℝ)) / (q : ℝ)) := by
    field_simp
  have h1 : ((q : ℝ) / ((q.totient : ℕ) : ℝ)) / (q : ℝ) ≤
      (((Nat.log 2 q : ℕ) : ℝ) + 1) / (q : ℝ) :=
    div_le_div_of_nonneg_right ht hqR.le
  have h0 : 0 ≤ ((q : ℝ) / ((q.totient : ℕ) : ℝ)) / (q : ℝ) := by positivity
  rw [f1_card]
  unfold cf
  rw [e]
  calc ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 *
        (((q : ℝ) / ((q.totient : ℕ) : ℝ)) / (q : ℝ))
      ≤ 1 * (((q : ℝ) / ((q.totient : ℕ) : ℝ)) / (q : ℝ)) :=
        mul_le_mul_of_nonneg_right hμ1 h0
    _ = ((q : ℝ) / ((q.totient : ℕ) : ℝ)) / (q : ℝ) := one_mul _
    _ ≤ (((Nat.log 2 q : ℕ) : ℝ) + 1) / (q : ℝ) := h1

/-- The harmonic sum. -/
theorem f1_harm (Rt : ℕ) :
    (∑ q ∈ Finset.Icc 1 Rt, (1 : ℝ) / (q : ℝ)) ≤ 1 + Real.log (Rt : ℝ) := by
  have h := harmonic_le_one_add_log Rt
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  have e : (∑ q ∈ Finset.Icc 1 Rt, (1 : ℝ) / (q : ℝ)) = ∑ q ∈ Finset.Icc 1 Rt, ((q : ℝ))⁻¹ :=
    Finset.sum_congr rfl (fun q _ => one_div _)
  rw [e]
  exact h

/-- The mass of one squared local model over a period. -/
theorem f1_mdl_mass (n q a : ℕ) :
    (∫ t in (0 : ℝ)..1, ‖mdl n q a t‖ ^ 2) ≤ cf q * ((n : ℝ) + 1) := by
  have e : (∫ t in (0 : ℝ)..1, ‖mdl n q a t‖ ^ 2) =
      cf q * ∫ t in (0 : ℝ)..1, ‖kern n (t - (a : ℝ) / (q : ℝ))‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    exact ml_mdl_sq n q a t
  rw [e]
  have hk := ml_kern_sq_integral n 0 1 ((a : ℝ) / (q : ℝ)) zero_le_one (by norm_num)
  exact mul_le_mul_of_nonneg_left hk (f1_cf_nonneg q)

/-- The mass of the model density over a period. -/
theorem f1_mden_mass (n Rt : ℕ) :
    (∫ t in (0 : ℝ)..1, Mden n Rt t) ≤
      ∑ q ∈ Finset.Icc 1 Rt, ((red q).card : ℝ) * cf q * ((n : ℝ) + 1) := by
  have hcont : ∀ q a : ℕ, Continuous (fun t : ℝ => ‖mdl n q a t‖ ^ 2) := fun q a =>
    ((mdl_continuous n q a).norm).pow 2
  have hq : ∀ q ∈ Finset.Icc 1 Rt, IntervalIntegrable
      (fun t : ℝ => ∑ a ∈ red q, ‖mdl n q a t‖ ^ 2) MeasureTheory.volume 0 1 := by
    intro q _
    exact (continuous_finsetSum _ (fun a _ => hcont q a)).intervalIntegrable 0 1
  have e1 : (∫ t in (0 : ℝ)..1, Mden n Rt t) =
      ∫ t in (0 : ℝ)..1, ∑ q ∈ Finset.Icc 1 Rt, ∑ a ∈ red q, ‖mdl n q a t‖ ^ 2 := rfl
  rw [e1, intervalIntegral.integral_finsetSum hq]
  apply Finset.sum_le_sum
  intro q _
  have ha : ∀ a ∈ red q, IntervalIntegrable
      (fun t : ℝ => ‖mdl n q a t‖ ^ 2) MeasureTheory.volume 0 1 := by
    intro a _
    exact (hcont q a).intervalIntegrable 0 1
  rw [intervalIntegral.integral_finsetSum ha]
  calc (∑ a ∈ red q, ∫ t in (0 : ℝ)..1, ‖mdl n q a t‖ ^ 2)
      ≤ ∑ _a ∈ red q, cf q * ((n : ℝ) + 1) :=
        Finset.sum_le_sum (fun a _ => f1_mdl_mass n q a)
    _ = ((red q).card : ℝ) * cf q * ((n : ℝ) + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- The mass of the model density: one logarithm from the totient, one from the harmonic sum. -/
theorem f1_mden_bound (n Rt : ℕ) :
    (∫ t in (0 : ℝ)..1, Mden n Rt t) ≤
      ((n : ℝ) + 1) * ((((Nat.log 2 Rt : ℕ) : ℝ) + 1) * (1 + Real.log (Rt : ℝ))) := by
  have h1 := f1_mden_mass n Rt
  have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have h2 : (∑ q ∈ Finset.Icc 1 Rt, ((red q).card : ℝ) * cf q * ((n : ℝ) + 1)) ≤
      ∑ q ∈ Finset.Icc 1 Rt,
        ((((Nat.log 2 Rt : ℕ) : ℝ) + 1) * ((n : ℝ) + 1)) * ((1 : ℝ) / (q : ℝ)) := by
    apply Finset.sum_le_sum
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hq2 : q ≤ Rt := (Finset.mem_Icc.mp hq).2
    have hw := f1_weight q hq1
    have hlog : ((Nat.log 2 q : ℕ) : ℝ) ≤ ((Nat.log 2 Rt : ℕ) : ℝ) := by
      exact_mod_cast Nat.log_mono_right hq2
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have h3 : (((Nat.log 2 q : ℕ) : ℝ) + 1) / (q : ℝ) ≤
        (((Nat.log 2 Rt : ℕ) : ℝ) + 1) / (q : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hqR.le
    calc ((red q).card : ℝ) * cf q * ((n : ℝ) + 1)
        ≤ ((((Nat.log 2 Rt : ℕ) : ℝ) + 1) / (q : ℝ)) * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (le_trans hw h3) hn1
      _ = ((((Nat.log 2 Rt : ℕ) : ℝ) + 1) * ((n : ℝ) + 1)) * ((1 : ℝ) / (q : ℝ)) := by ring
  have h4 : (∑ q ∈ Finset.Icc 1 Rt,
        ((((Nat.log 2 Rt : ℕ) : ℝ) + 1) * ((n : ℝ) + 1)) * ((1 : ℝ) / (q : ℝ))) =
      ((((Nat.log 2 Rt : ℕ) : ℝ) + 1) * ((n : ℝ) + 1)) *
        ∑ q ∈ Finset.Icc 1 Rt, (1 : ℝ) / (q : ℝ) := by
    rw [Finset.mul_sum]
  have h6 : (0 : ℝ) ≤ (((Nat.log 2 Rt : ℕ) : ℝ) + 1) * ((n : ℝ) + 1) := by positivity
  have h7 := mul_le_mul_of_nonneg_left (f1_harm Rt) h6
  calc (∫ t in (0 : ℝ)..1, Mden n Rt t)
      ≤ ∑ q ∈ Finset.Icc 1 Rt, ((red q).card : ℝ) * cf q * ((n : ℝ) + 1) := h1
    _ ≤ ∑ q ∈ Finset.Icc 1 Rt,
        ((((Nat.log 2 Rt : ℕ) : ℝ) + 1) * ((n : ℝ) + 1)) * ((1 : ℝ) / (q : ℝ)) := h2
    _ = ((((Nat.log 2 Rt : ℕ) : ℝ) + 1) * ((n : ℝ) + 1)) *
        ∑ q ∈ Finset.Icc 1 Rt, (1 : ℝ) / (q : ℝ) := h4
    _ ≤ ((((Nat.log 2 Rt : ℕ) : ℝ) + 1) * ((n : ℝ) + 1)) * (1 + Real.log (Rt : ℝ)) := h7
    _ = ((n : ℝ) + 1) * ((((Nat.log 2 Rt : ℕ) : ℝ) + 1) * (1 + Real.log (Rt : ℝ))) := by ring

/-- The mass of the density difference: Parseval order with two logarithms. -/
theorem fd_l1 (n Rt : ℕ) (hn : 2 ≤ n) (hR : 1 ≤ Rt) :
    (∫ t in (0 : ℝ)..1, |Fd n Rt t|) ≤
      ((n : ℝ) + 1) * (Real.log (n : ℝ) ^ 2 +
        (((Nat.log 2 Rt : ℕ) : ℝ) + 1) * (1 + Real.log (Rt : ℝ))) := by
  have _hn : 2 ≤ n := hn
  have _hR : 1 ≤ Rt := hR
  have hc2 : Continuous (fun t : ℝ => ‖spec n w t‖ ^ 2) := ((spec_continuous n w).norm).pow 2
  have hcM : Continuous (fun t : ℝ => Mden n Rt t) := Mden_continuous n Rt
  have hcF : Continuous (fun t : ℝ => |Fd n Rt t|) := (Fd_continuous n Rt).abs
  have hpt : ∀ t : ℝ, |Fd n Rt t| ≤ ‖spec n w t‖ ^ 2 + Mden n Rt t := by
    intro t
    have h1 : 0 ≤ ‖spec n w t‖ ^ 2 := sq_nonneg _
    have h2 := Mden_nonneg n Rt t
    unfold Fd
    rw [abs_le]
    constructor
    · linarith
    · linarith
  have hmono : (∫ t in (0 : ℝ)..1, |Fd n Rt t|) ≤
      ∫ t in (0 : ℝ)..1, (‖spec n w t‖ ^ 2 + Mden n Rt t) := by
    apply intervalIntegral.integral_mono_on zero_le_one (hcF.intervalIntegrable 0 1)
      ((hc2.intervalIntegrable 0 1).add (hcM.intervalIntegrable 0 1))
    intro t _
    exact hpt t
  have hsplit : (∫ t in (0 : ℝ)..1, (‖spec n w t‖ ^ 2 + Mden n Rt t)) =
      (∫ t in (0 : ℝ)..1, ‖spec n w t‖ ^ 2) + ∫ t in (0 : ℝ)..1, Mden n Rt t :=
    intervalIntegral.integral_add (hc2.intervalIntegrable 0 1) (hcM.intervalIntegrable 0 1)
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
  have hmden := f1_mden_bound n Rt
  rw [hsplit] at hmono
  rw [mul_add]
  linarith

end
end ShortLagC

namespace ShortLagC
noncomputable section
open LongLag0b

/-- One term of the difference of the two lag correlations. -/
theorem ll_term (n h k : ℕ) :
    high n k * high n (k + h) - w k * w (k + h) =
      -(low n k * w (k + h) + high n k * low n (k + h)) := by
  unfold high
  ring

theorem ll_high_nonneg (n k : ℕ) : 0 ≤ high n k := by
  unfold high low
  by_cases hc : k ^ 3 ≤ n
  · rw [ite_eq_left hc, sub_self]
  · rw [ite_eq_right hc, sub_zero]
    exact pb_w_nonneg k

theorem ll_high_le (n k : ℕ) : high n k ≤ w k := by
  have h1 := pb_low_nonneg n k
  unfold high
  linarith

/-- A sum over the lag range whose terms are at most `c` and vanish beyond the integer square
root has at most `sqrt n + 1` terms that count. -/
theorem ll_count (n h : ℕ) (g : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hle : ∀ k ∈ Finset.range (n + 1 - h), g k ≤ c)
    (hzero : ∀ k ∈ Finset.range (n + 1 - h), Nat.sqrt n < k → g k = 0) :
    (∑ k ∈ Finset.range (n + 1 - h), g k) ≤ (((Nat.sqrt n : ℕ) : ℝ) + 1) * c := by
  have hpt : ∀ k ∈ Finset.range (n + 1 - h), g k ≤
      Set.indicator (Finset.range (Nat.sqrt n + 1) : Set ℕ) (fun _ : ℕ => c) k := by
    intro k hk
    by_cases hks : k ∈ Finset.range (Nat.sqrt n + 1)
    · have e1 : Set.indicator (Finset.range (Nat.sqrt n + 1) : Set ℕ)
          (fun _ : ℕ => c) k = c :=
        Set.indicator_of_mem (Finset.mem_coe.mpr hks) _
      rw [e1]
      exact hle k hk
    · have e1 : Set.indicator (Finset.range (Nat.sqrt n + 1) : Set ℕ)
          (fun _ : ℕ => c) k = 0 :=
        Set.indicator_of_notMem (fun hm => hks (Finset.mem_coe.mp hm)) _
      have hk2 : Nat.sqrt n < k := by
        by_contra hm
        exact hks (Finset.mem_range.mpr (by omega))
      rw [e1, hzero k hk hk2]
  have hsub : Finset.range (Nat.sqrt n + 1) ⊆ Finset.range (n + 1) := by
    have h1 := Nat.sqrt_le_self n
    exact Finset.range_subset_range.mpr (by omega)
  have h1 : (∑ k ∈ Finset.range (n + 1 - h), g k) ≤
      ∑ k ∈ Finset.range (n + 1 - h), Set.indicator (Finset.range (Nat.sqrt n + 1) : Set ℕ)
        (fun _ : ℕ => c) k := Finset.sum_le_sum hpt
  have h2 : (∑ k ∈ Finset.range (n + 1 - h),
      Set.indicator (Finset.range (Nat.sqrt n + 1) : Set ℕ) (fun _ : ℕ => c) k) ≤
      ∑ k ∈ Finset.range (n + 1), Set.indicator (Finset.range (Nat.sqrt n + 1) : Set ℕ)
        (fun _ : ℕ => c) k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      (fun k _ _ => Set.indicator_nonneg (fun _ _ => hc) k)
  have h3 : (∑ k ∈ Finset.range (n + 1), Set.indicator (Finset.range (Nat.sqrt n + 1) : Set ℕ)
        (fun _ : ℕ => c) k) = (((Nat.sqrt n : ℕ) : ℝ) + 1) * c := by
    rw [Finset.sum_indicator_subset _ hsub, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
  linarith

/-- The lag correlation of the high primes differs little from the one of all primes, every lag. -/
theorem low_lag (n h : ℕ) (hn : 2 ≤ n) :
    |A n h (high n) - A n h w| ≤
      2 * (((Nat.sqrt n : ℕ) : ℝ) + 1) * Real.log (n : ℝ) ^ 2 := by
  have _hn : 2 ≤ n := hn
  have hl0 : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have e : A n h (high n) - A n h w =
      -((∑ k ∈ Finset.range (n + 1 - h), low n k * w (k + h)) +
        ∑ k ∈ Finset.range (n + 1 - h), high n k * low n (k + h)) := by
    unfold A
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun k _ => ll_term n h k)
  have hs1 : 0 ≤ ∑ k ∈ Finset.range (n + 1 - h), low n k * w (k + h) :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (pb_low_nonneg n k) (pb_w_nonneg _))
  have hs2 : 0 ≤ ∑ k ∈ Finset.range (n + 1 - h), high n k * low n (k + h) :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (ll_high_nonneg n k) (pb_low_nonneg n _))
  have hb1 : (∑ k ∈ Finset.range (n + 1 - h), low n k * w (k + h)) ≤
      (((Nat.sqrt n : ℕ) : ℝ) + 1) * Real.log (n : ℝ) ^ 2 := by
    apply ll_count n h (fun k => low n k * w (k + h)) (Real.log (n : ℝ) ^ 2) (sq_nonneg _)
    · intro k hk
      have hkn : k + h ≤ n := by
        have h1 := Finset.mem_range.mp hk
        omega
      show low n k * w (k + h) ≤ Real.log (n : ℝ) ^ 2
      rw [pow_two]
      exact mul_le_mul (pb_low_le n k (by omega)) (pb_w_le n (k + h) hkn) (pb_w_nonneg _) hl0
    · intro k _ hk2
      show low n k * w (k + h) = 0
      rw [pb_low_zero n k hk2, zero_mul]
  have hb2 : (∑ k ∈ Finset.range (n + 1 - h), high n k * low n (k + h)) ≤
      (((Nat.sqrt n : ℕ) : ℝ) + 1) * Real.log (n : ℝ) ^ 2 := by
    apply ll_count n h (fun k => high n k * low n (k + h)) (Real.log (n : ℝ) ^ 2) (sq_nonneg _)
    · intro k hk
      have hkn : k + h ≤ n := by
        have h1 := Finset.mem_range.mp hk
        omega
      show high n k * low n (k + h) ≤ Real.log (n : ℝ) ^ 2
      rw [pow_two]
      exact mul_le_mul (le_trans (ll_high_le n k) (pb_w_le n k (by omega)))
        (pb_low_le n (k + h) hkn) (pb_low_nonneg n _) hl0
    · intro k _ hk2
      show high n k * low n (k + h) = 0
      rw [pb_low_zero n (k + h) (by omega), mul_zero]
  rw [e, abs_neg, abs_of_nonneg (add_nonneg hs1 hs2)]
  linarith

end
end ShortLagC

namespace ShortLagC
noncomputable section
open LongLag0b

/-- GRH: the energy of the prime sum minus its local model on an arc of radius `r` around `a / q`. -/
theorem arc_energy : ∃ C : ℝ, 0 < C ∧ ∀ (n q a : ℕ) (r : ℝ), 600 ≤ n → 1 ≤ q → q ≤ n →
    a.Coprime q → 1 / (n : ℝ) ≤ r → r ≤ 1 / 25 →
    (∫ t in ((a : ℝ) / (q : ℝ) - r)..((a : ℝ) / (q : ℝ) + r),
      ‖spec n w t - mdl n q a t‖ ^ 2) ≤
      C * ((q : ℝ) * (n : ℝ) * r + 1) * Real.log (n : ℝ) ^ 4 := by
  obtain ⟨C, hC, hsh⟩ := le_shell_energy
  refine ⟨C, hC, fun n q a r hn hq1 hqn hcop hr1 hr2 => ?_⟩
  have hnr : (600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hqn600 : (600 : ℝ) ≤ (q : ℝ) * (n : ℝ) := by
    have h := mul_le_mul hq1r hnr (by norm_num) (by linarith)
    linarith
  have h600 : 1 / ((q : ℝ) * (n : ℝ)) ≤ 1 / 600 :=
    one_div_le_one_div_of_le (by norm_num) hqn600
  have h24 : r + 1 / ((q : ℝ) * (n : ℝ)) ≤ 1 / 24 := by
    have e : (1 / 25 : ℝ) + 1 / 600 = 1 / 24 := by norm_num
    linarith
  exact hsh n q a r (by omega) hq1 hqn hcop hr1 h24

end
end ShortLagC

namespace ShortLagC
noncomputable section
open LongLag0b

/-- The shell sum with quadratic decay: the weight is at most 1 everywhere and at most `4 ^ (-j)`
between the radii `b + 2 ^ j / ν` and `b + 2 ^ (j + 1) / ν`; the density has mass at most
`A + Bq 2 ^ j` inside the radius `b + 2 ^ j / ν`. The sum is geometric: no logarithm is lost. -/
theorem we_shells (k F : ℝ → ℝ) (hk : Continuous k) (hF : Continuous F) (hF0 : ∀ t, 0 ≤ F t)
    (c b ν A Bq : ℝ) (hb : 0 ≤ b) (hν : 0 < ν) (hA : 0 ≤ A) (J : ℕ)
    (hk1 : ∀ t, k t ≤ 1)
    (hkj : ∀ j : ℕ, j < J → ∀ t, b + (2 : ℝ) ^ j / ν ≤ |t - c| →
      |t - c| ≤ b + (2 : ℝ) ^ (j + 1) / ν → k t ≤ (1 / 4 : ℝ) ^ j)
    (hE : ∀ j : ℕ, j ≤ J →
      (∫ t in (c - (b + (2 : ℝ) ^ j / ν))..(c + (b + (2 : ℝ) ^ j / ν)), F t) ≤
        A + Bq * (2 : ℝ) ^ j) :
    ∀ j : ℕ, j ≤ J →
      (∫ t in (c - (b + (2 : ℝ) ^ j / ν))..(c + (b + (2 : ℝ) ^ j / ν)), k t * F t) ≤
        A * (3 - 2 * (1 / 4 : ℝ) ^ j) + Bq * (5 - 4 * (1 / 2 : ℝ) ^ j) := by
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
    have e1 : A * (3 - 2 * (1 / 4 : ℝ) ^ 0) + Bq * (5 - 4 * (1 / 2 : ℝ) ^ 0) = A + Bq := by
      rw [pow_zero, pow_zero]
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
    have hp0 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ j := by positivity
    have hstep := le_step k F hk hF hF0 (c - (b + (2 : ℝ) ^ (j + 1) / ν))
      (c - (b + (2 : ℝ) ^ j / ν)) (c + (b + (2 : ℝ) ^ j / ν)) (c + (b + (2 : ℝ) ^ (j + 1) / ν))
      ((1 / 4 : ℝ) ^ j) (by linarith) (by linarith) (by linarith) hp0
      (by
        intro t ht
        rcases ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
        · exact hkj j hjJ t (le_abs.mpr (Or.inr (by linarith)))
            (abs_le.mpr ⟨by linarith, by linarith⟩)
        · exact hkj j hjJ t (le_abs.mpr (Or.inl (by linarith)))
            (abs_le.mpr ⟨by linarith, by linarith⟩))
    have hE' := hE (j + 1) hj
    have h5 := mul_le_mul_of_nonneg_left hE' hp0
    have hp2 : (1 / 4 : ℝ) ^ j * (2 : ℝ) ^ (j + 1) = 2 * (1 / 2 : ℝ) ^ j := by
      have e : (1 / 4 : ℝ) * 2 = 1 / 2 := by norm_num
      rw [pow_succ, ← mul_assoc, ← mul_pow, e]
      ring
    have h6 : (1 / 4 : ℝ) ^ j * (A + Bq * (2 : ℝ) ^ (j + 1)) =
        A * (1 / 4 : ℝ) ^ j + 2 * Bq * (1 / 2 : ℝ) ^ j := by
      linear_combination Bq * hp2
    have e1 : (1 / 4 : ℝ) ^ (j + 1) = (1 / 4 : ℝ) ^ j * (1 / 4) := pow_succ _ _
    have e2 : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2 : ℝ) ^ j * (1 / 2) := pow_succ _ _
    have hA4 : 0 ≤ A * (1 / 4 : ℝ) ^ j := mul_nonneg hA hp0
    rw [e1, e2]
    linarith

/-- The size facts for a Fejer order `N` at least `10 ^ 4`; the last shell has index
`Nat.log 2 (N / 50)`. -/
theorem we_numeric (N : ℕ) (hN : 10000 ≤ N) :
    (100 : ℝ) ≤ ((Nat.sqrt N : ℕ) : ℝ) ∧
    (N : ℝ) ≤ (((Nat.sqrt N : ℕ) : ℝ) + 1) * Real.sqrt (N : ℝ) ∧
    ((Nat.sqrt N : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) ∧
    (2 : ℝ) ^ Nat.log 2 (N / 50) * 50 ≤ (N : ℝ) ∧
    (N : ℝ) ≤ (2 : ℝ) ^ Nat.log 2 (N / 50) * 100 := by
  have h1n : 100 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
  have h1 : (100 : ℝ) ≤ ((Nat.sqrt N : ℕ) : ℝ) := by exact_mod_cast h1n
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hs0 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  have hlt : Real.sqrt (N : ℝ) ≤ ((Nat.sqrt N : ℕ) : ℝ) + 1 := Real.real_sqrt_le_nat_sqrt_succ
  have h2 : (N : ℝ) ≤ (((Nat.sqrt N : ℕ) : ℝ) + 1) * Real.sqrt (N : ℝ) := by
    have h := Real.mul_self_sqrt hN0
    have h' := mul_le_mul_of_nonneg_right hlt hs0
    linarith
  have h3 : ((Nat.sqrt N : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := Real.nat_sqrt_le_real_sqrt
  have hJ1 : 2 ^ Nat.log 2 (N / 50) ≤ N / 50 := Nat.pow_log_le_self 2 (by omega)
  have hJ2 : N / 50 < 2 ^ (Nat.log 2 (N / 50)).succ := Nat.lt_pow_succ_log_self (by norm_num) _
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = Nat.log 2 (N / 50) := ⟨_, rfl⟩
  rw [← hJ] at hJ1 hJ2 ⊢
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = 2 ^ J := ⟨_, rfl⟩
  have h3n : p * 50 ≤ N := by
    rw [← hp] at hJ1
    omega
  have h4n : N < p * 100 := by
    rw [pow_succ, ← hp] at hJ2
    omega
  have hpr : ((p : ℕ) : ℝ) = (2 : ℝ) ^ J := by
    rw [hp]
    push_cast
    ring
  have h4 : (2 : ℝ) ^ J * 50 ≤ (N : ℝ) := by
    rw [← hpr]
    exact_mod_cast h3n
  have h5 : (N : ℝ) ≤ (2 : ℝ) ^ J * 100 := by
    rw [← hpr]
    exact_mod_cast h4n.le
  exact ⟨h1, h2, h3, h4, h5⟩

/-- The Fejer kernel at a point of modulus between `d` and one half. -/
theorem we_fej_far (N : ℕ) (hN : 1 ≤ N) (y d : ℝ) (hd : 0 < d) (hy1 : d ≤ |y|)
    (hy2 : |y| ≤ 1 / 2) : fej N y ≤ 1 / (4 * (N : ℝ) * d ^ 2) := by
  have hNr : (0 : ℝ) < (N : ℝ) := by
    have h : 0 < N := by omega
    exact_mod_cast h
  have h := fej_decay N hN y (lt_of_lt_of_le hd hy1) hy2
  refine le_trans h ?_
  have hsq : d ^ 2 ≤ y ^ 2 := by
    have h1 := pow_le_pow_left₀ hd.le hy1 2
    rw [sq_abs] at h1
    exact h1
  apply one_div_le_one_div_of_le (mul_pos (mul_pos (by norm_num) hNr) (pow_pos hd 2))
  exact mul_le_mul_of_nonneg_left hsq (mul_pos (by norm_num) hNr).le

theorem we_quarter_pow (j : ℕ) : (1 / 4 : ℝ) ^ j = 1 / ((2 : ℝ) ^ j) ^ 2 := by
  rw [← pow_mul, mul_comm j 2, pow_mul, one_div_pow]
  norm_num

/-- The kernel bound on the shell with inner radius `p / Nr`, normalised. -/
theorem we_shell_num (Nr p : ℝ) (hN : 0 < Nr) (hp : 0 < p) :
    1 / (4 * Nr * (p / Nr) ^ 2) ≤ 1 / p ^ 2 * Nr := by
  have e : 1 / (4 * Nr * (p / Nr) ^ 2) = 1 / p ^ 2 * Nr / 4 := by
    field_simp
  rw [e]
  have h : 0 ≤ 1 / p ^ 2 * Nr := by positivity
  linarith

/-- The kernel bound beyond the distance one hundredth, normalised. -/
theorem we_tail_num (Nr : ℝ) (hN : 0 < Nr) :
    1 / (4 * Nr * (1 / 100 : ℝ) ^ 2) = 2500 / Nr ^ 2 * Nr := by
  field_simp
  norm_num

/-- The final arithmetic of the window energy: shells and Parseval tail. The Dirichlet order
`M1 - 1` satisfies `Nr <= M1 s` with `s` the square root of the Fejer order `Nr`, so that
`Nr q b <= s` and `q <= s`: the bound is `ν s` times the logarithms, no power of `Nr` is lost. -/
theorem we_arith (C0 q ν Nr M1 s b Λ I A Bq p p' Ez : ℝ) (hC0 : 0 < C0) (hq : 1 ≤ q)
    (hqs : q ≤ s) (hNs : Nr ≤ M1 * s) (hM1 : 0 < M1) (hN1 : 1 ≤ Nr) (hNν : Nr ≤ ν)
    (hb0 : 0 ≤ b) (hb : b ≤ 1 / (M1 * q)) (hΛ : 1 ≤ Λ) (hp : 0 ≤ p) (hp' : 0 ≤ p')
    (hA : A = C0 * (q * ν * b + 1) * Λ ^ 4) (hBq : Bq = C0 * (q * ν / Nr) * Λ ^ 4)
    (hE : Ez ≤ 2 * (ν + 1) * (Λ ^ 2 + 1))
    (hI : I ≤ A * (3 - 2 * p) + Bq * (5 - 4 * p') + 2500 / Nr ^ 2 * Ez) :
    Nr * I ≤ (11 * C0 + 20000) * ν * s * Λ ^ 4 := by
  have hq0 : 0 < q := by linarith
  have hs1 : 1 ≤ s := le_trans hq hqs
  have hN0 : 0 < Nr := by linarith
  have hν1 : 1 ≤ ν := le_trans hN1 hNν
  have hν0 : 0 < ν := by linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  have hΛ4 : 0 ≤ Λ ^ 4 := pow_nonneg hΛ0 4
  have h24 : Λ ^ 2 ≤ Λ ^ 4 := pow_le_pow_right₀ hΛ (by norm_num)
  have h04 : 1 ≤ Λ ^ 4 := one_le_pow₀ hΛ
  have hM1q : 0 < M1 * q := mul_pos hM1 hq0
  have hbq : b * (M1 * q) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hb hM1q.le
    have e : 1 / (M1 * q) * (M1 * q) = 1 := one_div_mul_cancel hM1q.ne'
    linarith
  have hNqb : Nr * (q * b) ≤ s := by
    have h1 : Nr * (b * (M1 * q)) ≤ Nr * 1 := mul_le_mul_of_nonneg_left hbq hN0.le
    have h2 : M1 * (Nr * (q * b)) ≤ M1 * s := by
      have e : M1 * (Nr * (q * b)) = Nr * (b * (M1 * q)) := by ring
      rw [e]
      linarith
    exact le_of_mul_le_mul_left h2 hM1
  have hνs : ν ≤ ν * s := by
    have h := mul_le_mul_of_nonneg_left hs1 hν0.le
    linarith
  have hA0 : 0 ≤ A := by
    rw [hA]
    have h : 0 ≤ q * ν * b := mul_nonneg (mul_nonneg hq0.le hν0.le) hb0
    exact mul_nonneg (mul_nonneg hC0.le (by linarith)) hΛ4
  have hBq0 : 0 ≤ Bq := by
    rw [hBq]
    exact mul_nonneg (mul_nonneg hC0.le (div_nonneg (mul_nonneg hq0.le hν0.le) hN0.le)) hΛ4
  have t1 : Nr * A ≤ 2 * C0 * (ν * s * Λ ^ 4) := by
    have e : Nr * A = C0 * (ν * (Nr * (q * b)) + Nr) * Λ ^ 4 := by
      rw [hA]
      ring
    rw [e]
    have h1 : ν * (Nr * (q * b)) ≤ ν * s := mul_le_mul_of_nonneg_left hNqb hν0.le
    have h2 : ν * (Nr * (q * b)) + Nr ≤ 2 * (ν * s) := by linarith
    have h3 : C0 * (ν * (Nr * (q * b)) + Nr) ≤ C0 * (2 * (ν * s)) :=
      mul_le_mul_of_nonneg_left h2 hC0.le
    have h4 := mul_le_mul_of_nonneg_right h3 hΛ4
    have e2 : C0 * (2 * (ν * s)) * Λ ^ 4 = 2 * C0 * (ν * s * Λ ^ 4) := by ring
    linarith
  have t2 : Nr * Bq ≤ C0 * (ν * s * Λ ^ 4) := by
    have e : Nr * Bq = C0 * (ν * q) * Λ ^ 4 := by
      rw [hBq]
      field_simp
    rw [e]
    have h1 : ν * q ≤ ν * s := mul_le_mul_of_nonneg_left hqs hν0.le
    have h3 : C0 * (ν * q) ≤ C0 * (ν * s) := mul_le_mul_of_nonneg_left h1 hC0.le
    have h4 := mul_le_mul_of_nonneg_right h3 hΛ4
    have e2 : C0 * (ν * s) * Λ ^ 4 = C0 * (ν * s * Λ ^ 4) := by ring
    linarith
  have t3 : Nr * (2500 / Nr ^ 2 * Ez) ≤ 20000 * (ν * s * Λ ^ 4) := by
    have e : Nr * (2500 / Nr ^ 2 * Ez) = 2500 / Nr * Ez := by
      field_simp
    rw [e]
    have h0 : 0 ≤ 2500 / Nr := div_nonneg (by norm_num) hN0.le
    have h1 : 2500 / Nr ≤ 2500 := by
      rw [div_le_iff₀ hN0]
      linarith
    have h2 : 2500 / Nr * Ez ≤ 2500 / Nr * (2 * (ν + 1) * (Λ ^ 2 + 1)) :=
      mul_le_mul_of_nonneg_left hE h0
    have h3 : (ν + 1) * (Λ ^ 2 + 1) ≤ (2 * ν) * (2 * Λ ^ 4) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    have h5 : 0 ≤ 2 * (ν + 1) * (Λ ^ 2 + 1) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)
    have h6 : 2500 / Nr * (2 * (ν + 1) * (Λ ^ 2 + 1)) ≤ 2500 * (2 * (ν + 1) * (Λ ^ 2 + 1)) :=
      mul_le_mul_of_nonneg_right h1 h5
    have h4 : ν * Λ ^ 4 ≤ ν * s * Λ ^ 4 := mul_le_mul_of_nonneg_right hνs hΛ4
    linarith
  have g1 : Nr * I ≤ Nr * (A * (3 - 2 * p) + Bq * (5 - 4 * p') + 2500 / Nr ^ 2 * Ez) :=
    mul_le_mul_of_nonneg_left hI hN0.le
  have g2 : Nr * (A * (3 - 2 * p) + Bq * (5 - 4 * p') + 2500 / Nr ^ 2 * Ez) =
      3 * (Nr * A) + 5 * (Nr * Bq) + Nr * (2500 / Nr ^ 2 * Ez) - 2 * (Nr * A * p) -
        4 * (Nr * Bq * p') := by ring
  have g3 : 0 ≤ Nr * A * p := mul_nonneg (mul_nonneg hN0.le hA0) hp
  have g4 : 0 ≤ Nr * Bq * p' := mul_nonneg (mul_nonneg hN0.le hBq0) hp'
  have e : (11 * C0 + 20000) * ν * s * Λ ^ 4 = 6 * C0 * (ν * s * Λ ^ 4) +
      5 * C0 * (ν * s * Λ ^ 4) + 20000 * (ν * s * Λ ^ 4) := by ring
  rw [e]
  linarith

/-- GRH: the Fejer mean at `x` of the error energy, `a / q` the Dirichlet fraction of `x` of order
`sqrt N`: at most `n sqrt N log^4 n`. -/
theorem win_energy : ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ n ≥ N0, ∀ (N q a : ℕ) (x : ℝ),
    10000 ≤ N → N ^ 2 ≤ n → 1 ≤ q → q ≤ Nat.sqrt N → a ≤ q → a.Coprime q →
    |x - (a : ℝ) / (q : ℝ)| ≤ 1 / ((((Nat.sqrt N : ℕ) : ℝ) + 1) * (q : ℝ)) →
    (∫ t in (0 : ℝ)..1, fej N (x - t) * ‖spec n w t - mdl n q a t‖ ^ 2) ≤
      C * (n : ℝ) * Real.sqrt (N : ℝ) * Real.log (n : ℝ) ^ 4 := by
  obtain ⟨C0, hC0, hsh⟩ := arc_energy
  refine ⟨11 * C0 + 20000, by positivity, 0,
    fun n _ N q a x hN hNn hq1 hqM _ hcop hβ => ?_⟩
  obtain ⟨hM100, hNM, hMs, hJ50, hJ100⟩ := we_numeric N hN
  have hN1 : 1 ≤ N := by omega
  have hNle : N ≤ n := le_trans (Nat.le_self_pow (by norm_num) N) hNn
  have hn8 : 100000000 ≤ n := by
    have h := Nat.mul_le_mul hN hN
    have e : N * N = N ^ 2 := (sq N).symm
    omega
  have hn2 : 600 ≤ n := by omega
  have hνr : (100000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
  have hν : (0 : ℝ) < (n : ℝ) := by linarith
  have hNr : (10000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNν : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNle
  have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hqMr : (q : ℝ) ≤ ((Nat.sqrt N : ℕ) : ℝ) := by exact_mod_cast hqM
  have hqs : (q : ℝ) ≤ Real.sqrt (N : ℝ) := le_trans hqMr hMs
  have hqn : q ≤ n := le_trans (le_trans hqM (Nat.sqrt_le_self N)) hNle
  have hlog : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hν]
    have h := Real.exp_one_lt_d9
    linarith
  -- the centre `c`, the distance `b` from `x` to it, the Dirichlet order plus one, the last shell
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (a : ℝ) / (q : ℝ) := ⟨_, rfl⟩
  rw [← hc] at hβ
  obtain ⟨M1, hM1⟩ : ∃ M1 : ℝ, M1 = ((Nat.sqrt N : ℕ) : ℝ) + 1 := ⟨_, rfl⟩
  rw [← hM1] at hβ hNM
  have hM101 : (101 : ℝ) ≤ M1 := by
    rw [hM1]
    linarith
  have hb0 : 0 ≤ |x - c| := abs_nonneg _
  have hb : |x - c| ≤ 1 / 101 := by
    refine le_trans hβ ?_
    apply one_div_le_one_div_of_le (by norm_num)
    have h := mul_le_mul hM101 hq1r (by norm_num) (by linarith)
    linarith
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = |x - c| := ⟨_, rfl⟩
  rw [← hbdef] at hb0 hb hβ
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = Nat.log 2 (N / 50) := ⟨_, rfl⟩
  rw [← hJ] at hJ50 hJ100
  have hpowJ : ∀ j : ℕ, j ≤ J → (2 : ℝ) ^ j / (N : ℝ) ≤ 1 / 50 := by
    intro j hj
    rw [div_le_iff₀ hNpos]
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
    linarith
  -- the weight and the density
  have hk : Continuous (fun t : ℝ => fej N (x - t) / (N : ℝ)) :=
    ((fej_continuous N).comp (continuous_const.sub continuous_id)).div_const _
  have hF : Continuous (fun t : ℝ => ‖spec n w t - mdl n q a t‖ ^ 2) :=
    (((spec_continuous n w).sub (mdl_continuous n q a)).norm).pow 2
  have hF0 : ∀ t : ℝ, 0 ≤ ‖spec n w t - mdl n q a t‖ ^ 2 := fun t => sq_nonneg _
  have hΛ4 : 0 ≤ Real.log (n : ℝ) ^ 4 := by positivity
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = C0 * ((q : ℝ) * (n : ℝ) * b + 1) * Real.log (n : ℝ) ^ 4 :=
    ⟨_, rfl⟩
  obtain ⟨Bq, hBq⟩ : ∃ Bq : ℝ,
      Bq = C0 * ((q : ℝ) * (n : ℝ) / (N : ℝ)) * Real.log (n : ℝ) ^ 4 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    have h : 0 ≤ (q : ℝ) * (n : ℝ) * b := mul_nonneg (mul_nonneg hq0.le hν.le) hb0
    exact mul_nonneg (mul_nonneg hC0.le (by linarith)) hΛ4
  -- the kernel everywhere
  have hk1 : ∀ t : ℝ, fej N (x - t) / (N : ℝ) ≤ 1 := by
    intro t
    rw [div_le_one hNpos]
    exact fej_le N hN1 (x - t)
  -- the kernel on the shells: quadratic decay
  have hkj : ∀ j : ℕ, j < J → ∀ t : ℝ, b + (2 : ℝ) ^ j / (N : ℝ) ≤ |t - c| →
      |t - c| ≤ b + (2 : ℝ) ^ (j + 1) / (N : ℝ) →
      fej N (x - t) / (N : ℝ) ≤ (1 / 4 : ℝ) ^ j := by
    intro j hj t ht1 ht2
    have hd := le_dist x t c
    rw [← hbdef] at hd
    have hp := hpowJ (j + 1) (Nat.succ_le_of_lt hj)
    have hx : |x - t| ≤ 1 / 2 := by linarith [hd.2]
    have hpj : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hdpos : 0 < (2 : ℝ) ^ j / (N : ℝ) := div_pos hpj hNpos
    have hfar : (2 : ℝ) ^ j / (N : ℝ) ≤ |x - t| := by linarith [hd.1]
    have h := we_fej_far N hN1 (x - t) ((2 : ℝ) ^ j / (N : ℝ)) hdpos hfar hx
    rw [div_le_iff₀ hNpos]
    refine le_trans h ?_
    rw [we_quarter_pow]
    exact we_shell_num (N : ℝ) ((2 : ℝ) ^ j) hNpos hpj
  -- the energy on the shells (GRH)
  have hE : ∀ j : ℕ, j ≤ J →
      (∫ t in (c - (b + (2 : ℝ) ^ j / (N : ℝ)))..(c + (b + (2 : ℝ) ^ j / (N : ℝ))),
        ‖spec n w t - mdl n q a t‖ ^ 2) ≤ A + Bq * (2 : ℝ) ^ j := by
    intro j hj
    have hp := hpowJ j hj
    have h1 : 1 / (n : ℝ) ≤ b + (2 : ℝ) ^ j / (N : ℝ) := by
      have h := div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j))
        hNpos.le
      have h' : 1 / (n : ℝ) ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le hNpos hNν
      linarith
    have h2 : b + (2 : ℝ) ^ j / (N : ℝ) ≤ 1 / 25 := by linarith
    have h := hsh n q a (b + (2 : ℝ) ^ j / (N : ℝ)) hn2 hq1 hqn hcop h1 h2
    rw [← hc] at h
    have e : C0 * ((q : ℝ) * (n : ℝ) * (b + (2 : ℝ) ^ j / (N : ℝ)) + 1) * Real.log (n : ℝ) ^ 4 =
        A + Bq * (2 : ℝ) ^ j := by
      rw [hA, hBq]
      ring
    rw [e] at h
    exact h
  -- the shell sum
  have hshell := we_shells (fun t : ℝ => fej N (x - t) / (N : ℝ))
    (fun t : ℝ => ‖spec n w t - mdl n q a t‖ ^ 2) hk hF hF0 c b (N : ℝ) A Bq hb0 hNpos hA0 J
    hk1 hkj hE J le_rfl
  -- beyond the last shell
  have hpJ := hpowJ J le_rfl
  have hJ100' : 1 / 100 ≤ (2 : ℝ) ^ J / (N : ℝ) := by
    rw [le_div_iff₀ hNpos]
    linarith
  have hxc := abs_le.mp (le_of_eq hbdef.symm)
  have hlast := le_step (fun t : ℝ => fej N (x - t) / (N : ℝ))
    (fun t : ℝ => ‖spec n w t - mdl n q a t‖ ^ 2) hk hF hF0 (x - 1 / 2)
    (c - (b + (2 : ℝ) ^ J / (N : ℝ))) (c + (b + (2 : ℝ) ^ J / (N : ℝ))) (x + 1 / 2)
    (2500 / (N : ℝ) ^ 2) (by linarith [hxc.1, hxc.2]) (by linarith) (by linarith [hxc.1, hxc.2])
    (by positivity)
    (by
      intro t ht
      have hx : |x - t| ≤ 1 / 2 := by
        rcases ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
        · exact abs_le.mpr ⟨by linarith [hxc.1, hxc.2], by linarith⟩
        · exact abs_le.mpr ⟨by linarith, by linarith [hxc.1, hxc.2]⟩
      have hfar : (1 / 100 : ℝ) ≤ |x - t| := by
        have hd := (le_dist x t c).1
        rw [← hbdef] at hd
        have htc : b + (2 : ℝ) ^ J / (N : ℝ) ≤ |t - c| := by
          rcases ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
          · exact le_abs.mpr (Or.inr (by linarith))
          · exact le_abs.mpr (Or.inl (by linarith))
        linarith
      have h := we_fej_far N hN1 (x - t) (1 / 100) (by norm_num) hfar hx
      rw [div_le_iff₀ hNpos]
      refine le_trans h (le_of_eq ?_)
      exact we_tail_num (N : ℝ) hNpos)
  -- the whole period
  have hper : Function.Periodic
      (fun t : ℝ => fej N (x - t) * ‖spec n w t - mdl n q a t‖ ^ 2) 1 := by
    intro t
    show fej N (x - (t + 1)) * ‖spec n w (t + 1) - mdl n q a (t + 1)‖ ^ 2 =
      fej N (x - t) * ‖spec n w t - mdl n q a t‖ ^ 2
    have e : x - t = x - (t + 1) + 1 := by ring
    rw [le_spec_periodic, le_mdl_periodic, e, fej_periodic]
  have ehalf : x - 1 / 2 + 1 = x + 1 / 2 := by ring
  have hshift := hper.intervalIntegral_add_eq 0 (x - 1 / 2)
  rw [zero_add, ehalf] at hshift
  have hfull := le_full_energy n q a hq1 (x - 1 / 2)
  rw [ehalf] at hfull
  have hscale : (∫ t in (x - 1 / 2)..(x + 1 / 2),
        fej N (x - t) * ‖spec n w t - mdl n q a t‖ ^ 2) =
      (N : ℝ) * ∫ t in (x - 1 / 2)..(x + 1 / 2),
        fej N (x - t) / (N : ℝ) * ‖spec n w t - mdl n q a t‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    show fej N (x - t) * ‖spec n w t - mdl n q a t‖ ^ 2 =
      (N : ℝ) * (fej N (x - t) / (N : ℝ) * ‖spec n w t - mdl n q a t‖ ^ 2)
    field_simp
  rw [hshift, hscale]
  have hp0 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ J := by positivity
  have hp0' : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ J := by positivity
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hM1pos : (0 : ℝ) < M1 := by linarith
  exact we_arith C0 (q : ℝ) (n : ℝ) (N : ℝ) M1 (Real.sqrt (N : ℝ)) b (Real.log (n : ℝ)) _ A Bq
    ((1 / 4 : ℝ) ^ J) ((1 / 2 : ℝ) ^ J) _ hC0 hq1r hqs hNM hM1pos hN1r hNν hb0 hβ hlog hp0 hp0'
    hA hBq hfull (by linarith)

end
end ShortLagC

namespace ShortLagC
noncomputable section
open LongLag0b

/-- The mass of a continuous function against its energy: pointwise
`F <= lam / 2 + F ^ 2 / (2 lam)` for every `lam > 0` (Cauchy-Schwarz with a free parameter). -/
theorem wc_l1 (F : ℝ → ℝ) (hF : Continuous F) (lam : ℝ) (hlam : 0 < lam) (u v : ℝ)
    (huv : u ≤ v) :
    (∫ t in u..v, F t) ≤ lam * (v - u) / 2 + (∫ t in u..v, F t ^ 2) / (2 * lam) := by
  have hpt : ∀ t : ℝ, F t ≤ lam / 2 + F t ^ 2 / (2 * lam) := by
    intro t
    have h := sq_nonneg (F t - lam)
    have e : lam / 2 + F t ^ 2 / (2 * lam) = (lam ^ 2 + F t ^ 2) / (2 * lam) := by
      field_simp
    rw [e, le_div_iff₀ (by linarith)]
    nlinarith
  have hc2 : Continuous (fun t : ℝ => F t ^ 2) := hF.pow 2
  have hc : Continuous (fun t : ℝ => lam / 2 + F t ^ 2 / (2 * lam)) :=
    continuous_const.add (hc2.div_const _)
  have hmono : (∫ t in u..v, F t) ≤ ∫ t in u..v, (lam / 2 + F t ^ 2 / (2 * lam)) :=
    intervalIntegral.integral_mono_on huv (hF.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
      (fun t _ => hpt t)
  have hsplit : (∫ t in u..v, (lam / 2 + F t ^ 2 / (2 * lam))) =
      lam * (v - u) / 2 + (∫ t in u..v, F t ^ 2) / (2 * lam) := by
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
        ((hc2.div_const _).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_div, smul_eq_mul]
    ring
  rw [hsplit] at hmono
  exact hmono

/-- The shell sum of the cross term: the weight is at most `ν + 1` everywhere and at most
`ν / 2 ^ (j + 1)` between the radii `2 ^ j / ν` and `2 ^ (j + 1) / ν`; the density has mass at
most `U 2 ^ j / ν` inside the radius `2 ^ j / ν`. Every shell contributes at most `U`. -/
theorem wc_shells (k F : ℝ → ℝ) (hk : Continuous k) (hF : Continuous F) (hF0 : ∀ t, 0 ≤ F t)
    (c ν U : ℝ) (hν : 1 ≤ ν) (hU : 0 ≤ U) (J : ℕ)
    (hk1 : ∀ t, k t ≤ ν + 1)
    (hkj : ∀ j : ℕ, j < J → ∀ t, (2 : ℝ) ^ j / ν ≤ |t - c| →
      |t - c| ≤ (2 : ℝ) ^ (j + 1) / ν → k t ≤ ν / (2 : ℝ) ^ (j + 1))
    (hD : ∀ j : ℕ, j ≤ J →
      (∫ t in (c - (2 : ℝ) ^ j / ν)..(c + (2 : ℝ) ^ j / ν), F t) ≤ U * ((2 : ℝ) ^ j / ν)) :
    ∀ j : ℕ, j ≤ J →
      (∫ t in (c - (2 : ℝ) ^ j / ν)..(c + (2 : ℝ) ^ j / ν), k t * F t) ≤ U * ((j : ℝ) + 2) := by
  have hν0 : 0 < ν := by linarith
  have hrad : ∀ j : ℕ, 0 ≤ (2 : ℝ) ^ j / ν := fun j =>
    div_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j) hν0.le
  intro j
  induction j with
  | zero =>
    intro h0
    have hr := hrad 0
    have hs := le_step k F hk hF hF0 (c - (2 : ℝ) ^ 0 / ν) c c (c + (2 : ℝ) ^ 0 / ν) (ν + 1)
      (by linarith) le_rfl (by linarith) (by linarith) (fun t _ => hk1 t)
    rw [intervalIntegral.integral_same, zero_add] at hs
    have h2 := hD 0 h0
    have h3 : (ν + 1) * (∫ t in (c - (2 : ℝ) ^ 0 / ν)..(c + (2 : ℝ) ^ 0 / ν), F t) ≤
        (ν + 1) * (U * ((2 : ℝ) ^ 0 / ν)) := mul_le_mul_of_nonneg_left h2 (by linarith)
    have e : (ν + 1) * (U * ((2 : ℝ) ^ 0 / ν)) = U * (1 + 1 / ν) := by
      rw [pow_zero]
      field_simp
    have h4 : 1 / ν ≤ 1 := by
      rw [div_le_one hν0]
      exact hν
    have h5 : U * (1 + 1 / ν) ≤ U * 2 := mul_le_mul_of_nonneg_left (by linarith) hU
    have e2 : U * (((0 : ℕ) : ℝ) + 2) = U * 2 := by
      rw [Nat.cast_zero, zero_add]
    rw [e2]
    linarith
  | succ j ih =>
    intro hj
    have hjJ : j < J := by omega
    have ih' := ih (by omega)
    have hr0 := hrad j
    have hr1 : (2 : ℝ) ^ j / ν ≤ (2 : ℝ) ^ (j + 1) / ν :=
      div_le_div_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_right j 1)) hν0.le
    have hpj : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
    have hM0 : 0 ≤ ν / (2 : ℝ) ^ (j + 1) := div_nonneg hν0.le hpj.le
    have hstep := le_step k F hk hF hF0 (c - (2 : ℝ) ^ (j + 1) / ν)
      (c - (2 : ℝ) ^ j / ν) (c + (2 : ℝ) ^ j / ν) (c + (2 : ℝ) ^ (j + 1) / ν)
      (ν / (2 : ℝ) ^ (j + 1)) (by linarith) (by linarith) (by linarith) hM0
      (by
        intro t ht
        rcases ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
        · exact hkj j hjJ t (le_abs.mpr (Or.inr (by linarith)))
            (abs_le.mpr ⟨by linarith, by linarith⟩)
        · exact hkj j hjJ t (le_abs.mpr (Or.inl (by linarith)))
            (abs_le.mpr ⟨by linarith, by linarith⟩))
    have hD' := hD (j + 1) hj
    have h5 := mul_le_mul_of_nonneg_left hD' hM0
    have e : ν / (2 : ℝ) ^ (j + 1) * (U * ((2 : ℝ) ^ (j + 1) / ν)) = U := by
      field_simp
    have e2 : (((j + 1 : ℕ) : ℝ)) = (j : ℝ) + 1 := Nat.cast_succ j
    rw [e2]
    rw [e] at h5
    linarith

/-- The local model is at most the Dirichlet kernel. -/
theorem wc_mdl_le (n q a : ℕ) (hq : 1 ≤ q) (t : ℝ) :
    ‖mdl n q a t‖ ≤ ‖kern n (t - (a : ℝ) / (q : ℝ))‖ := by
  have h := ml_mdl_sq n q a t
  have hc := ml_coef_le q hq
  have hk : 0 ≤ ‖kern n (t - (a : ℝ) / (q : ℝ))‖ ^ 2 := sq_nonneg _
  have h2 : ‖mdl n q a t‖ ^ 2 ≤ ‖kern n (t - (a : ℝ) / (q : ℝ))‖ ^ 2 := by
    rw [h]
    have h3 := mul_le_mul_of_nonneg_right hc hk
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

/-- Real arithmetic: the mass `D` of the error on the ball of radius `p / ν` from its energy `E`
there and the parameter `lam`. -/
theorem wc_mass (C0 q ν lam Λ p D E : ℝ) (hC0 : 0 < C0) (hq : 1 ≤ q) (hν : 0 < ν)
    (hlam : 0 < lam) (hp : 1 ≤ p) (hΛ : 0 ≤ Λ)
    (hE : E ≤ C0 * (q * ν * (p / ν) + 1) * Λ ^ 4)
    (hD : D ≤ lam * (2 * (p / ν)) / 2 + E / (2 * lam)) :
    D ≤ (lam + C0 * q * ν * Λ ^ 4 / lam) * (p / ν) := by
  have hΛ4 : 0 ≤ Λ ^ 4 := pow_nonneg hΛ 4
  have h1 : q * ν * (p / ν) = q * p := by field_simp
  have h2 : q * p + 1 ≤ 2 * (q * p) := by
    have h := mul_le_mul hq hp (by norm_num) (by linarith)
    linarith
  have h3 : E ≤ C0 * (2 * (q * p)) * Λ ^ 4 := by
    rw [h1] at hE
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC0.le) hΛ4
    linarith
  have h4 : E / (2 * lam) ≤ C0 * (2 * (q * p)) * Λ ^ 4 / (2 * lam) :=
    div_le_div_of_nonneg_right h3 (by linarith)
  have e : (lam + C0 * q * ν * Λ ^ 4 / lam) * (p / ν) =
      lam * (2 * (p / ν)) / 2 + C0 * (2 * (q * p)) * Λ ^ 4 / (2 * lam) := by
    field_simp
  rw [e]
  linarith

/-- The reciprocal bound of the kernel at the inner radius of a shell. -/
theorem wc_inv_num (ν p : ℝ) (hν : 0 < ν) (hp : 0 < p) : 1 / (2 * (p / ν)) = ν / (p * 2) := by
  field_simp

/-- The final arithmetic of the cross term with the parameter `lam = Nr Λ`: the shells cost
`Nr ^ 2 Λ ^ 2 + C0 q ν Λ ^ 4`, the tail `Nr ^ 2 Λ + ν Λ`; with `Nr ^ 2 <= ν` and `q <= s` this is
`ν s Λ ^ 4`: no power of `Nr` is lost. -/
theorem wc_arith (C0 q ν Nr s Λ lam U Jr I D Ez : ℝ) (hC0 : 0 < C0) (hq : 1 ≤ q) (hqs : q ≤ s)
    (hN1 : 1 ≤ Nr) (hNν : Nr ^ 2 ≤ ν) (hΛ : 1 ≤ Λ) (hJ : Jr + 1 ≤ 3 * Λ)
    (hlam : lam = Nr * Λ) (hU : U = lam + C0 * q * ν * Λ ^ 4 / lam)
    (hE : Ez ≤ 2 * (ν + 1) * (Λ ^ 2 + 1))
    (hD : D ≤ lam * 1 / 2 + Ez / (2 * lam))
    (hI : I ≤ U * (Jr + 2) + 25 * D) :
    Nr * I ≤ (4 * C0 + 117) * ν * s * Λ ^ 4 := by
  have hq0 : 0 < q := by linarith
  have hs1 : 1 ≤ s := le_trans hq hqs
  have hN0 : 0 < Nr := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hν1 : 1 ≤ ν := le_trans (one_le_pow₀ hN1) hNν
  have hν0 : 0 < ν := by linarith
  have hNne : Nr ≠ 0 := hN0.ne'
  have hΛne : Λ ≠ 0 := hΛ0.ne'
  have hΛ2 : 0 ≤ Λ ^ 2 := sq_nonneg Λ
  have hΛ3 : 0 ≤ Λ ^ 3 := pow_nonneg hΛ0.le 3
  have hΛ4 : 0 ≤ Λ ^ 4 := pow_nonneg hΛ0.le 4
  have h12 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ
  have h14 : Λ ≤ Λ ^ 4 := by
    have h := pow_le_pow_right₀ hΛ (by norm_num : 1 ≤ 4)
    rw [pow_one] at h
    exact h
  have h24 : Λ ^ 2 ≤ Λ ^ 4 := pow_le_pow_right₀ hΛ (by norm_num)
  have hνs : ν * Λ ^ 4 ≤ ν * s * Λ ^ 4 := by
    have h3 : ν * 1 ≤ ν * s := mul_le_mul_of_nonneg_left hs1 hν0.le
    have h4 : ν * 1 * Λ ^ 4 ≤ ν * s * Λ ^ 4 := mul_le_mul_of_nonneg_right h3 hΛ4
    linarith
  have a4 : ν * Λ ≤ ν * s * Λ ^ 4 := by
    have h2 : ν * Λ ≤ ν * Λ ^ 4 := mul_le_mul_of_nonneg_left h14 hν0.le
    linarith
  have a1 : Nr ^ 2 * Λ ≤ ν * s * Λ ^ 4 := by
    have h1 : Nr ^ 2 * Λ ≤ ν * Λ := mul_le_mul_of_nonneg_right hNν hΛ0.le
    linarith
  have a2 : Nr ^ 2 * Λ ^ 2 ≤ ν * s * Λ ^ 4 := by
    have h1 : Nr ^ 2 * Λ ^ 2 ≤ ν * Λ ^ 2 := mul_le_mul_of_nonneg_right hNν hΛ2
    have h2 : ν * Λ ^ 2 ≤ ν * Λ ^ 4 := mul_le_mul_of_nonneg_left h24 hν0.le
    linarith
  have a3 : q * ν * Λ ^ 4 ≤ ν * s * Λ ^ 4 := by
    have h1 : ν * q ≤ ν * s := mul_le_mul_of_nonneg_left hqs hν0.le
    have h2 := mul_le_mul_of_nonneg_right h1 hΛ4
    linarith
  have eU : Nr * U = Nr ^ 2 * Λ + C0 * q * ν * Λ ^ 3 := by
    rw [hU, hlam]
    field_simp
  have hNU0 : 0 ≤ Nr * U := by
    rw [eU]
    have h1 : 0 ≤ Nr ^ 2 * Λ := mul_nonneg (sq_nonneg Nr) hΛ0.le
    have h2 : 0 ≤ C0 * q * ν * Λ ^ 3 :=
      mul_nonneg (mul_nonneg (mul_nonneg hC0.le hq0.le) hν0.le) hΛ3
    linarith
  have s1 : Nr * (U * (Jr + 2)) ≤ (4 + 4 * C0) * (ν * s * Λ ^ 4) := by
    have h1 : Jr + 2 ≤ 4 * Λ := by linarith
    have h2 : Nr * U * (Jr + 2) ≤ Nr * U * (4 * Λ) := mul_le_mul_of_nonneg_left h1 hNU0
    have e : Nr * U * (4 * Λ) = 4 * (Nr ^ 2 * Λ ^ 2) + 4 * C0 * (q * ν * Λ ^ 4) := by
      rw [eU]
      ring
    have h3 : C0 * (q * ν * Λ ^ 4) ≤ C0 * (ν * s * Λ ^ 4) := mul_le_mul_of_nonneg_left a3 hC0.le
    have e' : Nr * (U * (Jr + 2)) = Nr * U * (Jr + 2) := by ring
    rw [e']
    linarith
  have s2 : Nr * (25 * D) ≤ (225 / 2) * (ν * s * Λ ^ 4) := by
    have h1 : Nr * (25 * D) ≤ Nr * (25 * (lam * 1 / 2 + Ez / (2 * lam))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD (by norm_num)) hN0.le
    have e : Nr * (25 * (lam * 1 / 2 + Ez / (2 * lam))) =
        25 / 2 * (Nr ^ 2 * Λ) + 25 / 2 * (Ez / Λ) := by
      rw [hlam]
      field_simp
    have h2 : Ez / Λ ≤ 2 * (ν + 1) * (Λ ^ 2 + 1) / Λ := div_le_div_of_nonneg_right hE hΛ0.le
    have h3 : 2 * (ν + 1) * (Λ ^ 2 + 1) / Λ ≤ 8 * (ν * Λ) := by
      rw [div_le_iff₀ hΛ0]
      have h4 : (ν + 1) * (Λ ^ 2 + 1) ≤ (2 * ν) * (2 * Λ ^ 2) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      linarith
    linarith
  have g : Nr * I ≤ Nr * (U * (Jr + 2) + 25 * D) := mul_le_mul_of_nonneg_left hI hN0.le
  have e : Nr * (U * (Jr + 2) + 25 * D) = Nr * (U * (Jr + 2)) + Nr * (25 * D) := by ring
  have hX0 : 0 ≤ ν * s * Λ ^ 4 := mul_nonneg (mul_nonneg hν0.le (by linarith)) hΛ4
  have e3 : (4 * C0 + 117) * ν * s * Λ ^ 4 = (4 + 4 * C0) * (ν * s * Λ ^ 4) +
      (225 / 2) * (ν * s * Λ ^ 4) + (1 / 2) * (ν * s * Λ ^ 4) := by ring
  rw [e3]
  linarith

/-- GRH: the Fejer mean of the cross term of the local model and the error. -/
theorem win_cross : ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ n ≥ N0, ∀ (N q a : ℕ) (x : ℝ),
    10000 ≤ N → N ^ 2 ≤ n → 1 ≤ q → q ≤ Nat.sqrt N → a ≤ q → a.Coprime q →
    (∫ t in (0 : ℝ)..1, fej N (x - t) *
      (‖mdl n q a t‖ * ‖spec n w t - mdl n q a t‖)) ≤
      C * (n : ℝ) * Real.sqrt (N : ℝ) * Real.log (n : ℝ) ^ 4 := by
  obtain ⟨C0, hC0, hsh⟩ := arc_energy
  refine ⟨4 * C0 + 117, by positivity, 0,
    fun n _ N q a x hN hNn hq1 hqM _ hcop => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNle : N ≤ n := le_trans (Nat.le_self_pow (by norm_num) N) hNn
  have hn8 : 100000000 ≤ n := by
    have h := Nat.mul_le_mul hN hN
    have e : N * N = N ^ 2 := (sq N).symm
    omega
  obtain ⟨_, hlog, hJ25, hJ50, hJlog⟩ := le_numeric n hn8
  have hn2 : 600 ≤ n := by omega
  have hνr : (100000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
  have hν : (0 : ℝ) < (n : ℝ) := by linarith
  have hν1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hNr : (10000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN2ν : (N : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hNn
  have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hqMr : (q : ℝ) ≤ ((Nat.sqrt N : ℕ) : ℝ) := by exact_mod_cast hqM
  have hqs : (q : ℝ) ≤ Real.sqrt (N : ℝ) := le_trans hqMr Real.nat_sqrt_le_real_sqrt
  have hqn : q ≤ n := le_trans (le_trans hqM (Nat.sqrt_le_self N)) hNle
  have hΛ0 : 0 < Real.log (n : ℝ) := by linarith
  -- the centre, the parameter of the pointwise inequality, the cost of a shell, the last shell
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (a : ℝ) / (q : ℝ) := ⟨_, rfl⟩
  obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ, lam = (N : ℝ) * Real.log (n : ℝ) := ⟨_, rfl⟩
  have hlam : 0 < lam := by
    rw [hlamdef]
    exact mul_pos hNpos hΛ0
  obtain ⟨U, hUdef⟩ : ∃ U : ℝ,
      U = lam + C0 * (q : ℝ) * (n : ℝ) * Real.log (n : ℝ) ^ 4 / lam := ⟨_, rfl⟩
  have hU0 : 0 ≤ U := by
    rw [hUdef]
    have h : 0 ≤ C0 * (q : ℝ) * (n : ℝ) * Real.log (n : ℝ) ^ 4 / lam :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC0.le hq0.le) hν.le)
        (pow_nonneg hΛ0.le 4)) hlam.le
    linarith
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = Nat.log 2 (n / 25) := ⟨_, rfl⟩
  rw [← hJ] at hJ25 hJ50 hJlog
  have hpowJ : ∀ j : ℕ, j ≤ J → (2 : ℝ) ^ j / (n : ℝ) ≤ 1 / 25 := by
    intro j hj
    rw [div_le_iff₀ hν]
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
    linarith
  -- the weight (the model) and the density (the error)
  have hk : Continuous (fun t : ℝ => ‖mdl n q a t‖) := (mdl_continuous n q a).norm
  have hF : Continuous (fun t : ℝ => ‖spec n w t - mdl n q a t‖) :=
    ((spec_continuous n w).sub (mdl_continuous n q a)).norm
  have hF0 : ∀ t : ℝ, 0 ≤ ‖spec n w t - mdl n q a t‖ := fun t => norm_nonneg _
  -- the model everywhere and away from the centre
  have hk1 : ∀ t : ℝ, ‖mdl n q a t‖ ≤ (n : ℝ) + 1 := fun t =>
    le_trans (wc_mdl_le n q a hq1 t) (mg_kern_le n _)
  have hkfar : ∀ (t d : ℝ), 0 < d → d ≤ |t - c| → |t - c| ≤ 1 / 2 →
      ‖mdl n q a t‖ ≤ 1 / (2 * d) := by
    intro t d hd h1 h2
    have h := wc_mdl_le n q a hq1 t
    rw [← hc] at h
    have h3 := mg_kern_inv n (t - c) (lt_of_lt_of_le hd h1) h2
    refine le_trans h (le_trans h3 ?_)
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hkj : ∀ j : ℕ, j < J → ∀ t : ℝ, (2 : ℝ) ^ j / (n : ℝ) ≤ |t - c| →
      |t - c| ≤ (2 : ℝ) ^ (j + 1) / (n : ℝ) →
      ‖mdl n q a t‖ ≤ (n : ℝ) / (2 : ℝ) ^ (j + 1) := by
    intro j hj t ht1 ht2
    have hp := hpowJ (j + 1) (Nat.succ_le_of_lt hj)
    have hpj : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have h := hkfar t ((2 : ℝ) ^ j / (n : ℝ)) (div_pos hpj hν) ht1 (by linarith)
    refine le_trans h (le_of_eq ?_)
    rw [pow_succ]
    exact wc_inv_num (n : ℝ) ((2 : ℝ) ^ j) hν hpj
  -- the mass of the error on the balls (GRH and the pointwise inequality)
  have hD : ∀ j : ℕ, j ≤ J →
      (∫ t in (c - (2 : ℝ) ^ j / (n : ℝ))..(c + (2 : ℝ) ^ j / (n : ℝ)),
        ‖spec n w t - mdl n q a t‖) ≤ U * ((2 : ℝ) ^ j / (n : ℝ)) := by
    intro j hj
    have hp := hpowJ j hj
    have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hr0 : 0 ≤ (2 : ℝ) ^ j / (n : ℝ) := div_nonneg (by linarith) hν.le
    have h1 : 1 / (n : ℝ) ≤ (2 : ℝ) ^ j / (n : ℝ) := div_le_div_of_nonneg_right hp1 hν.le
    have h := hsh n q a ((2 : ℝ) ^ j / (n : ℝ)) hn2 hq1 hqn hcop h1 hp
    rw [← hc] at h
    have hl := wc_l1 (fun t : ℝ => ‖spec n w t - mdl n q a t‖) hF lam hlam
      (c - (2 : ℝ) ^ j / (n : ℝ)) (c + (2 : ℝ) ^ j / (n : ℝ)) (by linarith)
    have e : c + (2 : ℝ) ^ j / (n : ℝ) - (c - (2 : ℝ) ^ j / (n : ℝ)) =
        2 * ((2 : ℝ) ^ j / (n : ℝ)) := by ring
    rw [e] at hl
    rw [hUdef]
    exact wc_mass C0 (q : ℝ) (n : ℝ) lam (Real.log (n : ℝ)) ((2 : ℝ) ^ j) _ _ hC0 hq1r hν hlam
      hp1 hΛ0.le h hl
  -- the shell sum
  have hshell := wc_shells (fun t : ℝ => ‖mdl n q a t‖)
    (fun t : ℝ => ‖spec n w t - mdl n q a t‖) hk hF hF0 c (n : ℝ) U hν1 hU0 J hk1 hkj hD
    J le_rfl
  -- beyond the last shell
  have hpJ := hpowJ J le_rfl
  have hJ50' : 1 / 50 ≤ (2 : ℝ) ^ J / (n : ℝ) := by
    rw [le_div_iff₀ hν]
    linarith
  have hlast := le_step (fun t : ℝ => ‖mdl n q a t‖)
    (fun t : ℝ => ‖spec n w t - mdl n q a t‖) hk hF hF0 (c - 1 / 2)
    (c - (2 : ℝ) ^ J / (n : ℝ)) (c + (2 : ℝ) ^ J / (n : ℝ)) (c + 1 / 2)
    25 (by linarith) (by linarith) (by linarith) (by norm_num)
    (by
      intro t ht
      have h1 : (1 / 50 : ℝ) ≤ |t - c| := by
        rcases ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
        · exact le_abs.mpr (Or.inr (by linarith))
        · exact le_abs.mpr (Or.inl (by linarith))
      have h2 : |t - c| ≤ 1 / 2 := by
        rcases ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
        · exact abs_le.mpr ⟨by linarith, by linarith⟩
        · exact abs_le.mpr ⟨by linarith, by linarith⟩
      have h := hkfar t (1 / 50) (by norm_num) h1 h2
      have e : (1 : ℝ) / (2 * (1 / 50)) = 25 := by norm_num
      rw [e] at h
      exact h)
  -- the mass of the error on the whole period
  have ehalf : c - 1 / 2 + 1 = c + 1 / 2 := by ring
  have hfull := le_full_energy n q a hq1 (c - 1 / 2)
  rw [ehalf] at hfull
  have hl := wc_l1 (fun t : ℝ => ‖spec n w t - mdl n q a t‖) hF lam hlam (c - 1 / 2)
    (c + 1 / 2) (by linarith)
  have e1 : c + 1 / 2 - (c - 1 / 2) = 1 := by ring
  rw [e1] at hl
  -- the Fejer kernel is at most its order; the whole period
  have hG : Continuous (fun t : ℝ => ‖mdl n q a t‖ * ‖spec n w t - mdl n q a t‖) := hk.mul hF
  have hG0 : ∀ t : ℝ, 0 ≤ ‖mdl n q a t‖ * ‖spec n w t - mdl n q a t‖ := fun t =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hfejc : Continuous (fun t : ℝ => fej N (x - t)) :=
    (fej_continuous N).comp (continuous_const.sub continuous_id)
  have hmono : (∫ t in (0 : ℝ)..1, fej N (x - t) *
        (‖mdl n q a t‖ * ‖spec n w t - mdl n q a t‖)) ≤
      ∫ t in (0 : ℝ)..1, (N : ℝ) * (‖mdl n q a t‖ * ‖spec n w t - mdl n q a t‖) := by
    apply intervalIntegral.integral_mono_on zero_le_one ((hfejc.mul hG).intervalIntegrable _ _)
      ((continuous_const.mul hG).intervalIntegrable _ _)
    intro t _
    exact mul_le_mul_of_nonneg_right (fej_le N hN1 (x - t)) (hG0 t)
  have hconst : (∫ t in (0 : ℝ)..1,
        (N : ℝ) * (‖mdl n q a t‖ * ‖spec n w t - mdl n q a t‖)) =
      (N : ℝ) * ∫ t in (0 : ℝ)..1, ‖mdl n q a t‖ * ‖spec n w t - mdl n q a t‖ :=
    intervalIntegral.integral_const_mul _ _
  have hper : Function.Periodic
      (fun t : ℝ => ‖mdl n q a t‖ * ‖spec n w t - mdl n q a t‖) 1 := by
    intro t
    show ‖mdl n q a (t + 1)‖ * ‖spec n w (t + 1) - mdl n q a (t + 1)‖ =
      ‖mdl n q a t‖ * ‖spec n w t - mdl n q a t‖
    rw [le_spec_periodic, le_mdl_periodic]
  have hshift := hper.intervalIntegral_add_eq 0 (c - 1 / 2)
  rw [zero_add, ehalf] at hshift
  rw [hconst, hshift] at hmono
  refine le_trans hmono ?_
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by linarith
  exact wc_arith C0 (q : ℝ) (n : ℝ) (N : ℝ) (Real.sqrt (N : ℝ)) (Real.log (n : ℝ)) lam U (J : ℝ)
    _ _ _ hC0 hq1r hqs hN1r hN2ν hlog hJlog hlamdef hUdef hfull hl (by linarith)

end
end ShortLagC

namespace ShortLagC
noncomputable section

/-- The Fejer kernel does not change under an integer shift. -/
theorem fj_shift (N : ℕ) (y : ℝ) (e : ℤ) : fej N (y + (e : ℝ)) = fej N y := by
  have hp : Function.Periodic (fej N) 1 := fun t => fej_periodic N t
  have h := (hp.int_mul e) y
  rw [mul_one] at h
  exact h

/-- Decay of the Fejer kernel in the distance to the integers. -/
theorem fj_far (N : ℕ) (hN : 1 ≤ N) (y δ : ℝ) (hδ : 0 < δ)
    (h : ∀ e : ℤ, δ ≤ |y - (e : ℝ)|) : fej N y ≤ 1 / (4 * (N : ℝ) * δ ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h1 := h (round y)
  have h2 : |y - (round y : ℝ)| ≤ 1 / 2 := abs_sub_round y
  have h3 : fej N y = fej N (y - (round y : ℝ)) := by
    have h0 := fj_shift N (y - (round y : ℝ)) (round y)
    rw [sub_add_cancel] at h0
    exact h0
  rw [h3]
  have h4 := fej_decay N hN (y - (round y : ℝ)) (lt_of_lt_of_le hδ h1) h2
  refine le_trans h4 ?_
  apply one_div_le_one_div_of_le (by positivity)
  have h5 : δ ^ 2 ≤ (y - (round y : ℝ)) ^ 2 := by
    rw [← sq_abs (y - (round y : ℝ))]
    exact pow_le_pow_left₀ hδ.le h1 2
  have h6 : (0 : ℝ) ≤ 4 * (N : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left h5 h6

/-- Inverse squares, zero at zero. -/
def fj_g (j : ℕ) : ℝ := if j = 0 then 0 else 1 / (j : ℝ) ^ 2

theorem fj_g_nonneg (j : ℕ) : 0 ≤ fj_g j := by
  unfold fj_g
  split_ifs
  · exact le_refl _
  · positivity

theorem fj_g_zero : fj_g 0 = 0 := by
  unfold fj_g
  split_ifs with h0
  · rfl
  · exact absurd rfl h0

theorem fj_g_pos (j : ℕ) (hj : 1 ≤ j) : fj_g j = 1 / (j : ℝ) ^ 2 := by
  unfold fj_g
  split_ifs with h0
  · omega
  · rfl

theorem fj_g_sum_two (k : ℕ) :
    (∑ c ∈ Finset.range (k + 2), fj_g c) ≤ 2 - 1 / ((k : ℝ) + 1) := by
  induction k with
  | zero =>
    show (∑ c ∈ Finset.range 2, fj_g c) ≤ 2 - 1 / (((0 : ℕ) : ℝ) + 1)
    rw [Finset.sum_range_succ, Finset.sum_range_one, fj_g_zero, fj_g_pos 1 (le_refl 1)]
    norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, fj_g_pos (k + 2) (by omega)]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : 1 / (((k + 2 : ℕ) : ℝ)) ^ 2 ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : (((k + 1 : ℕ) : ℝ)) + 1 = (k : ℝ) + 2 := by
      push_cast
      ring
    rw [h2]
    linarith

theorem fj_g_sum (k : ℕ) : (∑ c ∈ Finset.range k, fj_g c) ≤ 2 := by
  have h1 : (∑ c ∈ Finset.range k, fj_g c) ≤ ∑ c ∈ Finset.range (k + 2), fj_g c :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun c _ _ => fj_g_nonneg c)
  have h2 := fj_g_sum_two k
  have h3 : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
  linarith

/-- The decay bound at distance at least `j / Qr`. -/
theorem fj_inv (Nr : ℝ) (hN : 0 < Nr) (Qr t : ℝ) (j : ℕ) (hj : 1 ≤ j) (hQ : 0 < Qr)
    (ht : (j : ℝ) / Qr ≤ t) :
    1 / (4 * Nr * t ^ 2) ≤ Qr ^ 2 / (4 * Nr) * fj_g j := by
  have hj' : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  rw [fj_g_pos j hj]
  have h1 : Qr ^ 2 / (4 * Nr) * (1 / (j : ℝ) ^ 2) = 1 / (4 * Nr * ((j : ℝ) / Qr) ^ 2) := by
    field_simp
  rw [h1]
  apply one_div_le_one_div_of_le (by positivity)
  have h2 : ((j : ℝ) / Qr) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht 2
  have h3 : (0 : ℝ) ≤ 4 * Nr := by positivity
  exact mul_le_mul_of_nonneg_left h2 h3

/-- One point of the grid of step `1 / q'` at offset `c` to the right of the base point. -/
theorem fj_point (N q' : ℕ) (hN : 1 ≤ N) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (c : ℕ)
    (hc1 : 1 ≤ c) (hc2 : c + 2 ≤ q') :
    fej N ((θ + (c : ℝ)) / (q' : ℝ)) ≤
      (q' : ℝ) ^ 2 / (4 * (N : ℝ)) * (fj_g c + fj_g (q' - 1 - c)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hqpos : (0 : ℝ) < (q' : ℝ) := by
    have h0 : 0 < q' := by omega
    exact_mod_cast h0
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
  have hcq : (c : ℝ) + 2 ≤ (q' : ℝ) := by exact_mod_cast hc2
  have hpre : 0 ≤ (q' : ℝ) ^ 2 / (4 * (N : ℝ)) := by positivity
  have hz0 : (c : ℝ) / (q' : ℝ) ≤ (θ + (c : ℝ)) / (q' : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hqpos.le
  have hzpos : 0 < (θ + (c : ℝ)) / (q' : ℝ) := lt_of_lt_of_le (by positivity) hz0
  rcases le_or_gt ((θ + (c : ℝ)) / (q' : ℝ)) (1 / 2) with hcase | hcase
  · have h1 := fej_decay N hN ((θ + (c : ℝ)) / (q' : ℝ))
      (by rw [abs_of_pos hzpos]; exact hzpos) (by rw [abs_of_pos hzpos]; exact hcase)
    have h2 := fj_inv (N : ℝ) hNpos (q' : ℝ) ((θ + (c : ℝ)) / (q' : ℝ)) c hc1 hqpos hz0
    have h3 : (q' : ℝ) ^ 2 / (4 * (N : ℝ)) * fj_g c ≤
        (q' : ℝ) ^ 2 / (4 * (N : ℝ)) * (fj_g c + fj_g (q' - 1 - c)) :=
      mul_le_mul_of_nonneg_left (by linarith [fj_g_nonneg (q' - 1 - c)]) hpre
    linarith
  · have hd1 : 1 ≤ q' - 1 - c := by omega
    have hdcast : (((q' - 1 - c : ℕ)) : ℝ) = (q' : ℝ) - 1 - (c : ℝ) := by
      have h0 : q' - 1 - c + c + 1 = q' := by omega
      have h0' : (((q' - 1 - c : ℕ)) : ℝ) + (c : ℝ) + 1 = (q' : ℝ) := by exact_mod_cast h0
      linarith
    have hz1 : (θ + (c : ℝ)) / (q' : ℝ) < 1 := by
      rw [div_lt_one hqpos]
      linarith
    have hw0 : (((q' - 1 - c : ℕ)) : ℝ) / (q' : ℝ) ≤ 1 - (θ + (c : ℝ)) / (q' : ℝ) := by
      rw [hdcast, div_le_iff₀ hqpos]
      have h0 : (1 - (θ + (c : ℝ)) / (q' : ℝ)) * (q' : ℝ) = (q' : ℝ) - (θ + (c : ℝ)) := by
        field_simp
      rw [h0]
      linarith
    have hsh : fej N ((θ + (c : ℝ)) / (q' : ℝ)) = fej N ((θ + (c : ℝ)) / (q' : ℝ) - 1) := by
      have h0 := fej_periodic N ((θ + (c : ℝ)) / (q' : ℝ) - 1)
      rw [sub_add_cancel] at h0
      exact h0
    have habs : |(θ + (c : ℝ)) / (q' : ℝ) - 1| = 1 - (θ + (c : ℝ)) / (q' : ℝ) := by
      rw [abs_of_neg (by linarith)]
      ring
    have h1 := fej_decay N hN ((θ + (c : ℝ)) / (q' : ℝ) - 1)
      (by rw [habs]; linarith) (by rw [habs]; linarith)
    have hsq : ((θ + (c : ℝ)) / (q' : ℝ) - 1) ^ 2 = (1 - (θ + (c : ℝ)) / (q' : ℝ)) ^ 2 := by
      ring
    rw [hsq] at h1
    have h2 := fj_inv (N : ℝ) hNpos (q' : ℝ) (1 - (θ + (c : ℝ)) / (q' : ℝ)) (q' - 1 - c) hd1
      hqpos hw0
    have h3 : (q' : ℝ) ^ 2 / (4 * (N : ℝ)) * fj_g (q' - 1 - c) ≤
        (q' : ℝ) ^ 2 / (4 * (N : ℝ)) * (fj_g c + fj_g (q' - 1 - c)) :=
      mul_le_mul_of_nonneg_left (by linarith [fj_g_nonneg c]) hpre
    rw [hsh]
    linarith

/-- The offset of the point `a'` of the grid to the right of the base point `m`. -/
def fj_off (q' : ℕ) (m : ℤ) (a' : ℕ) : ℕ := ((m - (a' : ℤ)) % (q' : ℤ)).toNat

theorem fj_off_cast (q' : ℕ) (hq' : 1 ≤ q') (m : ℤ) (a' : ℕ) :
    ((fj_off q' m a' : ℕ) : ℤ) = (m - (a' : ℤ)) % (q' : ℤ) := by
  have hqZ : (q' : ℤ) ≠ 0 := by
    have h0 : (0 : ℤ) < (q' : ℤ) := by exact_mod_cast hq'
    exact ne_of_gt h0
  unfold fj_off
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ)

theorem fj_off_lt (q' : ℕ) (hq' : 1 ≤ q') (m : ℤ) (a' : ℕ) : fj_off q' m a' < q' := by
  have hqZ : (0 : ℤ) < (q' : ℤ) := by exact_mod_cast hq'
  have h1 := Int.emod_lt_of_pos (m - (a' : ℤ)) hqZ
  rw [← fj_off_cast q' hq' m a'] at h1
  exact_mod_cast h1

theorem fj_off_inj (q' : ℕ) (hq' : 1 ≤ q') (m : ℤ) (a1 a2 : ℕ) (h1 : a1 < q') (h2 : a2 < q')
    (h12 : fj_off q' m a1 = fj_off q' m a2) : a1 = a2 := by
  have e1 : (m - (a1 : ℤ)) % (q' : ℤ) = (m - (a2 : ℤ)) % (q' : ℤ) := by
    rw [← fj_off_cast q' hq' m a1, ← fj_off_cast q' hq' m a2, h12]
  have e2 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e1
  have e3 : (q' : ℤ) ∣ ((m - (a1 : ℤ)) - (m - (a2 : ℤ))) := Int.dvd_of_emod_eq_zero e2
  have e4 : ((m - (a1 : ℤ)) - (m - (a2 : ℤ))) = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd e3
    rw [abs_lt]
    constructor <;> omega
  omega

/-- The offset represents the point modulo one. -/
theorem fj_off_rep (N q' : ℕ) (hq' : 1 ≤ q') (x : ℝ) (m : ℤ) (θ : ℝ)
    (hmθ : (q' : ℝ) * x = (m : ℝ) + θ) (a' : ℕ) :
    fej N (x - (a' : ℝ) / (q' : ℝ)) =
      fej N ((θ + ((fj_off q' m a' : ℕ) : ℝ)) / (q' : ℝ)) := by
  have hqpos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'
  have hdiv : (m - (a' : ℤ)) % (q' : ℤ) + (q' : ℤ) * ((m - (a' : ℤ)) / (q' : ℤ)) =
      m - (a' : ℤ) := Int.emod_add_mul_ediv _ _
  rw [← fj_off_cast q' hq' m a'] at hdiv
  obtain ⟨e, he⟩ : ∃ e : ℤ, ((fj_off q' m a' : ℕ) : ℤ) + (q' : ℤ) * e = m - (a' : ℤ) :=
    ⟨_, hdiv⟩
  have heR : ((fj_off q' m a' : ℕ) : ℝ) + (q' : ℝ) * (e : ℝ) = (m : ℝ) - (a' : ℝ) := by
    exact_mod_cast he
  have hrep : x - (a' : ℝ) / (q' : ℝ) =
      (θ + ((fj_off q' m a' : ℕ) : ℝ)) / (q' : ℝ) + (e : ℝ) := by
    have hx : x = ((m : ℝ) + θ) / (q' : ℝ) := by
      rw [← hmθ]
      field_simp
    have hoffR : ((fj_off q' m a' : ℕ) : ℝ) = (m : ℝ) - (a' : ℝ) - (q' : ℝ) * (e : ℝ) := by
      linarith
    rw [hx, hoffR]
    field_simp
    ring
  rw [hrep]
  exact fj_shift N _ e

/-- The majorant of one row in terms of the offset. -/
def fj_G (N q' : ℕ) (Bd : ℝ) (c : ℕ) : ℝ :=
  (if c = 0 then Bd else 0) + (if c = q' - 1 then Bd else 0) +
    (q' : ℝ) ^ 2 / (4 * (N : ℝ)) * (fj_g c + fj_g (q' - 1 - c))

theorem fj_G_parts (N q' : ℕ) (Bd : ℝ) (hBd : 0 ≤ Bd) (c : ℕ) :
    0 ≤ (if c = 0 then Bd else 0) ∧ 0 ≤ (if c = q' - 1 then Bd else 0) ∧
      0 ≤ (q' : ℝ) ^ 2 / (4 * (N : ℝ)) * (fj_g c + fj_g (q' - 1 - c)) := by
  refine ⟨?_, ?_, ?_⟩
  · split_ifs
    · exact hBd
    · exact le_refl _
  · split_ifs
    · exact hBd
    · exact le_refl _
  · exact mul_nonneg (by positivity) (add_nonneg (fj_g_nonneg c) (fj_g_nonneg (q' - 1 - c)))

theorem fj_G_nonneg (N q' : ℕ) (Bd : ℝ) (hBd : 0 ≤ Bd) (c : ℕ) : 0 ≤ fj_G N q' Bd c := by
  obtain ⟨h1, h2, h3⟩ := fj_G_parts N q' Bd hBd c
  unfold fj_G
  linarith

theorem fj_G_sum (N q' : ℕ) (hN : 1 ≤ N) (Bd : ℝ) (hBd : 0 ≤ Bd) :
    (∑ c ∈ Finset.range q', fj_G N q' Bd c) ≤ 2 * Bd + (q' : ℝ) ^ 2 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpre : 0 ≤ (q' : ℝ) ^ 2 / (4 * (N : ℝ)) := by positivity
  unfold fj_G
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_range_reflect fj_g q', Finset.sum_ite_eq', Finset.sum_ite_eq']
  have h1 : (if 0 ∈ Finset.range q' then Bd else 0) ≤ Bd := by
    split_ifs
    · exact le_refl _
    · exact hBd
  have h2 : (if q' - 1 ∈ Finset.range q' then Bd else 0) ≤ Bd := by
    split_ifs
    · exact le_refl _
    · exact hBd
  have h3 := fj_g_sum q'
  have h4 : (q' : ℝ) ^ 2 / (4 * (N : ℝ)) *
      ((∑ c ∈ Finset.range q', fj_g c) + ∑ c ∈ Finset.range q', fj_g c) ≤
      (q' : ℝ) ^ 2 / (4 * (N : ℝ)) * 4 :=
    mul_le_mul_of_nonneg_left (by linarith) hpre
  have h5 : (q' : ℝ) ^ 2 / (4 * (N : ℝ)) * 4 = (q' : ℝ) ^ 2 / (N : ℝ) := by
    field_simp
  linarith

/-- One point of a row against the majorant. -/
theorem fj_pt (N q' : ℕ) (hN : 1 ≤ N) (hq' : 1 ≤ q') (x Bd : ℝ) (hBd : 0 ≤ Bd) (m : ℤ) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hmθ : (q' : ℝ) * x = (m : ℝ) + θ) (a' : ℕ)
    (hb : fej N (x - (a' : ℝ) / (q' : ℝ)) ≤ Bd) :
    fej N (x - (a' : ℝ) / (q' : ℝ)) ≤ fj_G N q' Bd (fj_off q' m a') := by
  obtain ⟨h1, h2, h3⟩ := fj_G_parts N q' Bd hBd (fj_off q' m a')
  have hlt := fj_off_lt q' hq' m a'
  unfold fj_G
  by_cases c0 : fj_off q' m a' = 0
  · rw [ite_eq_left c0] at h1 ⊢
    linarith
  · by_cases c1 : fj_off q' m a' = q' - 1
    · rw [ite_eq_left c1] at h2 ⊢
      linarith
    · have hp := fj_point N q' hN θ hθ0 hθ1 (fj_off q' m a') (by omega) (by omega)
      rw [fj_off_rep N q' hq' x m θ hmθ a']
      linarith

/-- One row: at most two near points, the others decay like inverse squares. -/
theorem fj_row (N q' : ℕ) (hN : 1 ≤ N) (hq' : 1 ≤ q') (x Bd : ℝ) (hBd : 0 ≤ Bd)
    (S : Finset ℕ) (hS : S ⊆ Finset.range q')
    (hb : ∀ a' ∈ S, fej N (x - (a' : ℝ) / (q' : ℝ)) ≤ Bd) :
    (∑ a' ∈ S, fej N (x - (a' : ℝ) / (q' : ℝ))) ≤ 2 * Bd + (q' : ℝ) ^ 2 / (N : ℝ) := by
  obtain ⟨m, θ, hθ0, hθ1, hmθ⟩ :
      ∃ (m : ℤ) (θ : ℝ), 0 ≤ θ ∧ θ < 1 ∧ (q' : ℝ) * x = (m : ℝ) + θ := by
    refine ⟨⌊(q' : ℝ) * x⌋, (q' : ℝ) * x - (⌊(q' : ℝ) * x⌋ : ℝ), ?_, ?_, by ring⟩
    · exact sub_nonneg.mpr (Int.floor_le _)
    · linarith [Int.lt_floor_add_one ((q' : ℝ) * x)]
  have hinj : Set.InjOn (fj_off q' m) (S : Set ℕ) := by
    intro a1 h1 a2 h2 h12
    exact fj_off_inj q' hq' m a1 a2 (Finset.mem_range.mp (hS (Finset.mem_coe.mp h1)))
      (Finset.mem_range.mp (hS (Finset.mem_coe.mp h2))) h12
  have hsub : S.image (fj_off q' m) ⊆ Finset.range q' := by
    intro c hc
    rw [Finset.mem_image] at hc
    obtain ⟨a', _, rfl⟩ := hc
    exact Finset.mem_range.mpr (fj_off_lt q' hq' m a')
  calc (∑ a' ∈ S, fej N (x - (a' : ℝ) / (q' : ℝ)))
      ≤ ∑ a' ∈ S, fj_G N q' Bd (fj_off q' m a') :=
        Finset.sum_le_sum (fun a' ha' =>
          fj_pt N q' hN hq' x Bd hBd m θ hθ0 hθ1 hmθ a' (hb a' ha'))
    _ = ∑ c ∈ S.image (fj_off q' m), fj_G N q' Bd c := (Finset.sum_image hinj).symm
    _ ≤ ∑ c ∈ Finset.range q', fj_G N q' Bd c :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun c _ _ => fj_G_nonneg N q' Bd hBd c)
    _ ≤ 2 * Bd + (q' : ℝ) ^ 2 / (N : ℝ) := fj_G_sum N q' hN Bd hBd

/-- Distinct reduced fractions are at least `1 / (q q')` apart modulo one. -/
theorem fj_spacing (q a q' a' : ℕ) (hq : 1 ≤ q) (hq' : 1 ≤ q') (hcop : a.Coprime q)
    (hcop' : a'.Coprime q') (ha' : a' < q') (hne : ¬ (q' = q ∧ a' = a % q)) (e : ℤ) :
    1 / ((q : ℝ) * (q' : ℝ)) ≤ |(a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ) - (e : ℝ)| := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqpos' : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'
  have hz : (a : ℤ) * (q' : ℤ) - (a' : ℤ) * (q : ℤ) - e * ((q : ℤ) * (q' : ℤ)) ≠ 0 := by
    intro h0
    have hc1 : IsCoprime (q : ℤ) (a : ℤ) := (Nat.isCoprime_iff_coprime.mpr hcop).symm
    have hc2 : IsCoprime (q' : ℤ) (a' : ℤ) := (Nat.isCoprime_iff_coprime.mpr hcop').symm
    have d1 : (q : ℤ) ∣ (a : ℤ) * (q' : ℤ) := by
      refine ⟨(a' : ℤ) + e * (q' : ℤ), ?_⟩
      linear_combination h0
    have d2 : (q : ℤ) ∣ (q' : ℤ) := hc1.dvd_of_dvd_mul_left d1
    have d3 : (q' : ℤ) ∣ ((a' : ℤ) + (q' : ℤ) * e) * (q : ℤ) := by
      refine ⟨(a : ℤ), ?_⟩
      linear_combination (-1 : ℤ) * h0
    have hc3 : IsCoprime (q' : ℤ) ((a' : ℤ) + (q' : ℤ) * e) := hc2.add_mul_left_right e
    have d4 : (q' : ℤ) ∣ (q : ℤ) := hc3.dvd_of_dvd_mul_left d3
    have hqq : q' = q :=
      Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp d4) (Int.natCast_dvd_natCast.mp d2)
    subst hqq
    have hqZ : (0 : ℤ) < (q' : ℤ) := by exact_mod_cast hq'
    have h1 : (q' : ℤ) * ((a : ℤ) - (a' : ℤ) - e * (q' : ℤ)) = 0 := by
      linear_combination h0
    have h2 : (a : ℤ) - (a' : ℤ) - e * (q' : ℤ) = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h (ne_of_gt hqZ)
      · exact h
    have h3 : (a : ℤ) = (a' : ℤ) + e * (q' : ℤ) := by linarith
    have h4 : (a : ℤ) % (q' : ℤ) = (a' : ℤ) := by
      rw [h3, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le a') (by exact_mod_cast ha')
    have h5 : ((a % q' : ℕ) : ℤ) = (a' : ℤ) := by
      rw [Int.natCast_emod]
      exact h4
    have h6 : a % q' = a' := by exact_mod_cast h5
    exact hne ⟨rfl, h6.symm⟩
  have hz1 : (1 : ℤ) ≤ |(a : ℤ) * (q' : ℤ) - (a' : ℤ) * (q : ℤ) - e * ((q : ℤ) * (q' : ℤ))| :=
    Int.one_le_abs hz
  have hz2 : (1 : ℝ) ≤
      |(a : ℝ) * (q' : ℝ) - (a' : ℝ) * (q : ℝ) - (e : ℝ) * ((q : ℝ) * (q' : ℝ))| := by
    exact_mod_cast hz1
  have heq : (a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ) - (e : ℝ) =
      ((a : ℝ) * (q' : ℝ) - (a' : ℝ) * (q : ℝ) - (e : ℝ) * ((q : ℝ) * (q' : ℝ))) /
        ((q : ℝ) * (q' : ℝ)) := by
    field_simp
  rw [heq, abs_div, abs_of_pos (mul_pos hqpos hqpos')]
  exact div_le_div_of_nonneg_right hz2 (mul_pos hqpos hqpos').le

/-- A fraction with a small denominator other than the Dirichlet fraction is far from `x`. -/
theorem fj_near (N q a q' a' : ℕ) (x : ℝ) (hN : 4 ≤ N) (hq : 1 ≤ q) (hqM : q ≤ Nat.sqrt N)
    (hq' : 1 ≤ q') (hq'M : 2 * q' ≤ Nat.sqrt N + 1) (hcop : a.Coprime q)
    (hcop' : a'.Coprime q') (ha' : a' < q') (hne : ¬ (q' = q ∧ a' = a % q))
    (hx : |x - (a : ℝ) / (q : ℝ)| ≤ 1 / ((((Nat.sqrt N : ℕ) : ℝ) + 1) * (q : ℝ))) :
    fej N (x - (a' : ℝ) / (q' : ℝ)) ≤ (q' : ℝ) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have h0 : 0 < N := by omega
    exact_mod_cast h0
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqpos' : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'
  have hMpos : (0 : ℝ) ≤ ((Nat.sqrt N : ℕ) : ℝ) := Nat.cast_nonneg _
  have key : ∀ e : ℤ, 1 / (2 * (q : ℝ) * (q' : ℝ)) ≤
      |x - (a' : ℝ) / (q' : ℝ) - (e : ℝ)| := by
    intro e
    have h1 := fj_spacing q a q' a' hq hq' hcop hcop' ha' hne e
    have h2 : |(a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ) - (e : ℝ)| ≤
        |x - (a' : ℝ) / (q' : ℝ) - (e : ℝ)| + |x - (a : ℝ) / (q : ℝ)| := by
      have h0 : (a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ) - (e : ℝ) =
          (x - (a' : ℝ) / (q' : ℝ) - (e : ℝ)) - (x - (a : ℝ) / (q : ℝ)) := by ring
      rw [h0]
      exact abs_sub _ _
    have h3 : 1 / ((((Nat.sqrt N : ℕ) : ℝ) + 1) * (q : ℝ)) ≤ 1 / (2 * (q : ℝ) * (q' : ℝ)) := by
      apply one_div_le_one_div_of_le (by positivity)
      have h0 : (2 : ℝ) * (q' : ℝ) ≤ ((Nat.sqrt N : ℕ) : ℝ) + 1 := by exact_mod_cast hq'M
      nlinarith
    have h4 : 1 / ((q : ℝ) * (q' : ℝ)) = 2 * (1 / (2 * (q : ℝ) * (q' : ℝ))) := by
      field_simp
    linarith
  have h5 := fj_far N (by omega) (x - (a' : ℝ) / (q' : ℝ)) (1 / (2 * (q : ℝ) * (q' : ℝ)))
    (by positivity) key
  refine le_trans h5 ?_
  have hqN : (q : ℝ) ^ 2 ≤ (N : ℝ) := by
    have h0 : q ^ 2 ≤ N := le_trans (Nat.pow_le_pow_left hqM 2) (Nat.sqrt_le' N)
    exact_mod_cast h0
  have e1 : 1 / (4 * (N : ℝ) * (1 / (2 * (q : ℝ) * (q' : ℝ))) ^ 2) =
      (q : ℝ) ^ 2 * (q' : ℝ) ^ 2 / (N : ℝ) := by
    field_simp
    ring
  rw [e1, div_le_iff₀ hNpos]
  have h6 := mul_le_mul_of_nonneg_right hqN (sq_nonneg (q' : ℝ))
  linarith

/-- The weight of a denominator against the binary logarithm. -/
theorem fj_cf_le (q' : ℕ) (hq' : 1 ≤ q') :
    cf q' ≤ (((Nat.log 2 q' : ℕ) : ℝ) + 1) ^ 2 / (q' : ℝ) ^ 2 := by
  have hφ : (0 : ℝ) < ((q'.totient : ℕ) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hq'
  have hqpos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'
  have hμ : ((ArithmeticFunction.moebius q' : ℤ) : ℝ) ^ 2 ≤ 1 := by
    have h := ArithmeticFunction.abs_moebius_le_one (n := q')
    have h' : |((ArithmeticFunction.moebius q' : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast h
    exact (sq_le_one_iff_abs_le_one _).mpr h'
  have ht := PacketAllMassRemainingSupport.GB4Bad.totientLogLower q' hq'
  have h1 : 1 / ((q'.totient : ℕ) : ℝ) ≤ (((Nat.log 2 q' : ℕ) : ℝ) + 1) / (q' : ℝ) := by
    rw [div_le_div_iff₀ hφ hqpos]
    rw [div_le_iff₀ hφ] at ht
    linarith
  have h2 : (1 / ((q'.totient : ℕ) : ℝ)) ^ 2 ≤
      ((((Nat.log 2 q' : ℕ) : ℝ) + 1) / (q' : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have h3 : cf q' ≤ (1 / ((q'.totient : ℕ) : ℝ)) ^ 2 := by
    unfold cf
    rw [one_div, inv_pow, ← one_div]
    exact div_le_div_of_nonneg_right hμ (by positivity)
  have h4 : ((((Nat.log 2 q' : ℕ) : ℝ) + 1) / (q' : ℝ)) ^ 2 =
      (((Nat.log 2 q' : ℕ) : ℝ) + 1) ^ 2 / (q' : ℝ) ^ 2 := div_pow _ _ _
  rw [h4] at h2
  exact le_trans h3 h2

/-- The binary logarithm of the Dirichlet order against the natural logarithm. -/
theorem fj_log (N : ℕ) (hN : 1 ≤ N) :
    ((Nat.log 2 (Nat.sqrt N) : ℕ) : ℝ) + 1 ≤ 2 * (Real.log (N : ℝ) + 1) := by
  have h1 : Nat.log 2 (Nat.sqrt N) ≤ Nat.log 2 N := Nat.log_mono_right (Nat.sqrt_le_self N)
  have h2 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have h3 : ((2 : ℝ)) ^ Nat.log 2 N ≤ (N : ℝ) := by exact_mod_cast h2
  have h4 : Real.log ((2 : ℝ) ^ Nat.log 2 N) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by positivity) h3
  rw [Real.log_pow] at h4
  have h5 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h6 : ((Nat.log 2 (Nat.sqrt N) : ℕ) : ℝ) ≤ ((Nat.log 2 N : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h7 : (0 : ℝ) ≤ ((Nat.log 2 N : ℕ) : ℝ) := Nat.cast_nonneg _
  have h8 : (0 : ℝ) ≤ ((Nat.log 2 N : ℕ) : ℝ) * (Real.log 2 - 1 / 2) :=
    mul_nonneg h7 (by linarith)
  nlinarith

/-- One denominator of the Farey sum. -/
theorem fj_den (N q a q' : ℕ) (x : ℝ) (hN : 4 ≤ N) (hq : 1 ≤ q) (hqM : q ≤ Nat.sqrt N)
    (hcop : a.Coprime q) (hq' : 1 ≤ q') (hq'M : q' ≤ Nat.sqrt N)
    (hx : |x - (a : ℝ) / (q : ℝ)| ≤ 1 / ((((Nat.sqrt N : ℕ) : ℝ) + 1) * (q : ℝ))) :
    (∑ a' ∈ red q',
      if q' = q ∧ a' = a % q then (0 : ℝ) else cf q' * fej N (x - (a' : ℝ) / (q' : ℝ))) ≤
      12 * (((Nat.log 2 (Nat.sqrt N) : ℕ) : ℝ) + 1) ^ 2 := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hNone : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hqpos' : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'
  have hcf0 : 0 ≤ cf q' := by
    unfold cf
    positivity
  have hcf := fj_cf_le q' hq'
  have hlog : (((Nat.log 2 q' : ℕ) : ℝ) + 1) ^ 2 ≤
      (((Nat.log 2 (Nat.sqrt N) : ℕ) : ℝ) + 1) ^ 2 := by
    have h1 : Nat.log 2 q' ≤ Nat.log 2 (Nat.sqrt N) := Nat.log_mono_right hq'M
    have h2 : ((Nat.log 2 q' : ℕ) : ℝ) ≤ ((Nat.log 2 (Nat.sqrt N) : ℕ) : ℝ) := by
      exact_mod_cast h1
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hlog0 : (0 : ℝ) ≤ (((Nat.log 2 q' : ℕ) : ℝ) + 1) ^ 2 := by positivity
  have hq'N : (q' : ℝ) ^ 2 ≤ (N : ℝ) := by
    have h0 : q' ^ 2 ≤ N := le_trans (Nat.pow_le_pow_left hq'M 2) (Nat.sqrt_le' N)
    exact_mod_cast h0
  have hsplit : (∑ a' ∈ red q',
      if q' = q ∧ a' = a % q then (0 : ℝ) else cf q' * fej N (x - (a' : ℝ) / (q' : ℝ))) =
      cf q' * ∑ a' ∈ (red q').filter (fun a' => ¬ (q' = q ∧ a' = a % q)),
        fej N (x - (a' : ℝ) / (q' : ℝ)) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, ← Finset.mul_sum]
  rw [hsplit]
  have hSsub : (red q').filter (fun a' => ¬ (q' = q ∧ a' = a % q)) ⊆ Finset.range q' := by
    intro a' ha'
    rw [Finset.mem_filter] at ha'
    exact Finset.mem_range.mpr (red_mem.mp ha'.1).1
  have hq2 : (q' : ℝ) ^ 2 / (N : ℝ) ≤ (q' : ℝ) ^ 2 := by
    rw [div_le_iff₀ hNpos]
    nlinarith [sq_nonneg (q' : ℝ)]
  by_cases hsmall : 2 * q' ≤ Nat.sqrt N + 1
  · have hb : ∀ a' ∈ (red q').filter (fun a' => ¬ (q' = q ∧ a' = a % q)),
        fej N (x - (a' : ℝ) / (q' : ℝ)) ≤ (q' : ℝ) ^ 2 := by
      intro a' ha'
      rw [Finset.mem_filter] at ha'
      have hr := red_mem.mp ha'.1
      exact fj_near N q a q' a' x hN hq hqM hq' hsmall hcop hr.2 hr.1 ha'.2 hx
    have hrow := fj_row N q' hN1 hq' x ((q' : ℝ) ^ 2) (by positivity) _ hSsub hb
    calc cf q' * ∑ a' ∈ (red q').filter (fun a' => ¬ (q' = q ∧ a' = a % q)),
          fej N (x - (a' : ℝ) / (q' : ℝ))
        ≤ cf q' * (3 * (q' : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hcf0
      _ ≤ (((Nat.log 2 q' : ℕ) : ℝ) + 1) ^ 2 / (q' : ℝ) ^ 2 * (3 * (q' : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hcf (by positivity)
      _ = 3 * (((Nat.log 2 q' : ℕ) : ℝ) + 1) ^ 2 := by field_simp
      _ ≤ 12 * (((Nat.log 2 (Nat.sqrt N) : ℕ) : ℝ) + 1) ^ 2 := by linarith
  · have hb : ∀ a' ∈ (red q').filter (fun a' => ¬ (q' = q ∧ a' = a % q)),
        fej N (x - (a' : ℝ) / (q' : ℝ)) ≤ (N : ℝ) := fun a' _ => fej_le N hN1 _
    have hrow := fj_row N q' hN1 hq' x (N : ℝ) hNpos.le _ hSsub hb
    have hbig : (N : ℝ) ≤ 4 * (q' : ℝ) ^ 2 := by
      have h1 : N < (Nat.sqrt N + 1) ^ 2 := Nat.lt_succ_sqrt' N
      have h2 : Nat.sqrt N + 1 ≤ 2 * q' := by omega
      have h3 : (Nat.sqrt N + 1) ^ 2 ≤ (2 * q') ^ 2 := Nat.pow_le_pow_left h2 2
      have h4 : N ≤ (2 * q') ^ 2 := by omega
      have h5 : (N : ℝ) ≤ ((2 * q' : ℕ) : ℝ) ^ 2 := by exact_mod_cast h4
      push_cast at h5
      nlinarith
    have hqN1 : (q' : ℝ) ^ 2 / (N : ℝ) ≤ (N : ℝ) := by
      rw [div_le_iff₀ hNpos]
      nlinarith
    calc cf q' * ∑ a' ∈ (red q').filter (fun a' => ¬ (q' = q ∧ a' = a % q)),
          fej N (x - (a' : ℝ) / (q' : ℝ))
        ≤ cf q' * (3 * (N : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hcf0
      _ ≤ (((Nat.log 2 q' : ℕ) : ℝ) + 1) ^ 2 / (q' : ℝ) ^ 2 * (3 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hcf (by positivity)
      _ ≤ (((Nat.log 2 q' : ℕ) : ℝ) + 1) ^ 2 / (q' : ℝ) ^ 2 * (12 * (q' : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 12 * (((Nat.log 2 q' : ℕ) : ℝ) + 1) ^ 2 := by field_simp
      _ ≤ 12 * (((Nat.log 2 (Nat.sqrt N) : ℕ) : ℝ) + 1) ^ 2 := by linarith

/-- Farey spacing: the Fejer kernel summed over the other fractions with denominators up to
`sqrt N`, weighted by `cf`. -/
theorem farey_fejer : ∃ C : ℝ, 0 < C ∧ ∀ (N q a : ℕ) (x : ℝ), 4 ≤ N →
    1 ≤ q → q ≤ Nat.sqrt N → a ≤ q → a.Coprime q →
    |x - (a : ℝ) / (q : ℝ)| ≤ 1 / ((((Nat.sqrt N : ℕ) : ℝ) + 1) * (q : ℝ)) →
    (∑ q' ∈ Finset.Icc 1 (Nat.sqrt N), ∑ a' ∈ red q',
      if q' = q ∧ a' = a % q then (0 : ℝ) else cf q' * fej N (x - (a' : ℝ) / (q' : ℝ))) ≤
      C * Real.sqrt (N : ℝ) * (Real.log (N : ℝ) + 1) ^ 2 := by
  refine ⟨48, by norm_num, ?_⟩
  intro N q a x hN hq hqM _haq hcop hx
  have hN1 : 1 ≤ N := by omega
  have hrows : ∀ q' ∈ Finset.Icc 1 (Nat.sqrt N), (∑ a' ∈ red q',
      if q' = q ∧ a' = a % q then (0 : ℝ) else cf q' * fej N (x - (a' : ℝ) / (q' : ℝ))) ≤
      12 * (((Nat.log 2 (Nat.sqrt N) : ℕ) : ℝ) + 1) ^ 2 := by
    intro q' hq'
    rw [Finset.mem_Icc] at hq'
    exact fj_den N q a q' x hN hq hqM hcop hq'.1 hq'.2 hx
  refine le_trans (Finset.sum_le_sum hrows) ?_
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  have hM : ((Nat.sqrt N : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := Real.nat_sqrt_le_real_sqrt
  have hM0 : (0 : ℝ) ≤ ((Nat.sqrt N : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlog := fj_log N hN1
  have hA0 : (0 : ℝ) ≤ ((Nat.log 2 (Nat.sqrt N) : ℕ) : ℝ) + 1 := by positivity
  have hsq : (((Nat.log 2 (Nat.sqrt N) : ℕ) : ℝ) + 1) ^ 2 ≤
      (2 * (Real.log (N : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ hA0 hlog 2
  calc ((Nat.sqrt N : ℕ) : ℝ) * (12 * (((Nat.log 2 (Nat.sqrt N) : ℕ) : ℝ) + 1) ^ 2)
      ≤ Real.sqrt (N : ℝ) * (12 * (2 * (Real.log (N : ℝ) + 1)) ^ 2) :=
        mul_le_mul hM (by linarith) (by positivity) (Real.sqrt_nonneg _)
    _ = 48 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ) + 1) ^ 2 := by ring

end
end ShortLagC

namespace ShortLagC
noncomputable section
open LongLag0b

/-- The Fejer mean of a continuous function as a cosine sum of its lags. -/
theorem wp_expand (g : ℝ → ℝ) (hg : Continuous g) (N : ℕ) (hN : 1 ≤ N) (x : ℝ) :
    (∫ t in (0 : ℝ)..1, fej N (x - t) * g t) =
      (∫ t in (0 : ℝ)..1, g t) +
        2 * ∑ h ∈ Finset.Icc 1 (N - 1), (1 - (h : ℝ) / (N : ℝ)) *
          ∫ t in (0 : ℝ)..1, g t * Real.cos (2 * Real.pi * (h : ℝ) * (x - t)) := by
  have hcos : ∀ h : ℕ, Continuous
      (fun t : ℝ => g t * Real.cos (2 * Real.pi * (h : ℝ) * (x - t))) := by
    intro h
    exact hg.mul (Real.continuous_cos.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))
  have e1 : (∫ t in (0 : ℝ)..1, fej N (x - t) * g t) =
      ∫ t in (0 : ℝ)..1, (g t + 2 * ∑ h ∈ Finset.Icc 1 (N - 1),
        (1 - (h : ℝ) / (N : ℝ)) * (g t * Real.cos (2 * Real.pi * (h : ℝ) * (x - t)))) := by
    apply intervalIntegral.integral_congr
    intro t _
    show fej N (x - t) * g t = g t + 2 * ∑ h ∈ Finset.Icc 1 (N - 1),
        (1 - (h : ℝ) / (N : ℝ)) * (g t * Real.cos (2 * Real.pi * (h : ℝ) * (x - t)))
    have e : ∀ h ∈ Finset.Icc 1 (N - 1),
        g t * ((1 - (h : ℝ) / (N : ℝ)) * Real.cos (2 * Real.pi * (h : ℝ) * (x - t))) =
          (1 - (h : ℝ) / (N : ℝ)) * (g t * Real.cos (2 * Real.pi * (h : ℝ) * (x - t))) :=
      fun h _ => mul_left_comm _ _ _
    rw [mul_comm (fej N (x - t)) (g t), fej_expand N hN (x - t), mul_add, mul_one,
      mul_left_comm, Finset.mul_sum, Finset.sum_congr rfl e]
  have hi1 : IntervalIntegrable (fun t : ℝ => g t) MeasureTheory.volume 0 1 :=
    hg.intervalIntegrable 0 1
  have hsc : Continuous (fun t : ℝ => ∑ h ∈ Finset.Icc 1 (N - 1),
      (1 - (h : ℝ) / (N : ℝ)) * (g t * Real.cos (2 * Real.pi * (h : ℝ) * (x - t)))) := by
    apply continuous_finsetSum
    intro h _
    exact continuous_const.mul (hcos h)
  have hi2 : IntervalIntegrable (fun t : ℝ => 2 * ∑ h ∈ Finset.Icc 1 (N - 1),
      (1 - (h : ℝ) / (N : ℝ)) * (g t * Real.cos (2 * Real.pi * (h : ℝ) * (x - t))))
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul hsc).intervalIntegrable 0 1
  have hsumc : ∀ h ∈ Finset.Icc 1 (N - 1), IntervalIntegrable (fun t : ℝ =>
      (1 - (h : ℝ) / (N : ℝ)) * (g t * Real.cos (2 * Real.pi * (h : ℝ) * (x - t))))
      MeasureTheory.volume 0 1 := by
    intro h _
    exact (continuous_const.mul (hcos h)).intervalIntegrable 0 1
  have hterm : ∀ h ∈ Finset.Icc 1 (N - 1),
      (∫ t in (0 : ℝ)..1, (1 - (h : ℝ) / (N : ℝ)) *
        (g t * Real.cos (2 * Real.pi * (h : ℝ) * (x - t)))) =
      (1 - (h : ℝ) / (N : ℝ)) *
        ∫ t in (0 : ℝ)..1, g t * Real.cos (2 * Real.pi * (h : ℝ) * (x - t)) := by
    intro h _
    rw [intervalIntegral.integral_const_mul]
  rw [e1, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum hsumc, Finset.sum_congr rfl hterm]

/-- One lag of a squared local model against the lag of the Fejer kernel at the fraction. -/
theorem wp_lag_le (n N q a h : ℕ) (hh1 : 1 ≤ h) (hhN : h ≤ N) (hN : 1 ≤ N) (hNn : N ≤ n)
    (x : ℝ) :
    (1 - (h : ℝ) / (N : ℝ)) *
      (∫ t in (0 : ℝ)..1, ‖mdl n q a t‖ ^ 2 * Real.cos (2 * Real.pi * (h : ℝ) * (x - t))) ≤
      cf q * (((n : ℝ) + 1) * ((1 - (h : ℝ) / (N : ℝ)) *
        Real.cos (2 * Real.pi * (h : ℝ) * (x - (a : ℝ) / (q : ℝ)))) + (N : ℝ)) := by
  have hcf0 : 0 ≤ cf q := by
    unfold cf
    positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [mdl_lag n q a h hh1 x]
  have hcast : ((n + 1 - h : ℕ) : ℝ) = (n : ℝ) + 1 - (h : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hcast]
  have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
  have hhN' : (h : ℝ) ≤ (N : ℝ) := by exact_mod_cast hhN
  have hc0 : 0 ≤ 1 - (h : ℝ) / (N : ℝ) := by
    rw [sub_nonneg, div_le_one hNpos]
    exact hhN'
  have hc1 : 1 - (h : ℝ) / (N : ℝ) ≤ 1 := by
    have h0 : 0 ≤ (h : ℝ) / (N : ℝ) := div_nonneg hh0 hNpos.le
    linarith
  have hcos1 := Real.neg_one_le_cos (2 * Real.pi * (h : ℝ) * (x - (a : ℝ) / (q : ℝ)))
  have hcos2 := Real.cos_le_one (2 * Real.pi * (h : ℝ) * (x - (a : ℝ) / (q : ℝ)))
  generalize (1 - (h : ℝ) / (N : ℝ)) = c at hc0 hc1 ⊢
  generalize Real.cos (2 * Real.pi * (h : ℝ) * (x - (a : ℝ) / (q : ℝ))) = k at hcos1 hcos2 ⊢
  have h1 : c * (cf q * ((n : ℝ) + 1 - (h : ℝ)) * k) =
      cf q * (((n : ℝ) + 1) * (c * k) - (h : ℝ) * (c * k)) := by ring
  rw [h1]
  apply mul_le_mul_of_nonneg_left _ hcf0
  have h2 : -1 ≤ c * k := by
    have h0 : 0 ≤ c * (k + 1) := mul_nonneg hc0 (by linarith)
    nlinarith
  have h3 : -(h : ℝ) ≤ (h : ℝ) * (c * k) := by
    have h0 : 0 ≤ (h : ℝ) * (c * k + 1) := mul_nonneg hh0 (by linarith)
    nlinarith
  linarith

/-- The Fejer mean of one squared local model. -/
theorem wp_peak (n N q a : ℕ) (hN : 1 ≤ N) (hNn : N ≤ n) (x : ℝ) :
    (∫ t in (0 : ℝ)..1, fej N (x - t) * ‖mdl n q a t‖ ^ 2) ≤
      cf q * (((n : ℝ) + 1) * fej N (x - (a : ℝ) / (q : ℝ)) + 2 * (N : ℝ) ^ 2) := by
  have hg : Continuous (fun t : ℝ => ‖mdl n q a t‖ ^ 2) := ((mdl_continuous n q a).norm).pow 2
  have hcf0 : 0 ≤ cf q := by
    unfold cf
    positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [wp_expand (fun t : ℝ => ‖mdl n q a t‖ ^ 2) hg N hN x]
  have hZ : (∫ t in (0 : ℝ)..1, ‖mdl n q a t‖ ^ 2) ≤ cf q * ((n : ℝ) + 1) := by
    have e : (∫ t in (0 : ℝ)..1, ‖mdl n q a t‖ ^ 2) =
        ∫ t in (0 : ℝ)..1, cf q * ‖kern n (t - (a : ℝ) / (q : ℝ))‖ ^ 2 := by
      apply intervalIntegral.integral_congr
      intro t _
      show ‖mdl n q a t‖ ^ 2 = cf q * ‖kern n (t - (a : ℝ) / (q : ℝ))‖ ^ 2
      rw [ml_mdl_sq]
      rfl
    rw [e, intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (ml_kern_sq_integral n 0 1 ((a : ℝ) / (q : ℝ)) (by norm_num) (by norm_num)) hcf0
  have hlag : ∀ h ∈ Finset.Icc 1 (N - 1),
      (1 - (h : ℝ) / (N : ℝ)) *
        (∫ t in (0 : ℝ)..1, ‖mdl n q a t‖ ^ 2 * Real.cos (2 * Real.pi * (h : ℝ) * (x - t))) ≤
      cf q * (((n : ℝ) + 1) * ((1 - (h : ℝ) / (N : ℝ)) *
        Real.cos (2 * Real.pi * (h : ℝ) * (x - (a : ℝ) / (q : ℝ)))) + (N : ℝ)) := by
    intro h hh
    rw [Finset.mem_Icc] at hh
    exact wp_lag_le n N q a h hh.1 (by omega) hN hNn x
  have hsum := Finset.sum_le_sum hlag
  have hR : (∑ h ∈ Finset.Icc 1 (N - 1), cf q * (((n : ℝ) + 1) * ((1 - (h : ℝ) / (N : ℝ)) *
        Real.cos (2 * Real.pi * (h : ℝ) * (x - (a : ℝ) / (q : ℝ)))) + (N : ℝ))) =
      cf q * (((n : ℝ) + 1) * (∑ h ∈ Finset.Icc 1 (N - 1), (1 - (h : ℝ) / (N : ℝ)) *
        Real.cos (2 * Real.pi * (h : ℝ) * (x - (a : ℝ) / (q : ℝ)))) +
          ((N - 1 : ℕ) : ℝ) * (N : ℝ)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  rw [hR] at hsum
  rw [fej_expand N hN (x - (a : ℝ) / (q : ℝ))]
  have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
  have h5 : cf q * (((N - 1 : ℕ) : ℝ) * (N : ℝ)) ≤ cf q * ((N : ℝ) ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hcf0
    nlinarith
  generalize (∑ h ∈ Finset.Icc 1 (N - 1), (1 - (h : ℝ) / (N : ℝ)) *
    Real.cos (2 * Real.pi * (h : ℝ) * (x - (a : ℝ) / (q : ℝ)))) = S at hsum ⊢
  generalize (∑ h ∈ Finset.Icc 1 (N - 1), (1 - (h : ℝ) / (N : ℝ)) *
    ∫ t in (0 : ℝ)..1, ‖mdl n q a t‖ ^ 2 * Real.cos (2 * Real.pi * (h : ℝ) * (x - t))) = T
    at hsum ⊢
  nlinarith

/-- One term of the density against the Fejer kernel; a marked term is zero. -/
theorem wp_term (n N q a : ℕ) (hN : 1 ≤ N) (hNn : N ≤ n) (x : ℝ) (p : Prop) [Decidable p] :
    (∫ t in (0 : ℝ)..1, fej N (x - t) * (if p then (0 : ℝ) else ‖mdl n q a t‖ ^ 2)) ≤
      ((n : ℝ) + 1) * (if p then (0 : ℝ) else cf q * fej N (x - (a : ℝ) / (q : ℝ))) +
        2 * (N : ℝ) ^ 2 * (if p then (0 : ℝ) else cf q) := by
  by_cases hp : p
  · have e : (fun t : ℝ => fej N (x - t) * (if p then (0 : ℝ) else ‖mdl n q a t‖ ^ 2)) =
        fun _ => (0 : ℝ) := by
      funext t
      rw [ite_eq_left hp, mul_zero]
    rw [e, intervalIntegral.integral_zero, ite_eq_left hp, ite_eq_left hp, mul_zero,
      mul_zero, add_zero]
  · have e : (fun t : ℝ => fej N (x - t) * (if p then (0 : ℝ) else ‖mdl n q a t‖ ^ 2)) =
        fun t : ℝ => fej N (x - t) * ‖mdl n q a t‖ ^ 2 := by
      funext t
      rw [ite_eq_right hp]
    rw [e, ite_eq_right hp, ite_eq_right hp]
    exact le_of_le_of_eq (wp_peak n N q a hN hNn x) (by ring)

/-- Continuity of one term. -/
theorem wp_cont (n N q a : ℕ) (x : ℝ) (p : Prop) [Decidable p] :
    Continuous (fun t : ℝ => fej N (x - t) * (if p then (0 : ℝ) else ‖mdl n q a t‖ ^ 2)) := by
  have h1 : Continuous (fun t : ℝ => fej N (x - t)) :=
    (fej_continuous N).comp (continuous_const.sub continuous_id)
  by_cases hp : p
  · have e : (fun t : ℝ => fej N (x - t) * (if p then (0 : ℝ) else ‖mdl n q a t‖ ^ 2)) =
        fun _ => (0 : ℝ) := by
      funext t
      rw [ite_eq_left hp, mul_zero]
    rw [e]
    exact continuous_const
  · have e : (fun t : ℝ => fej N (x - t) * (if p then (0 : ℝ) else ‖mdl n q a t‖ ^ 2)) =
        fun t : ℝ => fej N (x - t) * ‖mdl n q a t‖ ^ 2 := by
      funext t
      rw [ite_eq_right hp]
    rw [e]
    exact h1.mul (((mdl_continuous n q a).norm).pow 2)

/-- The Fejer mean of the density without one peak, term by term. -/
theorem wp_sum (n N q a : ℕ) (x : ℝ) (hN : 1 ≤ N) (hNn : N ≤ n) :
    (∫ t in (0 : ℝ)..1, ∑ q' ∈ Finset.Icc 1 (Nat.sqrt N), ∑ a' ∈ red q',
        fej N (x - t) * (if q' = q ∧ a' = a % q then (0 : ℝ) else ‖mdl n q' a' t‖ ^ 2)) ≤
      ((n : ℝ) + 1) * (∑ q' ∈ Finset.Icc 1 (Nat.sqrt N), ∑ a' ∈ red q',
        if q' = q ∧ a' = a % q then (0 : ℝ) else cf q' * fej N (x - (a' : ℝ) / (q' : ℝ))) +
      2 * (N : ℝ) ^ 2 * (∑ q' ∈ Finset.Icc 1 (Nat.sqrt N), ∑ a' ∈ red q',
        if q' = q ∧ a' = a % q then (0 : ℝ) else cf q') := by
  have hint1 : ∀ q' ∈ Finset.Icc 1 (Nat.sqrt N), IntervalIntegrable (fun t : ℝ =>
      ∑ a' ∈ red q',
        fej N (x - t) * (if q' = q ∧ a' = a % q then (0 : ℝ) else ‖mdl n q' a' t‖ ^ 2))
      MeasureTheory.volume 0 1 := by
    intro q' _
    exact (continuous_finsetSum _ (fun a' _ => wp_cont n N q' a' x _)).intervalIntegrable 0 1
  have hint2 : ∀ q' : ℕ, ∀ a' ∈ red q', IntervalIntegrable (fun t : ℝ =>
      fej N (x - t) * (if q' = q ∧ a' = a % q then (0 : ℝ) else ‖mdl n q' a' t‖ ^ 2))
      MeasureTheory.volume 0 1 := by
    intro q' a' _
    exact (wp_cont n N q' a' x _).intervalIntegrable 0 1
  rw [intervalIntegral.integral_finsetSum hint1, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q' _
  rw [intervalIntegral.integral_finsetSum (hint2 q'), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a' _
  exact wp_term n N q' a' hN hNn x _

/-- The residue of the Dirichlet fraction gives the same local model. -/
theorem wp_mod (n q a : ℕ) (haq : a ≤ q) (hcop : a.Coprime q) (t : ℝ) :
    mdl n q (a % q) t = mdl n q a t := by
  rcases Nat.lt_or_ge a q with h | h
  · rw [Nat.mod_eq_of_lt h]
  · have haq' : a = q := le_antisymm haq h
    subst haq'
    have h1 : a = 1 := (Nat.coprime_self a).mp hcop
    subst h1
    unfold mdl
    have e0 : ((1 % 1 : ℕ) : ℝ) = 0 := by norm_num
    have e1 : t - ((1 % 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) =
        t - ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) + 1 := by
      rw [e0]
      norm_num
    rw [e1, le_kern_periodic]

theorem wp_mod_mem (q a : ℕ) (hq : 1 ≤ q) (haq : a ≤ q) (hcop : a.Coprime q) :
    a % q ∈ red q := by
  rw [red_mem]
  refine ⟨Nat.mod_lt a (by omega), ?_⟩
  rcases Nat.lt_or_ge a q with h | h
  · rw [Nat.mod_eq_of_lt h]
    exact hcop
  · have haq' : a = q := le_antisymm haq h
    subst haq'
    have h1 : a = 1 := (Nat.coprime_self a).mp hcop
    subst h1
    exact Nat.coprime_one_right _

/-- A double sum with one marked index. -/
theorem wp_pick (M q r : ℕ) (hq : q ∈ Finset.Icc 1 M) (hr : r ∈ red q) (F : ℕ → ℕ → ℝ) :
    (∑ q' ∈ Finset.Icc 1 M, ∑ a' ∈ red q', if q' = q ∧ a' = r then F q' a' else 0) =
      F q r := by
  have h1 : ∀ q' ∈ Finset.Icc 1 M,
      (∑ a' ∈ red q', if q' = q ∧ a' = r then F q' a' else 0) =
        if q' = q then F q r else 0 := by
    intro q' _
    by_cases hqq : q' = q
    · subst hqq
      rw [ite_eq_left (rfl : q' = q')]
      have h2 : ∀ a' ∈ red q', (if q' = q' ∧ a' = r then F q' a' else 0) =
          if a' = r then F q' a' else 0 := by
        intro a' _
        by_cases har : a' = r
        · rw [ite_eq_left har, ite_eq_left ⟨rfl, har⟩]
        · rw [ite_eq_right har, ite_eq_right (fun h => har h.2)]
      rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq', ite_eq_left hr]
    · rw [ite_eq_right hqq]
      apply Finset.sum_eq_zero
      intro a' _
      exact ite_eq_right (fun h => hqq h.1)
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq', ite_eq_left hq]

/-- The model density without the peak of the Dirichlet fraction. -/
theorem wp_split (n M q a : ℕ) (hq : 1 ≤ q) (hqM : q ≤ M) (haq : a ≤ q) (hcop : a.Coprime q)
    (t : ℝ) :
    Mden n M t - ‖mdl n q a t‖ ^ 2 =
      ∑ q' ∈ Finset.Icc 1 M, ∑ a' ∈ red q',
        if q' = q ∧ a' = a % q then (0 : ℝ) else ‖mdl n q' a' t‖ ^ 2 := by
  have hpick : (∑ q' ∈ Finset.Icc 1 M, ∑ a' ∈ red q',
      if q' = q ∧ a' = a % q then ‖mdl n q' a' t‖ ^ 2 else 0) = ‖mdl n q (a % q) t‖ ^ 2 :=
    wp_pick M q (a % q) (Finset.mem_Icc.mpr ⟨hq, hqM⟩) (wp_mod_mem q a hq haq hcop)
      (fun q' a' => ‖mdl n q' a' t‖ ^ 2)
  have hterm : ∀ q' ∈ Finset.Icc 1 M, ∀ a' ∈ red q', ‖mdl n q' a' t‖ ^ 2 =
      (if q' = q ∧ a' = a % q then (0 : ℝ) else ‖mdl n q' a' t‖ ^ 2) +
        (if q' = q ∧ a' = a % q then ‖mdl n q' a' t‖ ^ 2 else 0) := by
    intro q' _ a' _
    split_ifs
    · rw [zero_add]
    · rw [add_zero]
  have hM : Mden n M t = (∑ q' ∈ Finset.Icc 1 M, ∑ a' ∈ red q',
        if q' = q ∧ a' = a % q then (0 : ℝ) else ‖mdl n q' a' t‖ ^ 2) +
      ∑ q' ∈ Finset.Icc 1 M, ∑ a' ∈ red q',
        if q' = q ∧ a' = a % q then ‖mdl n q' a' t‖ ^ 2 else 0 := by
    unfold Mden
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q' hq'
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (hterm q' hq')
  rw [hM, hpick, wp_mod n q a haq hcop t]
  ring

/-- The weights of all fractions with denominators up to `M`. -/
theorem wp_count (M q r : ℕ) :
    (∑ q' ∈ Finset.Icc 1 M, ∑ a' ∈ red q', if q' = q ∧ a' = r then (0 : ℝ) else cf q') ≤
      (M : ℝ) := by
  have h1 : ∀ q' ∈ Finset.Icc 1 M,
      (∑ a' ∈ red q', if q' = q ∧ a' = r then (0 : ℝ) else cf q') ≤ 1 := by
    intro q' hq'
    rw [Finset.mem_Icc] at hq'
    have hcf0 : 0 ≤ cf q' := by
      unfold cf
      positivity
    have h2 : (∑ a' ∈ red q', if q' = q ∧ a' = r then (0 : ℝ) else cf q') ≤
        ∑ a' ∈ red q', cf q' := by
      apply Finset.sum_le_sum
      intro a' _
      split_ifs
      · exact hcf0
      · exact le_refl _
    refine le_trans h2 ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (red q').card = q'.totient := by
      unfold red
      rw [Nat.totient_eq_card_coprime]
      congr 1
      apply Finset.filter_congr
      intro a' _
      exact Nat.coprime_comm
    rw [hcard]
    unfold cf
    have hφ : (1 : ℝ) ≤ ((q'.totient : ℕ) : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hq'.1
    have hμ : ((ArithmeticFunction.moebius q' : ℤ) : ℝ) ^ 2 ≤ 1 := by
      have h := ArithmeticFunction.abs_moebius_le_one (n := q')
      have h' : |((ArithmeticFunction.moebius q' : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast h
      exact (sq_le_one_iff_abs_le_one _).mpr h'
    rw [← mul_div_assoc, div_le_one (by positivity)]
    have h3 : ((q'.totient : ℕ) : ℝ) * ((ArithmeticFunction.moebius q' : ℤ) : ℝ) ^ 2 ≤
        ((q'.totient : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hμ (by linarith)
    nlinarith
  calc (∑ q' ∈ Finset.Icc 1 M, ∑ a' ∈ red q', if q' = q ∧ a' = r then (0 : ℝ) else cf q')
      ≤ ∑ q' ∈ Finset.Icc 1 M, (1 : ℝ) := Finset.sum_le_sum h1
    _ = (M : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.add_sub_cancel]

/-- The final real arithmetic. -/
theorem wp_arith (C1 nr Nr s l m FF CC : ℝ) (hC1 : 0 < C1) (hn : 1 ≤ nr)
    (hNn : Nr ^ 2 ≤ nr) (hs : 0 ≤ s) (hl : 1 ≤ l) (hm0 : 0 ≤ m) (hml : m ≤ l)
    (hFF : FF ≤ C1 * s * m ^ 2) (hCC : CC ≤ s) :
    (nr + 1) * FF + 2 * Nr ^ 2 * CC ≤ (2 * C1 + 2) * nr * s * l ^ 2 := by
  have hm2 : m ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ hm0 hml 2
  have hl2 : 1 ≤ l ^ 2 := by nlinarith
  have hCs : 0 ≤ C1 * s := mul_nonneg hC1.le hs
  have h1 : FF ≤ C1 * s * l ^ 2 := le_trans hFF (mul_le_mul_of_nonneg_left hm2 hCs)
  have hCsl : 0 ≤ C1 * s * l ^ 2 := mul_nonneg hCs (by positivity)
  have h2 : (nr + 1) * FF ≤ (2 * nr) * (C1 * s * l ^ 2) := by
    have h3 : (nr + 1) * FF ≤ (nr + 1) * (C1 * s * l ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h4 : (nr + 1) * (C1 * s * l ^ 2) ≤ (2 * nr) * (C1 * s * l ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hCsl
    linarith
  have hN2 : 0 ≤ 2 * Nr ^ 2 := by positivity
  have h5 : 2 * Nr ^ 2 * CC ≤ 2 * Nr ^ 2 * s := mul_le_mul_of_nonneg_left hCC hN2
  have h6 : 2 * Nr ^ 2 * s ≤ 2 * nr * s := by
    have h7 : 2 * Nr ^ 2 ≤ 2 * nr := by linarith
    exact mul_le_mul_of_nonneg_right h7 hs
  have h8 : 2 * nr * s ≤ 2 * nr * s * l ^ 2 := by
    have h9 : 0 ≤ 2 * nr * s := by positivity
    nlinarith
  nlinarith

/-- The Fejer mean at `x` of the model density without the peak of the Dirichlet fraction. -/
theorem win_peaks : ∃ C : ℝ, 0 < C ∧ ∀ (n N q a : ℕ) (x : ℝ), 2 ≤ n → 4 ≤ N → N ^ 2 ≤ n →
    1 ≤ q → q ≤ Nat.sqrt N → a ≤ q → a.Coprime q →
    |x - (a : ℝ) / (q : ℝ)| ≤ 1 / ((((Nat.sqrt N : ℕ) : ℝ) + 1) * (q : ℝ)) →
    0 ≤ (∫ t in (0 : ℝ)..1, fej N (x - t) * (Mden n (Nat.sqrt N) t - ‖mdl n q a t‖ ^ 2)) ∧
    (∫ t in (0 : ℝ)..1, fej N (x - t) * (Mden n (Nat.sqrt N) t - ‖mdl n q a t‖ ^ 2)) ≤
      C * (n : ℝ) * Real.sqrt (N : ℝ) * Real.log (n : ℝ) ^ 2 := by
  obtain ⟨C1, hC1, hF⟩ := farey_fejer
  refine ⟨2 * C1 + 2, by linarith, ?_⟩
  intro n N q a x _hn hN hNn hq hqM haq hcop hx
  have hN1 : 1 ≤ N := by omega
  have hNle : N ≤ n := le_trans (Nat.le_self_pow (by norm_num) N) hNn
  have hFF := hF N q a x hN hq hqM haq hcop hx
  have e1 : (∫ t in (0 : ℝ)..1,
        fej N (x - t) * (Mden n (Nat.sqrt N) t - ‖mdl n q a t‖ ^ 2)) =
      ∫ t in (0 : ℝ)..1, ∑ q' ∈ Finset.Icc 1 (Nat.sqrt N), ∑ a' ∈ red q',
        fej N (x - t) * (if q' = q ∧ a' = a % q then (0 : ℝ) else ‖mdl n q' a' t‖ ^ 2) := by
    apply intervalIntegral.integral_congr
    intro t _
    show fej N (x - t) * (Mden n (Nat.sqrt N) t - ‖mdl n q a t‖ ^ 2) =
      ∑ q' ∈ Finset.Icc 1 (Nat.sqrt N), ∑ a' ∈ red q',
        fej N (x - t) * (if q' = q ∧ a' = a % q then (0 : ℝ) else ‖mdl n q' a' t‖ ^ 2)
    rw [wp_split n (Nat.sqrt N) q a hq hqM haq hcop t, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q' _
    rw [Finset.mul_sum]
  rw [e1]
  constructor
  · apply intervalIntegral.integral_nonneg (by norm_num)
    intro t _
    apply Finset.sum_nonneg
    intro q' _
    apply Finset.sum_nonneg
    intro a' _
    apply mul_nonneg (fej_nonneg N _)
    split_ifs
    · exact le_refl _
    · positivity
  · refine le_trans (wp_sum n N q a x hN1 hNle) ?_
    have hCC := wp_count (Nat.sqrt N) q (a % q)
    have hM : ((Nat.sqrt N : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := Real.nat_sqrt_le_real_sqrt
    have hNr4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hNnr : (N : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hNn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by nlinarith
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have h0 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h0, Real.log_pow]
      norm_num
    have hlogN : 1 ≤ Real.log (N : ℝ) := by
      have h0 : Real.log 4 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hNr4
      linarith
    have hlogn : 2 * Real.log (N : ℝ) ≤ Real.log (n : ℝ) := by
      have h0 : Real.log ((N : ℝ) ^ 2) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by positivity) hNnr
      rw [Real.log_pow] at h0
      norm_num at h0
      exact h0
    exact wp_arith C1 (n : ℝ) (N : ℝ) (Real.sqrt (N : ℝ)) (Real.log (n : ℝ))
      (Real.log (N : ℝ) + 1) _ _ hC1 hn1 hNnr (Real.sqrt_nonneg _) (by linarith)
      (by linarith) (by linarith) hFF (le_trans hCC hM)

end
end ShortLagC

namespace ShortLagC
noncomputable section
open LongLag0b

/-- Difference of two squares against the difference of the bases. -/
theorem sb_sq_diff (u v e : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (he : 0 ≤ e) (h : |u - v| ≤ e) :
    |u ^ 2 - v ^ 2| ≤ e ^ 2 + 2 * v * e := by
  have h' := abs_le.mp h
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ e - (v - u)) (by linarith : (0 : ℝ) ≤ v + u),
      mul_nonneg he (by linarith : (0 : ℝ) ≤ v + e - u)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ v + e - u)
      (by linarith : (0 : ℝ) ≤ v + e + u)]

/-- The integrand between the two combinations of the three window integrands. -/
theorem sb_pt (F u v e D : ℝ) (hF : 0 ≤ F) (hu : 0 ≤ u) (hv : 0 ≤ v) (he : 0 ≤ e)
    (h : |u - v| ≤ e) :
    (u ^ 2 - D) * F ≤ F * e ^ 2 + 2 * (F * (v * e)) - F * (D - v ^ 2) ∧
    -(F * e ^ 2 + 2 * (F * (v * e))) - F * (D - v ^ 2) ≤ (u ^ 2 - D) * F := by
  have h1 := abs_le.mp (sb_sq_diff u v e hu hv he h)
  have h2 := mul_le_mul_of_nonneg_left h1.2 hF
  have h3 := mul_le_mul_of_nonneg_left h1.1 hF
  constructor
  · nlinarith
  · nlinarith

/-- A reduced fraction of Dirichlet quality for every point of the closed unit interval. -/
theorem sb_frac (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (M : ℕ) (hM : 1 ≤ M) :
    ∃ q a : ℕ, 1 ≤ q ∧ q ≤ M ∧ a ≤ q ∧ a.Coprime q ∧
      |x - (a : ℝ) / (q : ℝ)| ≤ 1 / (((M : ℝ) + 1) * (q : ℝ)) := by
  have hpos : (0 : ℝ) ≤ 1 / (((M : ℝ) + 1) * ((1 : ℕ) : ℝ)) := by positivity
  rcases eq_or_lt_of_le hx.1 with h0 | h0
  · refine ⟨1, 0, le_refl 1, hM, Nat.zero_le 1, Nat.coprime_one_right 0, ?_⟩
    have e : x - ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 0 := by
      rw [← h0]
      norm_num
    rw [e, abs_zero]
    exact hpos
  rcases eq_or_lt_of_le hx.2 with h1 | h1
  · refine ⟨1, 1, le_refl 1, hM, le_refl 1, Nat.coprime_one_right 1, ?_⟩
    have e : x - ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 0 := by
      rw [h1]
      norm_num
    rw [e, abs_zero]
    exact hpos
  · exact ctr_rat x h0 h1 M hM

/-- Sizes of the Fejer order and of the Dirichlet order for large `n`. -/
theorem sb_sizes (n : ℕ) (hn : 5000 ^ 4 ≤ n) :
    10000 ≤ NN n ∧ NN n ^ 2 ≤ n ∧ 3 ≤ n ∧ 1 ≤ Rr n := by
  have h1 : 5000 ^ 2 ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt']
    have e : ((5000 : ℕ) ^ 2) ^ 2 = 5000 ^ 4 := by norm_num
    rw [e]
    exact hn
  have h2 : 5000 ≤ HH n := by
    unfold HH
    rw [Nat.le_sqrt']
    exact h1
  have h3 : HH n ^ 2 ≤ Nat.sqrt n := Nat.sqrt_le' _
  have h4 : Nat.sqrt n ^ 2 ≤ n := Nat.sqrt_le' n
  have h5 : NN n = 2 * HH n := rfl
  have h6 : NN n ^ 2 = 4 * HH n ^ 2 := by
    rw [h5]
    ring
  have h7 : (4 : ℕ) ≤ Nat.sqrt n := le_trans (by norm_num) h1
  have h8 : 4 * Nat.sqrt n ≤ Nat.sqrt n ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ h7
  have h9 : (3 : ℕ) ≤ 5000 ^ 4 := by norm_num
  refine ⟨by omega, ?_, le_trans h9 hn, ?_⟩
  · calc NN n ^ 2 = 4 * HH n ^ 2 := h6
      _ ≤ 4 * Nat.sqrt n := Nat.mul_le_mul_left 4 h3
      _ ≤ Nat.sqrt n ^ 2 := h8
      _ ≤ n := h4
  · unfold Rr
    rw [Nat.le_sqrt']
    have e : (1 : ℕ) ^ 2 = 1 := by norm_num
    rw [e]
    omega

/-- The Fejer mean of the density difference from the three window integrals. -/
theorem sb_core (n Rt N q a : ℕ) (x B1 B2 B3 : ℝ)
    (e1 : (∫ t in (0 : ℝ)..1, fej N (x - t) * ‖spec n w t - mdl n q a t‖ ^ 2) ≤ B1)
    (e2 : (∫ t in (0 : ℝ)..1, fej N (x - t) *
      (‖mdl n q a t‖ * ‖spec n w t - mdl n q a t‖)) ≤ B2)
    (e3 : 0 ≤ (∫ t in (0 : ℝ)..1, fej N (x - t) * (Mden n Rt t - ‖mdl n q a t‖ ^ 2)))
    (e4 : (∫ t in (0 : ℝ)..1, fej N (x - t) * (Mden n Rt t - ‖mdl n q a t‖ ^ 2)) ≤ B3) :
    |∫ t in (0 : ℝ)..1, Fd n Rt t * fej N (x - t)| ≤ B1 + 2 * B2 + B3 := by
  have cK : Continuous (fun t : ℝ => fej N (x - t)) :=
    (fej_continuous N).comp (continuous_const.sub continuous_id)
  have cS : Continuous (fun t : ℝ => spec n w t) := spec_continuous n w
  have cm : Continuous (fun t : ℝ => mdl n q a t) := mdl_continuous n q a
  have cE : Continuous (fun t : ℝ => ‖spec n w t - mdl n q a t‖) := (cS.sub cm).norm
  have c1 : Continuous (fun t : ℝ => fej N (x - t) * ‖spec n w t - mdl n q a t‖ ^ 2) :=
    cK.mul (cE.pow 2)
  have c2 : Continuous (fun t : ℝ => fej N (x - t) *
      (‖mdl n q a t‖ * ‖spec n w t - mdl n q a t‖)) := cK.mul (cm.norm.mul cE)
  have c3 : Continuous (fun t : ℝ => fej N (x - t) * (Mden n Rt t - ‖mdl n q a t‖ ^ 2)) :=
    cK.mul ((Mden_continuous n Rt).sub (cm.norm.pow 2))
  have cg : Continuous (fun t : ℝ => Fd n Rt t * fej N (x - t)) :=
    (Fd_continuous n Rt).mul cK
  have hpt : ∀ t : ℝ,
      Fd n Rt t * fej N (x - t) ≤ fej N (x - t) * ‖spec n w t - mdl n q a t‖ ^ 2 +
        2 * (fej N (x - t) * (‖mdl n q a t‖ * ‖spec n w t - mdl n q a t‖)) -
        fej N (x - t) * (Mden n Rt t - ‖mdl n q a t‖ ^ 2) ∧
      -(fej N (x - t) * ‖spec n w t - mdl n q a t‖ ^ 2 +
        2 * (fej N (x - t) * (‖mdl n q a t‖ * ‖spec n w t - mdl n q a t‖))) -
        fej N (x - t) * (Mden n Rt t - ‖mdl n q a t‖ ^ 2) ≤ Fd n Rt t * fej N (x - t) := by
    intro t
    exact sb_pt (fej N (x - t)) ‖spec n w t‖ ‖mdl n q a t‖ ‖spec n w t - mdl n q a t‖
      (Mden n Rt t) (fej_nonneg N (x - t)) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (abs_norm_sub_norm_le _ _)
  have i1 : IntervalIntegrable
      (fun t : ℝ => fej N (x - t) * ‖spec n w t - mdl n q a t‖ ^ 2) MeasureTheory.volume 0 1 :=
    c1.intervalIntegrable 0 1
  have i2 : IntervalIntegrable (fun t : ℝ => 2 * (fej N (x - t) *
      (‖mdl n q a t‖ * ‖spec n w t - mdl n q a t‖))) MeasureTheory.volume 0 1 :=
    (continuous_const.mul c2).intervalIntegrable 0 1
  have i3 : IntervalIntegrable
      (fun t : ℝ => fej N (x - t) * (Mden n Rt t - ‖mdl n q a t‖ ^ 2))
      MeasureTheory.volume 0 1 := c3.intervalIntegrable 0 1
  have ig : IntervalIntegrable (fun t : ℝ => Fd n Rt t * fej N (x - t))
      MeasureTheory.volume 0 1 := cg.intervalIntegrable 0 1
  have i12 : IntervalIntegrable (fun t : ℝ => fej N (x - t) * ‖spec n w t - mdl n q a t‖ ^ 2 +
      2 * (fej N (x - t) * (‖mdl n q a t‖ * ‖spec n w t - mdl n q a t‖)))
      MeasureTheory.volume 0 1 := i1.add i2
  have l12 : (∫ t in (0 : ℝ)..1, (fej N (x - t) * ‖spec n w t - mdl n q a t‖ ^ 2 +
      2 * (fej N (x - t) * (‖mdl n q a t‖ * ‖spec n w t - mdl n q a t‖)))) =
      (∫ t in (0 : ℝ)..1, fej N (x - t) * ‖spec n w t - mdl n q a t‖ ^ 2) +
        2 * ∫ t in (0 : ℝ)..1, fej N (x - t) *
          (‖mdl n q a t‖ * ‖spec n w t - mdl n q a t‖) := by
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul]
  have hup : (∫ t in (0 : ℝ)..1, Fd n Rt t * fej N (x - t)) ≤
      (∫ t in (0 : ℝ)..1, fej N (x - t) * ‖spec n w t - mdl n q a t‖ ^ 2) +
        2 * (∫ t in (0 : ℝ)..1, fej N (x - t) *
          (‖mdl n q a t‖ * ‖spec n w t - mdl n q a t‖)) -
        ∫ t in (0 : ℝ)..1, fej N (x - t) * (Mden n Rt t - ‖mdl n q a t‖ ^ 2) := by
    rw [← l12, ← intervalIntegral.integral_sub i12 i3]
    exact intervalIntegral.integral_mono_on (by norm_num) ig (i12.sub i3)
      (fun t _ => (hpt t).1)
  have i12n : IntervalIntegrable
      (fun t : ℝ => -(fej N (x - t) * ‖spec n w t - mdl n q a t‖ ^ 2 +
      2 * (fej N (x - t) * (‖mdl n q a t‖ * ‖spec n w t - mdl n q a t‖))))
      MeasureTheory.volume 0 1 := i12.neg
  have hdn : -((∫ t in (0 : ℝ)..1, fej N (x - t) * ‖spec n w t - mdl n q a t‖ ^ 2) +
        2 * (∫ t in (0 : ℝ)..1, fej N (x - t) *
          (‖mdl n q a t‖ * ‖spec n w t - mdl n q a t‖))) -
        (∫ t in (0 : ℝ)..1, fej N (x - t) * (Mden n Rt t - ‖mdl n q a t‖ ^ 2)) ≤
      ∫ t in (0 : ℝ)..1, Fd n Rt t * fej N (x - t) := by
    rw [← l12, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_sub i12n i3]
    exact intervalIntegral.integral_mono_on (by norm_num) (i12n.sub i3) ig
      (fun t _ => (hpt t).2)
  rw [abs_le]
  constructor
  · linarith
  · linarith

/-- GRH: the Fejer mean of the density difference is at most `n sqrt N log^4 n` at every point. -/
theorem sup_bound : ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ n ≥ N0, ∀ x ∈ Set.Icc (0 : ℝ) 1,
    |∫ t in (0 : ℝ)..1, Fd n (Rr n) t * fej (NN n) (x - t)| ≤
      C * (n : ℝ) * Real.sqrt ((NN n : ℕ) : ℝ) * Real.log (n : ℝ) ^ 4 := by
  obtain ⟨C1, hC1, N1, h1⟩ := win_energy
  obtain ⟨C2, hC2, N2, h2⟩ := win_cross
  obtain ⟨C3, hC3, h3⟩ := win_peaks
  refine ⟨C1 + 2 * C2 + C3, by positivity, max (max N1 N2) (5000 ^ 4), ?_⟩
  intro n hn x hx
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : 5000 ^ 4 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hN, hNsq, hn3', hR⟩ := sb_sizes n hn3
  obtain ⟨q, a, hq1, hqR, haq, hcop, hxa⟩ := sb_frac x hx (Rr n) hR
  have e1 := h1 n hn1 (NN n) q a x hN hNsq hq1 hqR haq hcop hxa
  have e2 := h2 n hn2 (NN n) q a x hN hNsq hq1 hqR haq hcop
  have e3 := h3 n (NN n) q a x (by omega) (by omega) hNsq hq1 hqR haq hcop hxa
  have hcore := sb_core n (Rr n) (NN n) q a x _ _ _ e1 e2 e3.1 e3.2
  -- the logarithm is at least one
  have hlog : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3'
    have he : Real.exp 1 ≤ (n : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    have h := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at h
  have hsq : Real.log (n : ℝ) ^ 2 ≤ Real.log (n : ℝ) ^ 4 :=
    pow_le_pow_right₀ hlog (by norm_num)
  have hA : (0 : ℝ) ≤ C3 * (n : ℝ) * Real.sqrt ((NN n : ℕ) : ℝ) := by positivity
  have h4 := mul_le_mul_of_nonneg_left hsq hA
  have e : (C1 + 2 * C2 + C3) * (n : ℝ) * Real.sqrt ((NN n : ℕ) : ℝ) * Real.log (n : ℝ) ^ 4 =
      C1 * (n : ℝ) * Real.sqrt ((NN n : ℕ) : ℝ) * Real.log (n : ℝ) ^ 4 +
      2 * (C2 * (n : ℝ) * Real.sqrt ((NN n : ℕ) : ℝ) * Real.log (n : ℝ) ^ 4) +
      C3 * (n : ℝ) * Real.sqrt ((NN n : ℕ) : ℝ) * Real.log (n : ℝ) ^ 4 := by ring
  rw [e]
  linarith

end
end ShortLagC

namespace ShortLagC
noncomputable section
open LongLag0b

/-- The final real arithmetic of the variance bound: the uniform bound of the Fejer mean
times the mass of the density difference. -/
theorem va_arith (C n s l I k r : ℝ) (hC : 0 < C) (hn : 1 ≤ n) (hs : 0 ≤ s) (hl : 1 ≤ l)
    (hk0 : 0 ≤ k) (hk : k ≤ 2 * l) (hr0 : 0 ≤ r) (hr : r ≤ l)
    (hI : I ≤ (n + 1) * (l ^ 2 + (k + 1) * (1 + r))) :
    (C * n * s * l ^ 4) * I ≤ 14 * C * n ^ 2 * s * l ^ 6 := by
  have hn0 : 0 < n := by linarith
  have hl0 : 0 < l := by linarith
  have h1 : (k + 1) * (1 + r) ≤ (2 * l + 1) * (1 + l) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h2 : l ^ 2 + (k + 1) * (1 + r) ≤ 7 * l ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * l + 1) (by linarith : (0 : ℝ) ≤ l - 1)]
  have h0 : 0 ≤ l ^ 2 + (k + 1) * (1 + r) := by
    have ha : 0 ≤ (k + 1) * (1 + r) := mul_nonneg (by linarith) (by linarith)
    have hb : 0 ≤ l ^ 2 := sq_nonneg l
    linarith
  have h3 : (n + 1) * (l ^ 2 + (k + 1) * (1 + r)) ≤ (2 * n) * (7 * l ^ 2) :=
    mul_le_mul (by linarith) h2 h0 (by linarith)
  have h4 : 0 ≤ C * n * s * l ^ 4 := by positivity
  calc (C * n * s * l ^ 4) * I ≤ (C * n * s * l ^ 4) * ((2 * n) * (7 * l ^ 2)) :=
        mul_le_mul_of_nonneg_left (le_trans hI h3) h4
    _ = 14 * C * n ^ 2 * s * l ^ 6 := by ring

/-- The binary logarithm of a number below `n` against the natural logarithm of `n`. -/
theorem va_natlog (m n : ℕ) (hm : m ≤ n) (hn : 1 ≤ n) :
    ((Nat.log 2 m : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have h1 : Nat.log 2 m ≤ Nat.log 2 n := Nat.log_mono_right hm
  have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h3 : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast h2
  have h4 : Real.log ((2 : ℝ) ^ Nat.log 2 n) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) h3
  rw [Real.log_pow] at h4
  have h5 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h
    linarith
  have h6 : ((Nat.log 2 m : ℕ) : ℝ) ≤ ((Nat.log 2 n : ℕ) : ℝ) := by exact_mod_cast h1
  have h7 : (0 : ℝ) ≤ ((Nat.log 2 n : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_nonneg h7 (sub_nonneg.mpr h5)]

/-- Sizes for `n` at least sixteen. -/
theorem va_sizes (n : ℕ) (hn : 16 ≤ n) :
    1 ≤ HH n ∧ 1 ≤ NN n ∧ 1 ≤ Rr n ∧ Rr n ≤ n := by
  have h1 : 4 ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt]
    omega
  have h2 : 2 ≤ HH n := by
    unfold HH
    rw [Nat.le_sqrt]
    omega
  have h3 : NN n = 2 * HH n := rfl
  have h4 : Rr n ≤ NN n := Nat.sqrt_le_self _
  have h5 : HH n ≤ Nat.sqrt n := Nat.sqrt_le_self _
  have h6 : Nat.sqrt n ^ 2 ≤ n := Nat.sqrt_le' n
  have h7 : 2 * Nat.sqrt n ≤ Nat.sqrt n ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have h8 : 1 ≤ Rr n := by
    unfold Rr
    rw [Nat.le_sqrt]
    omega
  refine ⟨by omega, by omega, h8, by omega⟩

/-- The inner Fejer mean is continuous in the outer variable: it is a cosine polynomial. -/
theorem va_cont (n Rt N : ℕ) (hN : 1 ≤ N) :
    Continuous (fun x : ℝ => ∫ t in (0 : ℝ)..1, Fd n Rt t * fej N (x - t)) := by
  have e : (fun x : ℝ => ∫ t in (0 : ℝ)..1, Fd n Rt t * fej N (x - t)) =
      fun x : ℝ => (∫ t in (0 : ℝ)..1, Fd n Rt t) +
        2 * ∑ h ∈ Finset.Icc 1 (N - 1), (1 - (h : ℝ) / (N : ℝ)) *
          (ER n Rt h * Real.cos (2 * Real.pi * (h : ℝ) * x)) :=
    funext (fun x => conv_expand n Rt N hN x)
  rw [e]
  have hc : ∀ h ∈ Finset.Icc 1 (N - 1), Continuous (fun x : ℝ => (1 - (h : ℝ) / (N : ℝ)) *
      (ER n Rt h * Real.cos (2 * Real.pi * (h : ℝ) * x))) := by
    intro h _
    exact continuous_const.mul (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  have hs : Continuous (fun x : ℝ => ∑ h ∈ Finset.Icc 1 (N - 1), (1 - (h : ℝ) / (N : ℝ)) *
      (ER n Rt h * Real.cos (2 * Real.pi * (h : ℝ) * x))) := continuous_finsetSum _ hc
  exact continuous_const.add (continuous_const.mul hs)

/-- The outer integral against a uniform bound of the inner Fejer mean. -/
theorem va_outer (n Rt N : ℕ) (Bd : ℝ) (hN : 1 ≤ N)
    (hG : ∀ x ∈ Set.Icc (0 : ℝ) 1, |∫ t in (0 : ℝ)..1, Fd n Rt t * fej N (x - t)| ≤ Bd) :
    (∫ x in (0 : ℝ)..1, Fd n Rt x * (∫ t in (0 : ℝ)..1, Fd n Rt t * fej N (x - t))) ≤
      Bd * ∫ t in (0 : ℝ)..1, |Fd n Rt t| := by
  have cG := va_cont n Rt N hN
  have cF : Continuous (fun x : ℝ => Fd n Rt x) := Fd_continuous n Rt
  have i1 : IntervalIntegrable
      (fun x : ℝ => Fd n Rt x * (∫ t in (0 : ℝ)..1, Fd n Rt t * fej N (x - t)))
      MeasureTheory.volume 0 1 := (cF.mul cG).intervalIntegrable 0 1
  have i2 : IntervalIntegrable (fun x : ℝ => Bd * |Fd n Rt x|) MeasureTheory.volume 0 1 :=
    (continuous_const.mul cF.abs).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num) i1 i2
  intro x hx
  have h1 := hG x hx
  have h2 : Fd n Rt x * (∫ t in (0 : ℝ)..1, Fd n Rt t * fej N (x - t)) ≤
      |Fd n Rt x| * |∫ t in (0 : ℝ)..1, Fd n Rt t * fej N (x - t)| := by
    rw [← abs_mul]
    exact le_abs_self _
  have h3 : |Fd n Rt x| * |∫ t in (0 : ℝ)..1, Fd n Rt t * fej N (x - t)| ≤
      |Fd n Rt x| * Bd := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  calc Fd n Rt x * (∫ t in (0 : ℝ)..1, Fd n Rt t * fej N (x - t))
      ≤ |Fd n Rt x| * |∫ t in (0 : ℝ)..1, Fd n Rt t * fej N (x - t)| := h2
    _ ≤ |Fd n Rt x| * Bd := h3
    _ = Bd * |Fd n Rt x| := mul_comm _ _

/-- GRH: the lag variance against the Ramanujan model, exponent one half of the lag range. -/
theorem variance : ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ n ≥ N0,
    (∑ h ∈ Finset.Icc 1 (HH n), ER n (Rr n) h ^ 2) ≤
      C * (n : ℝ) ^ 2 * Real.sqrt ((NN n : ℕ) : ℝ) * Real.log (n : ℝ) ^ 6 := by
  obtain ⟨C, hC, N0, hsb⟩ := sup_bound
  refine ⟨14 * C, by positivity, max N0 16, ?_⟩
  intro n hn
  have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hH, hNN, hR, hRn⟩ := va_sizes n hn16
  have hdual : (∑ h ∈ Finset.Icc 1 (HH n), ER n (Rr n) h ^ 2) ≤
      ∫ x in (0 : ℝ)..1, Fd n (Rr n) x *
        (∫ t in (0 : ℝ)..1, Fd n (Rr n) t * fej (NN n) (x - t)) :=
    variance_dual n (Rr n) (HH n) hH
  have hout := va_outer n (Rr n) (NN n) _ hNN (hsb n hn0)
  have hl1 := fd_l1 n (Rr n) (by omega) hR
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hn' : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have he : Real.exp 1 ≤ (n : ℝ) := by
      have h := Real.exp_one_lt_d9
      norm_num at h
      linarith
    have h := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at h
  have hRr1 : (1 : ℝ) ≤ ((Rr n : ℕ) : ℝ) := by exact_mod_cast hR
  have hRrn : ((Rr n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hRn
  have hr0 : 0 ≤ Real.log ((Rr n : ℕ) : ℝ) := Real.log_nonneg hRr1
  have hr : Real.log ((Rr n : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by linarith) hRrn
  have hk := va_natlog (Rr n) n hRn (by omega)
  have hfin := va_arith C (n : ℝ) (Real.sqrt ((NN n : ℕ) : ℝ)) (Real.log (n : ℝ))
    (∫ t in (0 : ℝ)..1, |Fd n (Rr n) t|) ((Nat.log 2 (Rr n) : ℕ) : ℝ)
    (Real.log ((Rr n : ℕ) : ℝ)) hC hnR (Real.sqrt_nonneg _) hlog (Nat.cast_nonneg _) hk hr0 hr
    hl1
  exact le_trans hdual (le_trans hout hfin)

end
end ShortLagC

namespace ShortLagC
noncomputable section
open Conjectures.Cuts.Task588ec683a63e78fb23171be6_aux

/-- A cosine with a nonzero integer frequency has mean zero on the unit interval. -/
theorem bm_cos_int (m : ℤ) (hm : m ≠ 0) :
    (∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * (m : ℝ) * t)) = 0 := by
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hc : (2 * Real.pi * (m : ℝ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmr
  rw [intervalIntegral.integral_comp_mul_left Real.cos hc, integral_cos, mul_zero, mul_one,
    Real.sin_zero, sub_zero]
  have e : 2 * Real.pi * (m : ℝ) = ((2 * m : ℤ) : ℝ) * Real.pi := by
    push_cast
    ring
  rw [e, Real.sin_int_mul_pi, smul_zero]

/-- Orthogonality of the cosines of positive integer frequencies on the unit interval. -/
theorem bm_orth (h k : ℕ) (hh : 1 ≤ h) (hk : 1 ≤ k) :
    (∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * (h : ℝ) * t) *
      Real.cos (2 * Real.pi * (k : ℝ) * t)) = if h = k then (1 / 2 : ℝ) else 0 := by
  have hprod : ∀ t : ℝ,
      Real.cos (2 * Real.pi * (h : ℝ) * t) * Real.cos (2 * Real.pi * (k : ℝ) * t) =
        (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (((h : ℤ) - (k : ℤ) : ℤ) : ℝ) * t) +
          (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (((h : ℤ) + (k : ℤ) : ℤ) : ℝ) * t) := by
    intro t
    have e1 : 2 * Real.pi * (((h : ℤ) - (k : ℤ) : ℤ) : ℝ) * t =
        2 * Real.pi * (h : ℝ) * t - 2 * Real.pi * (k : ℝ) * t := by
      push_cast
      ring
    have e2 : 2 * Real.pi * (((h : ℤ) + (k : ℤ) : ℤ) : ℝ) * t =
        2 * Real.pi * (h : ℝ) * t + 2 * Real.pi * (k : ℝ) * t := by
      push_cast
      ring
    rw [e1, e2, Real.cos_sub, Real.cos_add]
    ring
  have hcont : ∀ m : ℤ,
      Continuous (fun t : ℝ => (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (m : ℝ) * t)) := by
    intro m
    fun_prop
  rw [intervalIntegral.integral_congr (fun t _ => hprod t),
    intervalIntegral.integral_add ((hcont _).intervalIntegrable _ _)
      ((hcont _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hsum : ((h : ℤ) + (k : ℤ)) ≠ 0 := by omega
  rw [bm_cos_int _ hsum, mul_zero, add_zero]
  by_cases hhk : h = k
  · subst hhk
    have hone : ∀ t : ℝ, Real.cos (2 * Real.pi * (((h : ℤ) - (h : ℤ) : ℤ) : ℝ) * t) = 1 := by
      intro t
      rw [sub_self, Int.cast_zero, mul_zero, zero_mul, Real.cos_zero]
    rw [intervalIntegral.integral_congr (fun t _ => hone t), intervalIntegral.integral_const,
      ite_eq_left (rfl : h = h)]
    norm_num
  · have hdiff : ((h : ℤ) - (k : ℤ)) ≠ 0 := by omega
    rw [bm_cos_int _ hdiff, mul_zero, ite_eq_right hhk]

/-- The square integral of a cosine polynomial without constant term. -/
theorem bm_sq_int (H : ℕ) (c : ℕ → ℝ) :
    (∫ t in (0 : ℝ)..1,
      (∑ h ∈ Finset.Icc 1 H, c h * Real.cos (2 * Real.pi * (h : ℝ) * t)) *
        (∑ k ∈ Finset.Icc 1 H, c k * Real.cos (2 * Real.pi * (k : ℝ) * t))) =
      (1 / 2 : ℝ) * ∑ h ∈ Finset.Icc 1 H, c h * c h := by
  have hexp : ∀ t : ℝ,
      (∑ h ∈ Finset.Icc 1 H, c h * Real.cos (2 * Real.pi * (h : ℝ) * t)) *
        (∑ k ∈ Finset.Icc 1 H, c k * Real.cos (2 * Real.pi * (k : ℝ) * t)) =
      ∑ h ∈ Finset.Icc 1 H, ∑ k ∈ Finset.Icc 1 H, (c h * c k) *
        (Real.cos (2 * Real.pi * (h : ℝ) * t) * Real.cos (2 * Real.pi * (k : ℝ) * t)) := by
    intro t
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hterm : ∀ h k : ℕ, Continuous (fun t : ℝ => (c h * c k) *
      (Real.cos (2 * Real.pi * (h : ℝ) * t) * Real.cos (2 * Real.pi * (k : ℝ) * t))) := by
    intro h k
    fun_prop
  have hrow : ∀ h : ℕ, Continuous (fun t : ℝ => ∑ k ∈ Finset.Icc 1 H, (c h * c k) *
      (Real.cos (2 * Real.pi * (h : ℝ) * t) * Real.cos (2 * Real.pi * (k : ℝ) * t))) := by
    intro h
    exact continuous_finsetSum _ (fun k _ => hterm h k)
  rw [intervalIntegral.integral_congr (fun t _ => hexp t),
    intervalIntegral.integral_finsetSum (fun h _ => (hrow h).intervalIntegrable _ _),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h hh
  have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
  rw [intervalIntegral.integral_finsetSum (fun k _ => (hterm h k).intervalIntegrable _ _),
    Finset.sum_eq_single h]
  · rw [intervalIntegral.integral_const_mul, bm_orth h h hh1 hh1,
      ite_eq_left (rfl : h = h)]
    ring
  · intro k hk hkh
    rw [intervalIntegral.integral_const_mul, bm_orth h k hh1 (Finset.mem_Icc.mp hk).1,
      ite_eq_right (Ne.symm hkh), mul_zero]
  · intro hnot
    exact absurd hh hnot

/-- Bessel inequality for the cosine coefficients of the indicator of a measurable set. -/
theorem bm_bessel (S : Set ℝ) (hS : MeasurableSet S) (H : ℕ) :
    (∑ h ∈ Finset.Icc 1 H,
      (∫ t in (0 : ℝ)..1,
        S.indicator (fun u => Real.cos (2 * Real.pi * (h : ℝ) * u)) t) ^ 2) ≤
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, S.indicator (fun _ => (1 : ℝ)) t := by
  let c : ℕ → ℝ := fun h =>
    ∫ t in (0 : ℝ)..1, S.indicator (fun u => Real.cos (2 * Real.pi * (h : ℝ) * u)) t
  let P : ℝ → ℝ := fun t => ∑ h ∈ Finset.Icc 1 H, c h * Real.cos (2 * Real.pi * (h : ℝ) * t)
  have hpt : ∀ t : ℝ, 0 ≤ (S.indicator (fun _ => (1 : ℝ)) t -
      4 * (∑ h ∈ Finset.Icc 1 H,
        c h * S.indicator (fun u => Real.cos (2 * Real.pi * (h : ℝ) * u)) t)) +
      4 * (P t * P t) := by
    intro t
    by_cases ht : t ∈ S
    · have h1 : ∀ h : ℕ, S.indicator (fun u => Real.cos (2 * Real.pi * (h : ℝ) * u)) t =
          Real.cos (2 * Real.pi * (h : ℝ) * t) := fun h => Set.indicator_of_mem ht _
      have h2 : (∑ h ∈ Finset.Icc 1 H,
          c h * S.indicator (fun u => Real.cos (2 * Real.pi * (h : ℝ) * u)) t) = P t :=
        Finset.sum_congr rfl (fun h _ => by rw [h1 h])
      rw [Set.indicator_of_mem ht, h2]
      nlinarith [sq_nonneg (1 - 2 * P t)]
    · have h1 : ∀ h : ℕ, S.indicator (fun u => Real.cos (2 * Real.pi * (h : ℝ) * u)) t = 0 :=
        fun h => Set.indicator_of_notMem ht _
      have h2 : (∑ h ∈ Finset.Icc 1 H,
          c h * S.indicator (fun u => Real.cos (2 * Real.pi * (h : ℝ) * u)) t) = 0 :=
        Finset.sum_eq_zero (fun h _ => by rw [h1 h, mul_zero])
      rw [Set.indicator_of_notMem ht, h2]
      nlinarith [mul_self_nonneg (P t)]
  have hI1 : IntervalIntegrable (S.indicator (fun _ => (1 : ℝ))) MeasureTheory.volume 0 1 :=
    intervalIntegrable_indicator_one hS
  have hIc : ∀ h : ℕ, IntervalIntegrable
      (S.indicator (fun u => Real.cos (2 * Real.pi * (h : ℝ) * u))) MeasureTheory.volume 0 1 :=
    fun h => intervalIntegrable_indicator_of_continuous (by fun_prop) hS
  have hIch : ∀ h : ℕ, IntervalIntegrable
      (fun t => c h * S.indicator (fun u => Real.cos (2 * Real.pi * (h : ℝ) * u)) t)
      MeasureTheory.volume 0 1 := fun h => (hIc h).const_mul (c h)
  have hIs : IntervalIntegrable (fun t => ∑ h ∈ Finset.Icc 1 H,
      c h * S.indicator (fun u => Real.cos (2 * Real.pi * (h : ℝ) * u)) t)
      MeasureTheory.volume 0 1 :=
    intervalIntegrable_finset_sum _ _ (fun h _ => hIch h)
  have hIs4 : IntervalIntegrable (fun t => 4 * (∑ h ∈ Finset.Icc 1 H,
      c h * S.indicator (fun u => Real.cos (2 * Real.pi * (h : ℝ) * u)) t))
      MeasureTheory.volume 0 1 := hIs.const_mul 4
  have hId : IntervalIntegrable (fun t => S.indicator (fun _ => (1 : ℝ)) t -
      4 * (∑ h ∈ Finset.Icc 1 H,
        c h * S.indicator (fun u => Real.cos (2 * Real.pi * (h : ℝ) * u)) t))
      MeasureTheory.volume 0 1 := hI1.sub hIs4
  have hPc : Continuous P :=
    continuous_finsetSum _ (fun h _ => by fun_prop)
  have hPP : IntervalIntegrable (fun t => 4 * (P t * P t)) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (hPc.mul hPc)).intervalIntegrable _ _
  have hs : (∫ t in (0 : ℝ)..1, ∑ h ∈ Finset.Icc 1 H,
      c h * S.indicator (fun u => Real.cos (2 * Real.pi * (h : ℝ) * u)) t) =
      ∑ h ∈ Finset.Icc 1 H, c h * c h := by
    rw [intervalIntegral.integral_finsetSum (fun h _ => hIch h)]
    apply Finset.sum_congr rfl
    intro h _
    rw [intervalIntegral.integral_const_mul]
  have hPint : (∫ t in (0 : ℝ)..1, P t * P t) =
      (1 / 2 : ℝ) * ∑ h ∈ Finset.Icc 1 H, c h * c h := bm_sq_int H c
  have hGint : (∫ t in (0 : ℝ)..1, ((S.indicator (fun _ => (1 : ℝ)) t -
      4 * (∑ h ∈ Finset.Icc 1 H,
        c h * S.indicator (fun u => Real.cos (2 * Real.pi * (h : ℝ) * u)) t)) +
      4 * (P t * P t))) =
      (∫ t in (0 : ℝ)..1, S.indicator (fun _ => (1 : ℝ)) t) -
        2 * ∑ h ∈ Finset.Icc 1 H, c h * c h := by
    rw [intervalIntegral.integral_add hId hPP, intervalIntegral.integral_sub hI1 hIs4,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hs, hPint]
    ring
  have h0 := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) zero_le_one
    (fun t (_ : t ∈ Set.Icc (0 : ℝ) 1) => hpt t)
  rw [hGint] at h0
  have hsq : (∑ h ∈ Finset.Icc 1 H,
      (∫ t in (0 : ℝ)..1,
        S.indicator (fun u => Real.cos (2 * Real.pi * (h : ℝ) * u)) t) ^ 2) =
      ∑ h ∈ Finset.Icc 1 H, c h * c h :=
    Finset.sum_congr rfl (fun h _ => sq (c h))
  rw [hsq]
  linarith

/-- Bessel inequality for the cosine coefficients of the mask. -/
theorem bessel_mask (n H : ℕ) :
    (∑ h ∈ Finset.Icc 1 H, V n h ^ 2) ≤
      (1 / 2) * ∫ t in (0 : ℝ)..1, (B n).indicator (fun _ => (1 : ℝ)) t := by
  exact bm_bessel (B n) (measurable_B n) H

end
end ShortLagC

namespace ShortLagC
noncomputable section
open Conjectures.Cuts.Task588ec683a63e78fb23171be6_aux

/-- Centring by the mean does not raise the square sum. -/
theorem m2_center (J : Finset ℕ) (v : ℕ → ℝ) :
    (∑ h ∈ J, (v h - (∑ j ∈ J, v j) / (J.card : ℝ)) ^ 2) ≤ ∑ h ∈ J, v h ^ 2 := by
  rcases J.eq_empty_or_nonempty with hJ | hne
  · rw [hJ, Finset.sum_empty, Finset.sum_empty]
  · have hc : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
    have hc0 : (J.card : ℝ) ≠ 0 := hc.ne'
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (∑ j ∈ J, v j) / (J.card : ℝ) := ⟨_, rfl⟩
    have hS : (∑ j ∈ J, v j) = (J.card : ℝ) * m := by
      rw [hm]
      field_simp
    rw [← hm]
    have hexp : (∑ h ∈ J, (v h - m) ^ 2) =
        (∑ h ∈ J, v h ^ 2) - 2 * m * (∑ h ∈ J, v h) + (J.card : ℝ) * m ^ 2 := by
      have h1 : ∀ h ∈ J, (v h - m) ^ 2 = v h ^ 2 - 2 * m * v h + m ^ 2 := fun h _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [hexp, hS]
    nlinarith [mul_nonneg hc.le (sq_nonneg m)]

/-- The block mean on the fibre of the binary logarithm. -/
theorem m2_avg (n k h : ℕ) (hlog : Nat.log 2 h = k) :
    avgV n h = (∑ j ∈ (R n).filter (fun i => Nat.log 2 i = k), V n j) /
      (((R n).filter (fun i => Nat.log 2 i = k)).card : ℝ) := by
  subst hlog
  rfl

/-- The centred coefficients have at most the square sum of the coefficients. -/
theorem m2_centred_le (n : ℕ) :
    (∑ h ∈ R n, (V n h - avgV n h) ^ 2) ≤ ∑ h ∈ R n, V n h ^ 2 := by
  have hmaps : ∀ h ∈ R n, Nat.log 2 h ∈ (R n).image (Nat.log 2) :=
    fun h hh => Finset.mem_image_of_mem _ hh
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun h => (V n h - avgV n h) ^ 2),
    ← Finset.sum_fiberwise_of_maps_to hmaps (fun h => V n h ^ 2)]
  apply Finset.sum_le_sum
  intro k _
  have hconst : ∀ h ∈ (R n).filter (fun i => Nat.log 2 i = k),
      (V n h - avgV n h) ^ 2 =
        (V n h - (∑ j ∈ (R n).filter (fun i => Nat.log 2 i = k), V n j) /
          (((R n).filter (fun i => Nat.log 2 i = k)).card : ℝ)) ^ 2 := by
    intro h hh
    rw [m2_avg n k h (Finset.mem_filter.mp hh).2]
  rw [Finset.sum_congr rfl hconst]
  exact m2_center _ (fun h => V n h)

/-- The lag range lies in the first lags up to the fourth root. -/
theorem m2_R_subset (n : ℕ) : R n ⊆ Finset.Icc 1 n.sqrt.sqrt := by
  intro h hh
  have hhI := Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1
  have hlow : 1 ≤ max (L n ^ 2 + 1) ⌊Real.exp ((L n : ℝ) / 16)⌋₊ :=
    (Nat.succ_le_succ (Nat.zero_le _)).trans (le_max_left _ _)
  exact Finset.mem_Icc.mpr ⟨hlow.trans hhI.1, hhI.2⟩

/-- The measure of the mask on one period, by the verified quarter-tail bound. -/
theorem m2_area (n : ℕ) :
    (∫ t in (0 : ℝ)..1, (B n).indicator (fun _ => (1 : ℝ)) t) ≤
      2 * (21 / 25 : ℝ) ^ (L n) := by
  have hL1 : 1 ≤ L n := le_max_left _ _
  have hLr : (0 : ℝ) < ((L n : ℕ) : ℝ) := by exact_mod_cast hL1
  have hA : (∫ t in (0 : ℝ)..1, (Aset n).indicator (fun _ => (1 : ℝ)) t) ≤
      2 * (21 / 25 : ℝ) ^ (L n) := by
    refine le_trans (le_of_eq ?_) (QuarterPacket.quarterTail (L n))
    apply intervalIntegral.integral_congr
    intro t _
    have hiff : t ∈ Aset n ↔ ((L n : ℕ) : ℝ) / 2 < QuarterPacket.packet (L n) t := by
      change (1 / 2 : ℝ) < packet (L n) t / ((L n : ℕ) : ℝ) ↔
        ((L n : ℕ) : ℝ) / 2 < packet (L n) t
      rw [lt_div_iff₀ hLr]
      constructor <;> intro h <;> linarith
    beta_reduce
    by_cases ht : t ∈ Aset n
    · rw [Set.indicator_of_mem ht, ite_eq_left (hiff.mp ht)]
    · rw [Set.indicator_of_notMem ht, ite_eq_right (fun h => ht (hiff.mpr h))]
  refine le_trans ?_ hA
  apply intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_indicator_one (measurable_B n))
    (intervalIntegrable_indicator_one (measurable_Aset n))
  intro t _
  by_cases ht : t ∈ B n
  · have htA : t ∈ Aset n := ht.2
    rw [Set.indicator_of_mem ht, Set.indicator_of_mem htA]
  · rw [Set.indicator_of_notMem ht]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) t

/-- The centred mask coefficients on the lag range: square sum at most `(21 / 25) ^ L`. -/
theorem mask_l2 (n : ℕ) :
    (∑ h ∈ R n, (V n h - avgV n h) ^ 2) ≤ (21 / 25 : ℝ) ^ (L n) := by
  have h1 := m2_centred_le n
  have h2 : (∑ h ∈ R n, V n h ^ 2) ≤ ∑ h ∈ Finset.Icc 1 n.sqrt.sqrt, V n h ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (m2_R_subset n) (fun h _ _ => sq_nonneg _)
  have h3 := bessel_mask n n.sqrt.sqrt
  have h4 := m2_area n
  linarith

end
end ShortLagC

namespace ShortLagC
noncomputable section

/-- The cosines over a full period of the denominator `m`: `m` if `m` divides `h`, else zero. -/
theorem re_full (m h : ℕ) (hm : 1 ≤ m) :
    (∑ b ∈ Finset.range m, Real.cos (2 * Real.pi * (h : ℝ) * ((b : ℝ) / (m : ℝ)))) =
      if m ∣ h then (m : ℝ) else 0 := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := hmpos.ne'
  by_cases hd : m ∣ h
  · rw [ite_eq_left hd]
    obtain ⟨k, rfl⟩ := hd
    have hinv : (m : ℝ) * (m : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hm0
    have hterm : ∀ b ∈ Finset.range m,
        Real.cos (2 * Real.pi * ((m * k : ℕ) : ℝ) * ((b : ℝ) / (m : ℝ))) = 1 := by
      intro b _
      have e : 2 * Real.pi * ((m * k : ℕ) : ℝ) * ((b : ℝ) / (m : ℝ)) =
          ((k * b : ℕ) : ℝ) * (2 * Real.pi) := by
        rw [Nat.cast_mul, Nat.cast_mul]
        calc 2 * Real.pi * ((m : ℝ) * (k : ℝ)) * ((b : ℝ) / (m : ℝ))
            = ((k : ℝ) * (b : ℝ)) * (2 * Real.pi) * ((m : ℝ) * (m : ℝ)⁻¹) := by ring
          _ = ((k : ℝ) * (b : ℝ)) * (2 * Real.pi) := by rw [hinv, mul_one]
      rw [e]
      exact Real.cos_nat_mul_two_pi _
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right hd]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hs : Real.sin (Real.pi * (h : ℝ) / (m : ℝ)) ≠ 0 := by
      intro h0
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h0
      apply hd
      have e : (k : ℝ) * (m : ℝ) = (h : ℝ) := by
        have h1 : (k : ℝ) * Real.pi * (m : ℝ) = Real.pi * (h : ℝ) := by
          rw [hk]
          exact div_mul_cancel₀ _ hm0
        have h2 : Real.pi * ((k : ℝ) * (m : ℝ)) = Real.pi * (h : ℝ) := by
          rw [← h1]
          ring
        exact mul_left_cancel₀ hpi h2
      have e2 : k * (m : ℤ) = (h : ℤ) := by exact_mod_cast e
      have e3 : (m : ℤ) ∣ (h : ℤ) := ⟨k, by rw [← e2, mul_comm]⟩
      exact Int.natCast_dvd_natCast.mp e3
    have hterm : ∀ b : ℕ,
        2 * Real.sin (Real.pi * (h : ℝ) / (m : ℝ)) *
          Real.cos (2 * Real.pi * (h : ℝ) * ((b : ℝ) / (m : ℝ))) =
        Real.sin ((2 * ((b + 1 : ℕ) : ℝ) - 1) * (Real.pi * (h : ℝ) / (m : ℝ))) -
          Real.sin ((2 * (b : ℝ) - 1) * (Real.pi * (h : ℝ) / (m : ℝ))) := by
      intro b
      have e1 : 2 * Real.pi * (h : ℝ) * ((b : ℝ) / (m : ℝ)) =
          2 * (b : ℝ) * (Real.pi * (h : ℝ) / (m : ℝ)) := by ring
      have e2 : (2 * ((b + 1 : ℕ) : ℝ) - 1) * (Real.pi * (h : ℝ) / (m : ℝ)) =
          2 * (b : ℝ) * (Real.pi * (h : ℝ) / (m : ℝ)) + Real.pi * (h : ℝ) / (m : ℝ) := by
        push_cast
        ring
      have e3 : (2 * (b : ℝ) - 1) * (Real.pi * (h : ℝ) / (m : ℝ)) =
          2 * (b : ℝ) * (Real.pi * (h : ℝ) / (m : ℝ)) - Real.pi * (h : ℝ) / (m : ℝ) := by ring
      rw [e1, e2, e3, Real.sin_add, Real.sin_sub]
      ring
    have hsum : 2 * Real.sin (Real.pi * (h : ℝ) / (m : ℝ)) *
        (∑ b ∈ Finset.range m, Real.cos (2 * Real.pi * (h : ℝ) * ((b : ℝ) / (m : ℝ)))) = 0 := by
      rw [Finset.mul_sum, Finset.sum_congr rfl (fun b _ => hterm b),
        Finset.sum_range_sub
          (fun b : ℕ => Real.sin ((2 * (b : ℝ) - 1) * (Real.pi * (h : ℝ) / (m : ℝ))))]
      have e4 : (2 * (m : ℝ) - 1) * (Real.pi * (h : ℝ) / (m : ℝ)) =
          (h : ℝ) * (2 * Real.pi) - Real.pi * (h : ℝ) / (m : ℝ) := by
        have h1 : (m : ℝ) * (Real.pi * (h : ℝ) / (m : ℝ)) = Real.pi * (h : ℝ) :=
          mul_div_cancel₀ _ hm0
        calc (2 * (m : ℝ) - 1) * (Real.pi * (h : ℝ) / (m : ℝ))
            = 2 * ((m : ℝ) * (Real.pi * (h : ℝ) / (m : ℝ))) -
                Real.pi * (h : ℝ) / (m : ℝ) := by ring
          _ = (h : ℝ) * (2 * Real.pi) - Real.pi * (h : ℝ) / (m : ℝ) := by
              rw [h1]
              ring
      have e5 : (2 * ((0 : ℕ) : ℝ) - 1) * (Real.pi * (h : ℝ) / (m : ℝ)) =
          -(Real.pi * (h : ℝ) / (m : ℝ)) := by
        push_cast
        ring
      rw [e4, e5, Real.sin_nat_mul_two_pi_sub, Real.sin_neg, sub_self]
    have h2 : (2 : ℝ) * Real.sin (Real.pi * (h : ℝ) / (m : ℝ)) ≠ 0 :=
      mul_ne_zero two_ne_zero hs
    exact (mul_eq_zero.mp hsum).resolve_left h2

/-- The cosines over the multiples of `d` below `d * m`. -/
theorem re_mult (d m h : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m) :
    (∑ a ∈ Finset.range (d * m),
      if d ∣ a then Real.cos (2 * Real.pi * (h : ℝ) * ((a : ℝ) / ((d * m : ℕ) : ℝ))) else 0) =
      if m ∣ h then (m : ℝ) else 0 := by
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    exact this.ne'
  have himg : (Finset.range (d * m)).filter (fun a => d ∣ a) =
      (Finset.range m).image (fun b => d * b) := by
    ext a
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨ha, b, rfl⟩
      exact ⟨b, Finset.mem_range.mpr (Nat.lt_of_mul_lt_mul_left ha), rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨(Nat.mul_lt_mul_left hd).mpr (Finset.mem_range.mp hb), dvd_mul_right d b⟩
  have e : ∀ b : ℕ, ((d * b : ℕ) : ℝ) / ((d * m : ℕ) : ℝ) = (b : ℝ) / (m : ℝ) := by
    intro b
    rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hd0]
  rw [← re_full m h hm, ← Finset.sum_filter, himg]
  calc (∑ a ∈ (Finset.range m).image (fun b => d * b),
        Real.cos (2 * Real.pi * (h : ℝ) * ((a : ℝ) / ((d * m : ℕ) : ℝ))))
      = ∑ b ∈ Finset.range m,
          Real.cos (2 * Real.pi * (h : ℝ) * (((d * b : ℕ) : ℝ) / ((d * m : ℕ) : ℝ))) :=
        Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hd hxy)
    _ = ∑ b ∈ Finset.range m, Real.cos (2 * Real.pi * (h : ℝ) * ((b : ℝ) / (m : ℝ))) := by
        apply Finset.sum_congr rfl
        intro b _
        rw [e b]

/-- Coprimality through the Moebius function. -/
theorem re_ind (a q : ℕ) (hq : 1 ≤ q) :
    (∑ d ∈ q.divisors, if d ∣ a then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0) =
      if Nat.gcd a q = 1 then (1 : ℝ) else 0 := by
  have hg : Nat.gcd a q ≠ 0 := by
    intro h0
    have h1 := Nat.eq_zero_of_gcd_eq_zero_right h0
    omega
  have hset : q.divisors.filter (fun d => d ∣ a) = (Nat.gcd a q).divisors := by
    ext d
    rw [Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨⟨h2, h1⟩, hg⟩
    · rintro ⟨⟨h1, h2⟩, _⟩
      exact ⟨⟨h2, by omega⟩, h1⟩
  have h2 := ArithmeticFunction.coe_mul_zeta_apply (R := ℤ) (f := ArithmeticFunction.moebius)
    (x := Nat.gcd a q)
  rw [ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply] at h2
  rw [← Finset.sum_filter, hset, ← Int.cast_sum, ← h2]
  by_cases hc : Nat.gcd a q = 1
  · rw [ite_eq_left hc, ite_eq_left hc, Int.cast_one]
  · rw [ite_eq_right hc, ite_eq_right hc, Int.cast_zero]

/-- The Ramanujan sum as a divisor sum. -/
theorem ram_eq (q h : ℕ) (hq : 1 ≤ q) :
    ram q h = ∑ d ∈ q.divisors,
      if d ∣ h then (d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) else 0 := by
  have hq0 : q ≠ 0 := by omega
  -- the reduced residues through the Moebius function
  have h1 : ram q h = ∑ a ∈ Finset.range q, ∑ d ∈ q.divisors,
      if d ∣ a then ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
        Real.cos (2 * Real.pi * (h : ℝ) * ((a : ℝ) / (q : ℝ))) else 0 := by
    unfold ram red
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    have e := re_ind a q hq
    have e2 : (∑ d ∈ q.divisors,
        if d ∣ a then ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
          Real.cos (2 * Real.pi * (h : ℝ) * ((a : ℝ) / (q : ℝ))) else 0) =
        (∑ d ∈ q.divisors, if d ∣ a then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0) *
          Real.cos (2 * Real.pi * (h : ℝ) * ((a : ℝ) / (q : ℝ))) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hda : d ∣ a
      · rw [ite_eq_left hda, ite_eq_left hda]
      · rw [ite_eq_right hda, ite_eq_right hda, zero_mul]
    rw [e2, e]
    by_cases hc : Nat.gcd a q = 1
    · have hc' : a.Coprime q := hc
      rw [ite_eq_left hc, ite_eq_left hc', one_mul]
    · have hc' : ¬ a.Coprime q := hc
      rw [ite_eq_right hc, ite_eq_right hc', zero_mul]
  -- the multiples of each divisor
  have h2 : ∀ d ∈ q.divisors, (∑ a ∈ Finset.range q,
      if d ∣ a then ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
        Real.cos (2 * Real.pi * (h : ℝ) * ((a : ℝ) / (q : ℝ))) else 0) =
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
        (if (q / d) ∣ h then ((q / d : ℕ) : ℝ) else 0) := by
    intro d hd
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hmpos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdq) hdpos
    have hqe : q = d * (q / d) := (Nat.mul_div_cancel' hdq).symm
    have key := re_mult d (q / d) h hdpos hmpos
    rw [← hqe] at key
    rw [← key, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hda : d ∣ a
    · rw [ite_eq_left hda, ite_eq_left hda]
    · rw [ite_eq_right hda, ite_eq_right hda, mul_zero]
  rw [h1, Finset.sum_comm, Finset.sum_congr rfl h2]
  -- the complementary divisor
  calc (∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
        (if (q / d) ∣ h then ((q / d : ℕ) : ℝ) else 0))
      = ∑ d ∈ q.divisors, (fun e : ℕ => if e ∣ h then
          (e : ℝ) * ((ArithmeticFunction.moebius (q / e) : ℤ) : ℝ) else 0) (q / d) := by
        apply Finset.sum_congr rfl
        intro d hd
        have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
        have e : q / (q / d) = d := Nat.div_div_self hdq hq0
        show _ = (if (q / d) ∣ h then
          ((q / d : ℕ) : ℝ) * ((ArithmeticFunction.moebius (q / (q / d)) : ℤ) : ℝ) else 0)
        rw [e]
        by_cases hc : (q / d) ∣ h
        · rw [ite_eq_left hc, ite_eq_left hc, mul_comm]
        · rw [ite_eq_right hc, ite_eq_right hc, mul_zero]
    _ = ∑ d ∈ q.divisors, if d ∣ h then
          (d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) else 0 :=
        Nat.sum_div_divisors q (fun e : ℕ => if e ∣ h then
          (e : ℝ) * ((ArithmeticFunction.moebius (q / e) : ℤ) : ℝ) else 0)

end
end ShortLagC

namespace ShortLagC
noncomputable section

/-- The harmonic sum. -/
theorem sw_harm (N : ℕ) : (∑ d ∈ Finset.Icc 1 N, ((d : ℝ))⁻¹) ≤ 1 + Real.log (N : ℝ) := by
  have h := harmonic_le_one_add_log N
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  exact h

/-- The sum of the divisors: at most `q (1 + log q)`. -/
theorem sw_sigma (q : ℕ) (hq : 1 ≤ q) :
    (∑ d ∈ q.divisors, (d : ℝ)) ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have h1 : (∑ d ∈ q.divisors, (d : ℝ)) = ∑ d ∈ q.divisors, (q : ℝ) * ((d : ℝ))⁻¹ := by
    calc (∑ d ∈ q.divisors, (d : ℝ)) = ∑ d ∈ q.divisors, ((q / d : ℕ) : ℝ) :=
          (Nat.sum_div_divisors q (fun d : ℕ => (d : ℝ))).symm
      _ = ∑ d ∈ q.divisors, (q : ℝ) * ((d : ℝ))⁻¹ := by
          apply Finset.sum_congr rfl
          intro d hd
          have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
          have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
          have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
          rw [Nat.cast_div hdq hd0, div_eq_mul_inv]
  have h2 : (∑ d ∈ q.divisors, ((d : ℝ))⁻¹) ≤ ∑ d ∈ Finset.Icc 1 q, ((d : ℝ))⁻¹ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      rw [Finset.mem_Icc]
      exact ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
    · intro d _ _
      positivity
  rw [h1, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (le_trans h2 (sw_harm q)) hqpos.le

/-- The weight of a denominator against its square: two logarithms. -/
theorem sw_cf_le (q : ℕ) (hq : 1 ≤ q) :
    cf q * (q : ℝ) ^ 2 ≤ (((Nat.log 2 q : ℕ) : ℝ) + 1) ^ 2 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hphi : (0 : ℝ) < ((q.totient : ℕ) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have ht := PacketAllMassRemainingSupport.GB4Bad.totientLogLower q hq
  have hmu : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 ≤ 1 := by
    rcases ArithmeticFunction.moebius_eq_or q with h | h | h <;> rw [h] <;> norm_num
  have h0 : 0 ≤ (q : ℝ) / ((q.totient : ℕ) : ℝ) := div_nonneg hqpos.le hphi.le
  have e : cf q * (q : ℝ) ^ 2 =
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * ((q : ℝ) / ((q.totient : ℕ) : ℝ)) ^ 2 := by
    unfold cf
    ring
  rw [e]
  calc ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * ((q : ℝ) / ((q.totient : ℕ) : ℝ)) ^ 2
      ≤ 1 * ((q : ℝ) / ((q.totient : ℕ) : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hmu (sq_nonneg _)
    _ = ((q : ℝ) / ((q.totient : ℕ) : ℝ)) ^ 2 := one_mul _
    _ ≤ (((Nat.log 2 q : ℕ) : ℝ) + 1) ^ 2 := pow_le_pow_left₀ h0 ht 2

/-- Real arithmetic of one denominator. -/
theorem sw_core (c s q a b A B : ℝ) (hq : 0 < q) (hc0 : 0 ≤ c) (hc : c * q ^ 2 ≤ a ^ 2)
    (hs : s ≤ q * b) (hb0 : 0 ≤ b) (ha0 : 0 ≤ a) (haA : a ≤ A) (hbB : b ≤ B) :
    c * s ≤ A ^ 2 * B * q⁻¹ := by
  rw [le_mul_inv_iff₀ hq]
  calc c * s * q ≤ c * (q * b) * q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hc0) hq.le
    _ = c * q ^ 2 * b := by ring
    _ ≤ a ^ 2 * b := mul_le_mul_of_nonneg_right hc hb0
    _ ≤ A ^ 2 * B := mul_le_mul (pow_le_pow_left₀ ha0 haA 2) hbB hb0 (sq_nonneg A)

/-- The weights of the Ramanujan model against the divisor sums: polylogarithmic. -/
theorem sr_weight (Rt : ℕ) (hR : 1 ≤ Rt) :
    (∑ q ∈ Finset.Icc 1 Rt, cf q * ∑ d ∈ q.divisors, (d : ℝ)) ≤
      (((Nat.log 2 Rt : ℕ) : ℝ) + 1) ^ 2 * (1 + Real.log (Rt : ℝ)) ^ 2 := by
  have hB0 : 0 ≤ 1 + Real.log (Rt : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Rt : ℝ) := by exact_mod_cast hR
    have h := Real.log_nonneg h1
    linarith
  have hterm : ∀ q ∈ Finset.Icc 1 Rt, cf q * ∑ d ∈ q.divisors, (d : ℝ) ≤
      (((Nat.log 2 Rt : ℕ) : ℝ) + 1) ^ 2 * (1 + Real.log (Rt : ℝ)) * ((q : ℝ))⁻¹ := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.1
    have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
    have hlog : Real.log (q : ℝ) ≤ Real.log (Rt : ℝ) :=
      Real.log_le_log hqpos (by exact_mod_cast hq.2)
    have hnl : ((Nat.log 2 q : ℕ) : ℝ) ≤ ((Nat.log 2 Rt : ℕ) : ℝ) := by
      exact_mod_cast Nat.log_mono_right hq.2
    have hc0 : 0 ≤ cf q := by
      unfold cf
      positivity
    exact sw_core (cf q) (∑ d ∈ q.divisors, (d : ℝ)) (q : ℝ) (((Nat.log 2 q : ℕ) : ℝ) + 1)
      (1 + Real.log (q : ℝ)) (((Nat.log 2 Rt : ℕ) : ℝ) + 1) (1 + Real.log (Rt : ℝ))
      hqpos hc0 (sw_cf_le q hq.1) (sw_sigma q hq.1) (by linarith) (by positivity)
      (by linarith) (by linarith)
  calc (∑ q ∈ Finset.Icc 1 Rt, cf q * ∑ d ∈ q.divisors, (d : ℝ))
      ≤ ∑ q ∈ Finset.Icc 1 Rt,
          (((Nat.log 2 Rt : ℕ) : ℝ) + 1) ^ 2 * (1 + Real.log (Rt : ℝ)) * ((q : ℝ))⁻¹ :=
        Finset.sum_le_sum hterm
    _ = (((Nat.log 2 Rt : ℕ) : ℝ) + 1) ^ 2 * (1 + Real.log (Rt : ℝ)) *
          ∑ q ∈ Finset.Icc 1 Rt, ((q : ℝ))⁻¹ := by rw [Finset.mul_sum]
    _ ≤ (((Nat.log 2 Rt : ℕ) : ℝ) + 1) ^ 2 * (1 + Real.log (Rt : ℝ)) *
          (1 + Real.log (Rt : ℝ)) :=
        mul_le_mul_of_nonneg_left (sw_harm Rt) (mul_nonneg (sq_nonneg _) hB0)
    _ = (((Nat.log 2 Rt : ℕ) : ℝ) + 1) ^ 2 * (1 + Real.log (Rt : ℝ)) ^ 2 := by ring

end
end ShortLagC

namespace ShortLagC
noncomputable section
open Conjectures.Cuts.Task588ec683a63e78fb23171be6_aux

/-- The lags of the statement: positive, at most the fourth root, even. -/
theorem sp_R_mem (n h : ℕ) (hh : h ∈ R n) : 1 ≤ h ∧ h ≤ HH n ∧ Even h := by
  unfold R at hh
  rw [Finset.mem_filter, Finset.mem_Icc] at hh
  have h1 : 1 ≤ max (L n ^ 2 + 1) ⌊Real.exp ((L n : ℝ) / 16)⌋₊ :=
    le_trans (Nat.le_add_left 1 _) (le_max_left _ _)
  exact ⟨le_trans h1 hh.1.1, hh.1.2, hh.2⟩

theorem sp_R_card (n : ℕ) : ((R n).card : ℝ) ≤ ((HH n : ℕ) : ℝ) := by
  have hsub : R n ⊆ Finset.Icc 1 (HH n) := by
    intro h hh
    rw [Finset.mem_Icc]
    exact ⟨(sp_R_mem n h hh).1, (sp_R_mem n h hh).2.1⟩
  have h := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h
  have h2 : (R n).card ≤ HH n := by omega
  exact_mod_cast h2

theorem sp_c_abs (n h : ℕ) (hh : h ∈ R n) : |V n h - avgV n h| ≤ 2 := by
  have h1 := abs_V_le_one n h
  have h2 := abs_avgV_le_one n h hh
  have h3 : |V n h - avgV n h| ≤ |V n h| + |avgV n h| := abs_sub _ _
  linarith

/-- The divisor sum of the centred mask coefficients with the weight `n + 1 - h`. -/
def sp_Tw (n d : ℕ) : ℝ :=
  ∑ h ∈ (R n).filter (fun h => d ∣ h), ((n + 1 - h : ℕ) : ℝ) * (V n h - avgV n h)

/-- The weighted divisor sum against the plain one: the difference is at most `2 HH ^ 2`. -/
theorem sp_Tw_le (n d : ℕ) :
    |sp_Tw n d| ≤ ((n : ℝ) + 1) * |T n d| + 2 * ((HH n : ℕ) : ℝ) ^ 2 := by
  have hHn : HH n ≤ n := le_trans (Nat.sqrt_le_self _) (Nat.sqrt_le_self _)
  have e : sp_Tw n d = ((n : ℝ) + 1) * T n d -
      ∑ h ∈ (R n).filter (fun h => d ∣ h), (h : ℝ) * (V n h - avgV n h) := by
    unfold sp_Tw T
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro h hh
    have hR := (Finset.mem_filter.mp hh).1
    have hle : h ≤ n + 1 := le_trans (sp_R_mem n h hR).2.1 (le_trans hHn (Nat.le_succ n))
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have hrem : |∑ h ∈ (R n).filter (fun h => d ∣ h), (h : ℝ) * (V n h - avgV n h)| ≤
      2 * ((HH n : ℕ) : ℝ) ^ 2 := by
    have hH0 : (0 : ℝ) ≤ ((HH n : ℕ) : ℝ) := Nat.cast_nonneg _
    calc |∑ h ∈ (R n).filter (fun h => d ∣ h), (h : ℝ) * (V n h - avgV n h)|
        ≤ ∑ h ∈ (R n).filter (fun h => d ∣ h), |(h : ℝ) * (V n h - avgV n h)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _h ∈ (R n).filter (fun h => d ∣ h), 2 * ((HH n : ℕ) : ℝ) := by
          apply Finset.sum_le_sum
          intro h hh
          have hR := (Finset.mem_filter.mp hh).1
          have h1 : (h : ℝ) ≤ ((HH n : ℕ) : ℝ) := by exact_mod_cast (sp_R_mem n h hR).2.1
          have h2 := sp_c_abs n h hR
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg h)]
          calc (h : ℝ) * |V n h - avgV n h| ≤ ((HH n : ℕ) : ℝ) * 2 :=
                mul_le_mul h1 h2 (abs_nonneg _) hH0
            _ = 2 * ((HH n : ℕ) : ℝ) := mul_comm _ _
      _ ≤ ∑ _h ∈ R n, 2 * ((HH n : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => mul_nonneg zero_le_two hH0)
      _ = ((R n).card : ℝ) * (2 * ((HH n : ℕ) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((HH n : ℕ) : ℝ) * (2 * ((HH n : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (sp_R_card n) (mul_nonneg zero_le_two hH0)
      _ = 2 * ((HH n : ℕ) : ℝ) ^ 2 := by ring
  have hn0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  rw [e]
  calc |((n : ℝ) + 1) * T n d -
        ∑ h ∈ (R n).filter (fun h => d ∣ h), (h : ℝ) * (V n h - avgV n h)|
      ≤ |((n : ℝ) + 1) * T n d| +
          |∑ h ∈ (R n).filter (fun h => d ∣ h), (h : ℝ) * (V n h - avgV n h)| := abs_sub _ _
    _ ≤ ((n : ℝ) + 1) * |T n d| + 2 * ((HH n : ℕ) : ℝ) ^ 2 := by
        rw [abs_mul, abs_of_nonneg hn0]
        exact add_le_add le_rfl hrem

/-- All lags are even: an odd modulus may be doubled. -/
theorem sp_T_odd (n d : ℕ) (hd : Odd d) : T n d = T n (2 * d) := by
  have hset : (R n).filter (fun h => d ∣ h) = (R n).filter (fun h => 2 * d ∣ h) := by
    ext h
    rw [Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨hh, hdh⟩
      have h2 : 2 ∣ h := even_iff_two_dvd.mp (sp_R_mem n h hh).2.2
      have hcop : Nat.Coprime 2 d := Nat.coprime_two_left.mpr hd
      exact ⟨hh, hcop.mul_dvd_of_dvd_of_dvd h2 hdh⟩
    · rintro ⟨hh, hdh⟩
      exact ⟨hh, dvd_trans (dvd_mul_left d 2) hdh⟩
  unfold T
  rw [hset]

/-- The divisor sums at the squarefree moduli. -/
theorem sp_T_sqf (n d : ℕ) (τ : ℝ) (hτ0 : 0 ≤ τ)
    (hτ : ∀ q : ℕ, Odd q → 3 ≤ q → |T n (2 * q)| ≤ τ) (hd : Squarefree d) : |T n d| ≤ τ := by
  rcases Nat.even_or_odd d with he | ho
  · obtain ⟨k, hk⟩ := he
    have hk2 : d = 2 * k := by omega
    have hkodd : Odd k := by
      by_contra hne
      rw [Nat.not_odd_iff_even] at hne
      obtain ⟨j, hj⟩ := hne
      have h4 : 2 * 2 ∣ d := ⟨j, by omega⟩
      have hu : (2 : ℕ) = 1 := Nat.isUnit_iff.mp (hd 2 h4)
      omega
    rcases Nat.lt_or_ge k 3 with hk3 | hk3
    · have e : d = 2 := by
        obtain ⟨j, hj⟩ := hkodd
        omega
      rw [e, T_two_eq_zero, abs_zero]
      exact hτ0
    · rw [hk2]
      exact hτ k hkodd hk3
  · rcases Nat.lt_or_ge d 3 with hd3 | hd3
    · have e : d = 1 := by
        obtain ⟨j, hj⟩ := ho
        omega
      have e2 : T n 1 = T n 2 := sp_T_odd n 1 odd_one
      rw [e, e2, T_two_eq_zero, abs_zero]
      exact hτ0
    · rw [sp_T_odd n d ho]
      exact hτ d ho hd3

/-- One denominator of the Ramanujan model. -/
theorem sp_inner (n q : ℕ) (τ : ℝ) (hτ0 : 0 ≤ τ)
    (hτ : ∀ q : ℕ, Odd q → 3 ≤ q → |T n (2 * q)| ≤ τ) :
    |cf q * ∑ d ∈ q.divisors,
        ((d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ)) * sp_Tw n d| ≤
      (((n : ℝ) + 1) * τ + 2 * ((HH n : ℕ) : ℝ) ^ 2) *
        (cf q * ∑ d ∈ q.divisors, (d : ℝ)) := by
  have hc0 : 0 ≤ cf q := by
    unfold cf
    positivity
  by_cases hsq : Squarefree q
  · rw [abs_mul, abs_of_nonneg hc0]
    have hin : |∑ d ∈ q.divisors,
          ((d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ)) * sp_Tw n d| ≤
        ∑ d ∈ q.divisors, (d : ℝ) * (((n : ℝ) + 1) * τ + 2 * ((HH n : ℕ) : ℝ) ^ 2) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
      intro d hd
      have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
      have hdsq : Squarefree d := Squarefree.squarefree_of_dvd hdq hsq
      have hT := sp_T_sqf n d τ hτ0 hτ hdsq
      have hTw := sp_Tw_le n d
      have hmu : |((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ)| ≤ 1 := by
        rcases ArithmeticFunction.moebius_eq_or (q / d) with h | h | h <;> rw [h] <;> norm_num
      have hn0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      have hTw2 : |sp_Tw n d| ≤ ((n : ℝ) + 1) * τ + 2 * ((HH n : ℕ) : ℝ) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hT hn0
        linarith
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      rw [abs_mul, abs_mul, abs_of_nonneg hd0]
      calc (d : ℝ) * |((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ)| * |sp_Tw n d|
          ≤ (d : ℝ) * 1 * (((n : ℝ) + 1) * τ + 2 * ((HH n : ℕ) : ℝ) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hmu hd0) hTw2 (abs_nonneg _)
              (mul_nonneg hd0 zero_le_one)
        _ = (d : ℝ) * (((n : ℝ) + 1) * τ + 2 * ((HH n : ℕ) : ℝ) ^ 2) := by ring
    calc cf q * |∑ d ∈ q.divisors,
          ((d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ)) * sp_Tw n d|
        ≤ cf q * ∑ d ∈ q.divisors,
            (d : ℝ) * (((n : ℝ) + 1) * τ + 2 * ((HH n : ℕ) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hin hc0
      _ = (((n : ℝ) + 1) * τ + 2 * ((HH n : ℕ) : ℝ) ^ 2) *
            (cf q * ∑ d ∈ q.divisors, (d : ℝ)) := by
          rw [← Finset.sum_mul]
          ring
  · have hz : cf q = 0 := by
      unfold cf
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
      simp
    rw [hz]
    simp

/-- The Ramanujan model against the centred mask coefficients as a sum of weighted divisor
sums. -/
theorem sp_expand (n Rt : ℕ) :
    (∑ h ∈ R n, ((n + 1 - h : ℕ) : ℝ) * SR Rt h * (V n h - avgV n h)) =
      ∑ q ∈ Finset.Icc 1 Rt, cf q * ∑ d ∈ q.divisors,
        ((d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ)) * sp_Tw n d := by
  have h1 : ∀ h ∈ R n, ((n + 1 - h : ℕ) : ℝ) * SR Rt h * (V n h - avgV n h) =
      ∑ q ∈ Finset.Icc 1 Rt, ∑ d ∈ q.divisors,
        cf q * ((d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ)) *
          (if d ∣ h then ((n + 1 - h : ℕ) : ℝ) * (V n h - avgV n h) else 0) := by
    intro h _
    unfold SR
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q hq
    rw [ram_eq q h (Finset.mem_Icc.mp hq).1, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : d ∣ h
    · rw [ite_eq_left hd, ite_eq_left hd]
      ring
    · rw [ite_eq_right hd, ite_eq_right hd]
      ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  calc (∑ h ∈ R n, cf q * ((d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ)) *
        (if d ∣ h then ((n + 1 - h : ℕ) : ℝ) * (V n h - avgV n h) else 0))
      = cf q * ((d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ)) *
          ∑ h ∈ R n, (if d ∣ h then ((n + 1 - h : ℕ) : ℝ) * (V n h - avgV n h) else 0) := by
        rw [Finset.mul_sum]
    _ = cf q * ((d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ)) * sp_Tw n d := by
        unfold sp_Tw
        rw [Finset.sum_filter]
    _ = cf q * (((d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ)) * sp_Tw n d) := by
        ring

/-- The Ramanujan model against the centred mask coefficients, from a bound of the divisor sums. -/
theorem sr_part (n Rt : ℕ) (τ : ℝ) (hn : 4 ≤ n) (hR : 1 ≤ Rt) (hτ0 : 0 ≤ τ)
    (hτ : ∀ q : ℕ, Odd q → 3 ≤ q → |T n (2 * q)| ≤ τ) :
    |∑ h ∈ R n, ((n + 1 - h : ℕ) : ℝ) * SR Rt h * (V n h - avgV n h)| ≤
      (((n : ℝ) + 1) * τ + 2 * ((HH n : ℕ) : ℝ) ^ 2) *
        ((((Nat.log 2 Rt : ℕ) : ℝ) + 1) ^ 2 * (1 + Real.log (Rt : ℝ)) ^ 2) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have h1 : 0 < n := lt_of_lt_of_le (by norm_num) hn
    exact_mod_cast h1
  have hB0 : 0 ≤ ((n : ℝ) + 1) * τ + 2 * ((HH n : ℕ) : ℝ) ^ 2 := by
    have h1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by linarith [hnpos]
    have h2 : 0 ≤ ((n : ℝ) + 1) * τ := mul_nonneg h1 hτ0
    have h3 : (0 : ℝ) ≤ 2 * ((HH n : ℕ) : ℝ) ^ 2 := by positivity
    linarith [h2, h3]
  rw [sp_expand n Rt]
  calc |∑ q ∈ Finset.Icc 1 Rt, cf q * ∑ d ∈ q.divisors,
          ((d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ)) * sp_Tw n d|
      ≤ ∑ q ∈ Finset.Icc 1 Rt, |cf q * ∑ d ∈ q.divisors,
          ((d : ℝ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ)) * sp_Tw n d| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ Finset.Icc 1 Rt, (((n : ℝ) + 1) * τ + 2 * ((HH n : ℕ) : ℝ) ^ 2) *
          (cf q * ∑ d ∈ q.divisors, (d : ℝ)) :=
        Finset.sum_le_sum (fun q _ => sp_inner n q τ hτ0 hτ)
    _ = (((n : ℝ) + 1) * τ + 2 * ((HH n : ℕ) : ℝ) ^ 2) *
          ∑ q ∈ Finset.Icc 1 Rt, cf q * ∑ d ∈ q.divisors, (d : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ (((n : ℝ) + 1) * τ + 2 * ((HH n : ℕ) : ℝ) ^ 2) *
          ((((Nat.log 2 Rt : ℕ) : ℝ) + 1) ^ 2 * (1 + Real.log (Rt : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left (sr_weight Rt hR) hB0

end
end ShortLagC

namespace ShortLagC
noncomputable section
open Conjectures.Cuts.Task588ec683a63e78fb23171be6_aux

/-- The model of the statement at an even lag as a double sum of divisibility conditions. -/
theorem mp_point (n h : ℕ) (he : 2 ∣ h) :
    M n h = ∑ d0 ∈ d0Set, ∑ S ∈ (primes7 (L n)).powerset,
      An n * w0 d0 * coeffS S * (if (2 * d0 * prodS S) ∣ h then (1 : ℝ) else 0) := by
  unfold M
  rw [prod_localFactor_expand n h, W_eq_sum_d0 h he, mul_left_comm, Finset.sum_mul_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d0 hd0
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  have hcop := coprime_two_d0_prodS (L n) d0 hd0 S (Finset.mem_powerset.mp hS)
  by_cases h1 : (2 * d0) ∣ h
  · by_cases h2 : prodS S ∣ h
    · have h3 : (2 * d0 * prodS S) ∣ h := hcop.mul_dvd_of_dvd_of_dvd h1 h2
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
      ring
    · have h3 : ¬ (2 * d0 * prodS S) ∣ h := fun hm => h2 (dvd_trans (dvd_mul_left _ _) hm)
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]
      ring
  · have h3 : ¬ (2 * d0 * prodS S) ∣ h := fun hm => h1 (dvd_trans (dvd_mul_right _ _) hm)
    rw [ite_eq_right h1, ite_eq_right h3]
    ring

/-- The model against any weight on the lag range, as a combination of divisor sums. -/
theorem mp_swap (n : ℕ) (g : ℕ → ℝ) :
    (∑ h ∈ R n, M n h * g h) =
      ∑ d0 ∈ d0Set, ∑ S ∈ (primes7 (L n)).powerset,
        An n * w0 d0 * coeffS S *
          ∑ h ∈ (R n).filter (fun h => (2 * d0 * prodS S) ∣ h), g h := by
  have h1 : ∀ h ∈ R n, M n h * g h = ∑ d0 ∈ d0Set, ∑ S ∈ (primes7 (L n)).powerset,
      An n * w0 d0 * coeffS S * (if (2 * d0 * prodS S) ∣ h then g h else 0) := by
    intro h hh
    have he : 2 ∣ h := even_iff_two_dvd.mp (Finset.mem_filter.mp hh).2
    rw [mp_point n h he, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d0 _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro S _
    by_cases h3 : (2 * d0 * prodS S) ∣ h
    · rw [ite_eq_left h3, ite_eq_left h3]
      ring
    · rw [ite_eq_right h3, ite_eq_right h3]
      ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d0 _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [← Finset.mul_sum, Finset.sum_filter]

/-- The lag range lies in the first lags up to the fourth root. -/
theorem mp_R_subset (n : ℕ) : R n ⊆ Finset.Icc 1 (HH n) := by
  intro h hh
  have hhI := Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1
  have hlow : 1 ≤ max (L n ^ 2 + 1) ⌊Real.exp ((L n : ℝ) / 16)⌋₊ :=
    (Nat.succ_le_succ (Nat.zero_le _)).trans (le_max_left _ _)
  exact Finset.mem_Icc.mpr ⟨hlow.trans hhI.1, hhI.2⟩

/-- The divisor sum with the weight `n + 1 - h` against `n + 1` times the plain divisor sum. -/
theorem mp_Tw (n d : ℕ) :
    |∑ h ∈ (R n).filter (fun h => d ∣ h), ((n + 1 - h : ℕ) : ℝ) * (V n h - avgV n h)| ≤
      ((n : ℝ) + 1) * |T n d| + 2 * ((HH n : ℕ) : ℝ) ^ 2 := by
  have hRsub := mp_R_subset n
  have hle : ∀ h ∈ R n, h ≤ HH n := fun h hh => (Finset.mem_Icc.mp (hRsub hh)).2
  have hsn : HH n ≤ n := (Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _)
  have hpt : ∀ h ∈ (R n).filter (fun h => d ∣ h),
      ((n + 1 - h : ℕ) : ℝ) * (V n h - avgV n h) =
        ((n : ℝ) + 1) * (V n h - avgV n h) - (h : ℝ) * (V n h - avgV n h) := by
    intro h hh
    have hh' : h ≤ n + 1 := by
      have := hle h (Finset.mem_filter.mp hh).1
      omega
    rw [Nat.cast_sub hh']
    push_cast
    ring
  have hsplit : (∑ h ∈ (R n).filter (fun h => d ∣ h),
      ((n + 1 - h : ℕ) : ℝ) * (V n h - avgV n h)) =
      ((n : ℝ) + 1) * T n d -
        ∑ h ∈ (R n).filter (fun h => d ∣ h), (h : ℝ) * (V n h - avgV n h) := by
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  have hcard : ((R n).filter (fun h => d ∣ h)).card ≤ HH n := by
    calc ((R n).filter (fun h => d ∣ h)).card ≤ (R n).card := Finset.card_filter_le _ _
      _ ≤ (Finset.Icc 1 (HH n)).card := Finset.card_le_card hRsub
      _ = HH n := by
        rw [Nat.card_Icc]
        omega
  have hrem : |∑ h ∈ (R n).filter (fun h => d ∣ h), (h : ℝ) * (V n h - avgV n h)| ≤
      2 * ((HH n : ℕ) : ℝ) ^ 2 := by
    calc |∑ h ∈ (R n).filter (fun h => d ∣ h), (h : ℝ) * (V n h - avgV n h)|
        ≤ ∑ h ∈ (R n).filter (fun h => d ∣ h), |(h : ℝ) * (V n h - avgV n h)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _h ∈ (R n).filter (fun h => d ∣ h), ((HH n : ℕ) : ℝ) * 2 := by
          apply Finset.sum_le_sum
          intro h hh
          have hR := (Finset.mem_filter.mp hh).1
          obtain ⟨h1a, h1b⟩ := abs_le.mp (abs_V_le_one n h)
          obtain ⟨h2a, h2b⟩ := abs_le.mp (abs_avgV_le_one n h hR)
          have hV : |V n h - avgV n h| ≤ 2 := by
            rw [abs_le]
            constructor <;> linarith
          have hhH : (h : ℝ) ≤ ((HH n : ℕ) : ℝ) := by exact_mod_cast hle h hR
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg h)]
          exact mul_le_mul hhH hV (abs_nonneg _) (Nat.cast_nonneg _)
      _ = (((R n).filter (fun h => d ∣ h)).card : ℝ) * (((HH n : ℕ) : ℝ) * 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((HH n : ℕ) : ℝ) * (((HH n : ℕ) : ℝ) * 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
            (mul_nonneg (Nat.cast_nonneg _) zero_le_two)
      _ = 2 * ((HH n : ℕ) : ℝ) ^ 2 := by ring
  have hn0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  rw [hsplit]
  calc |((n : ℝ) + 1) * T n d -
        ∑ h ∈ (R n).filter (fun h => d ∣ h), (h : ℝ) * (V n h - avgV n h)|
      ≤ |((n : ℝ) + 1) * T n d| +
        |∑ h ∈ (R n).filter (fun h => d ∣ h), (h : ℝ) * (V n h - avgV n h)| := abs_sub _ _
    _ ≤ ((n : ℝ) + 1) * |T n d| + 2 * ((HH n : ℕ) : ℝ) ^ 2 := by
        rw [abs_mul, abs_of_nonneg hn0]
        exact add_le_add le_rfl hrem

/-- Every divisor sum that occurs in the model is controlled by the hypothesis. -/
theorem mp_T_le (n : ℕ) (τ : ℝ) (hτ0 : 0 ≤ τ)
    (hτ : ∀ q : ℕ, Odd q → 3 ≤ q → |T n (2 * q)| ≤ τ)
    (d0 : ℕ) (hd0 : d0 ∈ d0Set) (S : Finset ℕ) (hS : S ⊆ primes7 (L n)) :
    |T n (2 * d0 * prodS S)| ≤ τ := by
  have hodd0 : Odd d0 := by
    rw [d0Set, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at hd0
    rcases hd0 with rfl | rfl | rfl | rfl
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨7, by norm_num⟩
  have hodd : Odd (d0 * prodS S) := hodd0.mul (odd_prodS (L n) S hS)
  rw [Nat.mul_assoc]
  by_cases h1 : d0 * prodS S = 1
  · rw [h1, Nat.mul_one, T_two_eq_zero, abs_zero]
    exact hτ0
  · have h3 : 3 ≤ d0 * prodS S := by
      obtain ⟨k, hk⟩ := hodd
      omega
    exact hτ _ hodd h3

/-- Real arithmetic of one term of the double sum. -/
theorem mp_core (a w c x Bd : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hw0 : 0 ≤ w) (hw2 : w ≤ 2)
    (hc : 0 ≤ c) (hx : |x| ≤ Bd) : |a * w * c * x| ≤ 2 * c * Bd := by
  have hB : 0 ≤ Bd := le_trans (abs_nonneg x) hx
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hw0, abs_of_nonneg hc]
  have h1 : a * w ≤ 2 := by
    have := mul_le_mul ha1 hw2 hw0 zero_le_one
    linarith
  have h2 : a * w * c ≤ 2 * c := mul_le_mul_of_nonneg_right h1 hc
  have h3 : 0 ≤ a * w * c := mul_nonneg (mul_nonneg ha0 hw0) hc
  calc a * w * c * |x| ≤ a * w * c * Bd := mul_le_mul_of_nonneg_left hx h3
    _ ≤ 2 * c * Bd := mul_le_mul_of_nonneg_right h2 hB

/-- The double sum over the wheel divisors and the sets of primes, from a bound of each term. -/
theorem mp_sum_bound (n : ℕ) (Bd : ℝ) (hBd0 : 0 ≤ Bd) (F : ℕ → Finset ℕ → ℝ)
    (hF : ∀ d0 ∈ d0Set, ∀ S ∈ (primes7 (L n)).powerset, |F d0 S| ≤ 2 * coeffS S * Bd) :
    |∑ d0 ∈ d0Set, ∑ S ∈ (primes7 (L n)).powerset, F d0 S| ≤ Bd * (8 * (L n : ℝ)) := by
  have hL1 : 1 ≤ L n := le_max_left _ _
  have hcard : d0Set.card = 4 := by decide
  calc |∑ d0 ∈ d0Set, ∑ S ∈ (primes7 (L n)).powerset, F d0 S|
      ≤ ∑ d0 ∈ d0Set, |∑ S ∈ (primes7 (L n)).powerset, F d0 S| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d0 ∈ d0Set, ∑ S ∈ (primes7 (L n)).powerset, |F d0 S| :=
        Finset.sum_le_sum (fun d0 _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ d0 ∈ d0Set, ∑ S ∈ (primes7 (L n)).powerset, 2 * coeffS S * Bd :=
        Finset.sum_le_sum (fun d0 hd0 => Finset.sum_le_sum (fun S hS => hF d0 hd0 S hS))
    _ = ∑ _d0 ∈ d0Set, 2 * Bd * ∑ S ∈ (primes7 (L n)).powerset, coeffS S := by
        apply Finset.sum_congr rfl
        intro d0 _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S _
        ring
    _ ≤ ∑ _d0 ∈ d0Set, 2 * Bd * (L n : ℝ) :=
        Finset.sum_le_sum (fun d0 _ =>
          mul_le_mul_of_nonneg_left (prod_coeffS_total (L n) hL1)
            (mul_nonneg zero_le_two hBd0))
    _ = Bd * (8 * (L n : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        push_cast
        ring

/-- The model of the statement against the centred mask coefficients, from a bound of the
divisor sums. -/
theorem m_part (n : ℕ) (τ : ℝ) (hn : 4 ≤ n) (hτ0 : 0 ≤ τ)
    (hτ : ∀ q : ℕ, Odd q → 3 ≤ q → |T n (2 * q)| ≤ τ) :
    |∑ h ∈ R n, ((n + 1 - h : ℕ) : ℝ) * M n h * (V n h - avgV n h)| ≤
      (((n : ℝ) + 1) * τ + 2 * ((HH n : ℕ) : ℝ) ^ 2) * (8 * (L n : ℝ)) := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hBd0 : 0 ≤ ((n : ℝ) + 1) * τ + 2 * ((HH n : ℕ) : ℝ) ^ 2 := by positivity
  have hre : (∑ h ∈ R n, ((n + 1 - h : ℕ) : ℝ) * M n h * (V n h - avgV n h)) =
      ∑ h ∈ R n, M n h * (((n + 1 - h : ℕ) : ℝ) * (V n h - avgV n h)) :=
    Finset.sum_congr rfl (fun h _ => by ring)
  rw [hre, mp_swap n (fun h => ((n + 1 - h : ℕ) : ℝ) * (V n h - avgV n h))]
  have hAn := An_bounds n
  apply mp_sum_bound n _ hBd0
  intro d0 hd0 S hS
  have hSsub := Finset.mem_powerset.mp hS
  have hw := w0_bounds d0
  have hT := mp_T_le n τ hτ0 hτ d0 hd0 S hSsub
  have hTw := mp_Tw n (2 * d0 * prodS S)
  have hmul : ((n : ℝ) + 1) * |T n (2 * d0 * prodS S)| ≤ ((n : ℝ) + 1) * τ :=
    mul_le_mul_of_nonneg_left hT hn0
  exact mp_core _ _ _ _ _ hAn.1 hAn.2 hw.1 hw.2 (coeffS_nonneg (L n) S hSsub)
    (by linarith)

end
end ShortLagC

namespace ShortLagC
noncomputable section
open Conjectures.Cuts.Task588ec683a63e78fb23171be6_aux

/-- A packet is at least minus its length. -/
theorem dm_lower (d : ℕ) (t : ℝ) : -(d : ℝ) ≤ packet d t := by
  unfold packet
  have h : ∀ j ∈ Finset.range d,
      (-1 : ℝ) ≤ Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t) :=
    fun j _ => Real.neg_one_le_cos _
  have h2 := Finset.sum_le_sum h
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_neg, mul_one] at h2
  exact h2

/-- Overshoot: a longer packet is at least the shorter one minus the extra length. -/
theorem dm_over (m d : ℕ) (t : ℝ) : packet m t ≤ packet (m + d) t + (d : ℝ) := by
  rw [packet_split]
  linarith [dm_lower d ((2 : ℝ) ^ m * t)]

/-- Blocks of equal length. -/
theorem dm_blocks (lam : ℕ) (t : ℝ) (b : ℕ) :
    packet (b * lam) t = ∑ i ∈ Finset.range b, packet lam ((2 : ℝ) ^ (i * lam) * t) := by
  induction b with
  | zero =>
    rw [Nat.zero_mul, Finset.sum_range_zero]
    unfold packet
    rw [Finset.sum_range_zero]
  | succ b ih =>
    rw [Finset.sum_range_succ, ← ih, show (b + 1) * lam = b * lam + lam by ring, packet_split]

/-- Jensen for the exponential over `b` blocks. -/
theorem dm_jensen (b : ℕ) (hb : 1 ≤ b) (s : ℝ) (p : ℕ → ℝ) :
    Real.exp (s * ∑ i ∈ Finset.range b, p i) ≤
      ∑ i ∈ Finset.range b, (1 / (b : ℝ)) * Real.exp (s * (b : ℝ) * p i) := by
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hw : (∑ _i ∈ Finset.range b, (1 / (b : ℝ))) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have h := convexOn_exp.map_sum_le (t := Finset.range b) (w := fun _ => 1 / (b : ℝ))
    (p := fun i => s * (b : ℝ) * p i) (fun i _ => by positivity) hw
    (fun i _ => Set.mem_univ _)
  have e : (∑ i ∈ Finset.range b, (1 / (b : ℝ)) • (s * (b : ℝ) * p i)) =
      s * ∑ i ∈ Finset.range b, p i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_eq_mul]
    field_simp
  rw [e] at h
  have e2 : (∑ i ∈ Finset.range b, (1 / (b : ℝ)) • Real.exp (s * (b : ℝ) * p i)) =
      ∑ i ∈ Finset.range b, (1 / (b : ℝ)) * Real.exp (s * (b : ℝ) * p i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_eq_mul]
  rw [e2] at h
  exact h

/-- The packet at `k / (2 q)` is unchanged when `k` grows by `q`. -/
theorem dm_shift (q lam k : ℕ) (hq : 1 ≤ q) :
    packet lam (((k + q : ℕ) : ℝ) / (2 * (q : ℝ))) = packet lam ((k : ℝ) / (2 * (q : ℝ))) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  unfold packet
  apply Finset.sum_congr rfl
  intro j _
  have e : 2 * Real.pi * (2 : ℝ) ^ (j + 1) * (((k + q : ℕ) : ℝ) / (2 * (q : ℝ))) =
      2 * Real.pi * (2 : ℝ) ^ (j + 1) * ((k : ℝ) / (2 * (q : ℝ))) +
        ((2 ^ j : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast
    field_simp
    ring
  rw [e, Real.cos_add_nat_mul_two_pi]

/-- The packet at `k / (2 q)` depends on `k` modulo `q` only. -/
theorem dm_mod (q lam k : ℕ) (hq : 1 ≤ q) :
    packet lam (((k % q : ℕ) : ℝ) / (2 * (q : ℝ))) = packet lam ((k : ℝ) / (2 * (q : ℝ))) := by
  have key : ∀ c r : ℕ, packet lam (((r + q * c : ℕ) : ℝ) / (2 * (q : ℝ))) =
      packet lam ((r : ℝ) / (2 * (q : ℝ))) := by
    intro c
    induction c with
    | zero =>
      intro r
      rw [Nat.mul_zero, Nat.add_zero]
    | succ c ih =>
      intro r
      have e : r + q * (c + 1) = (r + q * c) + q := by ring
      rw [e, dm_shift q lam (r + q * c) hq, ih]
  have h := key (k / q) (k % q)
  rw [Nat.mod_add_div] at h
  exact h.symm

/-- Multiplication by a power of two is injective on the residues below an odd `q`. -/
theorem dm_inj (q o : ℕ) (hodd : Odd q) :
    ∀ r ∈ Finset.Icc 1 (q - 1), ∀ r' ∈ Finset.Icc 1 (q - 1),
      (2 ^ o * r) % q = (2 ^ o * r') % q → r = r' := by
  intro r hr r' hr' h
  rw [Finset.mem_Icc] at hr hr'
  have hcop : Nat.gcd q (2 ^ o) = 1 := (Nat.coprime_two_right.mpr hodd).pow_right o
  have h1 : 2 ^ o * r ≡ 2 ^ o * r' [MOD q] := h
  have h2 : r ≡ r' [MOD q] := Nat.ModEq.cancel_left_of_coprime hcop h1
  exact Nat.ModEq.eq_of_lt_of_lt h2 (by omega) (by omega)

/-- A nonnegative function summed along an injective map into a finite set. -/
theorem dm_sum_inj (u v : Finset ℕ) (i : ℕ → ℕ) (F : ℕ → ℝ) (hF : ∀ x, 0 ≤ F x)
    (hmaps : ∀ r ∈ u, i r ∈ v) (hinj : ∀ r ∈ u, ∀ r' ∈ u, i r = i r' → r = r') :
    (∑ r ∈ u, F (i r)) ≤ ∑ x ∈ v, F x := by
  rw [← Finset.sum_image hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    exact hmaps r hr
  · intro x _ _
    exact hF x

/-- The index set of the fractions is two copies of the nonzero residues. -/
theorem dm_Kset (q : ℕ) (hq : 3 ≤ q) (Φ : ℕ → ℝ) (hΦ : ∀ k, Φ (k + q) = Φ k) :
    (∑ k ∈ (Finset.Icc 1 (2 * q - 1)).erase q, Φ k) =
      2 * ∑ r ∈ Finset.Icc 1 (q - 1), Φ r := by
  have hset : (Finset.Icc 1 (2 * q - 1)).erase q =
      Finset.Icc 1 (q - 1) ∪ (Finset.Icc 1 (q - 1)).image (fun r => r + q) := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hne, h1, h2⟩
      by_cases hk : k < q
      · left
        omega
      · right
        exact ⟨k - q, by omega, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨r, ⟨h1, h2⟩, rfl⟩)
      · omega
      · omega
  have hdisj : Disjoint (Finset.Icc 1 (q - 1))
      ((Finset.Icc 1 (q - 1)).image (fun r => r + q)) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hk'
    rw [Finset.mem_Icc] at hk hr
    omega
  rw [hset, Finset.sum_union hdisj,
    Finset.sum_image (fun x _ y _ h => Nat.add_right_cancel h)]
  have e : (∑ x ∈ Finset.Icc 1 (q - 1), Φ (x + q)) = ∑ x ∈ Finset.Icc 1 (q - 1), Φ x :=
    Finset.sum_congr rfl (fun x _ => hΦ x)
  rw [e]
  ring

/-- The exponential moment of a short packet over the grid `r / (2 q)`, `r < q`. -/
theorem dm_grid (q lam : ℕ) (σ : ℝ) (hq : 1 ≤ q) (hσ : 0 ≤ σ) (hlam : 2 ^ lam ≤ q) :
    (∑ r ∈ Finset.range q, Real.exp (σ * packet lam ((r : ℝ) / (2 * (q : ℝ))))) ≤
      2 * (q : ℝ) * Real.exp (2 * Real.pi * σ) * Real.cosh σ ^ lam := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hf : Continuous (fun t : ℝ => Real.exp (σ * packet lam t)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_packet lam))
  have hlamR : (2 : ℝ) ^ lam ≤ (q : ℝ) := by exact_mod_cast hlam
  have hE : Real.exp (2 * Real.pi * σ) * Real.exp (-(2 * Real.pi * σ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpt : ∀ r : ℕ, Real.exp (σ * packet lam ((r : ℝ) / (2 * (q : ℝ)))) ≤
      (2 * (q : ℝ) * Real.exp (2 * Real.pi * σ)) *
        ∫ t in ((r : ℝ) / (2 * (q : ℝ)))..(((r + 1 : ℕ) : ℝ) / (2 * (q : ℝ))),
          Real.exp (σ * packet lam t) := by
    intro r
    have hlen : ((r + 1 : ℕ) : ℝ) / (2 * (q : ℝ)) - (r : ℝ) / (2 * (q : ℝ)) =
        1 / (2 * (q : ℝ)) := by
      push_cast
      field_simp
      ring
    have hle : (r : ℝ) / (2 * (q : ℝ)) ≤ ((r + 1 : ℕ) : ℝ) / (2 * (q : ℝ)) := by
      have h0 : (0 : ℝ) < 1 / (2 * (q : ℝ)) := by positivity
      linarith
    have hlow : ∀ t ∈ Set.Icc ((r : ℝ) / (2 * (q : ℝ))) (((r + 1 : ℕ) : ℝ) / (2 * (q : ℝ))),
        Real.exp (σ * packet lam ((r : ℝ) / (2 * (q : ℝ)))) * Real.exp (-(2 * Real.pi * σ)) ≤
          Real.exp (σ * packet lam t) := by
      intro t ht
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hl : |packet lam ((r : ℝ) / (2 * (q : ℝ))) - packet lam t| ≤
          2 * Real.pi * (2 : ℝ) ^ (lam + 1) * |(r : ℝ) / (2 * (q : ℝ)) - t| :=
        LongLag0b.hc_lip lam _ _
      have hd : |(r : ℝ) / (2 * (q : ℝ)) - t| ≤ 1 / (2 * (q : ℝ)) := by
        rw [abs_le]
        constructor
        · linarith [ht.2]
        · have h0 : (0 : ℝ) < 1 / (2 * (q : ℝ)) := by positivity
          linarith [ht.1]
      have hc : 2 * Real.pi * (2 : ℝ) ^ (lam + 1) * |(r : ℝ) / (2 * (q : ℝ)) - t| ≤ 2 * Real.pi := by
        have h1 : 2 * Real.pi * (2 : ℝ) ^ (lam + 1) * |(r : ℝ) / (2 * (q : ℝ)) - t| ≤
            2 * Real.pi * (2 : ℝ) ^ (lam + 1) * (1 / (2 * (q : ℝ))) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
        have h2 : 2 * Real.pi * (2 : ℝ) ^ (lam + 1) * (1 / (2 * (q : ℝ))) =
            2 * Real.pi * ((2 : ℝ) ^ lam / (q : ℝ)) := by
          rw [pow_succ]
          field_simp
        have h3 : (2 : ℝ) ^ lam / (q : ℝ) ≤ 1 := (div_le_one hq0).mpr hlamR
        have h4 : 2 * Real.pi * ((2 : ℝ) ^ lam / (q : ℝ)) ≤ 2 * Real.pi * 1 :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        linarith
      have hdiff : packet lam ((r : ℝ) / (2 * (q : ℝ))) - packet lam t ≤ 2 * Real.pi :=
        le_trans (le_abs_self _) (le_trans hl hc)
      have hmul := mul_le_mul_of_nonneg_left hdiff hσ
      linarith
    have hint : (((r + 1 : ℕ) : ℝ) / (2 * (q : ℝ)) - (r : ℝ) / (2 * (q : ℝ))) *
        (Real.exp (σ * packet lam ((r : ℝ) / (2 * (q : ℝ)))) * Real.exp (-(2 * Real.pi * σ))) ≤
        ∫ t in ((r : ℝ) / (2 * (q : ℝ)))..(((r + 1 : ℕ) : ℝ) / (2 * (q : ℝ))),
          Real.exp (σ * packet lam t) := by
      have hi1 : IntervalIntegrable (fun _ : ℝ =>
          Real.exp (σ * packet lam ((r : ℝ) / (2 * (q : ℝ)))) * Real.exp (-(2 * Real.pi * σ)))
          MeasureTheory.volume ((r : ℝ) / (2 * (q : ℝ))) (((r + 1 : ℕ) : ℝ) / (2 * (q : ℝ))) :=
        continuous_const.intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun t : ℝ => Real.exp (σ * packet lam t))
          MeasureTheory.volume ((r : ℝ) / (2 * (q : ℝ))) (((r + 1 : ℕ) : ℝ) / (2 * (q : ℝ))) :=
        hf.intervalIntegrable _ _
      have h := intervalIntegral.integral_mono_on hle hi1 hi2 hlow
      rw [intervalIntegral.integral_const, smul_eq_mul] at h
      exact h
    rw [hlen] at hint
    have e : Real.exp (σ * packet lam ((r : ℝ) / (2 * (q : ℝ)))) =
        (2 * (q : ℝ) * Real.exp (2 * Real.pi * σ)) * (1 / (2 * (q : ℝ)) *
          (Real.exp (σ * packet lam ((r : ℝ) / (2 * (q : ℝ)))) *
            Real.exp (-(2 * Real.pi * σ)))) := by
      have e1 : (2 * (q : ℝ) * Real.exp (2 * Real.pi * σ)) * (1 / (2 * (q : ℝ)) *
          (Real.exp (σ * packet lam ((r : ℝ) / (2 * (q : ℝ)))) *
            Real.exp (-(2 * Real.pi * σ)))) =
          Real.exp (σ * packet lam ((r : ℝ) / (2 * (q : ℝ)))) *
            (Real.exp (2 * Real.pi * σ) * Real.exp (-(2 * Real.pi * σ))) := by
        field_simp
      rw [e1, hE, mul_one]
    calc Real.exp (σ * packet lam ((r : ℝ) / (2 * (q : ℝ))))
        = (2 * (q : ℝ) * Real.exp (2 * Real.pi * σ)) * (1 / (2 * (q : ℝ)) *
          (Real.exp (σ * packet lam ((r : ℝ) / (2 * (q : ℝ)))) *
            Real.exp (-(2 * Real.pi * σ)))) := e
      _ ≤ (2 * (q : ℝ) * Real.exp (2 * Real.pi * σ)) *
          ∫ t in ((r : ℝ) / (2 * (q : ℝ)))..(((r + 1 : ℕ) : ℝ) / (2 * (q : ℝ))),
            Real.exp (σ * packet lam t) := mul_le_mul_of_nonneg_left hint (by positivity)
  have hsum : (∑ r ∈ Finset.range q,
      ∫ t in ((r : ℝ) / (2 * (q : ℝ)))..(((r + 1 : ℕ) : ℝ) / (2 * (q : ℝ))),
        Real.exp (σ * packet lam t)) =
      ∫ t in (((0 : ℕ) : ℝ) / (2 * (q : ℝ)))..(((q : ℕ) : ℝ) / (2 * (q : ℝ))),
        Real.exp (σ * packet lam t) :=
    intervalIntegral.sum_integral_adjacent_intervals (a := fun r : ℕ => (r : ℝ) / (2 * (q : ℝ)))
      (fun r _ => hf.intervalIntegrable (μ := MeasureTheory.volume) _ _)
  have h0 : ((0 : ℕ) : ℝ) / (2 * (q : ℝ)) = 0 := by
    rw [Nat.cast_zero, zero_div]
  have hhalf : ((q : ℕ) : ℝ) / (2 * (q : ℝ)) = 1 / 2 := by
    field_simp
  rw [h0, hhalf] at hsum
  have hhalf_le : (∫ t in (0 : ℝ)..(1 / 2), Real.exp (σ * packet lam t)) ≤
      ∫ t in (0 : ℝ)..1, Real.exp (σ * packet lam t) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := MeasureTheory.volume) 0 (1 / 2))
      (hf.intervalIntegrable (μ := MeasureTheory.volume) (1 / 2) 1)
    have hnn : 0 ≤ ∫ t in (1 / 2 : ℝ)..1, Real.exp (σ * packet lam t) :=
      intervalIntegral.integral_nonneg (by norm_num) (fun t _ => (Real.exp_pos _).le)
    linarith
  have hmom := exponentialMoment lam σ
  have hK : (0 : ℝ) ≤ 2 * (q : ℝ) * Real.exp (2 * Real.pi * σ) := by positivity
  calc (∑ r ∈ Finset.range q, Real.exp (σ * packet lam ((r : ℝ) / (2 * (q : ℝ)))))
      ≤ ∑ r ∈ Finset.range q, (2 * (q : ℝ) * Real.exp (2 * Real.pi * σ)) *
          ∫ t in ((r : ℝ) / (2 * (q : ℝ)))..(((r + 1 : ℕ) : ℝ) / (2 * (q : ℝ))),
            Real.exp (σ * packet lam t) := Finset.sum_le_sum (fun r _ => hpt r)
    _ = (2 * (q : ℝ) * Real.exp (2 * Real.pi * σ)) *
          ∫ t in (0 : ℝ)..(1 / 2), Real.exp (σ * packet lam t) := by
        rw [← Finset.mul_sum, hsum]
    _ ≤ (2 * (q : ℝ) * Real.exp (2 * Real.pi * σ)) * Real.cosh σ ^ lam :=
        mul_le_mul_of_nonneg_left (le_trans hhalf_le hmom) hK

/-- The exponential moment of the packet over the fractions `k / (2 q)`, `q` odd, `q` not dividing
`k`: blocks of length at most `log2 q`, doubling permutes the nonzero residues. -/
theorem disc_moment (q m b : ℕ) (s : ℝ) (hq : 3 ≤ q) (hodd : Odd q) (hs : 0 ≤ s)
    (hb : 1 ≤ b) (hm : m ≤ b * Nat.log 2 q) :
    (∑ k ∈ (Finset.Icc 1 (2 * q - 1)).erase q,
      Real.exp (s * packet m ((k : ℝ) / (2 * (q : ℝ))))) ≤
      4 * (q : ℝ) * Real.exp ((2 * Real.pi + 1) * (s * (b : ℝ))) *
        Real.cosh (s * (b : ℝ)) ^ (m / b + 1) := by
  have hq1 : 1 ≤ q := by omega
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  -- the block length
  obtain ⟨lam, hlam⟩ : ∃ lam : ℕ, lam = (m + b - 1) / b := ⟨_, rfl⟩
  have hlam1 : m ≤ b * lam := by
    rw [hlam]
    have h1 := Nat.div_add_mod (m + b - 1) b
    have h2 := Nat.mod_lt (m + b - 1) (by omega : b > 0)
    omega
  have hlam2 : b * lam ≤ m + b - 1 := by
    rw [hlam]
    exact Nat.mul_div_le _ _
  have hlam3 : lam ≤ Nat.log 2 q := by
    rw [hlam]
    have h1 : m + b - 1 < b * (Nat.log 2 q + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have h2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (by rwa [Nat.mul_comm] at h1 :
      m + b - 1 < (Nat.log 2 q + 1) * b)
    omega
  have hlam4 : lam ≤ m / b + 1 := by
    rw [hlam]
    have h1 : m + b - 1 < (m / b + 1 + 1) * b := by
      have h2 := Nat.div_add_mod m b
      have h3 := Nat.mod_lt m (by omega : b > 0)
      have h4 : (m / b + 1 + 1) * b = b * (m / b) + 2 * b := by ring
      omega
    have h5 := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr h1
    omega
  have hpow : 2 ^ lam ≤ q := le_trans (Nat.pow_le_pow_right (by norm_num) hlam3)
    (Nat.pow_log_le_self 2 (by omega))
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b * lam = m + d := ⟨b * lam - m, by omega⟩
  have hdb : (d : ℝ) ≤ (b : ℝ) := by
    have : d ≤ b := by omega
    exact_mod_cast this
  -- pointwise bound for one fraction
  have hpt : ∀ k : ℕ, Real.exp (s * packet m ((k : ℝ) / (2 * (q : ℝ)))) ≤
      Real.exp (s * (b : ℝ)) * ∑ i ∈ Finset.range b, (1 / (b : ℝ)) *
        Real.exp (s * (b : ℝ) * packet lam ((((2 ^ (i * lam) * k) % q : ℕ) : ℝ) / (2 * (q : ℝ)))) := by
    intro k
    have h1 : packet m ((k : ℝ) / (2 * (q : ℝ))) ≤
        packet (b * lam) ((k : ℝ) / (2 * (q : ℝ))) + (d : ℝ) := by
      rw [hd]
      exact dm_over m d _
    have h2 : packet (b * lam) ((k : ℝ) / (2 * (q : ℝ))) =
        ∑ i ∈ Finset.range b,
          packet lam ((((2 ^ (i * lam) * k) % q : ℕ) : ℝ) / (2 * (q : ℝ))) := by
      rw [dm_blocks]
      apply Finset.sum_congr rfl
      intro i _
      rw [dm_mod q lam (2 ^ (i * lam) * k) hq1]
      congr 1
      push_cast
      ring
    have h3 : s * packet m ((k : ℝ) / (2 * (q : ℝ))) ≤
        s * (b : ℝ) + s * ∑ i ∈ Finset.range b,
          packet lam ((((2 ^ (i * lam) * k) % q : ℕ) : ℝ) / (2 * (q : ℝ))) := by
      rw [← h2]
      have h4 := mul_le_mul_of_nonneg_left h1 hs
      have h5 := mul_le_mul_of_nonneg_left hdb hs
      linarith
    calc Real.exp (s * packet m ((k : ℝ) / (2 * (q : ℝ))))
        ≤ Real.exp (s * (b : ℝ) + s * ∑ i ∈ Finset.range b,
          packet lam ((((2 ^ (i * lam) * k) % q : ℕ) : ℝ) / (2 * (q : ℝ)))) :=
          Real.exp_le_exp.mpr h3
      _ = Real.exp (s * (b : ℝ)) * Real.exp (s * ∑ i ∈ Finset.range b,
          packet lam ((((2 ^ (i * lam) * k) % q : ℕ) : ℝ) / (2 * (q : ℝ)))) := Real.exp_add _ _
      _ ≤ Real.exp (s * (b : ℝ)) * ∑ i ∈ Finset.range b, (1 / (b : ℝ)) *
          Real.exp (s * (b : ℝ) *
            packet lam ((((2 ^ (i * lam) * k) % q : ℕ) : ℝ) / (2 * (q : ℝ)))) :=
          mul_le_mul_of_nonneg_left (dm_jensen b hb s _) (Real.exp_pos _).le
  -- the sum over the fractions of one block
  have hgrid := dm_grid q lam (s * (b : ℝ)) hq1 (by positivity) hpow
  have hblock : ∀ i : ℕ, (∑ k ∈ (Finset.Icc 1 (2 * q - 1)).erase q,
      Real.exp (s * (b : ℝ) *
        packet lam ((((2 ^ (i * lam) * k) % q : ℕ) : ℝ) / (2 * (q : ℝ))))) ≤
      2 * (2 * (q : ℝ) * Real.exp (2 * Real.pi * (s * (b : ℝ))) *
        Real.cosh (s * (b : ℝ)) ^ lam) := by
    intro i
    have hper : ∀ k : ℕ, Real.exp (s * (b : ℝ) *
        packet lam ((((2 ^ (i * lam) * (k + q)) % q : ℕ) : ℝ) / (2 * (q : ℝ)))) =
        Real.exp (s * (b : ℝ) *
          packet lam ((((2 ^ (i * lam) * k) % q : ℕ) : ℝ) / (2 * (q : ℝ)))) := by
      intro k
      have e : (2 ^ (i * lam) * (k + q)) % q = (2 ^ (i * lam) * k) % q := by
        rw [Nat.mul_add, Nat.add_mul_mod_self_right]
      rw [e]
    rw [dm_Kset q hq (fun k => Real.exp (s * (b : ℝ) *
      packet lam ((((2 ^ (i * lam) * k) % q : ℕ) : ℝ) / (2 * (q : ℝ))))) hper]
    have hinj := dm_sum_inj (Finset.Icc 1 (q - 1)) (Finset.range q)
      (fun r => (2 ^ (i * lam) * r) % q)
      (fun x => Real.exp (s * (b : ℝ) * packet lam ((x : ℝ) / (2 * (q : ℝ)))))
      (fun x => (Real.exp_pos _).le)
      (fun r _ => Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
      (dm_inj q (i * lam) hodd)
    exact mul_le_mul_of_nonneg_left (le_trans hinj hgrid) (by norm_num)
  -- total
  have hb1 : (1 / (b : ℝ)) * (b : ℝ) = 1 := by field_simp
  have hc1 : (1 : ℝ) ≤ Real.cosh (s * (b : ℝ)) := Real.one_le_cosh _
  have hcpow : Real.cosh (s * (b : ℝ)) ^ lam ≤ Real.cosh (s * (b : ℝ)) ^ (m / b + 1) :=
    pow_le_pow_right₀ hc1 hlam4
  have hB0 : (0 : ℝ) ≤ 2 * (2 * (q : ℝ) * Real.exp (2 * Real.pi * (s * (b : ℝ))) *
      Real.cosh (s * (b : ℝ)) ^ lam) := by positivity
  calc (∑ k ∈ (Finset.Icc 1 (2 * q - 1)).erase q,
        Real.exp (s * packet m ((k : ℝ) / (2 * (q : ℝ)))))
      ≤ ∑ k ∈ (Finset.Icc 1 (2 * q - 1)).erase q,
          Real.exp (s * (b : ℝ)) * ∑ i ∈ Finset.range b, (1 / (b : ℝ)) *
            Real.exp (s * (b : ℝ) *
              packet lam ((((2 ^ (i * lam) * k) % q : ℕ) : ℝ) / (2 * (q : ℝ)))) :=
        Finset.sum_le_sum (fun k _ => hpt k)
    _ = Real.exp (s * (b : ℝ)) * ∑ i ∈ Finset.range b, (1 / (b : ℝ)) *
          ∑ k ∈ (Finset.Icc 1 (2 * q - 1)).erase q,
            Real.exp (s * (b : ℝ) *
              packet lam ((((2 ^ (i * lam) * k) % q : ℕ) : ℝ) / (2 * (q : ℝ)))) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
    _ ≤ Real.exp (s * (b : ℝ)) * ∑ _i ∈ Finset.range b, (1 / (b : ℝ)) *
          (2 * (2 * (q : ℝ) * Real.exp (2 * Real.pi * (s * (b : ℝ))) *
            Real.cosh (s * (b : ℝ)) ^ lam)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (hblock i) (by positivity)
    _ = Real.exp (s * (b : ℝ)) * (2 * (2 * (q : ℝ) * Real.exp (2 * Real.pi * (s * (b : ℝ))) *
          Real.cosh (s * (b : ℝ)) ^ lam)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc ((b : ℕ) : ℝ),
          mul_comm ((b : ℕ) : ℝ), hb1, one_mul]
    _ ≤ Real.exp (s * (b : ℝ)) * (2 * (2 * (q : ℝ) * Real.exp (2 * Real.pi * (s * (b : ℝ))) *
          Real.cosh (s * (b : ℝ)) ^ (m / b + 1))) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left hcpow (by positivity)
    _ = 4 * (q : ℝ) * Real.exp ((2 * Real.pi + 1) * (s * (b : ℝ))) *
          Real.cosh (s * (b : ℝ)) ^ (m / b + 1) := by
        have e : Real.exp ((2 * Real.pi + 1) * (s * (b : ℝ))) =
            Real.exp (s * (b : ℝ)) * Real.exp (2 * Real.pi * (s * (b : ℝ))) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [e]
        ring

end
end ShortLagC

namespace ShortLagC
noncomputable section
open Conjectures.Cuts.Task588ec683a63e78fb23171be6_aux

/-- The mask near a point `c` at scale `2 ^ (-m)`: the head of the packet at `c` against the
exponential moment of the tail. -/
theorem ls_one (n m : ℕ) (c s : ℝ) (hs : 0 ≤ s) (hmL : m ≤ L n) :
    (∫ t in (c - (2 : ℝ)⁻¹ ^ m)..(c + (2 : ℝ)⁻¹ ^ m),
        (Aset n).indicator (fun _ => (1 : ℝ)) t) ≤
      2 * (2 : ℝ)⁻¹ ^ m * (Real.exp (s * (packet m c + 4 * Real.pi - (L n : ℝ) / 2)) *
        Real.cosh s ^ (L n - m)) := by
  have hδpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
  have hLpos : 0 < L n := by
    unfold L
    omega
  have hLr : (0 : ℝ) < (L n : ℝ) := by exact_mod_cast hLpos
  have htail_cont : Continuous (fun t : ℝ => packet (L n - m) ((2 : ℝ) ^ m * t)) :=
    (continuous_packet (L n - m)).comp (continuous_const.mul continuous_id)
  have hiA := intervalIntegrable_indicator_one (measurable_Aset n)
    (a := c - (2 : ℝ)⁻¹ ^ m) (b := c + (2 : ℝ)⁻¹ ^ m)
  have he_cont : Continuous (fun t : ℝ =>
      Real.exp (s * (packet m c + 4 * Real.pi - (L n : ℝ) / 2)) *
        Real.exp (s * packet (L n - m) ((2 : ℝ) ^ m * t))) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul htail_cont))
  have hpt : ∀ t ∈ Set.Icc (c - (2 : ℝ)⁻¹ ^ m) (c + (2 : ℝ)⁻¹ ^ m),
      (Aset n).indicator (fun _ => (1 : ℝ)) t ≤
        Real.exp (s * (packet m c + 4 * Real.pi - (L n : ℝ) / 2)) *
          Real.exp (s * packet (L n - m) ((2 : ℝ) ^ m * t)) := by
    intro t ht
    rw [← Real.exp_add]
    by_cases hA : t ∈ Aset n
    · rw [Set.indicator_of_mem hA]
      have hK : (L n : ℝ) / 2 < packet (L n) t := by
        change (1 / 2 : ℝ) < packet (L n) t / (L n : ℝ) at hA
        have := (lt_div_iff₀ hLr).mp hA
        linarith
      have hsp : packet (L n) t = packet m t + packet (L n - m) ((2 : ℝ) ^ m * t) := by
        have hadd : m + (L n - m) = L n := Nat.add_sub_of_le hmL
        conv_lhs => rw [← hadd]
        exact packet_split m (L n - m) t
      have htc : |t - c| ≤ (2 : ℝ)⁻¹ ^ m := by
        rw [abs_le]
        constructor <;> linarith [ht.1, ht.2]
      have hlip := (abs_le.mp (packet_lipschitz m t c htc)).2
      have h0 : 0 ≤ packet m c + 4 * Real.pi - (L n : ℝ) / 2 +
          packet (L n - m) ((2 : ℝ) ^ m * t) := by linarith
      have h1 := mul_nonneg hs h0
      exact Real.one_le_exp_iff.mpr (by linarith)
    · rw [Set.indicator_of_notMem hA]
      exact (Real.exp_pos _).le
  have hstep1 :
      (∫ t in (c - (2 : ℝ)⁻¹ ^ m)..(c + (2 : ℝ)⁻¹ ^ m),
          (Aset n).indicator (fun _ => (1 : ℝ)) t) ≤
        Real.exp (s * (packet m c + 4 * Real.pi - (L n : ℝ) / 2)) *
          ∫ t in (c - (2 : ℝ)⁻¹ ^ m)..(c + (2 : ℝ)⁻¹ ^ m),
            Real.exp (s * packet (L n - m) ((2 : ℝ) ^ m * t)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith) hiA (he_cont.intervalIntegrable ..) hpt
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hsub : (∫ t in (c - (2 : ℝ)⁻¹ ^ m)..(c + (2 : ℝ)⁻¹ ^ m),
        Real.exp (s * packet (L n - m) ((2 : ℝ) ^ m * t))) =
      2 * (2 : ℝ)⁻¹ ^ m * ∫ w in (0 : ℝ)..1, Real.exp (s * packet (L n - m) w) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun w => Real.exp (s * packet (L n - m) w)) h2m_pos.ne'
      (a := c - (2 : ℝ)⁻¹ ^ m) (b := c + (2 : ℝ)⁻¹ ^ m)
    rw [hcomp, smul_eq_mul]
    have hmul : (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
    have hl : (2 : ℝ) ^ m * (c - (2 : ℝ)⁻¹ ^ m) = (2 : ℝ) ^ m * c - 1 := by rw [mul_sub, hmul]
    have hr' : (2 : ℝ) ^ m * (c + (2 : ℝ)⁻¹ ^ m) = (2 : ℝ) ^ m * c + 1 := by rw [mul_add, hmul]
    rw [hl, hr']
    have hper : Function.Periodic (fun w => Real.exp (s * packet (L n - m) w)) 1 :=
      fun w => congrArg (fun u => Real.exp (s * u)) (periodic_packet (L n - m) w)
    have hcont : Continuous (fun w => Real.exp (s * packet (L n - m) w)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_packet (L n - m)))
    rw [periodic_integral_len2 _ hcont hper ((2 : ℝ) ^ m * c)]
    have hinv : ((2 : ℝ) ^ m)⁻¹ = (2 : ℝ)⁻¹ ^ m := by rw [inv_pow]
    rw [hinv]
    ring
  have hmom := exponentialMoment (L n - m) s
  rw [hsub] at hstep1
  have h3 : 2 * (2 : ℝ)⁻¹ ^ m * ∫ w in (0 : ℝ)..1, Real.exp (s * packet (L n - m) w) ≤
      2 * (2 : ℝ)⁻¹ ^ m * Real.cosh s ^ (L n - m) :=
    mul_le_mul_of_nonneg_left hmom (by positivity)
  have h4 := mul_le_mul_of_nonneg_left h3
    (Real.exp_pos (s * (packet m c + 4 * Real.pi - (L n : ℝ) / 2))).le
  have e : Real.exp (s * (packet m c + 4 * Real.pi - (L n : ℝ) / 2)) *
      (2 * (2 : ℝ)⁻¹ ^ m * Real.cosh s ^ (L n - m)) =
      2 * (2 : ℝ)⁻¹ ^ m * (Real.exp (s * (packet m c + 4 * Real.pi - (L n : ℝ) / 2)) *
        Real.cosh s ^ (L n - m)) := by ring
  rw [e] at h4
  exact le_trans hstep1 h4

/-- Real arithmetic of the exponent. -/
theorem ls_core (Lr br lr : ℝ) (hb : 1 ≤ br) (hl : lr * br ≤ Lr) :
    1 / (2 * br) * (4 * Real.pi - Lr / 2) + Lr / (8 * br) +
      (2 * Real.pi + 1) * (1 / (2 * br) * br) + (Lr / (16 * br) + 1 / 8) ≤ 11 - lr / 16 := by
  have hb0 : (0 : ℝ) < br := by linarith
  have hx : lr ≤ Lr / br := (le_div_iff₀ hb0).mpr hl
  have h2 : 2 * Real.pi / br ≤ 2 * Real.pi := div_le_self (by positivity) hb
  have e : 1 / (2 * br) * (4 * Real.pi - Lr / 2) + Lr / (8 * br) +
      (2 * Real.pi + 1) * (1 / (2 * br) * br) + (Lr / (16 * br) + 1 / 8) =
      2 * Real.pi / br + Real.pi + 5 / 8 - (Lr / br) / 16 := by
    field_simp
    ring
  rw [e]
  have hpi := Real.pi_lt_d2
  linarith

/-- The mask near the fractions `k / (2 q)` at scale `2 ^ (-m)`, summed over `k`: a power saving
in `q`. -/
theorem local_sum : ∃ C : ℝ, 0 < C ∧ ∀ (n q m : ℕ), 4 ≤ n → 3 ≤ q → Odd q →
    Nat.log 2 q ≤ m → m ≤ L n / 2 →
    (∑ k ∈ (Finset.Icc 1 (2 * q - 1)).erase q,
      ∫ t in ((k : ℝ) / (2 * (q : ℝ)) - (2 : ℝ)⁻¹ ^ m)..((k : ℝ) / (2 * (q : ℝ)) + (2 : ℝ)⁻¹ ^ m),
        (Aset n).indicator (fun _ => (1 : ℝ)) t) ≤
      C * (q : ℝ) * (2 : ℝ)⁻¹ ^ m * Real.exp (-((Nat.log 2 q : ℕ) : ℝ) / 16) := by
  refine ⟨8 * Real.exp 11, by positivity, fun n q m _hn hq hodd hlm hmL => ?_⟩
  have hl1 : 1 ≤ Nat.log 2 q := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hmL' : m ≤ L n := le_trans hmL (Nat.div_le_self _ 2)
  have h2m : 2 * m ≤ L n := by omega
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = (m + Nat.log 2 q - 1) / Nat.log 2 q := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod (m + Nat.log 2 q - 1) (Nat.log 2 q)
  have hml := Nat.mod_lt (m + Nat.log 2 q - 1) (by omega : Nat.log 2 q > 0)
  rw [← hb] at hdm
  have hmb : m ≤ b * Nat.log 2 q := by
    rw [Nat.mul_comm]
    omega
  have hbl : b * Nat.log 2 q ≤ L n := by
    rw [Nat.mul_comm]
    omega
  have hb1 : 1 ≤ b := by
    by_contra h0
    have hb0 : b = 0 := by omega
    rw [hb0] at hmb
    omega
  have hbr : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
  have hb0 : (0 : ℝ) < (b : ℝ) := by linarith
  have hs : (0 : ℝ) ≤ 1 / (2 * (b : ℝ)) := by positivity
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hδ0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
  have hdisc := disc_moment q m b (1 / (2 * (b : ℝ))) hq hodd hs hb1 hmb
  -- the two cosh powers
  have hX2 : Real.cosh (1 / (2 * (b : ℝ))) ^ (L n - m) ≤
      Real.exp ((L n : ℝ) / (8 * (b : ℝ))) := by
    have h1 : Real.cosh (1 / (2 * (b : ℝ))) ^ (L n - m) ≤
        Real.exp ((1 / (2 * (b : ℝ))) ^ 2 / 2) ^ (L n - m) :=
      pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) _
    rw [← Real.exp_nat_mul] at h1
    refine le_trans h1 (Real.exp_le_exp.mpr ?_)
    have h2 : ((L n - m : ℕ) : ℝ) ≤ (L n : ℝ) := by exact_mod_cast Nat.sub_le (L n) m
    have h3 : (1 / (2 * (b : ℝ))) ^ 2 / 2 ≤ 1 / (8 * (b : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h6 : (1 / (2 * (b : ℝ))) ^ 2 * (b : ℝ) = 1 / (4 * (b : ℝ)) := by
        field_simp
        ring
      have h9 : (1 : ℝ) / (4 * (b : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      calc (1 / (2 * (b : ℝ))) ^ 2 * (8 * (b : ℝ))
          = 8 * ((1 / (2 * (b : ℝ))) ^ 2 * (b : ℝ)) := by ring
        _ = 8 * (1 / (4 * (b : ℝ))) := by rw [h6]
        _ ≤ 8 * (1 / 4) := mul_le_mul_of_nonneg_left h9 (by norm_num)
        _ = 1 * 2 := by norm_num
    have h7 : (0 : ℝ) ≤ (1 / (2 * (b : ℝ))) ^ 2 / 2 := by positivity
    have h8 : (0 : ℝ) ≤ (L n : ℝ) := Nat.cast_nonneg _
    calc ((L n - m : ℕ) : ℝ) * ((1 / (2 * (b : ℝ))) ^ 2 / 2)
        ≤ (L n : ℝ) * ((1 / (2 * (b : ℝ))) ^ 2 / 2) := mul_le_mul_of_nonneg_right h2 h7
      _ ≤ (L n : ℝ) * (1 / (8 * (b : ℝ))) := mul_le_mul_of_nonneg_left h3 h8
      _ = (L n : ℝ) / (8 * (b : ℝ)) := by ring
  have hsb : 1 / (2 * (b : ℝ)) * (b : ℝ) = 1 / 2 := by
    field_simp
  have hX4 : Real.cosh (1 / (2 * (b : ℝ)) * (b : ℝ)) ^ (m / b + 1) ≤
      Real.exp ((L n : ℝ) / (16 * (b : ℝ)) + 1 / 8) := by
    rw [hsb]
    have h1 : Real.cosh (1 / 2) ^ (m / b + 1) ≤ Real.exp ((1 / 2 : ℝ) ^ 2 / 2) ^ (m / b + 1) :=
      pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) _
    rw [← Real.exp_nat_mul] at h1
    refine le_trans h1 (Real.exp_le_exp.mpr ?_)
    have h2 : ((m / b : ℕ) : ℝ) ≤ (m : ℝ) / (b : ℝ) := Nat.cast_div_le
    have h3 : (m : ℝ) ≤ (L n : ℝ) / 2 := by
      have : (2 : ℝ) * (m : ℝ) ≤ (L n : ℝ) := by exact_mod_cast h2m
      linarith
    have h4 : (m : ℝ) / (b : ℝ) ≤ (L n : ℝ) / 2 / (b : ℝ) :=
      div_le_div_of_nonneg_right h3 hb0.le
    have h5 : (L n : ℝ) / 2 / (b : ℝ) = (L n : ℝ) / (2 * (b : ℝ)) := by
      rw [div_div]
    have e : (((m / b + 1 : ℕ)) : ℝ) * ((1 / 2 : ℝ) ^ 2 / 2) =
        ((m / b : ℕ) : ℝ) / 8 + 1 / 8 := by
      push_cast
      ring
    rw [e]
    have h6 : (L n : ℝ) / (16 * (b : ℝ)) = (L n : ℝ) / (2 * (b : ℝ)) / 8 := by
      rw [div_div]
      ring_nf
    rw [h6]
    linarith
  -- the exponent
  have hcore := ls_core (L n : ℝ) (b : ℝ) ((Nat.log 2 q : ℕ) : ℝ) hbr
    (by
      have : Nat.log 2 q * b ≤ L n := by
        rw [Nat.mul_comm]
        exact hbl
      exact_mod_cast this)
  -- per fraction
  have hone : ∀ k ∈ (Finset.Icc 1 (2 * q - 1)).erase q,
      (∫ t in ((k : ℝ) / (2 * (q : ℝ)) - (2 : ℝ)⁻¹ ^ m)..((k : ℝ) / (2 * (q : ℝ)) + (2 : ℝ)⁻¹ ^ m),
        (Aset n).indicator (fun _ => (1 : ℝ)) t) ≤
      (2 * (2 : ℝ)⁻¹ ^ m * (Real.exp (1 / (2 * (b : ℝ)) * (4 * Real.pi - (L n : ℝ) / 2)) *
        Real.cosh (1 / (2 * (b : ℝ))) ^ (L n - m))) *
        Real.exp (1 / (2 * (b : ℝ)) * packet m ((k : ℝ) / (2 * (q : ℝ)))) := by
    intro k _
    have h := ls_one n m ((k : ℝ) / (2 * (q : ℝ))) (1 / (2 * (b : ℝ))) hs hmL'
    have e : Real.exp (1 / (2 * (b : ℝ)) *
        (packet m ((k : ℝ) / (2 * (q : ℝ))) + 4 * Real.pi - (L n : ℝ) / 2)) =
        Real.exp (1 / (2 * (b : ℝ)) * (4 * Real.pi - (L n : ℝ) / 2)) *
          Real.exp (1 / (2 * (b : ℝ)) * packet m ((k : ℝ) / (2 * (q : ℝ)))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e] at h
    refine le_trans h (le_of_eq ?_)
    ring
  have hpre0 : (0 : ℝ) ≤ 2 * (2 : ℝ)⁻¹ ^ m *
      (Real.exp (1 / (2 * (b : ℝ)) * (4 * Real.pi - (L n : ℝ) / 2)) *
        Real.cosh (1 / (2 * (b : ℝ))) ^ (L n - m)) := by
    have := Real.cosh_pos (1 / (2 * (b : ℝ)))
    positivity
  -- product of the four exponential factors
  have hprod : Real.exp (1 / (2 * (b : ℝ)) * (4 * Real.pi - (L n : ℝ) / 2)) *
      Real.cosh (1 / (2 * (b : ℝ))) ^ (L n - m) *
      (Real.exp ((2 * Real.pi + 1) * (1 / (2 * (b : ℝ)) * (b : ℝ))) *
        Real.cosh (1 / (2 * (b : ℝ)) * (b : ℝ)) ^ (m / b + 1)) ≤
      Real.exp 11 * Real.exp (-((Nat.log 2 q : ℕ) : ℝ) / 16) := by
    have hc2 : (0 : ℝ) ≤ Real.cosh (1 / (2 * (b : ℝ))) ^ (L n - m) :=
      pow_nonneg (Real.cosh_pos _).le _
    have hc4 : (0 : ℝ) ≤ Real.cosh (1 / (2 * (b : ℝ)) * (b : ℝ)) ^ (m / b + 1) :=
      pow_nonneg (Real.cosh_pos _).le _
    have h1 : Real.exp (1 / (2 * (b : ℝ)) * (4 * Real.pi - (L n : ℝ) / 2)) *
        Real.cosh (1 / (2 * (b : ℝ))) ^ (L n - m) ≤
        Real.exp (1 / (2 * (b : ℝ)) * (4 * Real.pi - (L n : ℝ) / 2)) *
          Real.exp ((L n : ℝ) / (8 * (b : ℝ))) :=
      mul_le_mul_of_nonneg_left hX2 (Real.exp_pos _).le
    have h2 : Real.exp ((2 * Real.pi + 1) * (1 / (2 * (b : ℝ)) * (b : ℝ))) *
        Real.cosh (1 / (2 * (b : ℝ)) * (b : ℝ)) ^ (m / b + 1) ≤
        Real.exp ((2 * Real.pi + 1) * (1 / (2 * (b : ℝ)) * (b : ℝ))) *
          Real.exp ((L n : ℝ) / (16 * (b : ℝ)) + 1 / 8) :=
      mul_le_mul_of_nonneg_left hX4 (Real.exp_pos _).le
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    refine le_trans h3 ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have e : 1 / (2 * (b : ℝ)) * (4 * Real.pi - (L n : ℝ) / 2) + (L n : ℝ) / (8 * (b : ℝ)) +
        ((2 * Real.pi + 1) * (1 / (2 * (b : ℝ)) * (b : ℝ)) +
          ((L n : ℝ) / (16 * (b : ℝ)) + 1 / 8)) =
        1 / (2 * (b : ℝ)) * (4 * Real.pi - (L n : ℝ) / 2) + (L n : ℝ) / (8 * (b : ℝ)) +
          (2 * Real.pi + 1) * (1 / (2 * (b : ℝ)) * (b : ℝ)) +
          ((L n : ℝ) / (16 * (b : ℝ)) + 1 / 8) := by ring
    rw [e]
    have e2 : 11 + -((Nat.log 2 q : ℕ) : ℝ) / 16 = 11 - ((Nat.log 2 q : ℕ) : ℝ) / 16 := by ring
    rw [e2]
    exact hcore
  calc (∑ k ∈ (Finset.Icc 1 (2 * q - 1)).erase q,
        ∫ t in ((k : ℝ) / (2 * (q : ℝ)) - (2 : ℝ)⁻¹ ^ m)..((k : ℝ) / (2 * (q : ℝ)) + (2 : ℝ)⁻¹ ^ m),
          (Aset n).indicator (fun _ => (1 : ℝ)) t)
      ≤ ∑ k ∈ (Finset.Icc 1 (2 * q - 1)).erase q,
          (2 * (2 : ℝ)⁻¹ ^ m * (Real.exp (1 / (2 * (b : ℝ)) * (4 * Real.pi - (L n : ℝ) / 2)) *
            Real.cosh (1 / (2 * (b : ℝ))) ^ (L n - m))) *
            Real.exp (1 / (2 * (b : ℝ)) * packet m ((k : ℝ) / (2 * (q : ℝ)))) :=
        Finset.sum_le_sum hone
    _ = (2 * (2 : ℝ)⁻¹ ^ m * (Real.exp (1 / (2 * (b : ℝ)) * (4 * Real.pi - (L n : ℝ) / 2)) *
          Real.cosh (1 / (2 * (b : ℝ))) ^ (L n - m))) *
          ∑ k ∈ (Finset.Icc 1 (2 * q - 1)).erase q,
            Real.exp (1 / (2 * (b : ℝ)) * packet m ((k : ℝ) / (2 * (q : ℝ)))) := by
        rw [Finset.mul_sum]
    _ ≤ (2 * (2 : ℝ)⁻¹ ^ m * (Real.exp (1 / (2 * (b : ℝ)) * (4 * Real.pi - (L n : ℝ) / 2)) *
          Real.cosh (1 / (2 * (b : ℝ))) ^ (L n - m))) *
          (4 * (q : ℝ) * Real.exp ((2 * Real.pi + 1) * (1 / (2 * (b : ℝ)) * (b : ℝ))) *
            Real.cosh (1 / (2 * (b : ℝ)) * (b : ℝ)) ^ (m / b + 1)) :=
        mul_le_mul_of_nonneg_left hdisc hpre0
    _ = (8 * (q : ℝ) * (2 : ℝ)⁻¹ ^ m) *
          (Real.exp (1 / (2 * (b : ℝ)) * (4 * Real.pi - (L n : ℝ) / 2)) *
            Real.cosh (1 / (2 * (b : ℝ))) ^ (L n - m) *
            (Real.exp ((2 * Real.pi + 1) * (1 / (2 * (b : ℝ)) * (b : ℝ))) *
              Real.cosh (1 / (2 * (b : ℝ)) * (b : ℝ)) ^ (m / b + 1))) := by ring
    _ ≤ (8 * (q : ℝ) * (2 : ℝ)⁻¹ ^ m) *
          (Real.exp 11 * Real.exp (-((Nat.log 2 q : ℕ) : ℝ) / 16)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 8 * Real.exp 11 * (q : ℝ) * (2 : ℝ)⁻¹ ^ m *
          Real.exp (-((Nat.log 2 q : ℕ) : ℝ) / 16) := by ring

end
end ShortLagC

namespace ShortLagC
noncomputable section
open Conjectures.Cuts.Task588ec683a63e78fb23171be6_aux

/-- The window of radius `1 / (4 q)` lies inside the dyadic scale `2 ^ (-(log2 q + 2))`. -/
theorem ss_quarter (q : ℕ) (hq : 3 ≤ q) :
    1 / (4 * (q : ℝ)) ≤ (2 : ℝ)⁻¹ ^ (Nat.log 2 q + 2) := by
  have hpow : 2 ^ Nat.log 2 q ≤ q := Nat.pow_log_le_self 2 (by omega)
  have hpowr : (2 : ℝ) ^ Nat.log 2 q ≤ (q : ℝ) := by exact_mod_cast hpow
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 q := by positivity
  have heq : (2 : ℝ)⁻¹ ^ (Nat.log 2 q + 2) = 1 / (4 * (2 : ℝ) ^ Nat.log 2 q) := by
    rw [inv_pow, pow_add, one_div]
    congr 1
    ring
  rw [heq]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- The modulus is below `2 ^ (L n / 2 + 1)`, so its binary logarithm is at most `L n / 2`. -/
theorem ss_log_le (n q : ℕ) (hn : 4 ≤ n) (hq : 3 ≤ q) (hqH : q ≤ n.sqrt.sqrt) :
    Nat.log 2 q ≤ L n / 2 := by
  have hHlt : n.sqrt.sqrt < 2 * 2 ^ (L n / 2) := sqrt_sqrt_lt_two_pow_half_L n hn
  have hlt : q < 2 ^ (L n / 2 + 1) := by
    rw [pow_succ']
    exact lt_of_le_of_lt hqH hHlt
  have h1 := Nat.log_lt_of_lt_pow (by omega : q ≠ 0) hlt
  omega

/-- Pointwise bound of the kernel on the window of radius `1 / (4 q)` around `k / (2 q)`: the core
of radius `2 ^ (-(L n / 2))` and the dyadic shells `m` with `log2 q + 2 ≤ m < L n / 2`. -/
theorem ss_pt (n q k a b : ℕ) (hn : 4 ≤ n) (hq : 3 ≤ q)
    (hqH : q ≤ n.sqrt.sqrt) (hbH : 2 * b ≤ n.sqrt.sqrt) (t : ℝ) :
    (B n ∩ Set.Icc ((k : ℝ) / (2 * (q : ℝ)) - 1 / (4 * (q : ℝ)))
        ((k : ℝ) / (2 * (q : ℝ)) + 1 / (4 * (q : ℝ)))).indicator
      (fun t => |∑ j ∈ Finset.Icc ((a + q - 1) / q) (b / q),
        Real.cos (2 * Real.pi * ((2 * q * j : ℕ) : ℝ) * t)|) t ≤
      (4 * (2 : ℝ) ^ (L n / 2) / (q : ℝ)) *
        (Aset n ∩ Set.Icc ((k : ℝ) / (2 * (q : ℝ)) - (2 : ℝ)⁻¹ ^ (L n / 2))
          ((k : ℝ) / (2 * (q : ℝ)) + (2 : ℝ)⁻¹ ^ (L n / 2))).indicator (fun _ => (1 : ℝ)) t +
      ∑ m ∈ Finset.Ico (Nat.log 2 q + 2) (L n / 2),
        ((2 : ℝ) ^ m / (q : ℝ)) *
          (Aset n ∩ Set.Icc ((k : ℝ) / (2 * (q : ℝ)) - (2 : ℝ)⁻¹ ^ m)
            ((k : ℝ) / (2 * (q : ℝ)) + (2 : ℝ)⁻¹ ^ m)).indicator (fun _ => (1 : ℝ)) t := by
  let a' := (a + q - 1) / q
  let b' := b / q
  let c : ℝ := (k : ℝ) / (2 * (q : ℝ))
  let Ik : Set ℝ := Set.Icc (c - 1 / (4 * (q : ℝ))) (c + 1 / (4 * (q : ℝ)))
  let mMax := L n / 2
  let U : ℕ → Set ℝ := fun m => Set.Icc (c - (2 : ℝ)⁻¹ ^ m) (c + (2 : ℝ)⁻¹ ^ m)
  let g : ℝ → ℝ := fun t =>
    |∑ j ∈ Finset.Icc a' b', Real.cos (2 * Real.pi * ((2 * q * j : ℕ) : ℝ) * t)|
  change (B n ∩ Ik).indicator g t ≤
    (4 * (2 : ℝ) ^ mMax / (q : ℝ)) * (Aset n ∩ U mMax).indicator (fun _ => (1 : ℝ)) t +
    ∑ m ∈ Finset.Ico (Nat.log 2 q + 2) mMax,
      ((2 : ℝ) ^ m / (q : ℝ)) * (Aset n ∩ U m).indicator (fun _ => (1 : ℝ)) t
  have hqp : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hHlt : n.sqrt.sqrt < 2 * 2 ^ mMax := sqrt_sqrt_lt_two_pow_half_L n hn
  have hNle : ((Finset.Icc a' b').card : ℝ) ≤ 4 * (2 : ℝ) ^ mMax / (q : ℝ) := by
    have hcard : (Finset.Icc a' b').card ≤ b / q + 1 := by
      rw [Nat.card_Icc]
      exact Nat.sub_le _ _
    have hbq : b / q ≤ n.sqrt.sqrt / q := Nat.div_le_div_right (by omega)
    have hle1 : ((Finset.Icc a' b').card : ℝ) ≤ (n.sqrt.sqrt : ℝ) / (q : ℝ) + 1 := by
      have h1 : (Finset.Icc a' b').card ≤ n.sqrt.sqrt / q + 1 := by omega
      have h2 : ((n.sqrt.sqrt / q : ℕ) : ℝ) ≤ (n.sqrt.sqrt : ℝ) / (q : ℝ) := Nat.cast_div_le
      have h3 : ((Finset.Icc a' b').card : ℝ) ≤ ((n.sqrt.sqrt / q : ℕ) : ℝ) + 1 := by
        exact_mod_cast h1
      linarith
    have hqHr : (q : ℝ) ≤ (n.sqrt.sqrt : ℝ) := by exact_mod_cast hqH
    have h1le : (1 : ℝ) ≤ (n.sqrt.sqrt : ℝ) / (q : ℝ) := (one_le_div hqp).mpr hqHr
    have hHltR : (n.sqrt.sqrt : ℝ) ≤ 2 * (2 : ℝ) ^ mMax := by exact_mod_cast hHlt.le
    calc
      ((Finset.Icc a' b').card : ℝ) ≤ 2 * ((n.sqrt.sqrt : ℝ) / (q : ℝ)) := by linarith
      _ ≤ 2 * ((2 * (2 : ℝ) ^ mMax) / (q : ℝ)) := by gcongr
      _ = 4 * (2 : ℝ) ^ mMax / (q : ℝ) := by ring
  have hnonneg_sum : ∀ m, 0 ≤ ((2 : ℝ) ^ m / (q : ℝ)) *
      (Aset n ∩ U m).indicator (fun _ => (1 : ℝ)) t := by
    intro m
    exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) t)
  have hnonneg_core : 0 ≤ (4 * (2 : ℝ) ^ mMax / (q : ℝ)) *
      (Aset n ∩ U mMax).indicator (fun _ => (1 : ℝ)) t :=
    mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) t)
  have hsum_nn : 0 ≤ ∑ m ∈ Finset.Ico (Nat.log 2 q + 2) mMax,
      (2 : ℝ) ^ m / (q : ℝ) * (Aset n ∩ U m).indicator (fun _ => (1 : ℝ)) t :=
    Finset.sum_nonneg fun m _ => hnonneg_sum m
  by_cases ht : t ∈ B n ∩ Ik
  · rw [Set.indicator_of_mem ht]
    have hAt : t ∈ Aset n := ht.1.2
    have hIkt : |t - c| ≤ 1 / (4 * (q : ℝ)) := by
      rw [abs_le]
      constructor <;> linarith [ht.2.1, ht.2.2]
    by_cases hcore : |t - c| ≤ (2 : ℝ)⁻¹ ^ mMax
    · have hUt : t ∈ Aset n ∩ U mMax := by
        refine ⟨hAt, ?_⟩
        have := abs_le.mp hcore
        exact ⟨by linarith, by linarith⟩
      have hg : g t ≤ 4 * (2 : ℝ) ^ mMax / (q : ℝ) := by
        calc
          g t ≤ ∑ j ∈ Finset.Icc a' b',
              |Real.cos (2 * Real.pi * ((2 * q * j : ℕ) : ℝ) * t)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ Finset.Icc a' b', (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => Real.abs_cos_le_one _
          _ = ((Finset.Icc a' b').card : ℝ) := by simp
          _ ≤ 4 * (2 : ℝ) ^ mMax / (q : ℝ) := hNle
      rw [Set.indicator_of_mem hUt, mul_one]
      linarith
    · have hcore' : (2 : ℝ)⁻¹ ^ mMax < |t - c| := not_le.mp hcore
      have hlt1 : |t - c| ≤ (2 : ℝ)⁻¹ ^ 0 := by
        rw [pow_zero]
        have hq3r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have : (1 : ℝ) ≤ 4 * (q : ℝ) := by linarith
        exact hIkt.trans ((div_le_one (by positivity)).mpr this)
      have hexm : ∃ m < mMax, (2 : ℝ)⁻¹ ^ (m + 1) < |t - c| ∧ |t - c| ≤ (2 : ℝ)⁻¹ ^ m := by
        have hstep : ∀ N : ℕ, (2 : ℝ)⁻¹ ^ N < |t - c| → |t - c| ≤ (2 : ℝ)⁻¹ ^ 0 →
            ∃ m < N, (2 : ℝ)⁻¹ ^ (m + 1) < |t - c| ∧ |t - c| ≤ (2 : ℝ)⁻¹ ^ m := by
          intro N
          induction N with
          | zero => intro h1 h2; linarith
          | succ N ih =>
            intro h1 h2
            by_cases hmid : |t - c| ≤ (2 : ℝ)⁻¹ ^ N
            · exact ⟨N, Nat.lt_succ_self N, h1, hmid⟩
            · obtain ⟨m, hm, hm1, hm2⟩ := ih (not_le.mp hmid) h2
              exact ⟨m, Nat.lt_succ_of_lt hm, hm1, hm2⟩
        exact hstep mMax hcore' hlt1
      obtain ⟨m, hmLt, hmLo, hmHi⟩ := hexm
      have hml : Nat.log 2 q + 2 ≤ m := by
        by_contra hlt
        have hle : m + 1 ≤ Nat.log 2 q + 2 := by omega
        have h1 : (2 : ℝ)⁻¹ ^ (Nat.log 2 q + 2) ≤ (2 : ℝ)⁻¹ ^ (m + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
        have h2 := ss_quarter q hq
        linarith
      have hUt : t ∈ Aset n ∩ U m := by
        refine ⟨hAt, ?_⟩
        have := abs_le.mp hmHi
        exact ⟨by linarith, by linarith⟩
      have hg : g t ≤ (2 : ℝ) ^ m / (q : ℝ) := by
        by_cases hab' : a' ≤ b'
        · have h2q : |2 * (q : ℝ) * (t - c)| ≤ 1 / 2 := by
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (q : ℝ))]
            have := mul_le_mul_of_nonneg_left hIkt (by positivity : (0 : ℝ) ≤ 2 * (q : ℝ))
            have hsimp : 2 * (q : ℝ) * (1 / (4 * (q : ℝ))) = 1 / 2 := by
              field_simp [hqp.ne']; ring
            linarith
          have hsin_eq : |Real.sin (Real.pi * (2 * (q : ℝ) * t))| =
              |Real.sin (Real.pi * (2 * (q : ℝ) * (t - c)))| := by
            have heq : Real.pi * (2 * (q : ℝ) * t) =
                Real.pi * (2 * (q : ℝ) * (t - c)) + (k : ℝ) * Real.pi := by
              dsimp [c]
              field_simp [hqp.ne']
              ring
            rw [heq, Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have hsin_lb : 4 * (q : ℝ) * |t - c| ≤ |Real.sin (Real.pi * (2 * (q : ℝ) * t))| := by
            rw [hsin_eq]
            have hs := sin_pi_lower h2q
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (q : ℝ))] at hs
            linarith
          have htc_pos : 0 < |t - c| := lt_trans (by positivity) hmLo
          have hsin_ne : Real.sin (Real.pi * (2 * (q : ℝ) * t)) ≠ 0 := by
            intro h0
            rw [h0, abs_zero] at hsin_lb
            nlinarith
          have hg_eq : g t = |∑ j ∈ Finset.Icc a' b',
              Real.cos (2 * Real.pi * (j : ℝ) * (2 * (q : ℝ) * t))| := by
            dsimp only [g]
            apply congrArg abs
            apply Finset.sum_congr rfl
            intro j _
            apply congrArg Real.cos
            push_cast
            ring
          rw [hg_eq]
          calc
            _ ≤ ‖∑ j ∈ Finset.Icc a' b', E (2 * (q : ℝ) * t) ^ j‖ :=
              abs_cos_Icc_le_norm a' b' (2 * (q : ℝ) * t)
            _ ≤ 1 / |Real.sin (Real.pi * (2 * (q : ℝ) * t))| :=
              norm_geom_Icc_le_sin a' b' hab' (2 * (q : ℝ) * t) hsin_ne
            _ ≤ 1 / (4 * (q : ℝ) * |t - c|) :=
              one_div_le_one_div_of_le (by positivity) hsin_lb
            _ ≤ 1 / (4 * (q : ℝ) * (2 : ℝ)⁻¹ ^ (m + 1)) :=
              one_div_le_one_div_of_le (by positivity) (by gcongr)
            _ = (2 : ℝ) ^ m / (2 * (q : ℝ)) := by
              rw [pow_succ, inv_pow]
              field_simp [hqp.ne']
              ring
            _ ≤ (2 : ℝ) ^ m / (q : ℝ) := by
              have : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
              rw [div_le_div_iff₀ (by positivity) hqp]
              nlinarith
        · have hE : Finset.Icc a' b' = ∅ := Finset.Icc_eq_empty hab'
          simp only [g, hE, Finset.sum_empty, abs_zero]
          positivity
      have hsingle : ((2 : ℝ) ^ m / (q : ℝ)) * (Aset n ∩ U m).indicator (fun _ => (1 : ℝ)) t ≤
          ∑ i ∈ Finset.Ico (Nat.log 2 q + 2) mMax,
            ((2 : ℝ) ^ i / (q : ℝ)) * (Aset n ∩ U i).indicator (fun _ => (1 : ℝ)) t :=
        Finset.single_le_sum (fun i _ => hnonneg_sum i) (Finset.mem_Ico.mpr ⟨hml, hmLt⟩)
      rw [Set.indicator_of_mem hUt, mul_one] at hsingle
      linarith
  · rw [Set.indicator_of_notMem ht]
    linarith

/-- The integral of the kernel over the window around `k / (2 q)`: the core and the shells, each
with the measure of the mask at that scale. -/
theorem ss_int (n q k a b : ℕ) (hn : 4 ≤ n) (hq : 3 ≤ q)
    (hqH : q ≤ n.sqrt.sqrt) (hbH : 2 * b ≤ n.sqrt.sqrt) :
    (∫ t in (0 : ℝ)..1,
      (B n ∩ Set.Icc ((k : ℝ) / (2 * (q : ℝ)) - 1 / (4 * (q : ℝ)))
          ((k : ℝ) / (2 * (q : ℝ)) + 1 / (4 * (q : ℝ)))).indicator
        (fun t => |∑ j ∈ Finset.Icc ((a + q - 1) / q) (b / q),
          Real.cos (2 * Real.pi * ((2 * q * j : ℕ) : ℝ) * t)|) t) ≤
      (4 * (2 : ℝ) ^ (L n / 2) / (q : ℝ)) *
        (∫ t in ((k : ℝ) / (2 * (q : ℝ)) - (2 : ℝ)⁻¹ ^ (L n / 2))..((k : ℝ) / (2 * (q : ℝ)) +
            (2 : ℝ)⁻¹ ^ (L n / 2)),
          (Aset n).indicator (fun _ => (1 : ℝ)) t) +
      ∑ m ∈ Finset.Ico (Nat.log 2 q + 2) (L n / 2),
        ((2 : ℝ) ^ m / (q : ℝ)) *
          (∫ t in ((k : ℝ) / (2 * (q : ℝ)) - (2 : ℝ)⁻¹ ^ m)..((k : ℝ) / (2 * (q : ℝ)) +
              (2 : ℝ)⁻¹ ^ m),
            (Aset n).indicator (fun _ => (1 : ℝ)) t) := by
  let a' := (a + q - 1) / q
  let b' := b / q
  let c : ℝ := (k : ℝ) / (2 * (q : ℝ))
  let Ik : Set ℝ := Set.Icc (c - 1 / (4 * (q : ℝ))) (c + 1 / (4 * (q : ℝ)))
  let mMax := L n / 2
  let U : ℕ → Set ℝ := fun m => Set.Icc (c - (2 : ℝ)⁻¹ ^ m) (c + (2 : ℝ)⁻¹ ^ m)
  let g : ℝ → ℝ := fun t =>
    |∑ j ∈ Finset.Icc a' b', Real.cos (2 * Real.pi * ((2 * q * j : ℕ) : ℝ) * t)|
  let rhs : ℝ → ℝ := fun t =>
    (4 * (2 : ℝ) ^ mMax / (q : ℝ)) * (Aset n ∩ U mMax).indicator (fun _ => (1 : ℝ)) t +
    ∑ m ∈ Finset.Ico (Nat.log 2 q + 2) mMax,
      ((2 : ℝ) ^ m / (q : ℝ)) * (Aset n ∩ U m).indicator (fun _ => (1 : ℝ)) t
  change (∫ t in (0 : ℝ)..1, (B n ∩ Ik).indicator g t) ≤
    (4 * (2 : ℝ) ^ mMax / (q : ℝ)) *
        (∫ t in (c - (2 : ℝ)⁻¹ ^ mMax)..(c + (2 : ℝ)⁻¹ ^ mMax),
          (Aset n).indicator (fun _ => (1 : ℝ)) t) +
      ∑ m ∈ Finset.Ico (Nat.log 2 q + 2) mMax,
        ((2 : ℝ) ^ m / (q : ℝ)) *
          (∫ t in (c - (2 : ℝ)⁻¹ ^ m)..(c + (2 : ℝ)⁻¹ ^ m),
            (Aset n).indicator (fun _ => (1 : ℝ)) t)
  have hqp : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, (B n ∩ Ik).indicator g t ≤ rhs t :=
    fun t _ => ss_pt n q k a b hn hq hqH hbH t
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hi_lhs : IntervalIntegrable ((B n ∩ Ik).indicator g) MeasureTheory.volume 0 1 :=
    intervalIntegrable_indicator_of_continuous hg_cont ((measurable_B n).inter measurableSet_Icc)
  have hi_term (m : ℕ) : IntervalIntegrable
      (fun t => ((2 : ℝ) ^ m / (q : ℝ)) * (Aset n ∩ U m).indicator (fun _ => (1 : ℝ)) t)
      MeasureTheory.volume 0 1 :=
    (intervalIntegrable_indicator_one ((measurable_Aset n).inter measurableSet_Icc)).const_mul _
  have hi_core : IntervalIntegrable
      (fun t => (4 * (2 : ℝ) ^ mMax / (q : ℝ)) * (Aset n ∩ U mMax).indicator (fun _ => (1 : ℝ)) t)
      MeasureTheory.volume 0 1 :=
    (intervalIntegrable_indicator_one ((measurable_Aset n).inter measurableSet_Icc)).const_mul _
  have hi_rhs : IntervalIntegrable rhs MeasureTheory.volume 0 1 :=
    hi_core.add (intervalIntegrable_finset_sum (Finset.Ico (Nat.log 2 q + 2) mMax) _
      (fun m _ => hi_term m))
  have hmeas_m (m : ℕ) :
      (∫ t in (0 : ℝ)..1, (Aset n ∩ U m).indicator (fun _ => (1 : ℝ)) t) ≤
        ∫ t in (c - (2 : ℝ)⁻¹ ^ m)..(c + (2 : ℝ)⁻¹ ^ m),
          (Aset n).indicator (fun _ => (1 : ℝ)) t := by
    have hδ : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m := by positivity
    exact integral_indicator_inter_Icc_le (measurable_Aset n) (by linarith)
  calc
    (∫ t in (0 : ℝ)..1, (B n ∩ Ik).indicator g t) ≤ ∫ t in (0 : ℝ)..1, rhs t :=
      intervalIntegral.integral_mono_on zero_le_one hi_lhs hi_rhs hpt
    _ = (4 * (2 : ℝ) ^ mMax / (q : ℝ)) *
          (∫ t in (0 : ℝ)..1, (Aset n ∩ U mMax).indicator (fun _ => (1 : ℝ)) t) +
        ∑ m ∈ Finset.Ico (Nat.log 2 q + 2) mMax, ((2 : ℝ) ^ m / (q : ℝ)) *
          (∫ t in (0 : ℝ)..1, (Aset n ∩ U m).indicator (fun _ => (1 : ℝ)) t) := by
          dsimp only [rhs]
          rw [intervalIntegral.integral_add hi_core
            (intervalIntegrable_finset_sum (Finset.Ico (Nat.log 2 q + 2) mMax) _
              (fun m _ => hi_term m)),
            intervalIntegral.integral_const_mul,
            intervalIntegral.integral_finsetSum (fun m _ => hi_term m)]
          congr 1
          apply Finset.sum_congr rfl
          intro m _
          exact intervalIntegral.integral_const_mul _ _
    _ ≤ (4 * (2 : ℝ) ^ mMax / (q : ℝ)) *
          (∫ t in (c - (2 : ℝ)⁻¹ ^ mMax)..(c + (2 : ℝ)⁻¹ ^ mMax),
            (Aset n).indicator (fun _ => (1 : ℝ)) t) +
        ∑ m ∈ Finset.Ico (Nat.log 2 q + 2) mMax,
          ((2 : ℝ) ^ m / (q : ℝ)) *
            (∫ t in (c - (2 : ℝ)⁻¹ ^ m)..(c + (2 : ℝ)⁻¹ ^ m),
              (Aset n).indicator (fun _ => (1 : ℝ)) t) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (hmeas_m mMax) (by positivity)
          · apply Finset.sum_le_sum
            intro m _
            exact mul_le_mul_of_nonneg_left (hmeas_m m) (by positivity)

/-- The shells around all fractions `k / (2 q)` with `q` not dividing `k`, summed over `k`. -/
theorem shell_sum : ∃ C : ℝ, 0 < C ∧ ∀ (n q a b : ℕ), 4 ≤ n → 3 ≤ q → Odd q →
    q ≤ n.sqrt.sqrt → a ≤ b → 2 * b ≤ n.sqrt.sqrt →
    (∑ k ∈ (Finset.Icc 1 (2 * q - 1)).erase q,
      ∫ t in (0 : ℝ)..1,
        (B n ∩ Set.Icc ((k : ℝ) / (2 * (q : ℝ)) - 1 / (4 * (q : ℝ)))
          ((k : ℝ) / (2 * (q : ℝ)) + 1 / (4 * (q : ℝ)))).indicator
          (fun t => |∑ j ∈ Finset.Icc ((a + q - 1) / q) (b / q),
            Real.cos (2 * Real.pi * ((2 * q * j : ℕ) : ℝ) * t)|) t) ≤
      C * ((L n : ℝ) + 1) * Real.exp (-((Nat.log 2 q : ℕ) : ℝ) / 16) := by
  obtain ⟨C0, hC0, h0⟩ := local_sum
  refine ⟨4 * C0, by linarith, ?_⟩
  intro n q a b hn hq hodd hqH hab hbH
  have hqp : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hl : Nat.log 2 q ≤ L n / 2 := ss_log_le n q hn hq hqH
  let Kset : Finset ℕ := (Finset.Icc 1 (2 * q - 1)).erase q
  let mMax := L n / 2
  let Ex : ℝ := Real.exp (-((Nat.log 2 q : ℕ) : ℝ) / 16)
  let I : ℕ → ℕ → ℝ := fun k m =>
    ∫ t in ((k : ℝ) / (2 * (q : ℝ)) - (2 : ℝ)⁻¹ ^ m)..((k : ℝ) / (2 * (q : ℝ)) + (2 : ℝ)⁻¹ ^ m),
      (Aset n).indicator (fun _ => (1 : ℝ)) t
  have hloc (m : ℕ) (h1 : Nat.log 2 q ≤ m) (h2 : m ≤ mMax) :
      (∑ k ∈ Kset, I k m) ≤ C0 * (q : ℝ) * (2 : ℝ)⁻¹ ^ m * Ex :=
    h0 n q m hn hq hodd h1 h2
  have hcancel (m : ℕ) : (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  have hExpos : 0 < Ex := Real.exp_pos _
  have hstep1 : (∑ k ∈ Kset,
      ∫ t in (0 : ℝ)..1,
        (B n ∩ Set.Icc ((k : ℝ) / (2 * (q : ℝ)) - 1 / (4 * (q : ℝ)))
          ((k : ℝ) / (2 * (q : ℝ)) + 1 / (4 * (q : ℝ)))).indicator
          (fun t => |∑ j ∈ Finset.Icc ((a + q - 1) / q) (b / q),
            Real.cos (2 * Real.pi * ((2 * q * j : ℕ) : ℝ) * t)|) t) ≤
      ∑ k ∈ Kset, ((4 * (2 : ℝ) ^ mMax / (q : ℝ)) * I k mMax +
        ∑ m ∈ Finset.Ico (Nat.log 2 q + 2) mMax, ((2 : ℝ) ^ m / (q : ℝ)) * I k m) :=
    Finset.sum_le_sum (fun k _ => ss_int n q k a b hn hq hqH hbH)
  have hstep2 : (∑ k ∈ Kset, ((4 * (2 : ℝ) ^ mMax / (q : ℝ)) * I k mMax +
        ∑ m ∈ Finset.Ico (Nat.log 2 q + 2) mMax, ((2 : ℝ) ^ m / (q : ℝ)) * I k m)) =
      (4 * (2 : ℝ) ^ mMax / (q : ℝ)) * (∑ k ∈ Kset, I k mMax) +
        ∑ m ∈ Finset.Ico (Nat.log 2 q + 2) mMax,
          ((2 : ℝ) ^ m / (q : ℝ)) * (∑ k ∈ Kset, I k m) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.mul_sum]
  have hstep3 : (4 * (2 : ℝ) ^ mMax / (q : ℝ)) * (∑ k ∈ Kset, I k mMax) +
        ∑ m ∈ Finset.Ico (Nat.log 2 q + 2) mMax,
          ((2 : ℝ) ^ m / (q : ℝ)) * (∑ k ∈ Kset, I k m) ≤
      (4 * (2 : ℝ) ^ mMax / (q : ℝ)) * (C0 * (q : ℝ) * (2 : ℝ)⁻¹ ^ mMax * Ex) +
        ∑ m ∈ Finset.Ico (Nat.log 2 q + 2) mMax,
          ((2 : ℝ) ^ m / (q : ℝ)) * (C0 * (q : ℝ) * (2 : ℝ)⁻¹ ^ m * Ex) := by
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (hloc mMax hl le_rfl) (by positivity)
    · apply Finset.sum_le_sum
      intro m hm
      have hm' := Finset.mem_Ico.mp hm
      exact mul_le_mul_of_nonneg_left (hloc m (by omega) (by omega)) (by positivity)
  have hstep4 : (4 * (2 : ℝ) ^ mMax / (q : ℝ)) * (C0 * (q : ℝ) * (2 : ℝ)⁻¹ ^ mMax * Ex) +
        ∑ m ∈ Finset.Ico (Nat.log 2 q + 2) mMax,
          ((2 : ℝ) ^ m / (q : ℝ)) * (C0 * (q : ℝ) * (2 : ℝ)⁻¹ ^ m * Ex) =
      4 * C0 * Ex + ((Finset.Ico (Nat.log 2 q + 2) mMax).card : ℝ) * (C0 * Ex) := by
    have h1 : (4 * (2 : ℝ) ^ mMax / (q : ℝ)) * (C0 * (q : ℝ) * (2 : ℝ)⁻¹ ^ mMax * Ex) =
        4 * C0 * Ex := by
      calc
        _ = 4 * C0 * Ex * ((2 : ℝ) ^ mMax * (2 : ℝ)⁻¹ ^ mMax) * ((q : ℝ) / (q : ℝ)) := by ring
        _ = _ := by rw [hcancel, div_self hqp.ne']; ring
    have h2 : ∀ m : ℕ, ((2 : ℝ) ^ m / (q : ℝ)) * (C0 * (q : ℝ) * (2 : ℝ)⁻¹ ^ m * Ex) =
        C0 * Ex := by
      intro m
      calc
        _ = C0 * Ex * ((2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m) * ((q : ℝ) / (q : ℝ)) := by ring
        _ = _ := by rw [hcancel, div_self hqp.ne']; ring
    rw [h1, Finset.sum_congr rfl (fun m _ => h2 m), Finset.sum_const, nsmul_eq_mul]
  have hstep5 : 4 * C0 * Ex + ((Finset.Ico (Nat.log 2 q + 2) mMax).card : ℝ) * (C0 * Ex) ≤
      4 * C0 * ((L n : ℝ) + 1) * Ex := by
    have hcard : ((Finset.Ico (Nat.log 2 q + 2) mMax).card : ℝ) ≤ (L n : ℝ) := by
      have hc : (Finset.Ico (Nat.log 2 q + 2) mMax).card ≤ L n := by
        rw [Nat.card_Ico]
        have := Nat.div_le_self (L n) 2
        omega
      exact_mod_cast hc
    have hCE : 0 ≤ C0 * Ex := mul_nonneg hC0.le hExpos.le
    have hLnn : (0 : ℝ) ≤ (L n : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hcard hCE, mul_nonneg hLnn hCE]
  exact le_trans hstep1 (le_trans (le_of_eq hstep2) (le_trans hstep3
    (le_trans (le_of_eq hstep4) hstep5)))

end
end ShortLagC

namespace ShortLagC
noncomputable section
open Conjectures.Cuts.Task588ec683a63e78fb23171be6_aux

/-- The modulus is below `2 ^ (L n / 2 + 1)`, so its binary logarithm is at most `L n / 2`. -/
theorem t2_log_le (n q : ℕ) (hn : 4 ≤ n) (hq : 3 ≤ q) (hqH : q ≤ n.sqrt.sqrt) :
    Nat.log 2 q ≤ L n / 2 := by
  have hHlt : n.sqrt.sqrt < 2 * 2 ^ (L n / 2) := sqrt_sqrt_lt_two_pow_half_L n hn
  have hlt : q < 2 ^ (L n / 2 + 1) := by
    rw [pow_succ']
    exact lt_of_le_of_lt hqH hHlt
  have h1 := Nat.log_lt_of_lt_pow (by omega : q ≠ 0) hlt
  omega

/-- Real arithmetic of the block count: `L + 1` blocks, each with one factor `L + 1` at most. -/
theorem t2_fin (x C Ex : ℝ) (hx : 0 ≤ x) (hE : 0 ≤ Ex) :
    (x + 1) * ((10 + C * (x + 1)) * Ex) ≤ (10 + C) * (x + 1) ^ 2 * Ex := by
  have h1 : (x + 1) * (10 + C * (x + 1)) ≤ (10 + C) * (x + 1) ^ 2 := by
    nlinarith [mul_nonneg hx (by linarith : (0 : ℝ) ≤ x + 1)]
  calc
    (x + 1) * ((10 + C * (x + 1)) * Ex) = ((x + 1) * (10 + C * (x + 1))) * Ex := by ring
    _ ≤ ((10 + C) * (x + 1) ^ 2) * Ex := mul_le_mul_of_nonneg_right h1 hE

/-- One dyadic block: the mass of the mask plus the windows around the fractions `k / (2 q)` with
`q` not dividing `k` (no hypothesis on the size of `q`). -/
theorem t2_block (n q a b : ℕ) (hq : 3 ≤ q) (hab : a ≤ b) :
    |∫ t in (0 : ℝ)..1, (B n).indicator (FJ a b q) t| ≤
      10 * Real.exp (-(L n : ℝ) / 8) +
      ∑ k ∈ (Finset.Icc 1 (2 * q - 1)).erase q,
        ∫ t in (0 : ℝ)..1,
          (B n ∩ Set.Icc ((k : ℝ) / (2 * (q : ℝ)) - 1 / (4 * (q : ℝ)))
            ((k : ℝ) / (2 * (q : ℝ)) + 1 / (4 * (q : ℝ)))).indicator
            (fun t => |∑ j ∈ Finset.Icc ((a + q - 1) / q) (b / q),
              Real.cos (2 * Real.pi * ((2 * q * j : ℕ) : ℝ) * t)|) t := by
  let a' := (a + q - 1) / q
  let b' := b / q
  let N := (Finset.Icc a' b').card
  let M := (Finset.Icc a b).card
  have hqp : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  let near : Set ℝ := {t : ℝ | ∃ m : ℤ, |2 * t - (m : ℝ)| ≤ 1 / (2 * (q : ℝ))}
  let Kset : Finset ℕ := (Finset.Icc 1 (2 * q - 1)).erase q
  let Ik : ℕ → Set ℝ := fun k =>
    Set.Icc ((k : ℝ) / (2 * (q : ℝ)) - 1 / (4 * (q : ℝ)))
      ((k : ℝ) / (2 * (q : ℝ)) + 1 / (4 * (q : ℝ)))
  let g1 : ℝ → ℝ := fun t =>
    |∑ j ∈ Finset.Icc a' b', Real.cos (2 * Real.pi * ((2 * q * j : ℕ) : ℝ) * t)|
  let rhs : ℝ → ℝ := fun t =>
    (10 : ℝ) * (B n).indicator (fun _ => (1 : ℝ)) t +
    ∑ k ∈ Kset, (B n ∩ Ik k).indicator g1 t
  change |∫ t in (0 : ℝ)..1, (B n).indicator (FJ a b q) t| ≤
    10 * Real.exp (-(L n : ℝ) / 8) +
      ∑ k ∈ Kset, ∫ t in (0 : ℝ)..1, (B n ∩ Ik k).indicator g1 t
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, |(B n).indicator (FJ a b q) t| ≤ rhs t := by
    intro t ht
    have hsum_nonneg : 0 ≤ ∑ k ∈ Kset, (B n ∩ Ik k).indicator g1 t := by
      apply Finset.sum_nonneg
      intro k _
      by_cases hk : t ∈ B n ∩ Ik k
      · rw [Set.indicator_of_mem hk]; exact abs_nonneg _
      · rw [Set.indicator_of_notMem hk]
    by_cases hBt : t ∈ B n
    · rw [Set.indicator_of_mem hBt]
      by_cases hnear : t ∈ near
      · have hFJ := near_zero_half_bound a b q hab (by omega) t hnear
        have hpi : 2 * Real.pi + 1 ≤ 10 := by linarith [Real.pi_lt_d2]
        dsimp [rhs]
        rw [Set.indicator_of_mem hBt, mul_one]
        linarith
      · have hfar : ∀ m : ℤ, 1 / (2 * (q : ℝ)) < |2 * t - (m : ℝ)| := by
          intro m
          by_contra hle
          exact hnear ⟨m, not_lt.mp hle⟩
        have h2 := far_second_term_bound a b q hab (by omega) t hfar
        have hFJ_tri : |FJ a b q t| ≤ g1 t + 2 := by
          have htri := abs_sub
            (∑ j ∈ Finset.Icc a' b', Real.cos (2 * Real.pi * ((2 * q * j : ℕ) : ℝ) * t))
            (((N : ℝ) / (M : ℝ)) *
              (∑ m ∈ Finset.Icc a b, Real.cos (2 * Real.pi * ((2 * m : ℕ) : ℝ) * t)))
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) / (M : ℝ))] at htri
          exact htri.trans (by linarith)
        let k0 : ℕ := ⌊2 * (q : ℝ) * t + 1 / 2⌋₊
        have hk0_nonneg : 0 ≤ 2 * (q : ℝ) * t + 1 / 2 := by nlinarith [ht.1]
        have hk0_le : (k0 : ℝ) ≤ 2 * (q : ℝ) * t + 1 / 2 := Nat.floor_le hk0_nonneg
        have hk0_gt : 2 * (q : ℝ) * t + 1 / 2 < (k0 : ℝ) + 1 := Nat.lt_floor_add_one _
        have hk0_Ikt : t ∈ Ik k0 := by
          have habs : |2 * (q : ℝ) * t - (k0 : ℝ)| ≤ 1 / 2 := by
            rw [abs_le]; constructor <;> linarith
          have hdiv : |t - (k0 : ℝ) / (2 * (q : ℝ))| ≤ 1 / (4 * (q : ℝ)) := by
            have heq : 2 * (q : ℝ) * t - (k0 : ℝ) =
                2 * (q : ℝ) * (t - (k0 : ℝ) / (2 * (q : ℝ))) := by
              field_simp [hqp.ne']
            rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (q : ℝ))] at habs
            rw [le_div_iff₀ (by positivity)]
            linarith
          have := abs_le.mp hdiv
          exact ⟨by linarith, by linarith⟩
        have hk0_le2q : k0 ≤ 2 * q := by
          have : (k0 : ℝ) < (2 * q + 1 : ℕ) := by
            push_cast
            nlinarith [ht.2]
          have : k0 < 2 * q + 1 := by exact_mod_cast this
          omega
        have hk0_ne0 : k0 ≠ 0 := by
          intro h0
          have hdist := hfar 0
          simp only [Int.cast_zero, sub_zero] at hdist
          have h1 : |t - 0| ≤ 1 / (4 * (q : ℝ)) := by
            have := hk0_Ikt
            dsimp [Ik] at this
            rw [h0] at this
            simp only [Nat.cast_zero, zero_div, zero_sub, zero_add] at this
            rw [abs_le]; exact ⟨by linarith [this.1], by linarith [this.2]⟩
          rw [sub_zero] at h1
          have : |2 * t| = 2 * |t| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          rw [this] at hdist
          have : 2 * (1 / (4 * (q : ℝ))) = 1 / (2 * (q : ℝ)) := by ring
          linarith
        have hk0_neq : k0 ≠ q := by
          intro hqeq
          have hdist := hfar 1
          simp only [Int.cast_one] at hdist
          have h1 : |t - 1 / 2| ≤ 1 / (4 * (q : ℝ)) := by
            have := hk0_Ikt
            dsimp [Ik] at this
            rw [hqeq] at this
            have hhalf : (q : ℝ) / (2 * (q : ℝ)) = 1 / 2 := by field_simp [hqp.ne']
            rw [hhalf] at this
            rw [abs_le]; exact ⟨by linarith [this.1], by linarith [this.2]⟩
          have : |2 * t - 1| = 2 * |t - 1 / 2| := by
            rw [show 2 * t - 1 = 2 * (t - 1 / 2) by ring, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          rw [this] at hdist
          have : 2 * (1 / (4 * (q : ℝ))) = 1 / (2 * (q : ℝ)) := by ring
          linarith
        have hk0_ne2q : k0 ≠ 2 * q := by
          intro h2q
          have hdist := hfar 2
          simp only [Int.cast_ofNat] at hdist
          have h1 : |t - 1| ≤ 1 / (4 * (q : ℝ)) := by
            have := hk0_Ikt
            dsimp [Ik] at this
            rw [h2q] at this
            have hone : ((2 * q : ℕ) : ℝ) / (2 * (q : ℝ)) = 1 := by
              push_cast; field_simp [hqp.ne']
            rw [hone] at this
            rw [abs_le]; exact ⟨by linarith [this.1], by linarith [this.2]⟩
          have : |2 * t - 2| = 2 * |t - 1| := by
            rw [show 2 * t - 2 = 2 * (t - 1) by ring, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          rw [this] at hdist
          have : 2 * (1 / (4 * (q : ℝ))) = 1 / (2 * (q : ℝ)) := by ring
          linarith
        have hk0_mem : k0 ∈ Kset := by
          dsimp [Kset]
          exact Finset.mem_erase.mpr ⟨hk0_neq, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        have hsingle : g1 t ≤ ∑ k ∈ Kset, (B n ∩ Ik k).indicator g1 t := by
          have hterm := Finset.single_le_sum (f := fun k => (B n ∩ Ik k).indicator g1 t)
            (fun k _ => by
              by_cases hk : t ∈ B n ∩ Ik k
              · rw [Set.indicator_of_mem hk]; exact abs_nonneg _
              · rw [Set.indicator_of_notMem hk])
            hk0_mem
          have hmem : t ∈ B n ∩ Ik k0 := ⟨hBt, hk0_Ikt⟩
          rwa [Set.indicator_of_mem hmem] at hterm
        dsimp [rhs]
        rw [Set.indicator_of_mem hBt, mul_one]
        linarith
    · rw [Set.indicator_of_notMem hBt, abs_zero]
      dsimp [rhs]
      rw [Set.indicator_of_notMem hBt, mul_zero, zero_add]
      exact hsum_nonneg
  have hg1_cont : Continuous g1 := by dsimp [g1]; fun_prop
  have hi_lhs : IntervalIntegrable (fun t => |(B n).indicator (FJ a b q) t|)
      MeasureTheory.volume 0 1 :=
    (intervalIntegrable_indicator_of_continuous (continuous_FJ a b q) (measurable_B n)).abs
  have hi_B : IntervalIntegrable (fun t => (10 : ℝ) * (B n).indicator (fun _ => (1 : ℝ)) t)
      MeasureTheory.volume 0 1 :=
    (intervalIntegrable_indicator_one (measurable_B n)).const_mul 10
  have hi_k (k : ℕ) : IntervalIntegrable ((B n ∩ Ik k).indicator g1) MeasureTheory.volume 0 1 :=
    intervalIntegrable_indicator_of_continuous hg1_cont ((measurable_B n).inter measurableSet_Icc)
  have hi_rhs : IntervalIntegrable rhs MeasureTheory.volume 0 1 :=
    hi_B.add (intervalIntegrable_finset_sum Kset _ (fun k _ => hi_k k))
  calc
    |∫ t in (0 : ℝ)..1, (B n).indicator (FJ a b q) t|
        ≤ ∫ t in (0 : ℝ)..1, |(B n).indicator (FJ a b q) t| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, rhs t :=
          intervalIntegral.integral_mono_on zero_le_one hi_lhs hi_rhs hpt
    _ = 10 * (∫ t in (0 : ℝ)..1, (B n).indicator (fun _ => (1 : ℝ)) t) +
        ∑ k ∈ Kset, ∫ t in (0 : ℝ)..1, (B n ∩ Ik k).indicator g1 t := by
          dsimp only [rhs]
          rw [intervalIntegral.integral_add hi_B
            (intervalIntegrable_finset_sum Kset _ (fun k _ => hi_k k)),
            intervalIntegral.integral_const_mul,
            intervalIntegral.integral_finsetSum (fun k _ => hi_k k)]
    _ ≤ 10 * Real.exp (-(L n : ℝ) / 8) +
        ∑ k ∈ Kset, ∫ t in (0 : ℝ)..1, (B n ∩ Ik k).indicator g1 t := by
          have hB := mul_le_mul_of_nonneg_left (area_B_le n) (by norm_num : (0 : ℝ) ≤ 10)
          linarith

/-- The divisor sums of the centred mask coefficients, every odd modulus up to the fourth root. -/
theorem T_regime2 : ∃ C : ℝ, 0 < C ∧ ∀ (n q : ℕ), 4 ≤ n → 3 ≤ q → Odd q → q ≤ n.sqrt.sqrt →
    |T n (2 * q)| ≤ C * ((L n : ℝ) + 1) ^ 2 * Real.exp (-((Nat.log 2 q : ℕ) : ℝ) / 16) := by
  obtain ⟨C1, hC1, h1⟩ := shell_sum
  refine ⟨10 + C1, by linarith, ?_⟩
  intro n q hn hq hodd hqH
  have hl : Nat.log 2 q ≤ L n / 2 := t2_log_le n q hn hq hqH
  have hLnn : (0 : ℝ) ≤ (L n : ℝ) := Nat.cast_nonneg _
  have hlr : ((Nat.log 2 q : ℕ) : ℝ) ≤ (L n : ℝ) / 2 := by
    have h2 : 2 * Nat.log 2 q ≤ L n := by omega
    have h3 : (2 : ℝ) * ((Nat.log 2 q : ℕ) : ℝ) ≤ (L n : ℝ) := by exact_mod_cast h2
    linarith
  have hexp_le : Real.exp (-(L n : ℝ) / 8) ≤ Real.exp (-((Nat.log 2 q : ℕ) : ℝ) / 16) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hEx : 0 < Real.exp (-((Nat.log 2 q : ℕ) : ℝ) / 16) := Real.exp_pos _
  have hblock : ∀ a b : ℕ, a ≤ b → 2 * b ≤ n.sqrt.sqrt →
      |∫ t in (0 : ℝ)..1, (B n).indicator (FJ a b q) t| ≤
        (10 + C1 * ((L n : ℝ) + 1)) * Real.exp (-((Nat.log 2 q : ℕ) : ℝ) / 16) := by
    intro a b hab hbH
    have hA := t2_block n q a b hq hab
    have hS := h1 n q a b hn hq hodd hqH hab hbH
    linarith
  rw [T_decompose_blocks n (2 * q) hn]
  calc
    _ ≤ ∑ k ∈ Finset.range (L n + 1),
          |∑ h ∈ ((R n).filter (fun h => Nat.log 2 h = k)).filter (fun h => (2 * q) ∣ h),
            (V n h - (∑ j ∈ (R n).filter (fun h => Nat.log 2 h = k), V n j) /
              (((R n).filter (fun h => Nat.log 2 h = k)).card : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range (L n + 1),
          (10 + C1 * ((L n : ℝ) + 1)) * Real.exp (-((Nat.log 2 q : ℕ) : ℝ) / 16) := by
        apply Finset.sum_le_sum
        intro k _
        rw [dyadic_block_to_integral n q k (by omega)]
        split_ifs with hab
        · have hbH : 2 * (min n.sqrt.sqrt (2 ^ (k + 1) - 1) / 2) ≤ n.sqrt.sqrt := by
            have := Nat.mul_div_le (min n.sqrt.sqrt (2 ^ (k + 1) - 1)) 2
            have := min_le_left n.sqrt.sqrt (2 ^ (k + 1) - 1)
            omega
          exact hblock _ _ hab hbH
        · rw [abs_zero]
          exact mul_nonneg (by nlinarith) hEx.le
    _ = ((L n : ℝ) + 1) *
          ((10 + C1 * ((L n : ℝ) + 1)) * Real.exp (-((Nat.log 2 q : ℕ) : ℝ) / 16)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ ≤ (10 + C1) * ((L n : ℝ) + 1) ^ 2 * Real.exp (-((Nat.log 2 q : ℕ) : ℝ) / 16) :=
        t2_fin (L n : ℝ) C1 _ hLnn hEx.le

end
end ShortLagC

namespace ShortLagC
noncomputable section
open Conjectures.Cuts.Task588ec683a63e78fb23171be6_aux

/-- Above the fourth root of `n` no lag is divisible by `2 q`: the divisor sum is empty. -/
theorem to_empty (n q : ℕ) (hq : n.sqrt.sqrt < q) : T n (2 * q) = 0 := by
  unfold T
  apply Finset.sum_eq_zero
  intro h hh
  exfalso
  have hmem := Finset.mem_filter.mp hh
  have hR : h ∈ R n := hmem.1
  have hdvd : 2 * q ∣ h := hmem.2
  have hIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hR).1
  have hle : h ≤ n.sqrt.sqrt := hIcc.2
  have h1 : 1 ≤ max (L n ^ 2 + 1) ⌊Real.exp ((L n : ℝ) / 16)⌋₊ :=
    (Nat.succ_le_succ (Nat.zero_le _)).trans (le_max_left _ _)
  have hpos : 0 < h := lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_one h1) hIcc.1
  have h2q : 2 * q ≤ h := Nat.le_of_dvd hpos hdvd
  omega

/-- Large `n`: the binary logarithm of `n` is at least `K`, and `n` is at least `4`. -/
theorem to_large (K : ℕ) : ∃ N : ℕ, ∀ n ≥ N, K ≤ Nat.log 2 n ∧ 4 ≤ n := by
  refine ⟨2 ^ (K + 2), fun n hn => ?_⟩
  have h1 : K + 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have h2 : 2 ^ 2 ≤ 2 ^ (K + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨by omega, le_trans h2 hn⟩

/-- The exponent of the first regime against the exponent of the statement. -/
theorem to_exp1 (Lr lr sr : ℝ) (hl : 1 ≤ lr) (h : sr * lr ^ 2 ≤ Lr) :
    -Lr / (32 * lr ^ 2) ≤ -sr / 32 := by
  have hlpos : (0 : ℝ) < lr := by linarith
  have hpos : (0 : ℝ) < 32 * lr ^ 2 := by positivity
  rw [div_le_div_iff₀ hpos (by norm_num)]
  nlinarith [h]

/-- Real arithmetic of the first regime. -/
theorem to_fin1 (x E1 Ex C y : ℝ) (hx : 0 ≤ x) (hC : 0 ≤ C) (hE1 : 0 ≤ E1) (hE : E1 ≤ Ex)
    (hT : y ≤ (x + 1) * (4 * x + 42) * E1) : y ≤ (42 + C) * (x + 1) ^ 2 * Ex := by
  have h1 : (x + 1) * (4 * x + 42) ≤ 42 * (x + 1) ^ 2 := by nlinarith [mul_nonneg hx hx]
  have h2 : (x + 1) * (4 * x + 42) * E1 ≤ 42 * (x + 1) ^ 2 * E1 :=
    mul_le_mul_of_nonneg_right h1 hE1
  have h3 : 42 * (x + 1) ^ 2 * E1 ≤ 42 * (x + 1) ^ 2 * Ex :=
    mul_le_mul_of_nonneg_left hE (by positivity)
  have hEx : 0 ≤ Ex := le_trans hE1 hE
  have h4 : 0 ≤ C * (x + 1) ^ 2 * Ex := mul_nonneg (mul_nonneg hC (by positivity)) hEx
  linarith

/-- Real arithmetic of the second regime. -/
theorem to_fin2 (x E2 Ex C y : ℝ) (hC : 0 ≤ C) (hE : E2 ≤ Ex) (hEx : 0 ≤ Ex)
    (hT : y ≤ C * (x + 1) ^ 2 * E2) : y ≤ (42 + C) * (x + 1) ^ 2 * Ex := by
  have h3 : C * (x + 1) ^ 2 * E2 ≤ C * (x + 1) ^ 2 * Ex :=
    mul_le_mul_of_nonneg_left hE (mul_nonneg hC (by positivity))
  have h4 : 0 ≤ 42 * (x + 1) ^ 2 * Ex := mul_nonneg (by positivity) hEx
  linarith

/-- The divisor sums of the centred mask coefficients are small for every odd modulus. -/
theorem T_odd_bound : ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ n ≥ N0, ∀ q : ℕ, Odd q → 3 ≤ q →
    |T n (2 * q)| ≤ C * ((L n : ℝ) + 1) ^ 2 *
      Real.exp (-((Nat.sqrt (Nat.sqrt (L n)) : ℕ) : ℝ) / 32) := by
  obtain ⟨C2, hC2, h2⟩ := T_regime2
  obtain ⟨N0, hN0⟩ := to_large 512
  refine ⟨42 + C2, by linarith, N0, ?_⟩
  intro n hn q hodd hq
  obtain ⟨hlog, hn4⟩ := hN0 n hn
  have hL256 : 256 ≤ L n := le_trans (by omega) (le_max_right 1 (Nat.log 2 n / 2))
  have hs16 : 16 ≤ Nat.sqrt (L n) := Nat.le_sqrt.mpr (by omega)
  have hs4 : 4 ≤ Nat.sqrt (Nat.sqrt (L n)) := Nat.le_sqrt.mpr (by omega)
  have h4 : Nat.sqrt (Nat.sqrt (L n)) ^ 4 ≤ L n := by
    have h1 : Nat.sqrt (Nat.sqrt (L n)) ^ 2 ≤ Nat.sqrt (L n) := Nat.le_sqrt'.mp le_rfl
    have h2' : Nat.sqrt (L n) ^ 2 ≤ L n := Nat.le_sqrt'.mp le_rfl
    calc
      Nat.sqrt (Nat.sqrt (L n)) ^ 4 = (Nat.sqrt (Nat.sqrt (L n)) ^ 2) ^ 2 := by ring
      _ ≤ Nat.sqrt (L n) ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ L n := h2'
  have hLnn : (0 : ℝ) ≤ (L n : ℝ) := Nat.cast_nonneg _
  have hEx : 0 < Real.exp (-((Nat.sqrt (Nat.sqrt (L n)) : ℕ) : ℝ) / 32) := Real.exp_pos _
  by_cases hqH : q ≤ n.sqrt.sqrt
  · by_cases hls : Nat.log 2 q ≤ Nat.sqrt (Nat.sqrt (L n))
    · -- first regime: the binary logarithm of the modulus is at most the fourth root of `L n`
      have hl1 : 1 ≤ Nat.log 2 q := Nat.le_log_of_pow_le (by decide) (by omega)
      have h56 : 56 * Nat.log 2 q ≤ L n := by
        calc
          56 * Nat.log 2 q ≤ 56 * Nat.sqrt (Nat.sqrt (L n)) := Nat.mul_le_mul_left 56 hls
          _ ≤ 4 ^ 3 * Nat.sqrt (Nat.sqrt (L n)) := Nat.mul_le_mul_right _ (by norm_num)
          _ ≤ Nat.sqrt (Nat.sqrt (L n)) ^ 3 * Nat.sqrt (Nat.sqrt (L n)) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs4 3)
          _ = Nat.sqrt (Nat.sqrt (L n)) ^ 4 := by ring
          _ ≤ L n := h4
      have hsl : Nat.sqrt (Nat.sqrt (L n)) * Nat.log 2 q ^ 2 ≤ L n := by
        calc
          Nat.sqrt (Nat.sqrt (L n)) * Nat.log 2 q ^ 2 ≤
              Nat.sqrt (Nat.sqrt (L n)) * Nat.sqrt (Nat.sqrt (L n)) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hls 2)
          _ = Nat.sqrt (Nat.sqrt (L n)) ^ 3 := by ring
          _ ≤ Nat.sqrt (Nat.sqrt (L n)) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
          _ ≤ L n := h4
      have hslr : ((Nat.sqrt (Nat.sqrt (L n)) : ℕ) : ℝ) * ((Nat.log 2 q : ℕ) : ℝ) ^ 2 ≤
          (L n : ℝ) := by
        exact_mod_cast hsl
      have hl1r : (1 : ℝ) ≤ ((Nat.log 2 q : ℕ) : ℝ) := by exact_mod_cast hl1
      have hT := T_regime1_bound n q hn4 hq hodd hqH h56
      have hexp : Real.exp (-(L n : ℝ) / (32 * (Nat.log 2 q : ℝ) ^ 2)) ≤
          Real.exp (-((Nat.sqrt (Nat.sqrt (L n)) : ℕ) : ℝ) / 32) :=
        Real.exp_le_exp.mpr (to_exp1 _ _ _ hl1r hslr)
      exact to_fin1 (L n : ℝ) _ _ C2 _ hLnn hC2.le (Real.exp_pos _).le hexp hT
    · -- second regime: the binary logarithm of the modulus exceeds the fourth root of `L n`
      have hsl : Nat.sqrt (Nat.sqrt (L n)) ≤ Nat.log 2 q := by omega
      have hslr : ((Nat.sqrt (Nat.sqrt (L n)) : ℕ) : ℝ) ≤ ((Nat.log 2 q : ℕ) : ℝ) := by
        exact_mod_cast hsl
      have hsnn : (0 : ℝ) ≤ ((Nat.sqrt (Nat.sqrt (L n)) : ℕ) : ℝ) := Nat.cast_nonneg _
      have hT := h2 n q hn4 hq hodd hqH
      have hexp : Real.exp (-((Nat.log 2 q : ℕ) : ℝ) / 16) ≤
          Real.exp (-((Nat.sqrt (Nat.sqrt (L n)) : ℕ) : ℝ) / 32) :=
        Real.exp_le_exp.mpr (by linarith)
      exact to_fin2 (L n : ℝ) _ _ C2 _ hC2.le hexp hEx.le hT
  · -- the modulus exceeds the fourth root of `n`: no lag is divisible by `2 q`
    rw [to_empty n q (by omega), abs_zero]
    exact mul_nonneg (mul_nonneg (by linarith) (by positivity)) hEx.le

end
end ShortLagC

namespace ShortLagC
noncomputable section
open Conjectures.Cuts.Task588ec683a63e78fb23171be6_aux

/-! ### Final assembly: the statement from the interface lemmas -/

/-- Polynomial growth against geometric decay. -/
theorem pg_main (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) (K : ℝ) :
    ∃ m0 : ℕ, ∀ m ≥ m0, K * (m : ℝ) ^ k * r ^ m ≤ 1 := by
  have habs : |r| < 1 := by
    rw [abs_of_pos hr0]
    exact hr1
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one k habs
  have hpos : (0 : ℝ) < 1 / (|K| + 1) := by positivity
  obtain ⟨m0, hm0⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hpos))
  refine ⟨m0, fun m hm => ?_⟩
  have h1 : (m : ℝ) ^ k * r ^ m < 1 / (|K| + 1) := hm0 m hm
  have h2 : 0 ≤ (m : ℝ) ^ k * r ^ m := by positivity
  have h3 : K ≤ |K| + 1 := by linarith [le_abs_self K]
  have h4 : (0 : ℝ) < |K| + 1 := by positivity
  calc K * (m : ℝ) ^ k * r ^ m = K * ((m : ℝ) ^ k * r ^ m) := by ring
    _ ≤ (|K| + 1) * ((m : ℝ) ^ k * r ^ m) := mul_le_mul_of_nonneg_right h3 h2
    _ ≤ (|K| + 1) * (1 / (|K| + 1)) := mul_le_mul_of_nonneg_left h1.le h4.le
    _ = 1 := by field_simp

/-- A power of two dominates a polynomial. -/
theorem pg_two (k : ℕ) (K : ℝ) : ∃ m0 : ℕ, ∀ m ≥ m0, K * (m : ℝ) ^ k ≤ (2 : ℝ) ^ m := by
  obtain ⟨m0, hm0⟩ := pg_main (1 / 2) (by norm_num) (by norm_num) k K
  refine ⟨m0, fun m hm => ?_⟩
  have h := hm0 m hm
  have h2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have e : (1 / 2 : ℝ) ^ m = 1 / (2 : ℝ) ^ m := by rw [one_div_pow]
  rw [e] at h
  have h3 := mul_le_mul_of_nonneg_right h h2.le
  have e2 : K * (m : ℝ) ^ k * (1 / (2 : ℝ) ^ m) * (2 : ℝ) ^ m = K * (m : ℝ) ^ k := by
    field_simp
  rw [e2, one_mul] at h3
  exact h3

/-! ### Sizes -/

theorem sz_ev (L0 : ℕ) : ∃ N : ℕ, ∀ n ≥ N, 4 ≤ n ∧ L0 ≤ L n := by
  refine ⟨max 4 (4 ^ L0), fun n hn => ⟨le_trans (le_max_left _ _) hn, ?_⟩⟩
  exact LongLag0b.gl_L_ge n L0 (le_trans (le_max_right _ _) hn)

theorem sz_L_eq (n : ℕ) (hn : 4 ≤ n) : L n = Nat.log 2 n / 2 := LongLag0b.gl_L_eq n hn

theorem sz_sqrt (n : ℕ) (hn : 4 ≤ n) : 2 ^ L n ≤ Nat.sqrt n := by
  rw [Nat.le_sqrt']
  have h : 4 ^ L n ≤ n := LongLag0b.gl_pow_le n hn
  have h2 : (2 ^ L n) ^ 2 = 4 ^ L n := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h2]
  exact h

theorem sz_H_ge (n : ℕ) (hn : 4 ≤ n) : 2 ^ (L n / 2) ≤ HH n := by
  unfold HH
  rw [Nat.le_sqrt']
  have h := sz_sqrt n hn
  have h2 : (2 ^ (L n / 2)) ^ 2 ≤ 2 ^ L n := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact le_trans h2 h

theorem sz_H_lt (n : ℕ) (hn : 4 ≤ n) : HH n < 2 * 2 ^ (L n / 2) :=
  sqrt_sqrt_lt_two_pow_half_L n hn

theorem sz_H_sq (n : ℕ) : HH n ^ 2 ≤ Nat.sqrt n := Nat.sqrt_le' _

theorem sz_S_sq (n : ℕ) : Nat.sqrt n ^ 2 ≤ n := Nat.sqrt_le' n

theorem sz_log (n : ℕ) (hn : 4 ≤ n) : Real.log (n : ℝ) ≤ 2 * (L n : ℝ) + 2 :=
  LongLag0b.gl_log_le n hn

/-- The logarithm against the half packet length. -/
theorem sz_log8 (n : ℕ) (hn : 4 ≤ n) (hm : 1 ≤ L n / 2) :
    Real.log (n : ℝ) ≤ 8 * ((L n / 2 : ℕ) : ℝ) := by
  have h1 := sz_log n hn
  have h2 : (L n : ℝ) ≤ 2 * ((L n / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : L n ≤ 2 * (L n / 2) + 1)
  have h3 : (1 : ℝ) ≤ ((L n / 2 : ℕ) : ℝ) := by exact_mod_cast hm
  linarith

theorem sz_S_two (n : ℕ) (hn : 4 ≤ n) : 2 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)

theorem sz_H_one (n : ℕ) (hn : 4 ≤ n) : 1 ≤ HH n :=
  le_trans Nat.one_le_two_pow (sz_H_ge n hn)

theorem sz_Rr_one (n : ℕ) (hn : 4 ≤ n) : 1 ≤ Rr n := by
  have h := sz_H_one n hn
  unfold Rr NN
  rw [Nat.le_sqrt']
  omega

theorem sz_Rr_le (n : ℕ) (hn : 4 ≤ n) : Rr n ≤ n := by
  have h1 : Rr n ≤ NN n := Nat.sqrt_le_self _
  have h2 : HH n ≤ Nat.sqrt n := Nat.sqrt_le_self _
  have h3 := sz_S_two n hn
  have h4 := sz_S_sq n
  have h5 : 2 * Nat.sqrt n ≤ Nat.sqrt n ^ 2 := by nlinarith
  unfold NN at h1
  omega

/-! ### The lag range and the centred weights -/

theorem R_sub (n : ℕ) : R n ⊆ Finset.Icc 1 (HH n) := by
  intro h hh
  unfold R at hh
  rw [Finset.mem_filter, Finset.mem_Icc] at hh
  rw [Finset.mem_Icc]
  have h1 : 1 ≤ max (L n ^ 2 + 1) ⌊Real.exp ((L n : ℝ) / 16)⌋₊ :=
    le_trans (Nat.le_add_left 1 _) (le_max_left _ _)
  exact ⟨le_trans h1 hh.1.1, hh.1.2⟩

theorem R_card (n : ℕ) : ((R n).card : ℝ) ≤ ((HH n : ℕ) : ℝ) := by
  have h := Finset.card_le_card (R_sub n)
  rw [Nat.card_Icc] at h
  have h2 : (R n).card ≤ HH n := by omega
  exact_mod_cast h2

theorem cw_abs (n h : ℕ) (hh : h ∈ R n) : |V n h - avgV n h| ≤ 2 := by
  have h1 := abs_V_le_one n h
  have h2 := abs_avgV_le_one n h hh
  have h3 : |V n h - avgV n h| ≤ |V n h| + |avgV n h| := abs_sub _ _
  linarith

/-- The high weight of the statement. -/
theorem hi_eq (n : ℕ) :
    (fun k : ℕ => if Nat.Prime k ∧ n < k ^ (3 : ℕ) then Real.log (k : ℝ) else (0 : ℝ)) =
      LongLag0b.high n := by
  funext k
  unfold LongLag0b.high LongLag0b.low LongLag0b.w
  by_cases hp : Nat.Prime k
  · by_cases hb : k ^ 3 ≤ n
    · have h1 : ¬ (Nat.Prime k ∧ n < k ^ 3) := fun h => absurd hb (not_le.mpr h.2)
      rw [ite_eq_right h1, ite_eq_left hb, ite_eq_left hp, sub_self]
    · have h1 : Nat.Prime k ∧ n < k ^ 3 := ⟨hp, not_le.mp hb⟩
      rw [ite_eq_left h1, ite_eq_right hb, ite_eq_left hp, sub_zero]
  · have h1 : ¬ (Nat.Prime k ∧ n < k ^ 3) := fun h => hp h.1
    rw [ite_eq_right h1, ite_eq_right hp]
    simp

/-! ### The three parts -/

/-- Part (a): the low primes. -/
theorem part_a (n : ℕ) (hn : 4 ≤ n) :
    |∑ h ∈ R n, (LongLag0b.A n h (LongLag0b.high n) - LongLag0b.A n h LongLag0b.w) *
        (V n h - avgV n h)| ≤
      4 * ((HH n : ℕ) : ℝ) * (((Nat.sqrt n : ℕ) : ℝ) + 1) * Real.log (n : ℝ) ^ 2 := by
  have hterm : ∀ h ∈ R n,
      |(LongLag0b.A n h (LongLag0b.high n) - LongLag0b.A n h LongLag0b.w) *
        (V n h - avgV n h)| ≤
      4 * (((Nat.sqrt n : ℕ) : ℝ) + 1) * Real.log (n : ℝ) ^ 2 := by
    intro h hh
    rw [abs_mul]
    have h1 := low_lag n h (by omega)
    have h2 := cw_abs n h hh
    have h3 : 0 ≤ 2 * (((Nat.sqrt n : ℕ) : ℝ) + 1) * Real.log (n : ℝ) ^ 2 := by positivity
    have h4 := mul_le_mul h1 h2 (abs_nonneg _) h3
    linarith
  have hc := R_card n
  have h0 : 0 ≤ 4 * (((Nat.sqrt n : ℕ) : ℝ) + 1) * Real.log (n : ℝ) ^ 2 := by positivity
  calc |∑ h ∈ R n, (LongLag0b.A n h (LongLag0b.high n) - LongLag0b.A n h LongLag0b.w) *
        (V n h - avgV n h)|
      ≤ ∑ h ∈ R n, |(LongLag0b.A n h (LongLag0b.high n) - LongLag0b.A n h LongLag0b.w) *
        (V n h - avgV n h)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _h ∈ R n, 4 * (((Nat.sqrt n : ℕ) : ℝ) + 1) * Real.log (n : ℝ) ^ 2 :=
        Finset.sum_le_sum hterm
    _ = ((R n).card : ℝ) * (4 * (((Nat.sqrt n : ℕ) : ℝ) + 1) * Real.log (n : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((HH n : ℕ) : ℝ) * (4 * (((Nat.sqrt n : ℕ) : ℝ) + 1) * Real.log (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hc h0
    _ = 4 * ((HH n : ℕ) : ℝ) * (((Nat.sqrt n : ℕ) : ℝ) + 1) * Real.log (n : ℝ) ^ 2 := by ring

/-- Part (b): Cauchy and Schwarz, the lag variance against the mask. -/
theorem part_b (n : ℕ) :
    (∑ h ∈ R n, ER n (Rr n) h * (V n h - avgV n h)) ^ 2 ≤
      (∑ h ∈ Finset.Icc 1 (HH n), ER n (Rr n) h ^ 2) * (21 / 25 : ℝ) ^ (L n) := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (R n) (fun h => ER n (Rr n) h)
    (fun h => V n h - avgV n h)
  have h2 : (∑ h ∈ R n, ER n (Rr n) h ^ 2) ≤ ∑ h ∈ Finset.Icc 1 (HH n), ER n (Rr n) h ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (R_sub n) (fun h _ _ => sq_nonneg _)
  have h3 := mask_l2 n
  have h4 : 0 ≤ ∑ h ∈ R n, (V n h - avgV n h) ^ 2 := Finset.sum_nonneg (fun h _ => sq_nonneg _)
  have h5 : 0 ≤ ∑ h ∈ Finset.Icc 1 (HH n), ER n (Rr n) h ^ 2 :=
    Finset.sum_nonneg (fun h _ => sq_nonneg _)
  exact le_trans h1 (mul_le_mul h2 h3 h4 h5)

/-- Part (c): the model difference. -/
theorem part_c (n : ℕ) (τ : ℝ) (hn : 4 ≤ n) (hτ0 : 0 ≤ τ)
    (hτ : ∀ q : ℕ, Odd q → 3 ≤ q → |T n (2 * q)| ≤ τ) :
    |∑ h ∈ R n, ((n + 1 - h : ℕ) : ℝ) * (SR (Rr n) h - M n h) * (V n h - avgV n h)| ≤
      (((n : ℝ) + 1) * τ + 2 * ((HH n : ℕ) : ℝ) ^ 2) *
        ((((Nat.log 2 (Rr n) : ℕ) : ℝ) + 1) ^ 2 * (1 + Real.log ((Rr n : ℕ) : ℝ)) ^ 2 +
          8 * (L n : ℝ)) := by
  have h1 := sr_part n (Rr n) τ hn (sz_Rr_one n hn) hτ0 hτ
  have h2 := m_part n τ hn hτ0 hτ
  have e : (∑ h ∈ R n, ((n + 1 - h : ℕ) : ℝ) * (SR (Rr n) h - M n h) * (V n h - avgV n h)) =
      (∑ h ∈ R n, ((n + 1 - h : ℕ) : ℝ) * SR (Rr n) h * (V n h - avgV n h)) -
      ∑ h ∈ R n, ((n + 1 - h : ℕ) : ℝ) * M n h * (V n h - avgV n h) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun h _ => by ring)
  rw [e, mul_add]
  exact le_trans (abs_sub _ _) (add_le_add h1 h2)

/-! ### Numerics -/

/-- Real arithmetic of part (a). -/
theorem core_a (n S Hh l M2 : ℝ) (hS1 : 1 ≤ S) (hH0 : 0 ≤ Hh) (hHS : Hh ^ 2 ≤ S)
    (hSn : S ^ 2 ≤ n) (hl : l ^ 2 ≤ 64 * M2) (_hM0 : 0 ≤ M2)
    (hkey : 512 * 884736 * M2 ≤ Hh) :
    4 * Hh * (S + 1) * l ^ 2 ≤ n / 884736 := by
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 884736)]
  have h1 : 4 * Hh * (S + 1) * l ^ 2 ≤ 4 * Hh * (2 * S) * (64 * M2) := by
    apply mul_le_mul _ hl (sq_nonneg _) (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  calc 4 * Hh * (S + 1) * l ^ 2 * 884736
      ≤ 4 * Hh * (2 * S) * (64 * M2) * 884736 := mul_le_mul_of_nonneg_right h1 (by norm_num)
    _ = (512 * 884736 * M2) * (Hh * S) := by ring
    _ ≤ Hh * (Hh * S) := mul_le_mul_of_nonneg_right hkey (by positivity)
    _ = Hh ^ 2 * S := by ring
    _ ≤ S * S := mul_le_mul_of_nonneg_right hHS (by linarith)
    _ = S ^ 2 := by ring
    _ ≤ n := hSn

theorem num_a : ∃ N : ℕ, ∀ n ≥ N,
    4 * ((HH n : ℕ) : ℝ) * (((Nat.sqrt n : ℕ) : ℝ) + 1) * Real.log (n : ℝ) ^ 2 ≤
      (n : ℝ) / 884736 := by
  obtain ⟨m0, hm0⟩ := pg_two 2 (512 * 884736)
  obtain ⟨N, hN⟩ := sz_ev (2 * (m0 + 1))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hn4, hL⟩ := hN n hn
  have hm1 : 1 ≤ L n / 2 := by omega
  have hmm : m0 ≤ L n / 2 := by omega
  have hpg := hm0 (L n / 2) hmm
  have hH : (2 : ℝ) ^ (L n / 2) ≤ ((HH n : ℕ) : ℝ) := by exact_mod_cast sz_H_ge n hn4
  have hlog := sz_log8 n hn4 hm1
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hlog2 : Real.log (n : ℝ) ^ 2 ≤ 64 * ((L n / 2 : ℕ) : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ hlog0 hlog 2
    rw [mul_pow] at h
    norm_num at h
    exact h
  have hS1 : (1 : ℝ) ≤ ((Nat.sqrt n : ℕ) : ℝ) := by
    have h := sz_S_two n hn4
    exact_mod_cast (by omega : 1 ≤ Nat.sqrt n)
  have hHS : ((HH n : ℕ) : ℝ) ^ 2 ≤ ((Nat.sqrt n : ℕ) : ℝ) := by exact_mod_cast sz_H_sq n
  have hSn : ((Nat.sqrt n : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast sz_S_sq n
  exact core_a (n : ℝ) _ _ _ _ hS1 (Nat.cast_nonneg _) hHS hSn hlog2 (by positivity)
    (le_trans hpg hH)

/-- Real arithmetic of part (b). -/
theorem core_b (C n y l6 M6 rm : ℝ) (hC : 0 < C) (hy : y ≤ 2 * rm) (hrm : 0 ≤ rm)
    (hl : l6 ≤ 8 ^ 6 * M6) (hl0 : 0 ≤ l6) (_hM0 : 0 ≤ M6)
    (hkey : C * 2 * 8 ^ 6 * 884736 ^ 2 * M6 * rm ≤ 1) :
    C * n ^ 2 * y * l6 ≤ (n / 884736) ^ 2 := by
  have hn0 : (0 : ℝ) ≤ n ^ 2 := sq_nonneg n
  have h1 : C * n ^ 2 * y * l6 ≤ C * n ^ 2 * (2 * rm) * (8 ^ 6 * M6) := by
    apply mul_le_mul _ hl hl0 (by positivity)
    exact mul_le_mul_of_nonneg_left hy (by positivity)
  have h2 : C * n ^ 2 * (2 * rm) * (8 ^ 6 * M6) =
      n ^ 2 / 884736 ^ 2 * (C * 2 * 8 ^ 6 * 884736 ^ 2 * M6 * rm) := by ring
  have h3 : n ^ 2 / 884736 ^ 2 * (C * 2 * 8 ^ 6 * 884736 ^ 2 * M6 * rm) ≤
      n ^ 2 / 884736 ^ 2 * 1 := mul_le_mul_of_nonneg_left hkey (by positivity)
  have h4 : n ^ 2 / 884736 ^ 2 * 1 = (n / 884736) ^ 2 := by ring
  linarith

theorem num_b (C : ℝ) (hC : 0 < C) : ∃ N : ℕ, ∀ n ≥ N,
    C * (n : ℝ) ^ 2 * Real.sqrt ((NN n : ℕ) : ℝ) * Real.log (n : ℝ) ^ 6 *
        (21 / 25 : ℝ) ^ (L n) ≤ ((n : ℝ) / 884736) ^ 2 := by
  obtain ⟨m0, hm0⟩ := pg_main (499 / 500) (by norm_num) (by norm_num) 6
    (C * 2 * 8 ^ 6 * 884736 ^ 2)
  obtain ⟨N, hN⟩ := sz_ev (2 * (m0 + 1))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hn4, hL⟩ := hN n hn
  have hm1 : 1 ≤ L n / 2 := by omega
  have hmm : m0 ≤ L n / 2 := by omega
  have hpg := hm0 (L n / 2) hmm
  have hNN : ((NN n : ℕ) : ℝ) ≤ 4 * (2 : ℝ) ^ (L n / 2) := by
    have h1 := sz_H_lt n hn4
    have h2 : NN n ≤ 4 * 2 ^ (L n / 2) := by
      unfold NN
      omega
    exact_mod_cast h2
  have hpow : ((21 / 25 : ℝ) ^ (L n)) ^ 2 ≤ ((21 / 25 : ℝ) ^ 4) ^ (L n / 2) := by
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hy0 : 0 ≤ Real.sqrt ((NN n : ℕ) : ℝ) * (21 / 25 : ℝ) ^ (L n) := by positivity
  have hz0 : 0 ≤ 2 * (499 / 500 : ℝ) ^ (L n / 2) := by positivity
  have hy2 : (Real.sqrt ((NN n : ℕ) : ℝ) * (21 / 25 : ℝ) ^ (L n)) ^ 2 ≤
      (2 * (499 / 500 : ℝ) ^ (L n / 2)) ^ 2 := by
    have e1 : (Real.sqrt ((NN n : ℕ) : ℝ) * (21 / 25 : ℝ) ^ (L n)) ^ 2 =
        ((NN n : ℕ) : ℝ) * ((21 / 25 : ℝ) ^ (L n)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [e1]
    calc ((NN n : ℕ) : ℝ) * ((21 / 25 : ℝ) ^ (L n)) ^ 2
        ≤ (4 * (2 : ℝ) ^ (L n / 2)) * ((21 / 25 : ℝ) ^ 4) ^ (L n / 2) :=
          mul_le_mul hNN hpow (by positivity) (by positivity)
      _ = 4 * (2 * (21 / 25 : ℝ) ^ 4) ^ (L n / 2) := by
          rw [mul_pow]
          ring
      _ ≤ 4 * ((499 / 500 : ℝ) ^ 2) ^ (L n / 2) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = (2 * (499 / 500 : ℝ) ^ (L n / 2)) ^ 2 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 (L n / 2)]
          norm_num
  have hy1 : Real.sqrt ((NN n : ℕ) : ℝ) * (21 / 25 : ℝ) ^ (L n) ≤
      2 * (499 / 500 : ℝ) ^ (L n / 2) := by
    by_contra hcon
    have hcon' := not_le.mp hcon
    nlinarith
  have hlog := sz_log8 n hn4 hm1
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hlog6 : Real.log (n : ℝ) ^ 6 ≤ 8 ^ 6 * ((L n / 2 : ℕ) : ℝ) ^ 6 := by
    have h := pow_le_pow_left₀ hlog0 hlog 6
    rw [mul_pow] at h
    exact h
  have hfin := core_b C (n : ℝ) (Real.sqrt ((NN n : ℕ) : ℝ) * (21 / 25 : ℝ) ^ (L n))
    (Real.log (n : ℝ) ^ 6) (((L n / 2 : ℕ) : ℝ) ^ 6) ((499 / 500 : ℝ) ^ (L n / 2)) hC hy1
    (by positivity) hlog6 (by positivity) (by positivity) hpg
  calc C * (n : ℝ) ^ 2 * Real.sqrt ((NN n : ℕ) : ℝ) * Real.log (n : ℝ) ^ 6 *
        (21 / 25 : ℝ) ^ (L n)
      = C * (n : ℝ) ^ 2 * (Real.sqrt ((NN n : ℕ) : ℝ) * (21 / 25 : ℝ) ^ (L n)) *
          Real.log (n : ℝ) ^ 6 := by ring
    _ ≤ ((n : ℝ) / 884736) ^ 2 := hfin

/-- Real arithmetic of part (c). -/
theorem core_c (C n S Hh Lr sr rs P : ℝ) (hC : 0 < C) (hn : 4 ≤ n) (hS2 : 2 ≤ S)
    (hHS : Hh ^ 2 ≤ S) (hSn : S ^ 2 ≤ n) (hLr : 1 ≤ Lr) (hsr : 1 ≤ sr)
    (hLs : Lr ≤ (sr + 1) ^ 4) (hrs : 0 ≤ rs) (hP0 : 0 ≤ P) (hP : P ≤ 2 * (2 * Lr + 3) ^ 4)
    (hk1 : 4 * C * 15625 * 2 * 884736 * 2 ^ 24 * sr ^ 24 * rs ≤ 1)
    (hk2 : 8 * 884736 * 625 * Lr ^ 4 ≤ S) :
    ((n + 1) * (C * (Lr + 1) ^ 2 * rs) + 2 * Hh ^ 2) * P ≤ n / 884736 := by
  have hu5 : (5 : ℝ) ≤ 2 * Lr + 3 := by linarith
  have hu0 : (0 : ℝ) ≤ 2 * Lr + 3 := by linarith
  have hsr0 : (0 : ℝ) ≤ sr := by linarith
  -- the polynomial in the packet length against the fourth root
  have hus : 2 * Lr + 3 ≤ 5 * (sr + 1) ^ 4 := by
    have h1 : (1 : ℝ) ≤ (sr + 1) ^ 4 := one_le_pow₀ (by linarith)
    linarith
  have hu6 : (2 * Lr + 3) ^ 6 ≤ 15625 * (sr + 1) ^ 24 := by
    have h := pow_le_pow_left₀ hu0 hus 6
    have e : (5 * (sr + 1) ^ 4) ^ 6 = 15625 * (sr + 1) ^ 24 := by ring
    rw [e] at h
    exact h
  have hs24 : (sr + 1) ^ 24 ≤ 2 ^ 24 * sr ^ 24 := by
    have h : (sr + 1) ^ 24 ≤ (2 * sr) ^ 24 := pow_le_pow_left₀ (by linarith) (by linarith) 24
    rw [mul_pow] at h
    exact h
  -- first part
  have hA : (n + 1) * (C * (Lr + 1) ^ 2 * rs) * P ≤ n / (2 * 884736) := by
    have h1 : (Lr + 1) ^ 2 ≤ (2 * Lr + 3) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : (n + 1) * (C * (Lr + 1) ^ 2 * rs) * P ≤
        (2 * n) * (C * (2 * Lr + 3) ^ 2 * rs) * (2 * (2 * Lr + 3) ^ 4) := by
      apply mul_le_mul _ hP hP0 (by positivity)
      apply mul_le_mul (by linarith) _ (by positivity) (by linarith)
      apply mul_le_mul_of_nonneg_right _ hrs
      exact mul_le_mul_of_nonneg_left h1 hC.le
    have h3 : (2 * n) * (C * (2 * Lr + 3) ^ 2 * rs) * (2 * (2 * Lr + 3) ^ 4) =
        4 * C * n * rs * (2 * Lr + 3) ^ 6 := by ring
    have h4 : 4 * C * n * rs * (2 * Lr + 3) ^ 6 ≤
        4 * C * n * rs * (15625 * (2 ^ 24 * sr ^ 24)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact le_trans hu6 (mul_le_mul_of_nonneg_left hs24 (by norm_num))
    have h5 : 4 * C * n * rs * (15625 * (2 ^ 24 * sr ^ 24)) =
        n / (2 * 884736) * (4 * C * 15625 * 2 * 884736 * 2 ^ 24 * sr ^ 24 * rs) := by ring
    have h6 : n / (2 * 884736) * (4 * C * 15625 * 2 * 884736 * 2 ^ 24 * sr ^ 24 * rs) ≤
        n / (2 * 884736) * 1 := mul_le_mul_of_nonneg_left hk1 (by positivity)
    linarith
  -- second part
  have hB : 2 * Hh ^ 2 * P ≤ n / (2 * 884736) := by
    have h1 : 2 * Hh ^ 2 * P ≤ 2 * S * (2 * (2 * Lr + 3) ^ 4) := by
      apply mul_le_mul _ hP hP0 (by positivity)
      linarith
    have h2 : (2 * Lr + 3) ^ 4 ≤ 625 * Lr ^ 4 := by
      have h := pow_le_pow_left₀ hu0 (by linarith : 2 * Lr + 3 ≤ 5 * Lr) 4
      have e : (5 * Lr) ^ 4 = 625 * Lr ^ 4 := by ring
      rw [e] at h
      exact h
    have h3 : 2 * S * (2 * (2 * Lr + 3) ^ 4) ≤ 2 * S * (2 * (625 * Lr ^ 4)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    have h4 : 2 * S * (2 * (625 * Lr ^ 4)) * (2 * 884736) = S * (8 * 884736 * 625 * Lr ^ 4) := by
      ring
    have h5 : S * (8 * 884736 * 625 * Lr ^ 4) ≤ S * S :=
      mul_le_mul_of_nonneg_left hk2 (by linarith)
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2 * 884736)]
    have h6 : 2 * Hh ^ 2 * P * (2 * 884736) ≤ 2 * S * (2 * (625 * Lr ^ 4)) * (2 * 884736) :=
      mul_le_mul_of_nonneg_right (le_trans h1 h3) (by norm_num)
    nlinarith
  have e : ((n + 1) * (C * (Lr + 1) ^ 2 * rs) + 2 * Hh ^ 2) * P =
      (n + 1) * (C * (Lr + 1) ^ 2 * rs) * P + 2 * Hh ^ 2 * P := by ring
  have e2 : n / 884736 = n / (2 * 884736) + n / (2 * 884736) := by ring
  rw [e, e2]
  exact add_le_add hA hB

theorem num_c (C : ℝ) (hC : 0 < C) : ∃ N : ℕ, ∀ n ≥ N,
    (((n : ℝ) + 1) * (C * ((L n : ℝ) + 1) ^ 2 *
        Real.exp (-((Nat.sqrt (Nat.sqrt (L n)) : ℕ) : ℝ) / 32)) + 2 * ((HH n : ℕ) : ℝ) ^ 2) *
      ((((Nat.log 2 (Rr n) : ℕ) : ℝ) + 1) ^ 2 * (1 + Real.log ((Rr n : ℕ) : ℝ)) ^ 2 +
        8 * (L n : ℝ)) ≤ (n : ℝ) / 884736 := by
  have hr0 : 0 < Real.exp (-1 / 32) := Real.exp_pos _
  have hr1 : Real.exp (-1 / 32) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  obtain ⟨s0, hs0⟩ := pg_main (Real.exp (-1 / 32)) hr0 hr1 24
    (4 * C * 15625 * 2 * 884736 * 2 ^ 24)
  obtain ⟨l0, hl0⟩ := pg_two 4 (8 * 884736 * 625)
  obtain ⟨N, hN⟩ := sz_ev (max ((max s0 1) ^ 4) (max l0 1))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hn4, hL⟩ := hN n hn
  have hLs : (max s0 1) ^ 4 ≤ L n := le_trans (le_max_left _ _) hL
  have hLl : l0 ≤ L n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL1 : 1 ≤ L n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hs : max s0 1 ≤ Nat.sqrt (Nat.sqrt (L n)) := by
    rw [Nat.le_sqrt', Nat.le_sqrt']
    calc ((max s0 1) ^ 2) ^ 2 = (max s0 1) ^ 4 := by ring
      _ ≤ L n := hLs
  have hs0' : s0 ≤ Nat.sqrt (Nat.sqrt (L n)) := le_trans (le_max_left _ _) hs
  have hs1 : 1 ≤ Nat.sqrt (Nat.sqrt (L n)) := le_trans (le_max_right _ _) hs
  have hLlt : L n < (Nat.sqrt (Nat.sqrt (L n)) + 1) ^ 4 := LongLag0b.gl_R_lt (L n)
  have hexp : Real.exp (-((Nat.sqrt (Nat.sqrt (L n)) : ℕ) : ℝ) / 32) =
      Real.exp (-1 / 32) ^ (Nat.sqrt (Nat.sqrt (L n))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp]
  have hRr1 := sz_Rr_one n hn4
  have hRrn := sz_Rr_le n hn4
  have hlogn := sz_log n hn4
  have hlog2 : (((Nat.log 2 (Rr n) : ℕ) : ℝ) + 1) ≤ 2 * (L n : ℝ) + 3 := by
    have h1 : Nat.log 2 (Rr n) ≤ Nat.log 2 n := Nat.log_mono_right hRrn
    have h2 := sz_L_eq n hn4
    have h3 : Nat.log 2 (Rr n) ≤ 2 * L n + 1 := by omega
    have h4 : ((Nat.log 2 (Rr n) : ℕ) : ℝ) ≤ 2 * (L n : ℝ) + 1 := by exact_mod_cast h3
    linarith
  have hlogR0 : 0 ≤ Real.log ((Rr n : ℕ) : ℝ) := Real.log_natCast_nonneg (Rr n)
  have hlogR : 1 + Real.log ((Rr n : ℕ) : ℝ) ≤ 2 * (L n : ℝ) + 3 := by
    have h1 : (0 : ℝ) < ((Rr n : ℕ) : ℝ) := by exact_mod_cast hRr1
    have h2 : ((Rr n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hRrn
    have h3 := Real.log_le_log h1 h2
    linarith
  have hLr1 : (1 : ℝ) ≤ (L n : ℝ) := by exact_mod_cast hL1
  have hu5 : (5 : ℝ) ≤ 2 * (L n : ℝ) + 3 := by linarith
  have hP : (((Nat.log 2 (Rr n) : ℕ) : ℝ) + 1) ^ 2 * (1 + Real.log ((Rr n : ℕ) : ℝ)) ^ 2 +
      8 * (L n : ℝ) ≤ 2 * (2 * (L n : ℝ) + 3) ^ 4 := by
    have h1 : (((Nat.log 2 (Rr n) : ℕ) : ℝ) + 1) ^ 2 ≤ (2 * (L n : ℝ) + 3) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlog2 2
    have h2 : (1 + Real.log ((Rr n : ℕ) : ℝ)) ^ 2 ≤ (2 * (L n : ℝ) + 3) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hlogR 2
    have h3 := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
    have h5 : (125 : ℝ) ≤ (2 * (L n : ℝ) + 3) ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) hu5 3
      norm_num at h
      exact h
    have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ 2 * (L n : ℝ) + 3)
    have e : (2 * (L n : ℝ) + 3) ^ 2 * (2 * (L n : ℝ) + 3) ^ 2 = (2 * (L n : ℝ) + 3) ^ 4 := by
      ring
    have e2 : (2 * (L n : ℝ) + 3) * (2 * (L n : ℝ) + 3) ^ 3 = (2 * (L n : ℝ) + 3) ^ 4 := by
      ring
    rw [e] at h3
    rw [e2] at h6
    linarith
  have hP0 : 0 ≤ (((Nat.log 2 (Rr n) : ℕ) : ℝ) + 1) ^ 2 *
      (1 + Real.log ((Rr n : ℕ) : ℝ)) ^ 2 + 8 * (L n : ℝ) := by positivity
  have hS2 : (2 : ℝ) ≤ ((Nat.sqrt n : ℕ) : ℝ) := by exact_mod_cast sz_S_two n hn4
  have hHS : ((HH n : ℕ) : ℝ) ^ 2 ≤ ((Nat.sqrt n : ℕ) : ℝ) := by exact_mod_cast sz_H_sq n
  have hSn : ((Nat.sqrt n : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast sz_S_sq n
  have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hsr1 : (1 : ℝ) ≤ ((Nat.sqrt (Nat.sqrt (L n)) : ℕ) : ℝ) := by exact_mod_cast hs1
  have hLs4 : (L n : ℝ) ≤ (((Nat.sqrt (Nat.sqrt (L n)) : ℕ) : ℝ) + 1) ^ 4 := by
    have h : ((L n : ℕ) : ℝ) < ((((Nat.sqrt (Nat.sqrt (L n)) + 1) ^ 4 : ℕ)) : ℝ) := by
      exact_mod_cast hLlt
    push_cast at h
    exact h.le
  have hk1 := hs0 (Nat.sqrt (Nat.sqrt (L n))) hs0'
  have hk2 : 8 * 884736 * 625 * (L n : ℝ) ^ 4 ≤ ((Nat.sqrt n : ℕ) : ℝ) := by
    have h1 := hl0 (L n) hLl
    have h2 : (2 : ℝ) ^ (L n) ≤ ((Nat.sqrt n : ℕ) : ℝ) := by exact_mod_cast sz_sqrt n hn4
    exact le_trans h1 h2
  exact core_c C (n : ℝ) _ _ _ _ _ _ hC hn4r hS2 hHS hSn hLr1 hsr1 hLs4 (by positivity) hP0 hP
    hk1 hk2

/-! ### The statement -/

/-- Core: the statement of task ad7de986 with the definitions of the verified modules. -/
theorem main_A : ∃ N : ℕ, ∀ n ≥ N, Even n →
    (2 : ℝ) * ∑ h ∈ R n,
      (LongLag0b.A n h (fun k : ℕ => if Nat.Prime k ∧ n < k ^ (3 : ℕ) then Real.log (k : ℝ)
          else (0 : ℝ)) - ((n + (1 : ℕ) - h : ℕ) : ℝ) * M n h) * (V n h - avgV n h) ≤
      (n : ℝ) / (147456 : ℝ) := by
  obtain ⟨Cv, hCv, Nv, hNv⟩ := variance
  obtain ⟨Ct, hCt, Nt, hNt⟩ := T_odd_bound
  obtain ⟨Na, hNa⟩ := num_a
  obtain ⟨Nb, hNb⟩ := num_b Cv hCv
  obtain ⟨Nc, hNc⟩ := num_c Ct hCt
  refine ⟨max (max (max Nv Nt) (max Na Nb)) (max Nc 4), fun n hn _ => ?_⟩
  have hnv : Nv ≤ n :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hn
  have hnt : Nt ≤ n :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hn
  have hna : Na ≤ n :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hn
  have hnb : Nb ≤ n :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hn
  have hnc : Nc ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn4 : 4 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  rw [hi_eq n]
  -- the three parts
  have hsplit : (∑ h ∈ R n, (LongLag0b.A n h (LongLag0b.high n) -
        ((n + (1 : ℕ) - h : ℕ) : ℝ) * M n h) * (V n h - avgV n h)) =
      (∑ h ∈ R n, (LongLag0b.A n h (LongLag0b.high n) - LongLag0b.A n h LongLag0b.w) *
        (V n h - avgV n h)) +
      (∑ h ∈ R n, ER n (Rr n) h * (V n h - avgV n h)) +
      ∑ h ∈ R n, ((n + 1 - h : ℕ) : ℝ) * (SR (Rr n) h - M n h) * (V n h - avgV n h) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro h _
    unfold ER
    ring
  rw [hsplit]
  -- (a)
  have ha := le_trans (part_a n hn4) (hNa n hna)
  -- (b)
  have hb2 : (∑ h ∈ R n, ER n (Rr n) h * (V n h - avgV n h)) ^ 2 ≤ ((n : ℝ) / 884736) ^ 2 := by
    have h1 := part_b n
    have h2 := hNv n hnv
    have h3 : (0 : ℝ) ≤ (21 / 25 : ℝ) ^ (L n) := by positivity
    have h4 := mul_le_mul_of_nonneg_right h2 h3
    have h5 := hNb n hnb
    linarith
  have hn0 : (0 : ℝ) ≤ (n : ℝ) / 884736 := by positivity
  have hb : |∑ h ∈ R n, ER n (Rr n) h * (V n h - avgV n h)| ≤ (n : ℝ) / 884736 := by
    exact abs_le.mpr (abs_le_of_sq_le_sq' hb2 hn0)
  -- (c)
  have hτ0 : 0 ≤ Ct * ((L n : ℝ) + 1) ^ 2 *
      Real.exp (-((Nat.sqrt (Nat.sqrt (L n)) : ℕ) : ℝ) / 32) := by positivity
  have hc := le_trans (part_c n _ hn4 hτ0 (hNt n hnt)) (hNc n hnc)
  -- total
  have h1 := (abs_le.mp ha).2
  have h2 := (abs_le.mp hb).2
  have h3 := (abs_le.mp hc).2
  have e : (n : ℝ) / 147456 = 2 * (3 * ((n : ℝ) / 884736)) := by ring
  rw [e]
  linarith

end
end ShortLagC

theorem Conjectures.Cuts.Taskd324cc3273afb62d2e8801a3 : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(x2 x3) / (↑x5 * ↑x3)}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => if x5 ^ (3 : ℕ) ≤ x4 then x1 x5 else (0 : ℝ); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => x1 x6 - x4 x5 x6; have x6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ)); have x7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(x6 x7); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ x3 x8 ∧ (1 / 2 : ℝ) < x7 x8 x9}; have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((x8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x10 : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun (x10 x11 : ℕ) (x12 : ℕ → ℝ) => ∑ x13 ∈ Finset.range (x10 + (1 : ℕ) - x11), x12 x13 * x12 (x13 + x11); have x11 : ℕ → ℝ := fun (x11 : ℕ) => if (2 : ℕ) ∣ x11 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x11 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x11 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ); ∃ (x12 : ℕ), ∀ x13 ≥ x12, Even x13 → ((2 : ℝ) * ∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13, if Even x16 then if x16 ≤ x13.sqrt.sqrt then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ) else (0 : ℝ)) ≤ ↑x13 / (18432 : ℝ)) := by
  exact Conjectures.Cuts.Cutd1a0fb33e23a2abcea5421a2 Conjectures.Cuts.Taskc4409f40917c72cfa746baa6 (Conjectures.Cuts.Cutdce85b4395ecd2b9a464076f ShortLagC.main_A Conjectures.Cuts.Task588ec683a63e78fb23171be6)
