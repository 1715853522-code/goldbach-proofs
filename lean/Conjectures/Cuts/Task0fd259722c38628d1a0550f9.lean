import Mathlib
import Main
import Conjectures.Cuts.Taske4bb6237620b33100a2f4df0
import Conjectures.Cuts.Task62a9ceb215df5c30856148f7

-- Copied from the verified module Conjectures.Cuts.Task6fd7a6e0b05b27520b40eae8 (author yanze6767): dyadic orbit sums and their moments.
open MeasureTheory Finset
open scoped Interval

namespace BSDyadicMoment

private def orbitSum (g : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, t => g t + orbitSum g n (2 * t)

private theorem orbit_continuous {g : ℝ → ℝ} (hg : Continuous g) (n : ℕ) :
    Continuous (orbitSum g n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact hg.add (ih.comp (continuous_const.mul continuous_id))

private theorem orbit_periodic {g : ℝ → ℝ} (hg : Function.Periodic g 1) (n : ℕ) :
    Function.Periodic (orbitSum g n) 1 := by
  induction n with
  | zero => intro t; rfl
  | succ n ih =>
    intro t
    simp only [orbitSum, hg t, show 2 * (t + 1) = (2 * t + 1) + 1 by ring]
    rw [ih (2 * t + 1), ih (2 * t)]

private theorem integrate_halves (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (0 : ℝ)..1, f t) =
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, f ((1 / 2 : ℝ) * t) + f ((1 / 2 : ℝ) * t + 1 / 2)) := by
  have hl := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) f
    (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have hr := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1) f
    (by norm_num : (1 / 2 : ℝ) ≠ 0) (1 / 2 : ℝ)
  rw [intervalIntegral.integral_add
    (by exact (hf.comp (continuous_const.mul continuous_id)).intervalIntegrable ..)
    (by exact (hf.comp ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable ..)]
  rw [hl, hr]
  norm_num
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable (0 : ℝ) (1 / 2)) (hf.intervalIntegrable (1 / 2) (1 : ℝ))
  linarith only [hadd]

private theorem integrate_doubling {f : ℝ → ℝ} (hf : Continuous f)
    (hperiod : Function.Periodic f 1) :
    (∫ t in (0 : ℝ)..1, f (2 * t)) = ∫ t in (0 : ℝ)..1, f t := by
  rw [integrate_halves (fun t : ℝ => f (2 * t)) (hf.comp (continuous_const.mul continuous_id))]
  simp only [show ∀ t : ℝ, 2 * ((1 / 2 : ℝ) * t) = t by intro t; ring,
    show ∀ t : ℝ, 2 * ((1 / 2 : ℝ) * t + 1 / 2) = t + 1 by intro t; ring,
    show ∀ t : ℝ, f (t + 1) = f t from hperiod]
  rw [intervalIntegral.integral_add (hf.intervalIntegrable ..) (hf.intervalIntegrable ..)]
  ring

private theorem normalized_orbit {g : ℝ → ℝ} (hg : Continuous g)
    (hperiod : Function.Periodic g 1)
    (hmean : ∀ t, Real.exp (g t) + Real.exp (g (t + 1 / 2)) = 2) (n : ℕ) :
    (∫ t in (0 : ℝ)..1, Real.exp (orbitSum g n t)) = 1 := by
  induction n with
  | zero =>
    simp [orbitSum, intervalIntegral.integral_const, smul_eq_mul]
  | succ n ih =>
    rw [integrate_halves (fun t : ℝ => Real.exp (orbitSum g (n + 1) t))
      (Real.continuous_exp.comp (orbit_continuous hg (n + 1)))]
    have hpair (t : ℝ) :
        Real.exp (orbitSum g (n + 1) ((1 / 2 : ℝ) * t)) +
          Real.exp (orbitSum g (n + 1) ((1 / 2 : ℝ) * t + 1 / 2)) =
        2 * Real.exp (orbitSum g n t) := by
      simp only [orbitSum, Real.exp_add,
        show 2 * ((1 / 2 : ℝ) * t) = t by ring,
        show 2 * ((1 / 2 : ℝ) * t + 1 / 2) = t + 1 by ring, orbit_periodic hperiod n t]
      rw [← add_mul, hmean ((1 / 2 : ℝ) * t)]
    simp_rw [hpair]
    rw [intervalIntegral.integral_const_mul, ih]
    norm_num

private theorem orbit_sum_eq (g : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    orbitSum g n t = ∑ j ∈ Finset.range n, g ((2 : ℝ)^j * t) := by
  induction n generalizing t with
  | zero => simp [orbitSum]
  | succ n ih =>
    rw [orbitSum, ih, Finset.sum_range_succ']
    simp only [pow_zero, one_mul]
    rw [add_comm (g t)]
    refine congrArg (· + g t) ?_
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [pow_succ]
    ring

theorem normalized_exponential_dyadic_sum {w : ℝ → ℝ} (hw : Continuous w)
    (hperiod : Function.Periodic w 1) (hhalf : ∀ t, w (t + 1 / 2) = -w t) (n : ℕ) :
    (∫ t in (0 : ℝ)..1, Real.exp (∑ j ∈ Finset.range n,
      (w ((2 : ℝ)^(j + 1) * t) - Real.log (Real.cosh (w ((2 : ℝ)^(j + 1) * t)))))) = 1 := by
  let g : ℝ → ℝ := fun t => w t - Real.log (Real.cosh (w t))
  have hg : Continuous g := hw.sub
    ((Real.continuous_cosh.comp hw).log fun t => (Real.cosh_pos (w t)).ne')
  have hp : Function.Periodic g 1 := by
    intro t
    simp only [g, hperiod t]
  have hmean (t : ℝ) : Real.exp (g t) + Real.exp (g (t + 1 / 2)) = 2 := by
    simp only [g, hhalf t, Real.cosh_neg, Real.exp_sub,
      Real.exp_log (Real.cosh_pos (w t)), ← add_div]
    apply (div_eq_iff (Real.cosh_pos (w t)).ne').2
    rw [Real.cosh_eq]
    ring
  have horbit :
      (fun t : ℝ => Real.exp (∑ j ∈ Finset.range n,
        (w ((2 : ℝ)^(j + 1) * t) - Real.log (Real.cosh (w ((2 : ℝ)^(j + 1) * t)))))) =
      (fun t : ℝ => Real.exp (orbitSum g n (2 * t))) := by
    funext t
    rw [orbit_sum_eq]
    refine congrArg Real.exp (Finset.sum_congr rfl ?_)
    intro j _
    rw [pow_succ]
    change g ((2 : ℝ)^j * 2 * t) = g ((2 : ℝ)^j * (2 * t))
    rw [mul_assoc]
  rw [horbit, integrate_doubling (f := fun t : ℝ => Real.exp (orbitSum g n t))
    (Real.continuous_exp.comp (orbit_continuous hg n))
    (fun t => congrArg Real.exp (orbit_periodic hp n t))]
  exact normalized_orbit hg hp hmean n

end BSDyadicMoment


open Finset MeasureTheory

namespace BSDyadicMoment

private theorem subgaussian {w : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hw : Continuous w) (hp : Function.Periodic w 1)
    (hh : ∀ t, w (t + 1/2) = -w t) (hbound : ∀ t, |w t| ≤ A) (d : ℕ) :
    (∫ t in (0:ℝ)..1, Real.exp (∑ j ∈ range d, w ((2:ℝ)^(j+1)*t))) ≤
      Real.exp ((d:ℝ)*A^2/2) := by
  let a (t : ℝ) := ∑ j ∈ range d, w ((2:ℝ)^(j+1)*t)
  let b (t : ℝ) := ∑ j ∈ range d,
    (w ((2:ℝ)^(j+1)*t) - Real.log (Real.cosh (w ((2:ℝ)^(j+1)*t))))
  have hb : (∫ t in (0:ℝ)..1, Real.exp (b t)) = 1 :=
    normalized_exponential_dyadic_sum hw hp hh d
  have hcontA : Continuous a := continuous_finsetSum _ (fun _ _ => hw.comp (continuous_const.mul continuous_id))
  have hcontB : Continuous b := by
    apply continuous_finsetSum
    intro j _
    have hf : Continuous (fun t : ℝ => w ((2:ℝ)^(j+1)*t)) :=
      hw.comp (continuous_const.mul continuous_id)
    exact hf.sub ((Real.continuous_cosh.comp hf).log fun t => (Real.cosh_pos _).ne')
  have hpoint (t : ℝ) : Real.exp (a t) ≤ Real.exp ((d:ℝ)*A^2/2)*Real.exp (b t) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    have hs (y : ℝ) : Real.log (Real.cosh (w y)) ≤ A^2/2 := by
      have ht := Real.log_le_log (Real.cosh_pos (w y)) (Real.cosh_le_exp_half_sq (w y))
      rw [Real.log_exp] at ht
      have hc : (w y)^2 ≤ A^2 := sq_le_sq.mpr (by simpa [abs_of_nonneg hA] using hbound y)
      linarith
    have hc : (∑ j ∈ range d, Real.log (Real.cosh (w ((2:ℝ)^(j+1)*t)))) ≤
        (d:ℝ)*(A^2/2) := by
      calc
        _ ≤ ∑ _ ∈ range d, A^2/2 := sum_le_sum (fun j _ => hs _)
        _ = _ := by simp
    dsimp [a,b]
    rw [sum_sub_distrib]
    linarith only [hc]
  change (∫ t in (0:ℝ)..1, Real.exp (a t)) ≤ _
  calc
    _ ≤ ∫ t in (0:ℝ)..1, Real.exp ((d:ℝ)*A^2/2)*Real.exp (b t) :=
      intervalIntegral.integral_mono_on zero_le_one
        ((Real.continuous_exp.comp hcontA).intervalIntegrable ..)
        ((continuous_const.mul (Real.continuous_exp.comp hcontB)).intervalIntegrable ..)
        (fun t _ => hpoint t)
    _ = _ := by rw [intervalIntegral.integral_const_mul,hb,mul_one]

end BSDyadicMoment
-- Copied from the verified module Conjectures.Cuts.Task6fd7a6e0b05b27520b40eae8 (author yanze6767): fixed-point grid certificate for the dyadic transfer operator, definitions.
namespace BSTransferArith

def S : ℤ := 2^64
def piNumerator : ℤ := 3141592653589793
def piDenominator : ℤ := 10^15
def expSplit : ℤ := 2^30

def divCeil (a b : ℤ) : ℤ := -((-a)/b)

def expLower (z : ℤ) : ℤ :=
  (List.range 30).foldl (fun a _ => a*a/S) ((expSplit*S+z)/expSplit)

def expUpper (z : ℤ) : ℤ :=
  (List.range 30).foldl (fun a _ => divCeil (a*a) S)
    (divCeil (expSplit*S*S) (expSplit*S-z))

structure Tilt where
  xNumerator : ℤ
  xDenominator : ℤ
  yNumerator : ℤ
  yDenominator : ℤ
  thresholdNumerator : ℤ
  thresholdDenominator : ℤ
deriving DecidableEq

def absInt (z : ℤ) : ℤ := Int.ofNat z.natAbs

def rad (a : Tilt) : ℤ :=
  absInt a.xNumerator * a.yDenominator + absInt a.yNumerator * a.xDenominator

def radDenom (a : Tilt) : ℤ := a.xDenominator * a.yDenominator

def trigPart (x y : ℤ) (k : ℕ) : ℤ :=
  x^k * y^(27-k) * ((Nat.factorial 27 / Nat.factorial k : ℕ) : ℤ)

def cosineNumerator (x y : ℤ) : ℤ :=
  (List.range 28).foldl (fun a k => if k % 4=0 then a+trigPart x y k
    else if k % 4=2 then a-trigPart x y k else a) 0

def sineNumerator (x y : ℤ) : ℤ :=
  (List.range 28).foldl (fun a k => if k % 4=1 then a+trigPart x y k
    else if k % 4=3 then a-trigPart x y k else a) 0

def trigError : ℤ :=
  divCeil (S*2*4^28) ((Nat.factorial 28 : ℕ) : ℤ) + divCeil S piDenominator

def projectionBounds (a : Tilt) (m j : ℕ) : ℤ × ℤ :=
  let x := piNumerator * (j : ℤ)
  let y := piDenominator * (m : ℤ)
  let p := a.xNumerator * a.yDenominator * cosineNumerator x y +
    a.yNumerator * a.xDenominator * sineNumerator x y
  let d := radDenom a * y^27 * ((Nat.factorial 27 : ℕ) : ℤ)
  let error := divCeil (rad a * trigError) (radDenom a)
  (S*p/d - error, divCeil (S*p) d + error)

def branchTwice (h : Array ℤ) (j offset : ℕ) : ℤ :=
  let k := (j/2+offset)%h.size
  if j % 2=0 then 2*h[k]! else h[k]! + h[(k+1)%h.size]!

structure Node where
  positive : ℤ × ℤ
  negative : ℤ × ℤ
  left : ℤ
  right : ℤ

def node (a : Tilt) (h : Array ℤ) (j : ℕ) : Node :=
  let bounds := projectionBounds a h.size j
  ⟨(expLower bounds.1, expUpper bounds.2),
    (expLower (-bounds.2), expUpper (-bounds.1)),
    branchTwice h j 0, branchTwice h j (h.size/2)⟩

def delta (a : Tilt) (m : ℕ) : ℤ :=
  divCeil (S*484*rad a) (49*radDenom a*4*(m:ℤ)^2)

def thresholdInput (a : Tilt) : ℤ :=
  S * (a.thresholdNumerator*1000 - 416*a.thresholdDenominator) / (1000*a.thresholdDenominator)

def threshold (a : Tilt) : ℤ := expLower (thresholdInput a)

abbrev admissible (z : ℤ) : Prop := -(expSplit*S) < z ∧ z < expSplit*S

def nodeAdmissible (a : Tilt) (m j : ℕ) : Prop :=
  admissible (projectionBounds a m j).1 ∧ admissible (projectionBounds a m j).2

instance (a : Tilt) (m j : ℕ) : Decidable (nodeAdmissible a m j) := by
  unfold nodeAdmissible
  infer_instance

def variation (x y : ℤ × ℤ) : ℤ := max (x.2 - y.1) (y.2 - x.1)

def Qfour (x : Node) : ℤ := x.left*x.positive.2 + x.right*x.negative.2

def checkRow (a : Tilt) (h : Array ℤ) (j : ℕ) : Bool :=
  let x := node a h j
  let y := node a h (j+1)
  let cross := absInt (y.left-x.left)*variation x.positive y.positive +
    absInt (y.right-x.right)*variation x.negative y.negative
  let factor := expUpper (delta a h.size)
  let cap := threshold a
  decide (nodeAdmissible a h.size j ∧ nodeAdmissible a h.size (j+1) ∧
    0 < h[j]! ∧ 0 < h[(j+1)%h.size]! ∧
    (4*Qfour x + cross)*factor ≤ 16*S*h[j]!*cap ∧
    (4*Qfour y + cross)*factor ≤ 16*S*h[(j+1)%h.size]!*cap)

def checkGrid (a : Tilt) (h : Array ℤ) : Bool :=
  decide (4 ≤ h.size ∧ h.size % 2 = 0 ∧ 0 < a.xDenominator ∧
    0 < a.yDenominator ∧ 0 < a.thresholdDenominator ∧
    admissible (delta a h.size) ∧ admissible (thresholdInput a)) &&
  (List.range h.size).all (checkRow a h)

-- Copied from the verified module Conjectures.Cuts.Task6fd7a6e0b05b27520b40eae8 (author yanze6767): soundness of the grid certificate and the exponential moment bound.
end BSTransferArith





namespace BSTransferInterp

noncomputable section

def chord (t u v : ℝ) : ℝ := (1-t)*u+t*v

def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ)*Complex.I)

def project (ξ η x : ℝ) : ℝ := ξ * Real.cos x + η * Real.sin x

private theorem phase_taylor {x y : ℝ} (h : |y-x| ≤ 1) :
    ‖phase y - phase x - (((y-x : ℝ) : ℂ)*Complex.I)*phase x‖ ≤ (y-x)^2 := by
  have hnorm : ‖(((y-x : ℝ) : ℂ)*Complex.I)‖ = |y-x| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have ht := Complex.exp_bound_sq ((x : ℂ)*Complex.I) (((y-x : ℝ) : ℂ)*Complex.I)
    (by rw [hnorm]; exact h)
  rw [Complex.norm_exp_ofReal_mul_I, one_mul, hnorm, sq_abs] at ht
  have hs : (x : ℂ)*Complex.I+(((y-x : ℝ) : ℂ)*Complex.I) = (y : ℂ)*Complex.I := by
    push_cast
    ring
  simpa only [hs, phase, smul_eq_mul] using ht

private theorem phase_chord_error {t a b : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hab : a ≤ b) (hwidth : b-a ≤ 1) :
    ‖phase (chord t a b) -
        (((1-t : ℝ) : ℂ)*phase a+(t:ℂ)*phase b)‖ ≤ (b-a)^2/4 := by
  let x := chord t a b
  have hax : a ≤ x := by unfold x chord; nlinarith only [mul_nonneg ht (sub_nonneg.mpr hab)]
  have hxb : x ≤ b := by
    unfold x chord
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hab)]
  have ht1 : 0 ≤ 1-t := sub_nonneg.mpr ht'
  let r (y : ℝ) := phase y - phase x - (((y-x : ℝ) : ℂ)*Complex.I)*phase x
  have ha : ‖r a‖ ≤ (a-x)^2 := phase_taylor (by rw [abs_of_nonpos (sub_nonpos.mpr hax)]; linarith)
  have hb : ‖r b‖ ≤ (b-x)^2 := phase_taylor (by rw [abs_of_nonneg (sub_nonneg.mpr hxb)]; linarith)
  have hidentity : phase x - (((1-t : ℝ) : ℂ)*phase a+(t:ℂ)*phase b) =
      -((((1-t : ℝ) : ℂ)*r a)+(t:ℂ)*r b) := by
    dsimp only [r, x, chord]
    push_cast
    ring
  change ‖phase x - (((1-t : ℝ) : ℂ)*phase a+(t:ℂ)*phase b)‖ ≤ _
  rw [hidentity, norm_neg]
  calc
    _ ≤ ‖(((1-t : ℝ) : ℂ)*r a)‖+‖(t:ℂ)*r b‖ := norm_add_le _ _
    _ ≤ (1-t)*(a-x)^2+t*(b-x)^2 := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ht1, abs_of_nonneg ht]
      exact add_le_add (mul_le_mul_of_nonneg_left ha ht1) (mul_le_mul_of_nonneg_left hb ht)
    _ = (t*(1-t))*(b-a)^2 := by dsimp only [x, chord]; ring
    _ ≤ _ := by
      have hquarter : t*(1-t) ≤ 1/4 := by nlinarith only [sq_nonneg (t-1/2)]
      calc
        _ ≤ (1/4)*(b-a)^2 := mul_le_mul_of_nonneg_right hquarter (sq_nonneg _)
        _ = _ := by ring

/-- The angle projection differs from its linear interpolation by at most a quadratic error. -/
theorem projection_chord_error (ξ η : ℝ) {t a b : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hab : a ≤ b) (hwidth : b-a ≤ 1) :
    |project ξ η (chord t a b) - chord t (project ξ η a) (project ξ η b)| ≤
      (|ξ|+|η|)*(b-a)^2/4 := by
  let d := phase (chord t a b) - (((1-t : ℝ) : ℂ)*phase a+(t:ℂ)*phase b)
  have hd : ‖d‖ ≤ (b-a)^2/4 := phase_chord_error ht ht' hab hwidth
  have hr : project ξ η (chord t a b) - chord t (project ξ η a) (project ξ η b) =
      ξ*d.re+η*d.im := by
    simp only [d, phase, project, chord, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, mul_zero, add_zero, sub_zero, zero_add]
    ring
  rw [hr]
  calc
    _ ≤ |ξ*d.re|+|η*d.im| := abs_add_le _ _
    _ ≤ |ξ| * ((b-a)^2/4)+|η| * ((b-a)^2/4) := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm d).trans hd) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm d).trans hd) (abs_nonneg _))
    _ = _ := by ring

private theorem chord_mul_le {t a b c d : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    chord t a b*chord t c d ≤ chord t (a*c) (b*d)+|b-a| * |d-c|/4 := by
  have hidentity : chord t a b*chord t c d - chord t (a*c) (b*d) =
      (t*(1-t))*(-((b-a)*(d-c))) := by unfold chord; ring
  have hp : 0 ≤ t*(1-t) := mul_nonneg ht (sub_nonneg.mpr ht')
  have hq : t*(1-t) ≤ 1/4 := by nlinarith only [sq_nonneg (t-1/2)]
  have hb : -((b-a)*(d-c)) ≤ |b-a| * |d-c| := by
    rw [← abs_mul]
    exact neg_le_abs _
  have hB : 0 ≤ |b-a| * |d-c| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have H := (mul_le_mul_of_nonneg_left hb hp).trans (mul_le_mul_of_nonneg_right hq hB)
  linarith only [H,hidentity]

private theorem exp_chord_le {t p p₀ p₁ δ : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hp : p ≤ chord t p₀ p₁ + δ) :
    Real.exp p ≤ Real.exp δ * chord t (Real.exp p₀) (Real.exp p₁) := by
  have hcv : Real.exp (chord t p₀ p₁) ≤ chord t (Real.exp p₀) (Real.exp p₁) := by
    simpa only [chord, smul_eq_mul] using
      (convexOn_exp.2 (Set.mem_univ p₀) (Set.mem_univ p₁)
        (sub_nonneg.mpr ht') ht (by ring : 1-t+t=1))
  calc
    _ ≤ Real.exp (chord t p₀ p₁+δ) := Real.exp_le_exp.mpr hp
    _ = Real.exp δ * Real.exp (chord t p₀ p₁) := by rw [Real.exp_add, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcv (Real.exp_pos δ).le

/-- Transfer on one cell reduces to its two endpoint values and a quadratic interpolation error. -/
theorem transfer_chord_bound {t p p₀ p₁ δ A₀ A₁ B₀ B₁ : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hp : |p-chord t p₀ p₁| ≤ δ)
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) :
    (Real.exp p*chord t A₀ A₁ + Real.exp (-p)*chord t B₀ B₁)/2 ≤
      Real.exp δ * (chord t
        ((Real.exp p₀*A₀+Real.exp (-p₀)*B₀)/2)
        ((Real.exp p₁*A₁+Real.exp (-p₁)*B₁)/2) +
        (|A₁-A₀| * |Real.exp p₁-Real.exp p₀| +
          |B₁-B₀| * |Real.exp (-p₁)-Real.exp (-p₀)|)/8) := by
  have h0 : 0 ≤ 1-t := sub_nonneg.mpr ht'
  have hP := exp_chord_le ht ht' (p := p) (p₀ := p₀) (p₁ := p₁) (δ := δ)
    (by linarith only [(abs_le.mp hp).2])
  have hM := exp_chord_le ht ht' (p := -p) (p₀ := -p₀) (p₁ := -p₁) (δ := δ)
    (by unfold chord at *; linarith only [(abs_le.mp hp).1])
  have hA : 0 ≤ chord t A₀ A₁ := add_nonneg (mul_nonneg h0 hA₀) (mul_nonneg ht hA₁)
  have hB : 0 ≤ chord t B₀ B₁ := add_nonneg (mul_nonneg h0 hB₀) (mul_nonneg ht hB₁)
  have hP' := mul_le_mul_of_nonneg_right hP hA
  have hM' := mul_le_mul_of_nonneg_right hM hB
  have H₀ := chord_mul_le ht ht' (a := A₀) (b := A₁) (c := Real.exp p₀) (d := Real.exp p₁)
  have H₁ := chord_mul_le ht ht' (a := B₀) (b := B₁) (c := Real.exp (-p₀)) (d := Real.exp (-p₁))
  have H₀' := mul_le_mul_of_nonneg_left H₀ (Real.exp_pos δ).le
  have H₁' := mul_le_mul_of_nonneg_left H₁ (Real.exp_pos δ).le
  unfold chord at *
  nlinarith only [hP', hM', H₀', H₁']

end
end BSTransferInterp



open MeasureTheory Finset
open scoped Interval


open MeasureTheory Finset
open scoped Interval

namespace BSDyadicMoment

/-- One step of the transfer operator for the doubling map. -/
noncomputable def transfer (w g : ℝ → ℝ) (t : ℝ) : ℝ :=
  (g ((1/2)*t) * Real.exp (w ((1/2)*t)) +
    g ((1/2)*t+1/2) * Real.exp (w ((1/2)*t+1/2)))/2

private theorem continuous_transfer {w g : ℝ → ℝ} (hw : Continuous w) (hg : Continuous g) :
    Continuous (transfer w g) := by
  unfold transfer
  fun_prop

private theorem transfer_orbit {w g : ℝ → ℝ} (hw : Continuous w) (hg : Continuous g)
    (hp : Function.Periodic w 1) (n : ℕ) :
    (∫ t in (0:ℝ)..1, g t * Real.exp (orbitSum w (n+1) t)) =
      ∫ t in (0:ℝ)..1, transfer w g t * Real.exp (orbitSum w n t) := by
  let F t := g t * Real.exp (orbitSum w (n+1) t)
  have hF : Continuous F := hg.mul (Real.continuous_exp.comp (orbit_continuous hw _))
  change (∫ t in (0:ℝ)..1, F t) = _
  rw [integrate_halves F hF, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [F,orbitSum,Real.exp_add,transfer,
    show 2 * ((1 / 2 : ℝ) * t) = t by ring,
    show 2 * ((1 / 2 : ℝ) * t + 1 / 2) = t + 1 by ring,
    orbit_periodic hp n t]
  ring

/-- A positive super-solution of the transfer operator bounds all dyadic exponential moments. -/
theorem exponential_dyadic_sum_le_of_transfer {w g : ℝ → ℝ}
    (hw : Continuous w) (hg : Continuous g) (hp : Function.Periodic w 1)
    {m M lam : ℝ} (hm : 0 < m) (hlam : 0 ≤ lam)
    (hglo : ∀ t ∈ Set.Icc (0:ℝ) 1, m ≤ g t)
    (hghi : ∀ t ∈ Set.Icc (0:ℝ) 1, g t ≤ M)
    (hsub : ∀ t ∈ Set.Icc (0:ℝ) 1, transfer w g t ≤ lam * g t)
    (n : ℕ) :
    (∫ t in (0:ℝ)..1, Real.exp (∑ j ∈ Finset.range n,
      w ((2:ℝ)^(j+1)*t))) ≤ (M/m)*lam^n := by
  let I (k : ℕ) := ∫ t in (0:ℝ)..1, g t * Real.exp (orbitSum w k t)
  have hmono {f h : ℝ → ℝ} (hf : Continuous f) (hh : Continuous h)
      (hle : ∀ t ∈ Set.Icc (0:ℝ) 1, f t ≤ h t) :
      (∫ t in (0:ℝ)..1, f t) ≤ ∫ t in (0:ℝ)..1, h t :=
    intervalIntegral.integral_mono_on zero_le_one (hf.intervalIntegrable _ _)
      (hh.intervalIntegrable _ _) hle
  have hstep (k : ℕ) : I (k+1) ≤ lam*I k := by
    unfold I
    rw [transfer_orbit hw hg hp, ← intervalIntegral.integral_const_mul]
    have hc := Real.continuous_exp.comp (orbit_continuous hw k)
    refine hmono ((continuous_transfer hw hg).mul hc)
      (continuous_const.mul (hg.mul hc)) ?_
    intro t ht
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hsub t ht) (Real.exp_pos _).le
  have hzero : I 0 ≤ M := by
    have h := hmono hg (continuous_const : Continuous (fun _ : ℝ => M)) hghi
    simpa only [I,orbitSum,Real.exp_zero,mul_one,intervalIntegral.integral_const,sub_zero,
      smul_eq_mul,one_mul] using h
  have hI (k : ℕ) : I k ≤ lam^k*M := by
    induction k with
    | zero => simpa only [pow_zero,one_mul] using hzero
    | succ k ih =>
      calc
        _ ≤ lam*I k := hstep k
        _ ≤ lam*(lam^k*M) := mul_le_mul_of_nonneg_left ih hlam
        _ = _ := by rw [pow_succ]; ring
  have hlo : m*(∫ t in (0:ℝ)..1, Real.exp (orbitSum w n t)) ≤ I n := by
    rw [← intervalIntegral.integral_const_mul]
    have hc := Real.continuous_exp.comp (orbit_continuous hw n)
    refine hmono (continuous_const.mul hc) (hg.mul hc) ?_
    intro t ht
    exact mul_le_mul_of_nonneg_right (hglo t ht) (Real.exp_pos _).le
  have horbit (t : ℝ) :
      (∑ j ∈ Finset.range n, w ((2:ℝ)^(j+1)*t)) = orbitSum w n (2*t) := by
    rw [orbit_sum_eq]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [pow_succ,mul_assoc]
  simp_rw [horbit]
  rw [integrate_doubling (f := fun t => Real.exp (orbitSum w n t))
    (Real.continuous_exp.comp (orbit_continuous hw n))
    (fun t => congrArg Real.exp (orbit_periodic hp n t))]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hm).2
  calc
    _ = m*(∫ t in (0:ℝ)..1, Real.exp (orbitSum w n t)) := by ring
    _ ≤ I n := hlo
    _ ≤ lam^n*M := hI n
    _ = M*lam^n := mul_comm _ _

end BSDyadicMoment


/- Append after GoldbachLiLiuTransferCertificateData. -/

namespace BSTransferArith

private theorem Spos : 0 < S := by norm_num [S]
private theorem SposR : 0 < (S : ℝ) := by exact_mod_cast Spos

theorem floor_cast_le {a b : ℤ} (hb : 0 < b) :
    ((a/b : ℤ) : ℝ) ≤ (a : ℝ)/(b : ℝ) := by
  apply (le_div_iff₀ (Int.cast_pos.mpr hb)).2
  exact_mod_cast Int.ediv_mul_le a hb.ne'

theorem ceil_cast_ge {a b : ℤ} (hb : 0 < b) :
    (a : ℝ)/(b : ℝ) ≤ (divCeil a b : ℝ) := by
  have h := floor_cast_le (a := -a) hb
  simp only [Int.cast_neg, neg_div] at h
  simp only [divCeil, Int.cast_neg]
  linarith only [h]

private theorem scaled_square_lower (a : ℤ) :
    ((a*a/S : ℤ) : ℝ)/(S:ℝ) ≤ ((a:ℝ)/(S:ℝ))^2 := by
  calc
    _ ≤ (((a*a : ℤ) : ℝ)/(S:ℝ))/(S:ℝ) :=
      div_le_div_of_nonneg_right (floor_cast_le Spos) SposR.le
    _ = _ := by push_cast; ring

private theorem scaled_square_upper (a : ℤ) :
    ((a:ℝ)/(S:ℝ))^2 ≤ (divCeil (a*a) S : ℝ)/(S:ℝ) := by
  calc
    _ = (((a*a : ℤ) : ℝ)/(S:ℝ))/(S:ℝ) := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceil_cast_ge Spos) SposR.le

private theorem iterate_lower (b : ℝ) (hb : 0 ≤ b) (a : ℤ)
    (ha : 0 ≤ a) (hab : (a:ℝ)/(S:ℝ) ≤ b) (k : ℕ) :
    let e := (List.range k).foldl (fun r _ => r*r/S) a
    0 ≤ e ∧ (e:ℝ)/(S:ℝ) ≤ b^(2^k : ℕ) := by
  induction k with
  | zero => simpa only [List.range_zero, List.foldl_nil, pow_zero, pow_one] using And.intro ha hab
  | succ k ih =>
      let r := (List.range k).foldl (fun r _ => r*r/S) a
      change 0 ≤ r ∧ (r:ℝ)/(S:ℝ) ≤ b^(2^k : ℕ) at ih
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change 0 ≤ r*r/S ∧ (((r*r/S : ℤ) : ℝ)/(S:ℝ)) ≤ b^(2^(k+1) : ℕ)
      refine ⟨Int.ediv_nonneg (mul_nonneg ih.1 ih.1) Spos.le, ?_⟩
      rw [pow_succ (2:ℕ) k, pow_mul]
      exact (scaled_square_lower r).trans
        (pow_le_pow_left₀ (div_nonneg ((by exact_mod_cast ih.1 : 0 ≤ (r:ℝ))) SposR.le) ih.2 2)

private theorem iterate_upper (b : ℝ) (hb : 0 ≤ b) (a : ℤ)
    (hab : b ≤ (a:ℝ)/(S:ℝ)) (k : ℕ) :
    b^(2^k : ℕ) ≤ (((List.range k).foldl (fun r _ => divCeil (r*r) S) a : ℤ) : ℝ) / (S:ℝ) := by
  induction k with
  | zero => simpa only [List.range_zero, List.foldl_nil, pow_zero, pow_one] using hab
  | succ k ih =>
      let r := (List.range k).foldl (fun r _ => divCeil (r*r) S) a
      change b^(2^k : ℕ) ≤ (r:ℝ)/(S:ℝ) at ih
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change b^(2^(k+1) : ℕ) ≤ (divCeil (r*r) S : ℝ)/(S:ℝ)
      rw [pow_succ (2:ℕ) k, pow_mul]
      exact (pow_le_pow_left₀ (pow_nonneg hb _) ih 2).trans (scaled_square_upper r)

private theorem exponential_scale (z : ℤ) :
    Real.exp (((z:ℝ)/(S:ℝ))/(expSplit:ℝ))^(2^30 : ℕ) =
      Real.exp ((z:ℝ)/(S:ℝ)) := by
  have hns : (expSplit : ℝ) ≠ 0 := by norm_num [expSplit]
  rw [← Real.exp_nat_mul]
  congr 1
  rw [show ((2^30 : ℕ) : ℝ) = (expSplit : ℝ) by norm_num [expSplit] ]
  field_simp [hns]

/-- Directed certificate arithmetic bounds exp(z/2^64) on each side. -/
theorem exponential_sound {z : ℤ} (hz₁ : -(expSplit*S) < z) (hz₂ : z < expSplit*S) :
    (expLower z : ℝ)/(S:ℝ) ≤ Real.exp ((z:ℝ)/(S:ℝ)) ∧
      Real.exp ((z:ℝ)/(S:ℝ)) ≤ (expUpper z : ℝ)/(S:ℝ) := by
  let n : ℝ := (expSplit : ℝ)
  let s : ℝ := (S : ℝ)
  let u := ((z:ℝ)/s)/n
  let b := Real.exp u
  have hnI : 0 < expSplit := by norm_num [expSplit]
  have hn : 0 < n := Int.cast_pos.mpr hnI
  have hs : 0 < s := SposR
  have hminus : 0 < expSplit*S-z := sub_pos.mpr hz₂
  have hminusR : 0 < n*s-(z:ℝ) := by
    dsimp only [n,s]
    exact_mod_cast hminus
  have hun : 0 < 1 - u := by
    dsimp only [u]
    rw [div_div, mul_comm s n]
    apply sub_pos.mpr ((div_lt_one (mul_pos hn hs)).mpr _)
    linarith only [hminusR]
  have hloI : 0 ≤ (expSplit*S+z)/expSplit :=
    Int.ediv_nonneg (by linarith only [hz₁]) hnI.le
  have hstartLo : (((expSplit*S+z)/expSplit : ℤ) : ℝ)/s ≤ b := by
    calc
      _ ≤ ((n*s+(z:ℝ))/n)/s := by
        simpa only [n, s, Int.cast_add, Int.cast_mul] using
          div_le_div_of_nonneg_right (floor_cast_le (a := expSplit*S+z) hnI) hs.le
      _ = 1+u := by dsimp only [u]; field_simp [hs.ne',hn.ne'] <;> ring
      _ ≤ b := by simpa only [add_comm] using Real.add_one_le_exp u
  have hrecip : b ≤ 1/(1-u) := by
    have hv : 1-u ≤ Real.exp (-u) := by linarith only [Real.add_one_le_exp (-u)]
    rw [Real.exp_neg] at hv
    apply (le_div_iff₀ hun).2
    calc
      _ ≤ b * (b⁻¹) := mul_le_mul_of_nonneg_left hv (Real.exp_pos u).le
      _ = _ := mul_inv_cancel₀ (Real.exp_pos u).ne'
  have hstartHi : b ≤ (divCeil (expSplit*S*S) (expSplit*S-z) : ℝ)/s := by
    apply hrecip.trans
    calc
      _ = ((n*s*s)/(n*s-(z:ℝ)))/s := by
        dsimp only [u]
        field_simp [hun.ne', hminusR.ne', hs.ne', hn.ne'] <;> ring
      _ ≤ _ := by
        simpa only [n, s, Int.cast_mul, Int.cast_sub] using
          div_le_div_of_nonneg_right (ceil_cast_ge (a := expSplit*S*S) hminus) hs.le
  constructor
  · unfold expLower
    have H := (iterate_lower b (Real.exp_pos u).le _ hloI hstartLo 30).2
    exact H.trans_eq (exponential_scale z)
  · unfold expUpper
    have H := iterate_upper b (Real.exp_pos u).le _ hstartHi 30
    exact (exponential_scale z).symm.le.trans H

end BSTransferArith


/- Append after GoldbachLiLiuTransferExpSound and BSTransferInterp. -/

open Finset

namespace BSTransferArith

noncomputable section

def Tilt.x (a : Tilt) : ℝ := (a.xNumerator : ℝ) / (a.xDenominator : ℝ)
def Tilt.y (a : Tilt) : ℝ := (a.yNumerator : ℝ) / (a.yDenominator : ℝ)
def Tilt.t (a : Tilt) : ℝ := (a.thresholdNumerator : ℝ) / (a.thresholdDenominator : ℝ)
def asReal (z : ℤ) : ℝ := (z : ℝ)/(S : ℝ)

private theorem abs_int_cast (a : ℤ) : (absInt a : ℝ) = |(a : ℝ)| := by
  change (((a.natAbs : ℕ) : ℤ) : ℝ) = _
  rw [Int.natCast_natAbs, Int.cast_abs]

private theorem radius_cast (a : Tilt) (hx : 0 < a.xDenominator) (hy : 0 < a.yDenominator) :
    ((rad a : ℤ) : ℝ) / (radDenom a : ℝ) = |a.x|+|a.y| := by
  have hxR : 0 < (a.xDenominator : ℝ) := by exact_mod_cast hx
  have hyR : 0 < (a.yDenominator : ℝ) := by exact_mod_cast hy
  unfold rad radDenom Tilt.x Tilt.y
  push_cast
  rw [abs_int_cast, abs_int_cast, abs_div, abs_div,
    abs_of_pos hxR, abs_of_pos hyR]
  field_simp [hxR.ne', hyR.ne'] <;> ring

private theorem fold_int_sum (f : ℕ → ℤ) (n : ℕ) :
    (List.range n).foldl (fun a k => a+f k) 0 = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.foldl_append, sum_range_succ, ih]
      rfl

private theorem cosine_to_sum (x y : ℤ) :
    cosineNumerator x y = ∑ k ∈ range 28,
      if k % 4=0 then trigPart x y k else if k % 4=2 then -trigPart x y k else 0 := by
  unfold cosineNumerator
  have h (a : ℤ) (k : ℕ) :
      (if k % 4=0 then a+trigPart x y k else if k % 4=2 then a-trigPart x y k else a) =
        a + (if k % 4=0 then trigPart x y k else if k % 4=2 then -trigPart x y k else 0) := by
    by_cases h0 : k % 4=0 <;> by_cases h2 : k % 4=2 <;> simp [h0,h2,sub_eq_add_neg]
  simp_rw [h]
  exact fold_int_sum _ _

private theorem sine_to_sum (x y : ℤ) :
    sineNumerator x y = ∑ k ∈ range 28,
      if k % 4=1 then trigPart x y k else if k % 4=3 then -trigPart x y k else 0 := by
  unfold sineNumerator
  have h (a : ℤ) (k : ℕ) :
      (if k % 4=1 then a+trigPart x y k else if k % 4=3 then a-trigPart x y k else a) =
        a + (if k % 4=1 then trigPart x y k else if k % 4=3 then -trigPart x y k else 0) := by
    by_cases h1 : k % 4=1 <;> by_cases h3 : k % 4=3 <;> simp [h1,h3,sub_eq_add_neg]
  simp_rw [h]
  exact fold_int_sum _ _

private theorem I_pow_mod_four (k : ℕ) : Complex.I^k = Complex.I^(k % 4) := by
  have hi : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, pow_two Complex.I,
      Complex.I_mul_I, neg_one_sq]
  have hk := Nat.mod_add_div k 4
  calc
    _ = Complex.I^(k % 4+4*(k/4)) := congrArg (fun n : ℕ => Complex.I^n) hk.symm
    _ = _ := by rw [pow_add, pow_mul, hi, one_pow, mul_one]

private def Taylor (r : ℝ) : ℂ :=
  ∑ k ∈ range 28, (((r:ℂ)*Complex.I)^k)/((k.factorial : ℕ) : ℂ)

private def commonDenom (y : ℤ) : ℝ := (y:ℝ)^27*(Nat.factorial 27:ℝ)

private theorem trig_part_cast {x y : ℤ} (hy : 0 < y) {k : ℕ} (hk : k ≤ 27) :
    (trigPart x y k : ℝ)/commonDenom y = ((x:ℝ)/(y:ℝ))^k/(k.factorial:ℝ) := by
  have hyR : (y:ℝ) ≠ 0 := by exact_mod_cast hy.ne'
  have hf : ((Nat.factorial 27/Nat.factorial k : ℕ):ℝ)*(k.factorial:ℝ) =
      (Nat.factorial 27:ℝ) := by
    exact_mod_cast ((Nat.mul_comm _ _).trans
      (Nat.mul_div_cancel' (Nat.factorial_dvd_factorial hk)))
  have hk0 : (k.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero k)
  have h270 : (Nat.factorial 27:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero 27)
  have hp : (y:ℝ)^(27-k)*(y:ℝ)^k = (y:ℝ)^27 := by rw [← pow_add, Nat.sub_add_cancel hk]
  simp only [trigPart, commonDenom, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  rw [div_pow, div_div]
  apply (div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hyR) h270)
    (mul_ne_zero (pow_ne_zero _ hyR) hk0)).2
  calc
    _ = (x:ℝ)^k * (((y:ℝ)^(27-k)*(y:ℝ)^k) *
        (((Nat.factorial 27/Nat.factorial k : ℕ):ℝ)*(k.factorial:ℝ))) := by ring
    _ = _ := by rw [hp, hf]

private theorem Taylor_re (x y : ℤ) (hy : 0 < y) :
    (Taylor ((x:ℝ)/(y:ℝ))).re = (cosineNumerator x y:ℝ)/commonDenom y := by
  rw [cosine_to_sum, Int.cast_sum, sum_div]
  unfold Taylor
  rw [Complex.re_sum]
  refine sum_congr rfl (fun k hk => ?_)
  have H := trig_part_cast (x := x) hy (show k ≤ 27 by have := mem_range.mp hk; omega)
  rw [mul_pow, I_pow_mod_four, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
    Complex.div_ofReal_re]
  have hm : k % 4 < 4 := Nat.mod_lt _ (by decide)
  have hPow : (((x:ℂ)/(y:ℂ))^k) = ((((x:ℝ)/(y:ℝ))^k : ℝ):ℂ) := by
    simp only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_intCast]
  have hRe : (((x:ℂ)/(y:ℂ))^k).re = ((x:ℝ)/(y:ℝ))^k := by rw [hPow, Complex.ofReal_re]
  have hIm : (((x:ℂ)/(y:ℂ))^k).im = 0 := by rw [hPow, Complex.ofReal_im]
  interval_cases h : k % 4 <;>
    simp [hRe, hIm, neg_div, pow_succ, Complex.I_mul_I, Complex.mul_re, H]

private theorem Taylor_im (x y : ℤ) (hy : 0 < y) :
    (Taylor ((x:ℝ)/(y:ℝ))).im = (sineNumerator x y:ℝ)/commonDenom y := by
  rw [sine_to_sum, Int.cast_sum, sum_div]
  unfold Taylor
  rw [Complex.im_sum]
  refine sum_congr rfl (fun k hk => ?_)
  have H := trig_part_cast (x := x) hy (show k ≤ 27 by have := mem_range.mp hk; omega)
  rw [mul_pow, I_pow_mod_four, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
    Complex.div_ofReal_im]
  have hm : k % 4 < 4 := Nat.mod_lt _ (by decide)
  have hPow : (((x:ℂ)/(y:ℂ))^k) = ((((x:ℝ)/(y:ℝ))^k : ℝ):ℂ) := by
    simp only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_intCast]
  have hRe : (((x:ℂ)/(y:ℂ))^k).re = ((x:ℝ)/(y:ℝ))^k := by rw [hPow, Complex.ofReal_re]
  have hIm : (((x:ℂ)/(y:ℂ))^k).im = 0 := by rw [hPow, Complex.ofReal_im]
  interval_cases h : k % 4 <;>
    simp [hRe, hIm, neg_div, pow_succ, Complex.I_mul_I, Complex.mul_im, H]

private theorem remainder_complex {r : ℝ} (hr : |r| ≤ 4) :
    ‖Complex.exp ((r:ℂ)*Complex.I)-Taylor r‖ ≤ 2*4^28/(Nat.factorial 28:ℝ) := by
  have hn : ‖(r:ℂ)*Complex.I‖ = |r| := by
    simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply (Complex.exp_bound' (n := 28) (x := (r:ℂ)*Complex.I) ?_).trans
  · rw [hn]
    calc
      _ ≤ 4^28/(Nat.factorial 28:ℝ)*2 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) hr _) (by positivity : (0:ℝ) ≤ Nat.factorial 28)) (by norm_num)
      _ = _ := by ring
  · rw [hn]
    norm_num
    linarith only [hr]

set_option maxHeartbeats 1200000 in
private theorem trig_rational {x y : ℤ} (hy : 0 < y)
    (hr : |(x:ℝ)/(y:ℝ)| ≤ 4) :
    |Real.cos ((x:ℝ)/(y:ℝ)) - (cosineNumerator x y:ℝ)/commonDenom y| ≤
        2*4^28/(Nat.factorial 28:ℝ) ∧
    |Real.sin ((x:ℝ)/(y:ℝ)) - (sineNumerator x y:ℝ)/commonDenom y| ≤
        2*4^28/(Nat.factorial 28:ℝ) := by
  let t := (x:ℝ)/(y:ℝ)
  let z := Complex.exp ((t:ℂ)*Complex.I)-Taylor t
  have hz : ‖z‖ ≤ 2*4^28/(Nat.factorial 28:ℝ) := remainder_complex hr
  constructor
  · have H := (Complex.abs_re_le_norm z).trans hz
    change |(Complex.exp ((t:ℂ)*Complex.I)-Taylor t).re| ≤ _ at H
    rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Taylor_re x y hy] at H
    exact H
  · have H := (Complex.abs_im_le_norm z).trans hz
    change |(Complex.exp ((t:ℂ)*Complex.I)-Taylor t).im| ≤ _ at H
    rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Taylor_im x y hy] at H
    exact H

private theorem trig_rounding :
    2*4^28/(Nat.factorial 28:ℝ)+1/(piDenominator:ℝ) ≤ asReal trigError := by
  unfold asReal trigError
  push_cast
  rw [add_div]
  apply add_le_add
  · have H := ceil_cast_ge (a := S*2*4^28)
      (b := (Nat.factorial 28:ℤ)) (by exact_mod_cast Nat.factorial_pos 28)
    calc
      _ = (((S*2*4^28 : ℤ) : ℝ)/(Nat.factorial 28:ℝ))/(S:ℝ) := by
        push_cast
        field_simp [SposR.ne'] <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right H SposR.le
  · have H := ceil_cast_ge (a := S) (b := piDenominator) (by norm_num [piDenominator])
    have := div_le_div_of_nonneg_right H SposR.le
    convert this using 1
    field_simp [SposR.ne'] <;> ring

theorem trig_node_bounds {m j : ℕ} (hm : 0 < m) (hj : j ≤ m) :
    let x := piNumerator*(j:ℤ)
    let y := piDenominator*(m:ℤ)
    |Real.cos (Real.pi*((j:ℝ)/(m:ℝ))) - (cosineNumerator x y:ℝ)/commonDenom y| ≤ asReal trigError ∧
    |Real.sin (Real.pi*((j:ℝ)/(m:ℝ))) - (sineNumerator x y:ℝ)/commonDenom y| ≤ asReal trigError := by
  let x := piNumerator*(j:ℤ)
  let y := piDenominator*(m:ℤ)
  let π₀ : ℝ := (piNumerator:ℝ)/(piDenominator:ℝ)
  let s : ℝ := (j:ℝ)/(m:ℝ)
  have hmR : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hs0 : 0 ≤ s := div_nonneg (Nat.cast_nonneg _) hmR.le
  have hs1 : s ≤ 1 := (div_le_one hmR).mpr (by exact_mod_cast hj)
  have hπ0 : 0 ≤ π₀ := by norm_num [π₀, piNumerator, piDenominator]
  have hπ4 : π₀ ≤ 4 := by norm_num [π₀, piNumerator, piDenominator]
  have hπ : |Real.pi-π₀| ≤ 1/(piDenominator:ℝ) := by
    apply abs_le.mpr
    constructor <;> norm_num [π₀, piNumerator, piDenominator] <;>
      linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
  have hy : 0 < y := mul_pos (by norm_num [piDenominator]) (by exact_mod_cast hm)
  have hxy : (x:ℝ)/(y:ℝ) = π₀*s := by
    simp only [x,y,π₀,s,Int.cast_mul,Int.cast_natCast]
    field_simp [hmR.ne', show (piDenominator:ℝ) ≠ 0 by norm_num [piDenominator] ]
  have hA : |(x:ℝ)/(y:ℝ)| ≤ 4 := by
    rw [hxy, abs_of_nonneg (mul_nonneg hπ0 hs0)]
    simpa using (mul_le_mul hπ4 hs1 hs0 (by norm_num : (0:ℝ) ≤ 4))
  have harg : |Real.pi*s-(x:ℝ)/(y:ℝ)| ≤ 1/(piDenominator:ℝ) := by
    rw [hxy, ← sub_mul, abs_mul, abs_of_nonneg hs0]
    calc
      _ ≤ |Real.pi-π₀| * 1 := mul_le_mul_of_nonneg_left hs1 (abs_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact hπ
  have h := trig_rational hy hA
  change |Real.cos (Real.pi*s) - (cosineNumerator x y:ℝ)/commonDenom y| ≤ _ ∧
    |Real.sin (Real.pi*s) - (sineNumerator x y:ℝ)/commonDenom y| ≤ _
  constructor
  · exact ((abs_sub_le _ (Real.cos ((x:ℝ)/(y:ℝ))) _).trans
      (add_le_add ((Real.abs_cos_sub_cos_le _ _).trans harg) h.1)).trans
        (by rw [add_comm]; exact trig_rounding)
  · exact ((abs_sub_le _ (Real.sin ((x:ℝ)/(y:ℝ))) _).trans
      (add_le_add ((Real.abs_sin_sub_sin_le _ _).trans harg) h.2)).trans
        (by rw [add_comm]; exact trig_rounding)

end
end BSTransferArith


/- Append after TransferTrigSound. -/

namespace BSTransferArith

open BSTransferInterp

noncomputable section

theorem projection_sound (a : Tilt) (hx : 0 < a.xDenominator) (hy : 0 < a.yDenominator)
    {m j : ℕ} (hm : 0 < m) (hj : j ≤ m) :
    asReal (projectionBounds a m j).1 ≤ project a.x a.y (Real.pi*((j:ℝ)/(m:ℝ))) ∧
    project a.x a.y (Real.pi*((j:ℝ)/(m:ℝ))) ≤ asReal (projectionBounds a m j).2 := by
  let x := piNumerator*(j:ℤ)
  let y := piDenominator*(m:ℤ)
  let θ := Real.pi*((j:ℝ)/(m:ℝ))
  let C := (cosineNumerator x y:ℝ)/commonDenom y
  let D := (sineNumerator x y:ℝ)/commonDenom y
  let p := a.xNumerator*a.yDenominator*cosineNumerator x y +
    a.yNumerator*a.xDenominator*sineNumerator x y
  let d := radDenom a * y^27 * (Nat.factorial 27:ℤ)
  let e := divCeil (rad a*trigError) (radDenom a)
  have hy0 : 0 < y := mul_pos (by norm_num [piDenominator]) (by exact_mod_cast hm)
  have hr : 0 < radDenom a := mul_pos hx hy
  have hd : 0 < d := by
    unfold d; exact mul_pos (mul_pos hr (pow_pos hy0 _)) (by exact_mod_cast Nat.factorial_pos 27)
  have htrig := trig_node_bounds hm hj
  have hC : |Real.cos θ-C| ≤ asReal trigError := htrig.1
  have hD : |Real.sin θ-D| ≤ asReal trigError := htrig.2
  have hp : (p:ℝ)/(d:ℝ) = a.x*C+a.y*D := by
    have hxR : (a.xDenominator:ℝ) ≠ 0 := by exact_mod_cast hx.ne'
    have hyR : (a.yDenominator:ℝ) ≠ 0 := by exact_mod_cast hy.ne'
    have hyR0 : (y:ℝ) ≠ 0 := by exact_mod_cast hy0.ne'
    have hf : (Nat.factorial 27:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero 27
    simp only [p,d,C,D,radDenom,commonDenom,Tilt.x,Tilt.y,
      Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
    field_simp [hxR,hyR,hyR0,hf]
  have hE₀ : (|a.x|+|a.y|)*asReal trigError ≤ asReal e := by
    have hh := div_le_div_of_nonneg_right (ceil_cast_ge (a := rad a * trigError) hr) SposR.le
    have hh' : ((rad a:ℝ)*(trigError:ℝ)/(radDenom a:ℝ))/(S:ℝ) ≤ asReal e := by
      simpa only [asReal,e,Int.cast_mul] using hh
    calc
      _ = ((rad a:ℝ)*(trigError:ℝ)/(radDenom a:ℝ))/(S:ℝ) := by
        rw [← radius_cast a hx hy]
        unfold asReal
        ring
      _ ≤ _ := hh'
  have hE : |project a.x a.y θ-(p:ℝ)/(d:ℝ)| ≤ asReal e := by
    rw [hp]
    unfold project
    rw [show a.x*Real.cos θ+a.y*Real.sin θ-(a.x*C+a.y*D) =
      a.x*(Real.cos θ-C)+a.y*(Real.sin θ-D) by ring]
    calc
      _ ≤ |a.x*(Real.cos θ-C)|+|a.y*(Real.sin θ-D)| := abs_add_le _ _
      _ ≤ |a.x| * asReal trigError + |a.y| * asReal trigError := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hC (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hD (abs_nonneg _))
      _ = _ := by ring
      _ ≤ _ := hE₀
  have hcalc : (((S*p:ℤ):ℝ)/(d:ℝ))/(S:ℝ) = (p:ℝ)/(d:ℝ) := by
    push_cast
    field_simp [SposR.ne', show (d:ℝ) ≠ 0 by exact_mod_cast hd.ne']
  have hlo : asReal (S*p/d) ≤ (p:ℝ)/(d:ℝ) :=
    (div_le_div_of_nonneg_right (floor_cast_le (a := S*p) hd) SposR.le).trans_eq hcalc
  have hhi : (p:ℝ)/(d:ℝ) ≤ asReal (divCeil (S*p) d) :=
    hcalc.symm.le.trans (div_le_div_of_nonneg_right (ceil_cast_ge (a := S*p) hd) SposR.le)
  change asReal (S*p/d-e) ≤ project a.x a.y θ ∧
    project a.x a.y θ ≤ asReal (divCeil (S*p) d+e)
  constructor
  · have h := (abs_le.mp hE).1
    unfold asReal at *
    push_cast
    rw [sub_div]
    linarith only [h,hlo]
  · have h := (abs_le.mp hE).2
    unfold asReal at *
    push_cast
    rw [add_div]
    linarith only [h,hhi]

theorem delta_sound (a : Tilt) (hx : 0 < a.xDenominator) (hy : 0 < a.yDenominator)
    {m : ℕ} (hm : 0 < m) :
    (|a.x|+|a.y|)*(Real.pi/(m:ℝ))^2/4 ≤ asReal (delta a m) := by
  let d := 49*radDenom a*4*(m:ℤ)^2
  have hd : 0 < d := by
    unfold d
    exact mul_pos (mul_pos (mul_pos (by norm_num) (mul_pos hx hy)) (by norm_num))
      (pow_pos (by exact_mod_cast hm) _)
  have hpi : Real.pi ≤ 22/7 := by linarith only [Real.pi_lt_d4]
  have hφ : Real.pi/(m:ℝ) ≤ (22/7)/(m:ℝ) :=
    div_le_div_of_nonneg_right hpi (Nat.cast_nonneg _)
  have hsq := pow_le_pow_left₀ (div_nonneg Real.pi_pos.le (Nat.cast_nonneg m)) hφ 2
  have hR : 0 ≤ |a.x|+|a.y| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  calc
    _ ≤ (|a.x|+|a.y|)*((22/7)/(m:ℝ))^2/4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hR) (by norm_num)
    _ = (((S*484*rad a:ℤ):ℝ)/(d:ℝ))/(S:ℝ) := by
      rw [← radius_cast a hx hy]
      have hmr : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      have hdr : (radDenom a:ℝ) ≠ 0 := by exact_mod_cast (mul_pos hx hy).ne'
      simp only [d,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
      field_simp [hmr,hdr,SposR.ne'] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceil_cast_ge (a := S*484*rad a) hd) SposR.le

end
end BSTransferArith


/- Append after TransferTrigSound. Continuous extension is immaterial off [0,1]. -/

open Finset

namespace BSTransferArith

open BSTransferInterp

noncomputable section

def height (h : Array ℤ) (j : ℕ) : ℝ := asReal (h[j % h.size]!)

def interpolant (h : Array ℤ) (x : ℝ) : ℝ :=
  ∑ k ∈ range (h.size+1), height h k * max 0 (1-|(h.size:ℝ)*x-(k:ℝ)|)

theorem continuous_interpolant (h : Array ℤ) : Continuous (interpolant h) := by
  unfold interpolant
  exact continuous_finsetSum _ (fun k _ => by fun_prop)

private theorem two_nodes_eq {m j : ℕ} (hj : j < m) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (c : ℕ → ℝ) :
    (∑ k ∈ range (m+1), c k * max 0 (1-|((j:ℝ)+u)-(k:ℝ)|)) = chord u (c j) (c (j+1)) := by
  let B : Finset ℕ := {j,j+1}
  have hB : B ⊆ range (m+1) := by
    intro k hk
    have hk' : k=j ∨ k=j+1 := by simpa [B] using hk
    rcases hk' with rfl|rfl <;> exact mem_range.mpr (by omega)
  rw [← sum_subset hB]
  · have hj1 : j ≠ j+1 := by omega
    rw [show B = insert j {j+1} from rfl, sum_insert (by simp [hj1]), sum_singleton]
    have hE : (j:ℝ)+u-((j+1:ℕ):ℝ)=u-1 := by push_cast; ring
    rw [hE, abs_of_nonpos (sub_nonpos.mpr hu'), show (j:ℝ)+u-(j:ℝ)=u by ring,
      abs_of_nonneg hu, max_eq_right (sub_nonneg.mpr hu')]
    rw [show 1 - -(u-1) = u by ring, max_eq_right hu]
    unfold chord
    ring
  · intro k _ hk
    have hk1 : k ≠ j := by intro h; exact hk (by simp [B,h])
    have hk2 : k ≠ j+1 := by intro h; exact hk (by simp [B,h])
    have h : k < j ∨ j+1 < k := by omega
    have H : 1 ≤ |(j:ℝ)+u-(k:ℝ)| := by
      rcases h with h|h
      · have h' : (k:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
        exact (by linarith only [h',hu] : (1:ℝ) ≤ (j:ℝ)+u-(k:ℝ)).trans (le_abs_self _)
      · have h' : (j:ℝ)+2 ≤ (k:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
        exact (by linarith only [h',hu'] : (1:ℝ) ≤ -((j:ℝ)+u-(k:ℝ))).trans (neg_le_abs _)
    rw [max_eq_left (sub_nonpos.mpr H), mul_zero]

theorem interpolant_cell (h : Array ℤ) {j : ℕ} (hj : j < h.size)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    interpolant h (((j:ℝ)+u)/(h.size:ℝ)) = chord u (height h j) (height h (j+1)) := by
  have hm : (h.size:ℝ) ≠ 0 := by exact_mod_cast (show h.size ≠ 0 by omega)
  unfold interpolant
  simp_rw [mul_div_cancel₀ _ hm]
  exact two_nodes_eq hj hu hu' _

theorem interpolant_endpoint (h : Array ℤ) (hm : 0 < h.size) :
    interpolant h 1 = height h h.size := by
  have hj : h.size-1 < h.size := by omega
  have hN : (h.size-1)+1 = h.size := by omega
  have hn : (h.size:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hR : ((h.size-1:ℕ):ℝ)+1 = (h.size:ℝ) := by exact_mod_cast hN
  simpa only [hR, div_self hn, chord, sub_self, zero_mul, one_mul, zero_add, hN] using
    (interpolant_cell h hj (show (0:ℝ)≤1 by norm_num) (le_refl (1:ℝ)))

theorem interpolant_node (h : Array ℤ) (hm : 0 < h.size) {j : ℕ} (hj : j ≤ h.size) :
    interpolant h ((j:ℝ)/(h.size:ℝ)) = height h j := by
  rcases lt_or_eq_of_le hj with hlt|rfl
  · simpa only [add_zero, chord, sub_zero, one_mul, zero_mul] using
      (interpolant_cell h hlt (u := 0) le_rfl zero_le_one)
  · have hn : (h.size:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [div_self hn, interpolant_endpoint h hm]

private theorem div_mod_real (j : ℕ) :
    (j:ℝ)/2 = ((j/2:ℕ):ℝ)+((j % 2:ℕ):ℝ)/2 := by
  have hj : ((j % 2:ℕ):ℝ) + 2*((j/2:ℕ):ℝ) = (j:ℝ) := by exact_mod_cast Nat.mod_add_div j 2
  linarith only [hj]

theorem branch_chord (h : Array ℤ) {j o : ℕ} (hjo : j/2+o < h.size)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    interpolant h ((((j:ℝ)+u)/(h.size:ℝ))/2+(o:ℝ)/(h.size:ℝ)) =
      chord u (interpolant h (((j:ℝ)/(h.size:ℝ))/2+(o:ℝ)/(h.size:ℝ)))
        (interpolant h (((j+1:ℕ):ℝ)/(h.size:ℝ)/2+(o:ℝ)/(h.size:ℝ))) := by
  let v : ℝ := ((j % 2:ℕ):ℝ)/2
  have hv : 0 ≤ v := by unfold v; positivity
  have hv1 : v ≤ 1/2 := by
    have hV : ((j % 2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show j % 2 ≤ 1 by omega)
    unfold v
    linarith only [hV]
  have hs : (h.size:ℝ) ≠ 0 := by exact_mod_cast (show h.size ≠ 0 by omega)
  have hcoords (t : ℝ) :
      (((j:ℝ)+t)/(h.size:ℝ))/2+(o:ℝ)/(h.size:ℝ) =
      ((((j/2+o:ℕ):ℝ))+(v+t/2))/(h.size:ℝ) := by
    have hD := div_mod_real j
    unfold v at *
    push_cast
    field_simp [hs] at *
    linarith only [hD]
  have h0 := hcoords 0
  have h1 := hcoords 1
  simp only [add_zero, zero_div] at h0
  push_cast
  rw [hcoords, h0, h1]
  rw [interpolant_cell h hjo (by linarith only [hv,hu]) (by linarith only [hv1,hu']),
    interpolant_cell h hjo hv (by linarith only [hv1]),
    interpolant_cell h hjo (by linarith only [hv]) (by linarith only [hv1])]
  unfold chord
  ring

theorem branch_sample (h : Array ℤ) {j o : ℕ} (hm : 0 < h.size)
    (hmEven : h.size % 2 = 0) (hj : j ≤ h.size) (ho : o ≤ h.size/2) :
    interpolant h (((j:ℝ)/(h.size:ℝ))/2+(o:ℝ)/(h.size:ℝ)) =
      (branchTwice h j o:ℝ)/(2*(S:ℝ)) := by
  have hjo : j/2+o ≤ h.size := by omega
  have hs : (h.size:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  let v : ℝ := ((j % 2:ℕ):ℝ)/2
  have hcoords :
      ((j:ℝ)/(h.size:ℝ))/2+(o:ℝ)/(h.size:ℝ) =
      (((j/2+o:ℕ):ℝ)+v)/(h.size:ℝ) := by
    have hD := div_mod_real j
    unfold v at *
    push_cast
    field_simp [hs] at *
    linarith only [hD]
  rw [hcoords]
  rcases lt_or_eq_of_le hjo with hlt|he
  · have hv : 0 ≤ v := by unfold v; positivity
    have hv1 : v ≤ 1 := by
      have hV : ((j % 2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show j % 2 ≤ 1 by omega)
      unfold v
      linarith only [hV]
    rw [interpolant_cell h hlt hv hv1]
    have hk : (j/2+o)%h.size = j/2+o := Nat.mod_eq_of_lt hlt
    by_cases hh : j % 2=0
    · simp only [v,hh,Nat.cast_zero,zero_div,chord,sub_zero,one_mul,zero_mul,add_zero,
        height, asReal, branchTwice, hk, if_true, Int.cast_mul, Int.cast_ofNat]
      ring
    · have h1 : j % 2=1 := by omega
      simp only [v,h1,Nat.cast_one,chord, height, asReal, branchTwice, hk,
        one_ne_zero, if_false, Int.cast_add]
      ring
  · have hh : j % 2=0 := by omega
    simp only [v,hh,Nat.cast_zero,zero_div,add_zero,he,div_self hs,
      interpolant_endpoint h hm, height, asReal, branchTwice, Nat.mod_self,
      if_true, Int.cast_mul, Int.cast_ofNat]
    ring

theorem cell_cover {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ j < m, ∃ u ∈ Set.Icc (0:ℝ) 1, x = ((j:ℝ)+u)/(m:ℝ) := by
  have hmR : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rcases lt_or_eq_of_le hx.2 with hx'|rfl
  · let j := ⌊(m:ℝ)*x⌋₊
    let u := (m:ℝ)*x-(j:ℝ)
    have hjlow : (j:ℝ) ≤ (m:ℝ)*x := Nat.floor_le (mul_nonneg hmR.le hx.1)
    have hjhi : (m:ℝ)*x < (j:ℝ)+1 := Nat.lt_floor_add_one _
    have hj : j < m := by
      have hR : (j:ℝ)<(m:ℝ) := hjlow.trans_lt (by nlinarith only [mul_pos hmR (sub_pos.mpr hx')])
      exact_mod_cast hR
    refine ⟨j,hj,u,⟨sub_nonneg.mpr hjlow, by unfold u; linarith only [hjhi]⟩,?_⟩
    unfold u
    field_simp [hmR.ne'] <;> ring
  · have hN : m-1+1=m := by omega
    have hR : ((m-1:ℕ):ℝ)+1=(m:ℝ) := by exact_mod_cast hN
    exact ⟨m-1, by omega, 1, ⟨zero_le_one, le_rfl⟩, by rw [hR, div_self hmR.ne']⟩

end
end BSTransferArith


/- Append after TransferProjectionSound and TransferGrid. -/

namespace BSTransferArith

open BSTransferInterp

noncomputable section

def potential (a : Tilt) (t : ℝ) : ℝ := project a.x a.y (2*Real.pi*t)

theorem potential_continuous (a : Tilt) : Continuous (potential a) := by
  unfold potential project
  fun_prop

theorem potential_periodic (a : Tilt) : Function.Periodic (potential a) 1 := by
  intro t
  unfold potential project
  rw [show 2*Real.pi*(t+1)=2*Real.pi*t+2*Real.pi by ring,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem potential_halves (a : Tilt) (t : ℝ) :
    potential a ((1/2)*t) = project a.x a.y (Real.pi*t) ∧
    potential a ((1/2)*t+1/2) = -project a.x a.y (Real.pi*t) := by
  unfold potential
  constructor
  · congr 1
    ring
  · rw [show 2*Real.pi*((1/2)*t+1/2)=Real.pi*t+Real.pi by ring]
    unfold project
    rw [Real.cos_add_pi, Real.sin_add_pi]
    ring

private theorem asReal_add (x y : ℤ) : asReal (x+y) = asReal x+asReal y := by
  simp only [asReal, Int.cast_add, add_div]

private theorem asReal_sub (x y : ℤ) : asReal (x-y) = asReal x-asReal y := by
  simp only [asReal, Int.cast_sub, sub_div]

private theorem asReal_le {x y : ℤ} (h : x ≤ y) : asReal x ≤ asReal y :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) SposR.le

private theorem asReal_abs (x : ℤ) : asReal (absInt x) = |asReal x| := by
  rw [asReal, abs_int_cast, asReal, abs_div, abs_of_pos SposR]

private theorem frac_sound (a : Tilt) (ht : 0 < a.thresholdDenominator) :
    asReal (thresholdInput a) ≤ a.t-416/1000 := by
  have hd : 0 < (1000:ℤ)*a.thresholdDenominator := mul_pos (by norm_num) ht
  have hh := div_le_div_of_nonneg_right (floor_cast_le (a := S*(a.thresholdNumerator*1000 -
    416*a.thresholdDenominator)) hd) SposR.le
  calc
    _ ≤ _ := hh
    _ = _ := by
      unfold Tilt.t
      push_cast
      field_simp [SposR.ne', show (a.thresholdDenominator:ℝ) ≠ 0 by exact_mod_cast ht.ne'] <;> ring

theorem threshold_sound (a : Tilt) (ht : 0 < a.thresholdDenominator)
    (h : admissible (thresholdInput a)) : asReal (threshold a) ≤ Real.exp (a.t-416/1000) :=
  (exponential_sound h.1 h.2).1.trans (Real.exp_le_exp.mpr (frac_sound a ht))

theorem endpoint_numerical (a : Tilt) (h : Array ℤ) (hx : 0 < a.xDenominator)
    (hy : 0 < a.yDenominator) (hm : 0 < h.size) {j : ℕ} (hj : j ≤ h.size)
    (ha : nodeAdmissible a h.size j) :
    let z := node a h j
    let p := project a.x a.y (Real.pi*((j:ℝ)/(h.size:ℝ)))
    (asReal z.positive.1 ≤ Real.exp p ∧ Real.exp p ≤ asReal z.positive.2) ∧
      (asReal z.negative.1 ≤ Real.exp (-p) ∧ Real.exp (-p) ≤ asReal z.negative.2) := by
  let P := projectionBounds a h.size j
  have hp := projection_sound a hx hy hm hj
  have hlo : admissible P.1 := ha.1
  have hhi : admissible P.2 := ha.2
  have hneg₁ : admissible (-P.1) := ⟨by linarith [hlo.2], by linarith [hlo.1]⟩
  have hneg₂ : admissible (-P.2) := ⟨by linarith [hhi.2], by linarith [hhi.1]⟩
  let p := project a.x a.y (Real.pi*((j:ℝ)/(h.size:ℝ)))
  have hn₁ : asReal (-P.2) ≤ -p := by
    unfold asReal
    rw [Int.cast_neg, neg_div]
    exact neg_le_neg hp.2
  have hn₂ : -p ≤ asReal (-P.1) := by
    unfold asReal
    rw [Int.cast_neg, neg_div]
    exact neg_le_neg hp.1
  exact ⟨⟨(exponential_sound hlo.1 hlo.2).1.trans (Real.exp_le_exp.mpr hp.1),
      (Real.exp_le_exp.mpr hp.2).trans (exponential_sound hhi.1 hhi.2).2⟩,
    ⟨(exponential_sound hneg₂.1 hneg₂.2).1.trans (Real.exp_le_exp.mpr hn₁),
      (Real.exp_le_exp.mpr hn₂).trans (exponential_sound hneg₁.1 hneg₁.2).2⟩⟩

theorem variation_sound {l r : ℤ×ℤ} {x y : ℝ}
    (hx : asReal l.1 ≤ x ∧ x ≤ asReal l.2) (hy : asReal r.1 ≤ y ∧ y ≤ asReal r.2) :
    |y-x| ≤ asReal (variation l r) := by
  unfold variation
  have hl := asReal_le (le_max_left (l.2-r.1) (r.2-l.1))
  have hr := asReal_le (le_max_right (l.2-r.1) (r.2-l.1))
  rw [asReal_sub] at hl hr
  exact abs_le.mpr ⟨by linarith only [hx.2,hy.1,hl], by linarith only [hx.1,hy.2,hr]⟩

private theorem energy_scale {Q C F H K : ℤ} (h : (4*Q+C)*F ≤ 16*S*H*K) :
    asReal F * ((Q:ℝ)/(4*(S:ℝ)^2)+(C:ℝ)/(16*(S:ℝ)^2)) ≤ asReal K*asReal H := by
  have hR : (4*(Q:ℝ)+(C:ℝ))*(F:ℝ) ≤ 16*(S:ℝ)*(H:ℝ)*(K:ℝ) := by exact_mod_cast h
  have hs : 0 < 16*(S:ℝ)^3 := mul_pos (by norm_num) (pow_pos SposR _)
  apply (mul_le_mul_iff_of_pos_right hs).mp
  convert hR using 1 <;> unfold asReal <;> field_simp [SposR.ne'] <;> ring

end
end BSTransferArith


/- Append after TransferRow and the checked abstract doubling transfer. -/

open Finset

namespace BSTransferArith

open BSTransferInterp

noncomputable section

def branchScaled (z : ℤ) : ℝ := asReal z / 2

def Cross (x y : Node) : ℤ :=
  absInt (y.left-x.left)*variation x.positive y.positive +
    absInt (y.right-x.right)*variation x.negative y.negative

def qUpper (x : Node) : ℝ := (Qfour x : ℝ)/(4*(S:ℝ)^2)

def crossUpper (x y : Node) : ℝ := (Cross x y:ℝ)/(16*(S:ℝ)^2)

private theorem branchScaled_sub_abs (x y : ℤ) :
    |branchScaled y-branchScaled x| = asReal (absInt (y-x))/2 := by
  unfold branchScaled
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2),
      ← asReal_sub, asReal_abs]

private theorem qUpper_eq (x : Node) :
    qUpper x = (asReal x.positive.2*branchScaled x.left +
      asReal x.negative.2*branchScaled x.right)/2 := by
  unfold qUpper Qfour branchScaled asReal
  push_cast
  field_simp [SposR.ne'] <;> ring

private theorem crossUpper_eq (x y : Node) :
    crossUpper x y = (asReal (absInt (y.left-x.left))/2 * asReal (variation x.positive y.positive)
      + asReal (absInt (y.right-x.right))/2 * asReal (variation x.negative y.negative))/8 := by
  unfold crossUpper Cross asReal
  push_cast
  field_simp [SposR.ne'] <;> ring

private theorem branch_sample' (h : Array ℤ) {j o : ℕ} (hm : 0 < h.size)
    (hmEven : h.size % 2=0) (hj : j ≤ h.size) (ho : o ≤ h.size/2) :
    interpolant h (((j:ℝ)/(h.size:ℝ))/2+(o:ℝ)/(h.size:ℝ)) =
      branchScaled (branchTwice h j o) := by
  rw [branch_sample h hm hmEven hj ho]
  unfold branchScaled asReal
  ring

private theorem hNode_pos (h : Array ℤ) (hH : ∀ j < h.size, 0 < h[j]!) (hm : 0 < h.size) (j : ℕ) :
    asReal 1 ≤ height h j := by
  apply asReal_le
  have hj := hH (j % h.size) (Nat.mod_lt _ hm)
  omega

private theorem interpolant_lower (h : Array ℤ) (hH : ∀ j < h.size, 0 < h[j]!) (hm : 0 < h.size)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : asReal 1 ≤ interpolant h x := by
  obtain ⟨j,hj,u,hu,rfl⟩ := cell_cover hm hx
  rw [interpolant_cell h hj hu.1 hu.2]
  have h0 := mul_le_mul_of_nonneg_left (hNode_pos h hH hm j) (sub_nonneg.mpr hu.2)
  have h1 := mul_le_mul_of_nonneg_left (hNode_pos h hH hm (j+1)) hu.1
  unfold chord
  linarith only [h0,h1]

private theorem interpolant_upper (h : Array ℤ) (hH : ∀ j < h.size, 0 < h[j]!) (hm : 0 < h.size)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    interpolant h x ≤ ∑ j ∈ range h.size, height h j := by
  let bound := ∑ j ∈ range h.size, height h j
  have hpos : 0 ≤ asReal 1 := div_nonneg (by norm_num) SposR.le
  have hnode (j : ℕ) : height h j ≤ bound := by
    have he : height h j = height h (j % h.size) := by simp [height,Nat.mod_mod]
    rw [he]
    exact single_le_sum (fun k _ => hpos.trans (hNode_pos h hH hm k))
      (mem_range.mpr (Nat.mod_lt _ hm))
  obtain ⟨j,hj,u,hu,rfl⟩ := cell_cover hm hx
  rw [interpolant_cell h hj hu.1 hu.2]
  have h0 := mul_le_mul_of_nonneg_left (hnode j) (sub_nonneg.mpr hu.2)
  have h1 := mul_le_mul_of_nonneg_left (hnode (j+1)) hu.1
  unfold chord
  linarith only [h0,h1]

private theorem half_grid (h : Array ℤ) (hEven : h.size % 2=0) (hm : 0 < h.size) :
    ((h.size/2:ℕ):ℝ)/(h.size:ℝ) = 1/2 := by
  have hD : (2:ℝ)*((h.size/2:ℕ):ℝ) = (h.size:ℝ) := by
    exact_mod_cast (show 2*(h.size/2)=h.size by omega)
  apply (div_eq_iff (by exact_mod_cast hm.ne' : (h.size:ℝ) ≠ 0)).2
  linarith only [hD]

theorem grid_transfer_sound (a : Tilt) (h : Array ℤ) (hc : checkGrid a h = true) :
    ∀ t ∈ Set.Icc (0:ℝ) 1,
      BSDyadicMoment.transfer (potential a) (interpolant h) t ≤
        Real.exp (a.t-416/1000) * interpolant h t := by
  let m := h.size
  unfold checkGrid at hc
  obtain ⟨hbase,hrows⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hm4,hmEven,hx,hy,ht,hd,hτ⟩ := of_decide_eq_true hbase
  have hm : 0 < m := by omega
  have hRow (j : ℕ) (hj : j < m) :
      nodeAdmissible a m j ∧ nodeAdmissible a m (j+1) ∧
      0 < h[j]! ∧ 0 < h[(j+1)%m]! ∧
      (4*Qfour (node a h j) + Cross (node a h j) (node a h (j+1)))*expUpper (delta a m)
        ≤ 16*S*h[j]!*threshold a ∧
      (4*Qfour (node a h (j+1)) + Cross (node a h j) (node a h (j+1)))*expUpper (delta a m)
        ≤ 16*S*h[(j+1)%m]!*threshold a :=
    of_decide_eq_true ((List.all_eq_true.mp hrows) j (List.mem_range.mpr hj))
  have hH (j : ℕ) (hj : j < m) : 0 < h[j]! := (hRow j hj).2.2.1
  have hhalf := half_grid h hmEven hm
  have hhalf_m : ((m/2:ℕ):ℝ)/(h.size:ℝ) = 1/2 := hhalf
  have hlow : 0 < asReal 1 := div_pos (by norm_num) SposR
  intro t htI
  obtain ⟨j,hj,u,hu,rfl⟩ := cell_cover hm htI
  let t := ((j:ℝ)+u)/(m:ℝ)
  let e₀ := node a h j
  let e₁ := node a h (j+1)
  let p₀ := project a.x a.y (Real.pi*((j:ℝ)/(m:ℝ)))
  let p₁ := project a.x a.y (Real.pi*(((j+1:ℕ):ℝ)/(m:ℝ)))
  let A₀ := branchScaled e₀.left
  let A₁ := branchScaled e₁.left
  let B₀ := branchScaled e₀.right
  let B₁ := branchScaled e₁.right
  have hR := hRow j hj
  have hE₀ := endpoint_numerical a h hx hy hm (show j ≤ m by omega) hR.1
  have hE₁ := endpoint_numerical a h hx hy hm (show j+1 ≤ m by omega) hR.2.1
  have hA₀ : interpolant h (((j:ℝ)/(m:ℝ))/2) = A₀ := by
    change _ = branchScaled (branchTwice h j 0)
    simpa only [Nat.cast_zero,zero_div,add_zero] using
      branch_sample' h hm hmEven (show j ≤ m by omega) (o := 0) (Nat.zero_le _)
  have hA₁ : interpolant h ((((j+1:ℕ):ℝ)/(m:ℝ))/2) = A₁ := by
    change _ = branchScaled (branchTwice h (j+1) 0)
    simpa only [Nat.cast_zero,zero_div,add_zero] using
      branch_sample' h hm hmEven (show j+1 ≤ m by omega) (o := 0) (Nat.zero_le _)
  have hB₀ : interpolant h (((j:ℝ)/(m:ℝ))/2+1/2) = B₀ := by
    change _ = branchScaled (branchTwice h j (m/2))
    have hh := branch_sample' h hm hmEven (show j ≤ m by omega) (le_refl (m/2))
    rw [hhalf_m] at hh
    exact hh
  have hB₁ : interpolant h ((((j+1:ℕ):ℝ)/(m:ℝ))/2+1/2) = B₁ := by
    change _ = branchScaled (branchTwice h (j+1) (m/2))
    have hh := branch_sample' h hm hmEven (show j+1 ≤ m by omega) (le_refl (m/2))
    rw [hhalf_m] at hh
    exact hh
  have hhalf_t : (1/2)*t = t/2 := by ring
  have hA : interpolant h ((1/2)*t) = chord u A₀ A₁ := by
    have hca := branch_chord h (o := 0) (by omega : j/2+0 < m) hu.1 hu.2
    simp only [Nat.cast_zero,zero_div,add_zero] at hca
    rw [hA₀,hA₁] at hca
    rw [hhalf_t]
    exact hca
  have hB : interpolant h ((1/2)*t+1/2) = chord u B₀ B₁ := by
    have hcb := branch_chord h (o := m/2) (by omega : j/2+m/2 < m) hu.1 hu.2
    rw [hhalf,hB₀,hB₁] at hcb
    rw [hhalf_t]
    exact hcb
  have hcell₀ : (j:ℝ)/(m:ℝ) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one (Nat.cast_pos.mpr hm)).mpr (by exact_mod_cast hj.le)⟩
  have hcell₁ : ((j+1:ℕ):ℝ)/(m:ℝ) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one (Nat.cast_pos.mpr hm)).mpr (by exact_mod_cast Nat.succ_le_of_lt hj)⟩
  have half_mem (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) :
      v/2 ∈ Set.Icc (0:ℝ) 1 ∧ v/2+1/2 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨⟨by linarith [hv.1],by linarith [hv.2]⟩,⟨by linarith [hv.1],by linarith [hv.2]⟩⟩
  have H₀ := half_mem _ hcell₀
  have H₁ := half_mem _ hcell₁
  have hApos₀ : 0 ≤ A₀ := hlow.le.trans (hA₀ ▸ interpolant_lower h hH hm H₀.1)
  have hApos₁ : 0 ≤ A₁ := hlow.le.trans (hA₁ ▸ interpolant_lower h hH hm H₁.1)
  have hBpos₀ : 0 ≤ B₀ := hlow.le.trans (hB₀ ▸ interpolant_lower h hH hm H₀.2)
  have hBpos₁ : 0 ≤ B₁ := hlow.le.trans (hB₁ ▸ interpolant_lower h hH hm H₁.2)
  have hwidth : Real.pi*(((j+1:ℕ):ℝ)/(m:ℝ))-Real.pi*((j:ℝ)/(m:ℝ)) = Real.pi/(m:ℝ) := by
    push_cast
    ring
  have hθ : chord u (Real.pi*((j:ℝ)/(m:ℝ))) (Real.pi*(((j+1:ℕ):ℝ)/(m:ℝ))) = Real.pi*t := by
    unfold t chord
    push_cast
    ring
  have hΘ := projection_chord_error a.x a.y hu.1 hu.2
    (by rw [← sub_nonneg,hwidth]; positivity :
      Real.pi*((j:ℝ)/(m:ℝ)) ≤ Real.pi*(((j+1:ℕ):ℝ)/(m:ℝ)))
    (by rw [hwidth]; apply (div_le_one (Nat.cast_pos.mpr hm)).mpr
        linarith only [Real.pi_lt_d4, show (4:ℝ) ≤ (m:ℝ) by exact_mod_cast hm4])
  rw [hwidth,hθ] at hΘ
  have hProj : |project a.x a.y (Real.pi*t)-chord u p₀ p₁| ≤ asReal (delta a m) :=
    hΘ.trans (delta_sound a hx hy hm)
  let trueQ₀ := (Real.exp p₀*A₀+Real.exp (-p₀)*B₀)/2
  let trueQ₁ := (Real.exp p₁*A₁+Real.exp (-p₁)*B₁)/2
  let trueR := (|A₁-A₀| * |Real.exp p₁-Real.exp p₀| +
    |B₁-B₀| * |Real.exp (-p₁)-Real.exp (-p₀)|)/8
  have hQ₀ : trueQ₀ ≤ qUpper e₀ := by
    rw [qUpper_eq]
    exact div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right hE₀.1.2 hApos₀)
      (mul_le_mul_of_nonneg_right hE₀.2.2 hBpos₀)) (by norm_num)
  have hQ₁ : trueQ₁ ≤ qUpper e₁ := by
    rw [qUpper_eq]
    exact div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right hE₁.1.2 hApos₁)
      (mul_le_mul_of_nonneg_right hE₁.2.2 hBpos₁)) (by norm_num)
  have hC : trueR ≤ crossUpper e₀ e₁ := by
    rw [crossUpper_eq]
    unfold trueR A₀ A₁ B₀ B₁
    rw [branchScaled_sub_abs, branchScaled_sub_abs]
    exact div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left (variation_sound hE₀.1 hE₁.1)
        (by rw [← branchScaled_sub_abs]; positivity))
        (mul_le_mul_of_nonneg_left (variation_sound hE₀.2 hE₁.2)
        (by rw [← branchScaled_sub_abs]; positivity))) (by norm_num)
  have hfull := transfer_chord_bound hu.1 hu.2 hProj hApos₀ hApos₁ hBpos₀ hBpos₁
  have hUpper : chord u trueQ₀ trueQ₁ + trueR ≤ chord u (qUpper e₀) (qUpper e₁) + crossUpper e₀ e₁ :=
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hQ₀ (sub_nonneg.mpr hu.2))
      (mul_le_mul_of_nonneg_left hQ₁ hu.1)) hC)
  have hu0 : 0 ≤ u := hu.1
  have hu1 : 0 ≤ 1-u := sub_nonneg.mpr hu.2
  have hzero : 0 ≤ chord u trueQ₀ trueQ₁ + trueR := by
    unfold chord trueQ₀ trueQ₁ trueR
    positivity
  have hF : Real.exp (asReal (delta a m)) ≤ asReal (expUpper (delta a m)) :=
    (exponential_sound hd.1 hd.2).2
  have hcert₀ := energy_scale hR.2.2.2.2.1
  have hcert₁ := energy_scale hR.2.2.2.2.2
  have hH₀ : asReal h[j]! = height h j := by
    unfold height
    rw [Nat.mod_eq_of_lt (show j < h.size from hj)]
  have hH₁ : asReal h[(j+1)%m]! = height h (j+1) := rfl
  change BSDyadicMoment.transfer (potential a) (interpolant h) t ≤ _
  rw [BSDyadicMoment.transfer, (potential_halves a t).1, (potential_halves a t).2, hA, hB]
  calc
    _ ≤ Real.exp (asReal (delta a m)) * (chord u trueQ₀ trueQ₁ + trueR) := by
      simpa only [trueQ₀,trueQ₁,trueR,mul_comm] using hfull
    _ ≤ asReal (expUpper (delta a m)) * (chord u (qUpper e₀) (qUpper e₁) + crossUpper e₀ e₁) :=
      mul_le_mul hF hUpper hzero ((Real.exp_pos _).le.trans hF)
    _ ≤ asReal (threshold a) * chord u (height h j) (height h (j+1)) := by
      rw [hH₀] at hcert₀
      rw [hH₁] at hcert₁
      change asReal (expUpper (delta a m)) * (qUpper e₀ + crossUpper e₀ e₁) ≤ _ at hcert₀
      change asReal (expUpper (delta a m)) * (qUpper e₁ + crossUpper e₀ e₁) ≤ _ at hcert₁
      have h0 := mul_le_mul_of_nonneg_left hcert₀ (sub_nonneg.mpr hu.2)
      have h1 := mul_le_mul_of_nonneg_left hcert₁ hu.1
      unfold chord
      nlinarith only [h0,h1]
    _ ≤ _ := by
      rw [interpolant_cell h hj hu.1 hu.2]
      apply mul_le_mul_of_nonneg_right (threshold_sound a ht hτ)
      rw [← interpolant_cell h hj hu.1 hu.2]
      exact hlow.le.trans (interpolant_lower h hH hm htI)


open MeasureTheory
open scoped Interval

theorem grid_exponential_moment (a : Tilt) (h : Array ℤ) (hc : checkGrid a h = true) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (∫ t in (0:ℝ)..1, Real.exp (∑ j ∈ range n, potential a ((2:ℝ)^(j+1)*t))) ≤
        C * Real.exp ((n:ℝ)*(a.t-416/1000)) := by
  obtain ⟨hbase,hrows⟩ := Bool.and_eq_true_iff.mp hc
  have hm4 : 4 ≤ h.size := (of_decide_eq_true hbase).1
  have hm : 0 < h.size := by omega
  have hH (j : ℕ) (hj : j < h.size) : 0 < h[j]! :=
    (of_decide_eq_true ((List.all_eq_true.mp hrows) j (List.mem_range.mpr hj))).2.2.1
  let L : ℝ := asReal 1
  let M : ℝ := ∑ j ∈ range h.size, height h j
  have hL : 0 < L := div_pos (by norm_num) SposR
  have hM : 0 < M := hL.trans_le
    ((interpolant_lower h hH hm (x := 0) (by simp)).trans
      (interpolant_upper h hH hm (x := 0) (by simp)))
  refine ⟨M/L,div_pos hM hL,fun n => ?_⟩
  rw [Real.exp_nat_mul]
  exact BSDyadicMoment.exponential_dyadic_sum_le_of_transfer
    (potential_continuous a) (continuous_interpolant h) (potential_periodic a)
    hL (Real.exp_pos _).le
    (fun _ hx => interpolant_lower h hH hm hx)
    (fun _ hx => interpolant_upper h hH hm hx)
    (grid_transfer_sound a h hc) n

end
end BSTransferArith
-- Copied from the verified module Conjectures.Goldbach.LinnikTripleCenteredEnergy (author ranko-sama): ten tilts with their grids and kernel checks.
namespace BSTransferArith

def grhTilt01 : Tilt := ⟨8978, 10000, 0, 1, 71322, 100000⟩
def grhGrid01 : Array ℤ := #[
  9223372036854775808, 9209382588309156864, 9179086768102694912, 9126680217667416064,
  9058851329391739904, 8967818300527839232, 8863099516391150592, 8740313502207090688,
  8606212251843392512, 8453658239090929664, 8292805770950239232, 8120919653835393024,
  7943963503411966976, 7757952405056683008, 7570345624356226048, 7379926611877045248,
  7191239642180620288, 7000675577344356352, 6815160360805063680, 6634735270189241344,
  6462192307031605248, 6296753669354490880, 6141746316745659392, 5998067217844963328,
  5866855570969862144, 5747575591351052288, 5642465377562595328, 5552903114562452480,
  5478688110850177024, 5420440910746389504, 5378350582504690688, 5353862274719036416,
  5345917321603792896, 5353862274719035392, 5378350582504690688, 5420440910746388480,
  5478688110850176000, 5552903114562453504, 5642465377562595328, 5747575591351052288,
  5866855570969863168, 5998067217844963328, 6141746316745659392, 6296753669354490880,
  6462192307031604224, 6634735270189240320, 6815160360805063680, 7000675577344356352,
  7191239642180618240, 7379926611877043200, 7570345624356225024, 7757952405056683008,
  7943963503411966976, 8120919653835393024, 8292805770950239232, 8453658239090929664,
  8606212251843392512, 8740313502207088640, 8863099516391150592, 8967818300527839232,
  9058851329391739904, 9126680217667416064, 9179086768102694912, 9209382588309156864]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem grhGrid01_check : checkGrid grhTilt01 grhGrid01 = true := by decide +kernel

def grhTilt02 : Tilt := ⟨9000, 10000, 1105, 10000, 71705, 100000⟩
def grhGrid02 : Array ℤ := #[
  9118332877240468480, 9171701707827209216, 9208891469211398144, 9223372036854775808,
  9221177696525200384, 9193361764313779200, 9149288158806001664, 9083215818438974464,
  9002146797911842816, 8897023549143136256, 8779036237106129920, 8643758625103650816,
  8498281535074240512, 8336467286072088576, 8167666619911887872, 7988942931947710464,
  7806582534857272320, 7614679341298566144, 7422751339947472896, 7229315466214347776,
  7039144301420475392, 6849637381364447232, 6666564449337275392, 6489625685231678464,
  6321805192296301568, 6161109173382596608, 6011972718745510912, 5875002126058403840,
  5751426288223251456, 5641101879027383296, 5545670246928804864, 5466288023628374016,
  5402781992209110016, 5354428783992686592, 5322625415378194432, 5308712623124330496,
  5311532736136200192, 5331587893511796736, 5368211035039101952, 5422467342699071488,
  5492717927344199680, 5578269817560029184, 5678824943995347968, 5794665497166202880,
  5924116022999738368, 6065918442329127936, 6219465905593848832, 6383771612341273600,
  6557565986232545280, 6736590082078486528, 6922310489061588992, 7112088600856960000,
  7305531956386802688, 7497531808083637248, 7689816487351533568, 7878043625367441408,
  8063129272422734848, 8236898021160854528, 8404012095849174016, 8558699304528823296,
  8703569786432256000, 8830008494768350208, 8943823257610177536, 9038458011758145536]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem grhGrid02_check : checkGrid grhTilt02 grhGrid02 = true := by decide +kernel

def grhTilt03 : Tilt := ⟨9102, 10000, 2610, 10000, 73416, 100000⟩
def grhGrid03 : Array ℤ := #[
  8640958871026979840, 8777064631076367360, 8899755579582531584, 9002711552080331776,
  9089958170131544064, 9152563490430087168, 9197960192408416256, 9219549492802457600,
  9223372036854775808, 9199227061416701952, 9157768345684697088, 9092897038465442816,
  9012062156380624896, 8906979840436967424, 8788190420524883968, 8650654708177698816,
  8502250768214467584, 8334414046750256128, 8159210846180092928, 7972970469652809728,
  7782923101089433600, 7583804820632531968, 7384633634403851264, 7183103507683343360,
  6984971903869005824, 6785740240417240064, 6593297538135027712, 6406604661204766720,
  6229471394836449280, 6059863800388998144, 5902302712276962304, 5756784674522503168,
  5625173384446173184, 5505544794984213504, 5401430650254281728, 5313645864137742336,
  5242328612881155072, 5187693980132993024, 5150184838394850304, 5131069899549706240,
  5129240945999644672, 5144820676217108480, 5177563392568038400, 5228775061560723456,
  5296542519535405056, 5381381284923039744, 5481811748701130752, 5598627095985307648,
  5729602270228248576, 5873493000673275904, 6029647038562615296, 6197770566225713152,
  6375807601920732160, 6561860744922328064, 6755009168971560960, 6953398184564737024,
  7155697584522940416, 7357225950143788032, 7559104681167975424, 7757695872741257216,
  7952993990721986560, 8138921683077274624, 8317873350730414080, 8484603765980427264]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem grhGrid03_check : checkGrid grhTilt03 grhGrid03 = true := by decide +kernel

def grhTilt04 : Tilt := ⟨9431, 10000, 5015, 10000, 78675, 100000⟩
def grhGrid04 : Array ℤ := #[
  7379499557445994496, 7603944732010115072, 7823350697490358272, 8033980945963581440,
  8235288359754318848, 8421651115304020992, 8594693958783080448, 8748897011159571456,
  8886382521607012352, 8998985854611539968, 9092302737407426560, 9159709576441541632,
  9206323864290668544, 9223372036854775808, 9219309968271006720, 9187252942812637184,
  9134941748685844480, 9052360849859746816, 8951602331039034368, 8826293073646306304,
  8685742032402046976, 8521598841580530688, 8345992445404544000, 8153552152676464640,
  7953741065841784832, 7738622536444849152, 7520614416593085440, 7295613197624887296,
  7071886209130669056, 6843808951664537600, 6621075871610518528, 6400898972977049600,
  6189474564290659328, 5981859048196036608, 5786161014143741952, 5600934568950310912,
  5429916158402732032, 5270877093818134528, 5127993650236772352, 5001044607788869632,
  4891474089495539712, 4798167581643762688, 4723240837935407104, 4667560585297395712,
  4630610441167694848, 4613062250104585216, 4614388891980375040, 4636178999110713344,
  4676459985588435968, 4736226337795587072, 4813887343581046784, 4911270406248290304,
  5025363993297556480, 5157729729837027328, 5305263080472488960, 5469295902571860992,
  5646335983005986816, 5836858881203241984, 6037759568445616128, 6249159584734017536,
  6467684846502193152, 6692397907919735808, 6920525655621304320, 7150364560006316032]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem grhGrid04_check : checkGrid grhTilt04 grhGrid04 = true := by decide +kernel

def grhTilt05 : Tilt := ⟨10929, 10000, 10929, 10000, 100401, 100000⟩
def grhGrid05 : Array ℤ := #[
  4095470946710284288, 4333226491011236352, 4585765315466179584, 4857916832431860736,
  5140896768644854784, 5441933147496173568, 5749031288215021568, 6065258049636646912,
  6381415270339339264, 6704622148027666432, 7021162507216173056, 7331387352566638592,
  7627626157785954304, 7912209325656284160, 8175806425774628864, 8415510904283998208,
  8627959559285680128, 8815386523488875520, 8970738513785168896, 9088531301327371264,
  9171394807345465344, 9215150298634156032, 9223372036854775808, 9188812744130202624,
  9120584324521759744, 9014128584868887552, 8877832243627835392, 8703776073290738688,
  8505654462458814464, 8275557091131908096, 8028308872781480960, 7756033056092409856,
  7474046929496715264, 7176532237345947648, 6876398798985776128, 6566373560440380416,
  6260412940016365568, 5950554663550679040, 5650599062094035968, 5354360566537419776,
  5072516997065939968, 4798857689163975680, 4543008358505177600, 4300389141179099136,
  4077752184627195904, 3870372830784693760, 3684472491871192576, 3517503813074344448,
  3372551217526499840, 3248030019787986944, 3145815405355462144, 3065685169485477376,
  3007653268426715136, 2972532677124192256, 2959417487567299072, 2970345561317592064,
  3002775744487958528, 3060717099424071168, 3139856046618468352, 3244164051178840064,
  3368750952966760448, 3519618523006324736, 3689722006204742656, 3883998916414179840]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem grhGrid05_check : checkGrid grhTilt05 grhGrid05 = true := by decide +kernel

def grhTilt06 : Tilt := ⟨12790, 10000, 35141, 10000, 193145, 100000⟩
def grhGrid06 : Array ℤ := #[
  464329679766287168, 456571579183372480, 451815756311945344, 450315139123525120,
  451737806763299264, 456732539471587520, 464640087788523904, 476161682737983360,
  490658691995800832, 509488221960481280, 531444544409186688, 557731517935669184,
  587349223505838720, 622196053073159168, 660681777260396032, 704611220061817984,
  752486756462712704, 807499169225736192, 866906948480716544, 933255304646275072,
  1004352697208223360, 1084224969671630336, 1169296984565272320, 1263000384950987776,
  1362175009058583040, 1472881944988822016, 1589442930242529792, 1716391401740571648,
  1849218257601340928, 1995417751543631872, 2147523480203453184, 2311254462263507968,
  2480442825718316544, 2666583721792686592, 2857790836188330496, 3061243402548236288,
  3268632588472641536, 3492363081471189504, 3718761567585630720, 3956299318560698368,
  4194543164009094656, 4450775328483788800, 4705667609070511104, 4969104233386137600,
  5228414400375137280, 5501408619396528128, 5767345352055250944, 6037018010638234624,
  6296277042236477440, 6570051845888652288, 6830016184850531328, 7087937389753020416,
  7328537403018920960, 7573980028998980608, 7798666735193448448, 8014379343910771712,
  8206357593122103296, 8402704583833105408, 8572353036997458944, 8726938457695374336,
  8852944440507500544, 8973387269934988288, 9063593001680884736, 9134021581936822272,
  9173965819220320256, 9214288788266118144, 9223372036854775808, 9210590625552702464,
  9168004195460933632, 9115801821965212672, 9035090717240628224, 8933121974707190784,
  8805653577815463936, 8675599116149586944, 8521985360096311296, 8350078567860060160,
  8158656928478065664, 7961519425849344000, 7748061723418982400, 7521237550755007488,
  7282524117850591232, 7048765669491402752, 6805557876958161920, 6554083100039555072,
  6297387831411308544, 6042692286027687936, 5785661668338821120, 5525770238535675904,
  5267038968948131840, 5017236791211899904, 4770220579585863680, 4524371877021443072,
  4283891396280925184, 4050931730183257088, 3824674484385820160, 3602766356212294656,
  3389123199194336768, 3187719123340482048, 2994557885026493952, 2807065862101543424,
  2628615422797528576, 2458919437352273920, 2298246375032627456, 2144044479308628224,
  1998992223498371840, 1863531287627069696, 1736561038615729920, 1615802737042720000,
  1503288505336181248, 1398015466531236352, 1300368383514875392, 1208457253546188544,
  1123694218938385792, 1046142004718852864, 974886701549428480, 908477479764271232,
  847868645912584320, 792318280882139776, 741962876029371520, 695802608426554880,
  654364786620154752, 617540400334278528, 584881664000130816, 555817413396446208,
  530557076780768704, 508948289507548416, 490797084711201408, 475954342784941504]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem grhGrid06_check : checkGrid grhTilt06 grhGrid06 = true := by decide +kernel

def grhTilt07 : Tilt := ⟨0, 1, 38601, 10000, 181700, 100000⟩
def grhGrid07 : Array ℤ := #[
  1027425266902449792, 967801123536595200, 913625409803165312, 864168122800866560,
  819775043611547392, 780359958283965568, 745519514252631296, 714876675280667904,
  688470633602510080, 666752011257462016, 648859271230880384, 634802433270710400,
  624340627741748224, 617909401721294080, 614838310740766976, 615573856492824064,
  619552153842128640, 627979248734055424, 639563831298497664, 655197334555671040,
  674005684417577472, 697317084991463936, 723865990443799680, 755076057435832576,
  789658051468056064, 829785211703357824, 873491797801770880, 922768665835072256,
  975855884522828160, 1035525496511966336, 1099309251664039680, 1169879275461419264,
  1244833737777582848, 1328569920362998272, 1417096668061421056, 1513831339476421376,
  1615577002897780480, 1727359793864620032, 1844419733592949248, 1971058265953756160,
  2102990673824837632, 2247128084193362688, 2396610380963727872, 2556698429945384960,
  2721757641613902848, 2900234010572227072, 3083261580469432320, 3277175255664953856,
  3474681384640694272, 3687433072510405632, 3902789853452794368, 4128280843744246784,
  4354685502573975040, 4594932812028631552, 4834270608576838656, 5081425629256706048,
  5325224310385079296, 5582338065935385600, 5833574930685474816, 6088959546729913344,
  6335415906201396224, 6590905716186866688, 6834375380261359616, 7076931747930046464,
  7304186089943091200, 7540229305151448064, 7757736119103896576, 7969080858523338752,
  8158845040171910144, 8349127906894374912, 8514970632467303424, 8669259255296003072,
  8796927484120771584, 8924152132641956864, 9022686122972327936, 9105737368741530624,
  9159213508317319168, 9206422429673757696, 9223372036854775808, 9222674355746731008,
  9192419359286222848, 9159355434760415232, 9097113774418788352, 9017499146050356224,
  8910878734213279744, 8797832672617326592, 8659703736559350784, 8506527962374076416,
  8331611426860358656, 8156596223513030656, 7962176698960431104, 7756572908955577344,
  7535517381756481536, 7313823069532402688, 7079731379288227840, 6839167427554176000,
  6590197144378861568, 6348439703020364800, 6100576759188047872, 5850635192023246848,
  5598156495949209600, 5351626657742590976, 5104900314085492736, 4860062735980684288,
  4617824937920944128, 4386198032815378432, 4158406695898296320, 3935162119917176320,
  3717706814499914240, 3509572953805453824, 3308112952518205952, 3112961653513481728,
  2925592529893069824, 2749719604484747264, 2581560275844779520, 2420199747838489088,
  2267037216945310976, 2122912380514573312, 1986798225111890176, 1857489461392768512,
  1736184416650904576, 1623958974861009664, 1519108259695404032, 1420444197334238720,
  1328893670043875584, 1244325088609559296, 1166297268746035200, 1093791223426022784]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem grhGrid07_check : checkGrid grhTilt07 grhGrid07 = true := by decide +kernel

def grhTilt08 : Tilt := ⟨-21122, 10000, 30165, 10000, 160248, 100000⟩
def grhGrid08 : Array ℤ := #[
  4382228897877005312, 4175195041711689728, 3971804622585786368, 3774039489612732416,
  3581326138604299776, 3398276435129170432, 3220861252437711872, 3050196940607244288,
  2885999105086644736, 2732008108876172800, 2584565799498058752, 2444205410356387840,
  2310774252289677312, 2186406733612547584, 2068827539541700864, 1958178436545084160,
  1854369614118842112, 1759381387793410560, 1670849779141656832, 1588758657739058432,
  1512992964348677376, 1444506311141438208, 1381960629231813632, 1325329396203324160,
  1274409032077230848, 1230349289421135360, 1191592602993712640, 1158248374302415872,
  1129963835033137920, 1107491099241071232, 1089737700962225152, 1077077991253586304,
  1068912154032564480, 1066710976583316992, 1068743214010432384, 1075731342266460672,
  1086782611731497216, 1103125057350493184, 1123332222221652352, 1148615121399929856,
  1177637492394962688, 1212524237305650176, 1251052298781300480, 1294984959453013760,
  1342481311179117312, 1395824621228747008, 1452649785861249792, 1515436189503360768,
  1581653349675835392, 1655116693683633920, 1732054768391810560, 1815687993968002048,
  1902754355004861696, 1997183088470692096, 2095001979390284288, 2200353930028477952,
  2309013513885666816, 2426622254637440000, 2547515599647579136, 2676719615650729984,
  2809014957123942912, 2950615802540644864, 3095092139600446976, 3248463951868704768,
  3404313555324641792, 3571809404530345984, 3741492422370225664, 3920244973999634944,
  4100465883384793088, 4291114974996062208, 4482442525558699520, 4682197827725489152,
  4881481970388491264, 5091478666603738112, 5299818022004262912, 5514845857746423808,
  5726566203499101184, 5946957996509273088, 6162333125135309824, 6381573524538483712,
  6593696789320216576, 6814012553489561600, 7025166269198382080, 7236407648943657984,
  7436088521778941952, 7639008709912574976, 7828050445037522944, 8012688089017997312,
  8181074271083495424, 8349826006574704640, 8500132645486923776, 8641487450222553088,
  8762433682451503104, 8879961712053808128, 8975370130426812416, 9058098308793498624,
  9117544747447681024, 9173960169289228288, 9206084191342089216, 9223372036854775808,
  9216241418583873536, 9202375858516970496, 9164130053579871232, 9110549564824860672,
  9033620319203174400, 8951177402451283968, 8846348479891073024, 8727556364074052608,
  8588431341788256256, 8445176041215143936, 8283352172105864192, 8110492140207728640,
  7921832635022790656, 7733662536170114048, 7531734320412259328, 7322636347632675840,
  7102852475296916480, 6885040732412326912, 6658834406960718848, 6429564678895166464,
  6194890998644669440, 5966024784149676032, 5733724407595392000, 5502099495921127424,
  5269637319200702464, 5044675431338199040, 4820486204421617664, 4599962134647342080]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem grhGrid08_check : checkGrid grhTilt08 grhGrid08 = true := by decide +kernel

def grhTilt09 : Tilt := ⟨-28447, 10000, 16424, 10000, 141766, 100000⟩
def grhGrid09 : Array ℤ := #[
  7994543468084361216, 7827656137992570880, 7649033190635395072, 7464403900101743616,
  7270294332397946880, 7076261131813948416, 6874630211816263680, 6669894708322074624,
  6459868400416028672, 6252749653895203840, 6042112103996909568, 5831254714365038592,
  5619000592789856256, 5411923965945709568, 5204940627530925056, 5000322911809733632,
  4797560490631304192, 4602610560176011264, 4410528033684955648, 4222788908606221824,
  4039244390168421376, 3863815933519878656, 3693281760567783424, 3528440788519142912,
  3369381119877604352, 3219112240229933056, 3074963130320456704, 2937242030638646784,
  2806148490971487744, 2683771032051331584, 2568063600225056768, 2459046871769198592,
  2356914218271297536, 2263711597475527424, 2177217218457480192, 2097342950992349952,
  2024202190108682752, 1958933945348705280, 1900155051713509376, 1847792528077338112,
  1801825163649044992, 1763467074248505088, 1731248964177685248, 1705215916979896576,
  1685171950339648768, 1672040171102352384, 1664606403529113344, 1663179345611065600,
  1667270223411530752, 1678434270342559488, 1694878845536678400, 1717254683409470464,
  1744720452557842688, 1778589033098051584, 1817273064665046528, 1861925240618576896,
  1911174900724680192, 1967370948677819648, 2027954261391895040, 2094637336507010048,
  2165450694533026048, 2242688980703273472, 2323724509777786880, 2411052413219894272,
  2501854981713999360, 2600348559234429952, 2702060897875302912, 2810293824919000064,
  2921345843906194432, 3039117624116120576, 3159229258347278336, 3286065524974454784,
  3414741041070036992, 3551358713934787584, 3689362689007491072, 3834184129328316416,
  3979772871271769600, 4132257000391339520, 4284811497967834624, 4444154763460739584,
  4602820008937000960, 4769954106852139008, 4935741497228761088, 5108046277584581632,
  5278101736679304192, 5454651510540621824, 5627976995628220416, 5807182716795184128,
  5982095283243127808, 6164279775016926208, 6341134228691974144, 6522617772422414336,
  6697510861954124800, 6877081576126594048, 7048763869553575936, 7223349962953101312,
  7388641368244116480, 7559495194843314176, 7719737951468632064, 7880576471346593792,
  8029303201927245824, 8179087331122434048, 8315317634474622976, 8449419907197202432,
  8568540054881915904, 8687598524071309312, 8790382062128223232, 8888019010166551552,
  8968207044897166336, 9045013719771891712, 9103396336210214912, 9154060995275905024,
  9185610077489990656, 9214306832662952960, 9223372036854775808, 9222871405348346880,
  9202679903704411136, 9176534367859323904, 9130856698488216576, 9074809140747188224,
  8999914939643991040, 8919757849585380352, 8821547389994468352, 8713280149184989184,
  8588356893616002048, 8458921306235835392, 8314209752841480192, 8161038665851401216]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem grhGrid09_check : checkGrid grhTilt09 grhGrid09 = true := by decide +kernel

def grhTilt10 : Tilt := ⟨-26397, 10000, 0, 1, 116317, 100000⟩
def grhGrid10 : Array ℤ := #[
  9223372036854775808, 9222543714425123840, 9207561093234735104, 9189136160124527616,
  9156689069155238912, 9120586659273575424, 9070741118076813312, 9017668633206573056,
  8951264217150536704, 8882984348758949888, 8801886494844134400, 8717986711513489408,
  8621929925862093824, 8523280282720167936, 8413265351178660864, 8301113519483265024,
  8178486583619411968, 8055630122683228160, 7923217232684187648, 7789528384313435136,
  7647342244811471872, 7504599095946986496, 7354483860155280384, 7204146309026362368,
  7047607664253067264, 6892706454222137344, 6732724200887525376, 6573652275185067008,
  6410701742636973056, 6249777778736454656, 6086144763683807232, 5924606366270061568,
  5761517879854316544, 5602759138473765888, 5443440681055368192, 5287304859210762240,
  5131658963997163520, 4980429245424238592, 4830627312383993856, 4684980473187672064,
  4541654697070992896, 4404123513141863936, 4269630031358436352, 4140051278401467904,
  4014226678943315968, 3894472934691169792, 3779053667583529472, 3669126952953994240,
  3564071080372615168, 3466037607597261824, 3373246048765321216, 3286320399397410304,
  3205014603909667328, 3130582819335373824, 3062042032114189824, 2999603148292905984,
  2943295936709766144, 2894218250974694400, 2851416886744967680, 2814835218764622336,
  2784662190076888576, 2761618698766357504, 2745054506414520832, 2734761293975692288,
  2730987095125459456, 2734761293975692288, 2745054506414519808, 2761618698766356480,
  2784662190076887040, 2814835218764621824, 2851416886744968192, 2894218250974693376,
  2943295936709764608, 2999603148292904448, 3062042032114187776, 3130582819335373824,
  3205014603909667840, 3286320399397410304, 3373246048765319168, 3466037607597262336,
  3564071080372615680, 3669126952953994240, 3779053667583526400, 3894472934691169792,
  4014226678943314944, 4140051278401467392, 4269630031358435840, 4404123513141862400,
  4541654697070989824, 4684980473187670016, 4830627312383990784, 4980429245424237568,
  5131658963997164544, 5287304859210759168, 5443440681055367168, 5602759138473765888,
  5761517879854313472, 5924606366270056448, 6086144763683802112, 6249777778736456704,
  6410701742636974080, 6573652275185068032, 6732724200887526400, 6892706454222134272,
  7047607664253066240, 7204146309026360320, 7354483860155275264, 7504599095946984448,
  7647342244811470848, 7789528384313435136, 7923217232684189696, 8055630122683231232,
  8178486583619415040, 8301113519483266048, 8413265351178654720, 8523280282720164864,
  8621929925862090752, 8717986711513485312, 8801886494844132352, 8882984348758945792,
  8951264217150538752, 9017668633206575104, 9070741118076815360, 9120586659273577472,
  9156689069155232768, 9189136160124527616, 9207561093234739200, 9222543714425123840]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem grhGrid10_check : checkGrid grhTilt10 grhGrid10 = true := by decide +kernel

end BSTransferArith

-- Copied from the verified module Conjectures.Goldbach.LinnikTripleCenteredEnergy (author ranko-sama): the mirrored tilt and its moment bound.
namespace BSTransferArith

open MeasureTheory Finset
open scoped Interval

def tiltNegY (a : Tilt) : Tilt :=
  ⟨a.xNumerator, a.xDenominator, -a.yNumerator, a.yDenominator,
   a.thresholdNumerator, a.thresholdDenominator⟩

theorem potential_tiltNegY_dyadic (a : Tilt) (j : ℕ) (t : ℝ) :
    potential (tiltNegY a) ((2 : ℝ) ^ (j + 1) * t) =
      potential a ((2 : ℝ) ^ (j + 1) * (1 - t)) := by
  unfold potential BSTransferInterp.project Tilt.x Tilt.y tiltNegY
  push_cast
  have harg : 2 * Real.pi * ((2 : ℝ) ^ (j + 1) * (1 - t)) =
      -(2 * Real.pi * ((2 : ℝ) ^ (j + 1) * t)) + ((2 ^ (j + 1) : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_neg, Real.sin_neg]
  ring

theorem grid_exponential_moment_neg (a : Tilt) (h : Array ℤ) (hc : checkGrid a h = true) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (∫ t in (0 : ℝ)..1, Real.exp (∑ j ∈ range n, potential (tiltNegY a) ((2 : ℝ) ^ (j + 1) * t))) ≤
        C * Real.exp ((n : ℝ) * (a.t - 416 / 1000)) := by
  obtain ⟨C, hC, hM⟩ := grid_exponential_moment a h hc
  refine ⟨C, hC, fun n => ?_⟩
  let g : ℝ → ℝ := fun u => Real.exp (∑ j ∈ range n, potential a ((2 : ℝ) ^ (j + 1) * u))
  have hpt : (fun t : ℝ => Real.exp (∑ j ∈ range n, potential (tiltNegY a) ((2 : ℝ) ^ (j + 1) * t))) =
      fun t => g (1 - t) :=
    funext (fun t => congrArg Real.exp (Finset.sum_congr rfl (fun j _ => potential_tiltNegY_dyadic a j t)))
  have heq : (∫ t in (0 : ℝ)..1, g (1 - t)) = ∫ u in (0 : ℝ)..1, g u := by
    have hsub := intervalIntegral.integral_comp_sub_left g (1 : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
    have h10 : (1 : ℝ) - 0 = 1 := by norm_num
    have h11 : (1 : ℝ) - 1 = 0 := by norm_num
    rw [h10, h11] at hsub
    exact hsub
  rw [hpt, heq]
  exact hM n

end BSTransferArith

namespace BShift

open Finset
open scoped ComplexConjugate
open BSTransferArith (Tilt potential tiltNegY)

noncomputable section

/-- Number of exponents in the two bands together. -/
def KK (X : ℕ) : ℕ := Nat.log 2 X / 2

/-- Number of exponents in the lower band. -/
def nA (X : ℕ) : ℕ := Nat.log 2 X / 2 / 2

/-- Number of exponents in the upper band. -/
def nB (X : ℕ) : ℕ := Nat.log 2 X / 2 - Nat.log 2 X / 2 / 2

/-- Denominator bound of the major arcs. -/
def QQ (X : ℕ) : ℕ := Nat.log 2 X ^ 2

/-- Complex dyadic sum with frequencies `2, 4, ..., 2 ^ m`. -/
def dy (m : ℕ) (t : ℝ) : ℂ := ∑ j ∈ Finset.range m, Packet34.ph ((2 : ℝ) ^ (j + 1) * t)

/-- Lower band sum at a real frequency. -/
def GA (X : ℕ) (t : ℝ) : ℂ := dy (nA X) t

/-- Upper band sum at a real frequency. -/
def GB (X : ℕ) (t : ℝ) : ℂ := dy (nB X) ((2 : ℝ) ^ nA X * t)

/-- The real point of a residue class. -/
def pt {M : ℕ} (θ : ZMod M) : ℝ := (θ.val : ℝ) / (M : ℝ)

/-- The minor arc condition at a real point. -/
def minorR (X : ℕ) (t : ℝ) : Prop :=
  ∀ q a : ℕ, 1 ≤ q → q ≤ QQ X → a ≤ q → a.Coprime q →
    (QQ X : ℝ) / ((q : ℝ) * (X : ℝ)) < |t - (a : ℝ) / (q : ℝ)|

/-- Resonant with negative real part. -/
def badR (X : ℕ) (t : ℝ) : Prop :=
  (nA X : ℝ) * (nB X : ℝ) / 2 < ‖GA X t‖ * ‖GB X t‖ ∧ (GA X t * conj (GB X t)).re < 0

open Classical in
/-- The bad residues: minor arc, resonant, negative real part. -/
def BadZ (X M : ℕ) [NeZero M] : Finset (ZMod M) :=
  Finset.univ.filter (fun θ : ZMod M => minorR X (pt θ) ∧ badR X (pt θ))

/-- Index of the dyadic cell of level `KK X` that holds the point of a residue. -/
def cell (X : ℕ) {M : ℕ} (θ : ZMod M) : ℕ := θ.val * 2 ^ KK X / M

/-- Prime sum with logarithmic weights over `[X, X + X / 2)`. -/
def Sw (X : ℕ) (t : ℝ) : ℂ :=
  Packet34.spec (X + X / 2 - 1) Packet34.w t - Packet34.spec (X - 1) Packet34.w t

/-- The tilt with zero direction. -/
def zeroTilt : Tilt := ⟨0, 1, 0, 1, 416, 1000⟩

/-- The certificates: the zero tilt, the ten verified tilts and their mirror images. -/
def certs : List Tilt :=
  [zeroTilt,
   BSTransferArith.grhTilt01, BSTransferArith.grhTilt02, BSTransferArith.grhTilt03,
   BSTransferArith.grhTilt04, BSTransferArith.grhTilt05, BSTransferArith.grhTilt06,
   BSTransferArith.grhTilt07, BSTransferArith.grhTilt08, BSTransferArith.grhTilt09,
   BSTransferArith.grhTilt10,
   tiltNegY BSTransferArith.grhTilt01, tiltNegY BSTransferArith.grhTilt02,
   tiltNegY BSTransferArith.grhTilt03, tiltNegY BSTransferArith.grhTilt04,
   tiltNegY BSTransferArith.grhTilt05, tiltNegY BSTransferArith.grhTilt06,
   tiltNegY BSTransferArith.grhTilt07, tiltNegY BSTransferArith.grhTilt08,
   tiltNegY BSTransferArith.grhTilt09, tiltNegY BSTransferArith.grhTilt10]

/-- Certified exponential rate of a tilt. -/
def lam (c : Tilt) : ℝ := c.t - 416 / 1000

/-- Tilted dyadic sum of length `m`. -/
def psum (c : Tilt) (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, potential c ((2 : ℝ) ^ (j + 1) * t)

/-- Excess of a normalised band sum over the certified rate. -/
def gap (c : Tilt) (z : ℂ) : ℝ := c.x * z.re + c.y * z.im - lam c

/-- Joint tilted sum over the two bands. -/
def jt (a b : Tilt) (X : ℕ) (t : ℝ) : ℝ :=
  psum a (nA X) t + psum b (nB X) ((2 : ℝ) ^ nA X * t)

/-- Threshold of the joint tilted sum on the bad set. -/
def thr (a b : Tilt) (X : ℕ) : ℝ :=
  (nA X : ℝ) * lam a + (nB X : ℝ) * lam b + 9 / 10 * (nA X : ℝ)

open Classical in
/-- Cells of level `KK X` on which some joint tilted sum reaches its threshold. -/
def hitc (X : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ KK X)).filter (fun k => ∃ t ∈ Packet34.J (KK X) k,
    ∃ a ∈ certs, ∃ b ∈ certs, thr a b X ≤ jt a b X t)

open Classical in
/-- Cells of level `l` on which the tilted sum of length `l` reaches `τ`. -/
def hitT (c : Tilt) (l : ℕ) (τ : ℝ) : Finset ℕ :=
  (Finset.range (2 ^ l)).filter (fun k => ∃ t ∈ Packet34.J l k, τ ≤ psum c l t)

open Classical in
/-- Number of reduced numerators of `q` at which one band has a large tilted sum. -/
def cntT (X q : ℕ) : ℕ :=
  ((Finset.range (q + 1)).filter (fun a : ℕ => a.Coprime q ∧ ∃ c ∈ certs,
    ((nA X : ℝ) * (lam c + 1 / 2) - 4 ≤ psum c (nA X) ((a : ℝ) / (q : ℝ))) ∨
    ((nB X : ℝ) * (lam c + 1 / 2) - 4 ≤
      psum c (nB X) ((2 : ℝ) ^ nA X * ((a : ℝ) / (q : ℝ)))))).card

end

end BShift

namespace BShift
open Finset
open scoped ComplexConjugate
open BSTransferArith (Tilt potential tiltNegY)
noncomputable section

theorem sz_add (X : ℕ) : nA X + nB X = KK X := by
  unfold nA nB KK
  omega

theorem sz_le (X : ℕ) : nA X ≤ nB X ∧ nB X ≤ nA X + 1 := by
  unfold nA nB
  omega

theorem sz_pow_le (X : ℕ) (hX : 1 ≤ X) : 4 ^ KK X ≤ X := by
  unfold KK
  have h1 : 2 ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 (by omega)
  have h2 : (4 : ℕ) ^ (Nat.log 2 X / 2) = 2 ^ (2 * (Nat.log 2 X / 2)) := by
    rw [pow_mul]
    norm_num
  rw [h2]
  exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) h1

theorem sz_lt_pow (X : ℕ) : X < 4 ^ (KK X + 1) := by
  unfold KK
  have h1 : X < 2 ^ (Nat.log 2 X).succ := Nat.lt_pow_succ_log_self (by norm_num) X
  have h2 : (4 : ℕ) ^ (Nat.log 2 X / 2 + 1) = 2 ^ (2 * (Nat.log 2 X / 2 + 1)) := by
    rw [pow_mul]
    norm_num
  rw [h2]
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem sz_log_ge (X k : ℕ) (h : 2 ^ k ≤ X) : k ≤ Nat.log 2 X :=
  Nat.le_log_of_pow_le (by norm_num) h

theorem sz_KK_ge (X k : ℕ) (h : 4 ^ k ≤ X) : k ≤ KK X := by
  unfold KK
  have h2 : (2 : ℕ) ^ (2 * k) = 4 ^ k := by
    rw [pow_mul]
    norm_num
  have h3 : 2 * k ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by norm_num) (by rw [h2]; exact h)
  omega

theorem sz_log_real (X : ℕ) (hX : 1 ≤ X) :
    (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
  have h1 : 2 ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 (by omega)
  have h2 : ((2 : ℝ) ^ Nat.log 2 X) ≤ (X : ℝ) := by exact_mod_cast h1
  have h3 : Real.log ((2 : ℝ) ^ Nat.log 2 X) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  exact h3

end
end BShift

namespace BShift
open Finset
open scoped ComplexConjugate
open BSTransferArith (Tilt potential tiltNegY)
noncomputable section

theorem cf_m0 : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (∫ t in (0 : ℝ)..1, Real.exp (psum zeroTilt n t)) ≤ C * Real.exp ((n : ℝ) * lam zeroTilt) := by
  refine ⟨1, one_pos, fun n => ?_⟩
  have hx : zeroTilt.x = 0 := by simp [Tilt.x, zeroTilt]
  have hy : zeroTilt.y = 0 := by simp [Tilt.y, zeroTilt]
  have hl : lam zeroTilt = 0 := by
    unfold lam
    simp only [Tilt.t, zeroTilt]
    norm_num
  have hp : ∀ t : ℝ, psum zeroTilt n t = 0 := by
    intro t
    unfold psum
    apply Finset.sum_eq_zero
    intro j _
    unfold potential BSTransferInterp.project
    rw [hx, hy]
    ring
  simp only [hp, hl, Real.exp_zero, mul_zero, mul_one]
  simp

theorem cf_m1 (a : Tilt) (h : Array ℤ) (hc : BSTransferArith.checkGrid a h = true) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (∫ t in (0 : ℝ)..1, Real.exp (psum a n t)) ≤ C * Real.exp ((n : ℝ) * lam a) :=
  BSTransferArith.grid_exponential_moment a h hc

theorem cf_m2 (a : Tilt) (h : Array ℤ) (hc : BSTransferArith.checkGrid a h = true) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (∫ t in (0 : ℝ)..1, Real.exp (psum (tiltNegY a) n t)) ≤
      C * Real.exp ((n : ℝ) * lam (tiltNegY a)) :=
  BSTransferArith.grid_exponential_moment_neg a h hc

theorem cf_cases (p : Tilt → Prop) (h0 : p zeroTilt)
    (h1 : p BSTransferArith.grhTilt01) (h2 : p BSTransferArith.grhTilt02)
    (h3 : p BSTransferArith.grhTilt03) (h4 : p BSTransferArith.grhTilt04)
    (h5 : p BSTransferArith.grhTilt05) (h6 : p BSTransferArith.grhTilt06)
    (h7 : p BSTransferArith.grhTilt07) (h8 : p BSTransferArith.grhTilt08)
    (h9 : p BSTransferArith.grhTilt09) (h10 : p BSTransferArith.grhTilt10)
    (g1 : p (tiltNegY BSTransferArith.grhTilt01)) (g2 : p (tiltNegY BSTransferArith.grhTilt02))
    (g3 : p (tiltNegY BSTransferArith.grhTilt03)) (g4 : p (tiltNegY BSTransferArith.grhTilt04))
    (g5 : p (tiltNegY BSTransferArith.grhTilt05)) (g6 : p (tiltNegY BSTransferArith.grhTilt06))
    (g7 : p (tiltNegY BSTransferArith.grhTilt07)) (g8 : p (tiltNegY BSTransferArith.grhTilt08))
    (g9 : p (tiltNegY BSTransferArith.grhTilt09)) (g10 : p (tiltNegY BSTransferArith.grhTilt10)) :
    ∀ c ∈ certs, p c := by
  intro c hc
  simp only [certs, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact g1
  · exact g2
  · exact g3
  · exact g4
  · exact g5
  · exact g6
  · exact g7
  · exact g8
  · exact g9
  · exact g10

theorem cf_moment : ∀ c ∈ certs, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (∫ t in (0 : ℝ)..1, Real.exp (psum c n t)) ≤ C * Real.exp ((n : ℝ) * lam c) :=
  cf_cases _ cf_m0
    (cf_m1 _ _ BSTransferArith.grhGrid01_check) (cf_m1 _ _ BSTransferArith.grhGrid02_check)
    (cf_m1 _ _ BSTransferArith.grhGrid03_check) (cf_m1 _ _ BSTransferArith.grhGrid04_check)
    (cf_m1 _ _ BSTransferArith.grhGrid05_check) (cf_m1 _ _ BSTransferArith.grhGrid06_check)
    (cf_m1 _ _ BSTransferArith.grhGrid07_check) (cf_m1 _ _ BSTransferArith.grhGrid08_check)
    (cf_m1 _ _ BSTransferArith.grhGrid09_check) (cf_m1 _ _ BSTransferArith.grhGrid10_check)
    (cf_m2 _ _ BSTransferArith.grhGrid01_check) (cf_m2 _ _ BSTransferArith.grhGrid02_check)
    (cf_m2 _ _ BSTransferArith.grhGrid03_check) (cf_m2 _ _ BSTransferArith.grhGrid04_check)
    (cf_m2 _ _ BSTransferArith.grhGrid05_check) (cf_m2 _ _ BSTransferArith.grhGrid06_check)
    (cf_m2 _ _ BSTransferArith.grhGrid07_check) (cf_m2 _ _ BSTransferArith.grhGrid08_check)
    (cf_m2 _ _ BSTransferArith.grhGrid09_check) (cf_m2 _ _ BSTransferArith.grhGrid10_check)

theorem cf_norm : ∀ c ∈ certs, c.x ^ 2 + c.y ^ 2 ≤ 16 := by
  apply cf_cases <;>
    norm_num [Tilt.x, Tilt.y, zeroTilt, tiltNegY, BSTransferArith.grhTilt01,
      BSTransferArith.grhTilt02, BSTransferArith.grhTilt03, BSTransferArith.grhTilt04,
      BSTransferArith.grhTilt05, BSTransferArith.grhTilt06, BSTransferArith.grhTilt07,
      BSTransferArith.grhTilt08, BSTransferArith.grhTilt09, BSTransferArith.grhTilt10]

theorem cf_lam : ∀ c ∈ certs, 0 ≤ lam c ∧ lam c ≤ 2 := by
  apply cf_cases <;>
    norm_num [lam, Tilt.t, zeroTilt, tiltNegY, BSTransferArith.grhTilt01,
      BSTransferArith.grhTilt02, BSTransferArith.grhTilt03, BSTransferArith.grhTilt04,
      BSTransferArith.grhTilt05, BSTransferArith.grhTilt06, BSTransferArith.grhTilt07,
      BSTransferArith.grhTilt08, BSTransferArith.grhTilt09, BSTransferArith.grhTilt10]

theorem cf_cs (x y c s : ℝ) (h : x ^ 2 + y ^ 2 ≤ 16) (hcs : c ^ 2 + s ^ 2 ≤ 1) :
    |x * c + y * s| ≤ 4 := by
  have h1 : (x * c + y * s) ^ 2 ≤ 16 := by
    have h2 : (x * c + y * s) ^ 2 + (x * s - y * c) ^ 2 = (x ^ 2 + y ^ 2) * (c ^ 2 + s ^ 2) := by
      ring
    have h3 : (x ^ 2 + y ^ 2) * (c ^ 2 + s ^ 2) ≤ 16 * 1 :=
      mul_le_mul h hcs (by positivity) (by norm_num)
    nlinarith [sq_nonneg (x * s - y * c)]
  have h4 : (x * c + y * s) ^ 2 ≤ 4 ^ 2 := by norm_num; exact h1
  exact abs_le.mpr (abs_le_of_sq_le_sq' h4 (by norm_num))

theorem cf_pot_abs : ∀ c ∈ certs, ∀ t : ℝ, |potential c t| ≤ 4 := by
  intro c hc t
  unfold potential BSTransferInterp.project
  exact cf_cs _ _ _ _ (cf_norm c hc) (by
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    linarith)

theorem cf_cs2 (x y dc ds d : ℝ) (h : x ^ 2 + y ^ 2 ≤ 16) (hd : dc ^ 2 + ds ^ 2 ≤ d ^ 2) :
    |x * dc + y * ds| ≤ 4 * |d| := by
  have h1 : (x * dc + y * ds) ^ 2 ≤ (4 * |d|) ^ 2 := by
    have h2 : (x * dc + y * ds) ^ 2 + (x * ds - y * dc) ^ 2 =
        (x ^ 2 + y ^ 2) * (dc ^ 2 + ds ^ 2) := by ring
    have h3 : (x ^ 2 + y ^ 2) * (dc ^ 2 + ds ^ 2) ≤ 16 * d ^ 2 :=
      mul_le_mul h hd (by positivity) (by norm_num)
    have h4 : (4 * |d|) ^ 2 = 16 * d ^ 2 := by
      rw [mul_pow, sq_abs]
      norm_num
    nlinarith [sq_nonneg (x * ds - y * dc)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' h1 (by positivity))

theorem cf_chord (u v : ℝ) :
    (Real.cos u - Real.cos v) ^ 2 + (Real.sin u - Real.sin v) ^ 2 ≤ (u - v) ^ 2 := by
  have h1 : (Real.cos u - Real.cos v) ^ 2 + (Real.sin u - Real.sin v) ^ 2 =
      2 - 2 * Real.cos (u - v) := by
    rw [Real.cos_sub]
    have hu := Real.sin_sq_add_cos_sq u
    have hv := Real.sin_sq_add_cos_sq v
    nlinarith
  have h2 := Real.one_sub_sq_div_two_le_cos (x := u - v)
  linarith

theorem cf_pot_lip : ∀ c ∈ certs, ∀ s t : ℝ,
    |potential c s - potential c t| ≤ 8 * Real.pi * |s - t| := by
  intro c hc s t
  unfold potential BSTransferInterp.project
  have h1 : c.x * Real.cos (2 * Real.pi * s) + c.y * Real.sin (2 * Real.pi * s) -
      (c.x * Real.cos (2 * Real.pi * t) + c.y * Real.sin (2 * Real.pi * t)) =
      c.x * (Real.cos (2 * Real.pi * s) - Real.cos (2 * Real.pi * t)) +
        c.y * (Real.sin (2 * Real.pi * s) - Real.sin (2 * Real.pi * t)) := by ring
  rw [h1]
  have h2 := cf_cs2 c.x c.y _ _ _ (cf_norm c hc) (cf_chord (2 * Real.pi * s) (2 * Real.pi * t))
  have h3 : |2 * Real.pi * s - 2 * Real.pi * t| = 2 * Real.pi * |s - t| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  rw [h3] at h2
  linarith

theorem cf_pot_periodic (c : Tilt) (t : ℝ) (k : ℤ) :
    potential c (t + (k : ℝ)) = potential c t := by
  have h := (BSTransferArith.potential_periodic c).int_mul k t
  simpa using h

theorem cf_pot_continuous (c : Tilt) : Continuous (potential c) :=
  BSTransferArith.potential_continuous c

theorem cf_psum_eq (c : Tilt) (m : ℕ) (t : ℝ) :
    psum c m t = c.x * (dy m t).re + c.y * (dy m t).im := by
  unfold psum dy
  rw [Complex.re_sum, Complex.im_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold potential BSTransferInterp.project Packet34.ph
  rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem cf_psum_continuous (c : Tilt) (m : ℕ) : Continuous (psum c m) := by
  unfold psum
  exact continuous_finsetSum _ (fun j _ =>
    (BSTransferArith.potential_continuous c).comp (continuous_const.mul continuous_id))

theorem cf_dy_norm (m : ℕ) (t : ℝ) : ‖dy m t‖ ≤ (m : ℝ) := by
  unfold dy
  calc ‖∑ j ∈ Finset.range m, Packet34.ph ((2 : ℝ) ^ (j + 1) * t)‖
      ≤ ∑ j ∈ Finset.range m, ‖Packet34.ph ((2 : ℝ) ^ (j + 1) * t)‖ := norm_sum_le _ _
    _ = ∑ j ∈ Finset.range m, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro j _
        unfold Packet34.ph
        exact Complex.norm_exp_ofReal_mul_I _
    _ = (m : ℝ) := by simp

theorem cf_zero_mem : zeroTilt ∈ certs := by
  simp [certs]

theorem cf_card : certs.length = 21 := rfl

end
end BShift

namespace BShift
open Finset
open scoped ComplexConjugate
open BSTransferArith (Tilt potential tiltNegY)
noncomputable section

/-- The modulus as a positive real number. -/
theorem br_M_pos (M : ℕ) [NeZero M] : (0 : ℝ) < (M : ℝ) := by
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)

/-- A sum over an interval of exponents as a sum over a range. -/
theorem br_sum_Icc (f : ℕ → ℂ) (lo hi : ℕ) :
    ∑ e ∈ Finset.Icc lo hi, f e = ∑ j ∈ Finset.range (hi + 1 - lo), f (lo + j) := by
  refine Finset.sum_nbij' (fun e => e - lo) (fun j => lo + j) ?_ ?_ ?_ ?_ ?_
  · intro e he
    have h := Finset.mem_Icc.mp he
    exact Finset.mem_range.mpr (by omega)
  · intro j hj
    have h := Finset.mem_range.mp hj
    exact Finset.mem_Icc.mpr (by omega)
  · intro e he
    have h := Finset.mem_Icc.mp he
    show lo + (e - lo) = e
    omega
  · intro j hj
    show lo + j - lo = j
    omega
  · intro e he
    have h := Finset.mem_Icc.mp he
    show f e = f (lo + (e - lo))
    congr 1
    omega

/-- The band sum at the opposite residue is the conjugate. -/
theorem br_Gf_neg {M : ℕ} [NeZero M] (E : Finset ℕ) (θ : ZMod M) :
    T62.Gf E (-θ) = conj (T62.Gf E θ) := by
  unfold T62.Gf
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [T62.conj_psi]
  congr 1
  ring

theorem br_pt_lt {M : ℕ} [NeZero M] (θ : ZMod M) : 0 ≤ pt θ ∧ pt θ < 1 := by
  have hM : (0 : ℝ) < (M : ℝ) := br_M_pos M
  have hv : (θ.val : ℝ) < (M : ℝ) := by exact_mod_cast ZMod.val_lt θ
  unfold pt
  refine ⟨div_nonneg (Nat.cast_nonneg _) hM.le, ?_⟩
  rw [div_lt_one hM]
  exact hv

theorem br_pt_inj {M : ℕ} [NeZero M] (θ θ' : ZMod M) (h : pt θ = pt θ') : θ = θ' := by
  have hM : (0 : ℝ) < (M : ℝ) := br_M_pos M
  unfold pt at h
  have h2 : (θ.val : ℝ) = (θ'.val : ℝ) := (div_left_inj₀ hM.ne').mp h
  have h3 : θ.val = θ'.val := by exact_mod_cast h2
  exact ZMod.val_injective M h3

theorem br_cell {M : ℕ} [NeZero M] (X : ℕ) (θ : ZMod M) :
    cell X θ < 2 ^ KK X ∧ pt θ ∈ Packet34.J (KK X) (cell X θ) := by
  have hM0 : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hM : (0 : ℝ) < (M : ℝ) := br_M_pos M
  have hv : θ.val < M := ZMod.val_lt θ
  have hp0 : 0 < 2 ^ KK X := Nat.pos_of_ne_zero (by positivity)
  have hp : (0 : ℝ) < (2 : ℝ) ^ KK X := by positivity
  have h1 : cell X θ * M ≤ θ.val * 2 ^ KK X := Nat.div_mul_le_self _ _
  have h2 : θ.val * 2 ^ KK X < cell X θ * M + M := Nat.lt_div_mul_add hM0
  have h1r : (cell X θ : ℝ) * (M : ℝ) ≤ (θ.val : ℝ) * (2 : ℝ) ^ KK X := by exact_mod_cast h1
  have h2r : (θ.val : ℝ) * (2 : ℝ) ^ KK X < (cell X θ : ℝ) * (M : ℝ) + (M : ℝ) := by
    exact_mod_cast h2
  refine ⟨?_, ?_⟩
  · unfold cell
    rw [Nat.div_lt_iff_lt_mul hM0]
    calc θ.val * 2 ^ KK X < M * 2 ^ KK X := mul_lt_mul_of_pos_right hv hp0
      _ = 2 ^ KK X * M := Nat.mul_comm _ _
  · rw [Packet34.mem_J]
    unfold pt
    constructor
    · rw [div_le_div_iff₀ hp hM]
      exact h1r
    · rw [div_le_div_iff₀ hM hp]
      linarith

theorem br_char {M : ℕ} [NeZero M] (m : ℕ) (θ : ZMod M) :
    ZMod.stdAddChar ((m : ZMod M) * θ) = Packet34.ph ((m : ℝ) * pt θ) := by
  rw [T62.psi_mul_val]
  unfold pt
  rw [mul_div_assoc]
  rfl

theorem br_Gf_lo {M : ℕ} [NeZero M] (X : ℕ) (θ : ZMod M) :
    T62.Gf (Finset.Icc 1 (Nat.log 2 X / 2 / 2)) θ = GA X (pt θ) := by
  unfold T62.Gf GA dy nA
  rw [br_sum_Icc]
  have hn : Nat.log 2 X / 2 / 2 + 1 - 1 = Nat.log 2 X / 2 / 2 := by omega
  rw [hn]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [br_char]
  congr 1
  push_cast
  ring

theorem br_Gf_hi {M : ℕ} [NeZero M] (X : ℕ) (θ : ZMod M) :
    T62.Gf (Finset.Icc (Nat.log 2 X / 2 / 2 + 1) (Nat.log 2 X / 2)) θ = GB X (pt θ) := by
  unfold T62.Gf GB dy nB nA
  rw [br_sum_Icc]
  have hn : Nat.log 2 X / 2 + 1 - (Nat.log 2 X / 2 / 2 + 1) =
      Nat.log 2 X / 2 - Nat.log 2 X / 2 / 2 := by omega
  rw [hn]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [br_char]
  congr 1
  push_cast
  ring

theorem br_res {M : ℕ} [NeZero M] (X : ℕ) (θ : ZMod M)
    (h : ((Finset.Icc 1 (Nat.log 2 X / 2 / 2)).card : ℝ) *
        ((Finset.Icc (Nat.log 2 X / 2 / 2 + 1) (Nat.log 2 X / 2)).card : ℝ) / 2 <
      ‖T62.Gf (Finset.Icc 1 (Nat.log 2 X / 2 / 2)) θ‖ *
        ‖T62.Gf (Finset.Icc (Nat.log 2 X / 2 / 2 + 1) (Nat.log 2 X / 2)) (-θ)‖) :
    (nA X : ℝ) * (nB X : ℝ) / 2 < ‖GA X (pt θ)‖ * ‖GB X (pt θ)‖ := by
  have hA : (Finset.Icc 1 (Nat.log 2 X / 2 / 2)).card = nA X := by
    rw [Nat.card_Icc]
    unfold nA
    omega
  have hB : (Finset.Icc (Nat.log 2 X / 2 / 2 + 1) (Nat.log 2 X / 2)).card = nB X := by
    rw [Nat.card_Icc]
    unfold nB
    omega
  rw [hA, hB, br_Gf_neg, Complex.norm_conj, br_Gf_lo, br_Gf_hi] at h
  exact h

theorem br_minor {M : ℕ} [NeZero M] (X : ℕ) (hX : 1 ≤ X) (θ : ZMod M)
    (h : ¬ ∃ (q : Fin (Nat.log 2 X ^ 2 + 1)) (a : Fin (Nat.log 2 X ^ 2 + 1)),
      0 < (q : ℕ) ∧ (a : ℕ) ≤ (q : ℕ) ∧ (a : ℕ).Coprime (q : ℕ) ∧
      X * ((q : ℕ) * θ.val - (a : ℕ) * M) ≤ Nat.log 2 X ^ 2 * M ∧
      X * ((a : ℕ) * M - (q : ℕ) * θ.val) ≤ Nat.log 2 X ^ 2 * M) :
    minorR X (pt θ) := by
  intro q a hq hqQ ha hcop
  by_contra hlt
  have hle : |pt θ - (a : ℝ) / (q : ℝ)| ≤ (QQ X : ℝ) / ((q : ℝ) * (X : ℝ)) := not_lt.mp hlt
  have hQ : QQ X = Nat.log 2 X ^ 2 := rfl
  have hM : (0 : ℝ) < (M : ℝ) := br_M_pos M
  have hXr : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hM' : (M : ℝ) ≠ 0 := hM.ne'
  have hq' : (q : ℝ) ≠ 0 := hqr.ne'
  -- the distance in integers
  have key : |(q : ℝ) * (θ.val : ℝ) - (a : ℝ) * (M : ℝ)| * (X : ℝ) ≤
      ((Nat.log 2 X ^ 2 : ℕ) : ℝ) * (M : ℝ) := by
    have e2 : pt θ - (a : ℝ) / (q : ℝ) =
        ((q : ℝ) * (θ.val : ℝ) - (a : ℝ) * (M : ℝ)) / ((q : ℝ) * (M : ℝ)) := by
      unfold pt
      field_simp
    rw [e2, abs_div, abs_of_pos (mul_pos hqr hM), hQ,
      div_le_div_iff₀ (mul_pos hqr hM) (mul_pos hqr hXr)] at hle
    have h3 : (q : ℝ) * (|(q : ℝ) * (θ.val : ℝ) - (a : ℝ) * (M : ℝ)| * (X : ℝ)) ≤
        (q : ℝ) * (((Nat.log 2 X ^ 2 : ℕ) : ℝ) * (M : ℝ)) := by
      calc (q : ℝ) * (|(q : ℝ) * (θ.val : ℝ) - (a : ℝ) * (M : ℝ)| * (X : ℝ)) =
            |(q : ℝ) * (θ.val : ℝ) - (a : ℝ) * (M : ℝ)| * ((q : ℝ) * (X : ℝ)) := by ring
        _ ≤ ((Nat.log 2 X ^ 2 : ℕ) : ℝ) * ((q : ℝ) * (M : ℝ)) := hle
        _ = (q : ℝ) * (((Nat.log 2 X ^ 2 : ℕ) : ℝ) * (M : ℝ)) := by ring
    exact le_of_mul_le_mul_left h3 hqr
  apply h
  have hqQ' : q < Nat.log 2 X ^ 2 + 1 := by
    rw [hQ] at hqQ
    omega
  have haQ' : a < Nat.log 2 X ^ 2 + 1 := by omega
  refine ⟨⟨q, hqQ'⟩, ⟨a, haQ'⟩, hq, ha, hcop, ?_, ?_⟩
  · show X * (q * θ.val - a * M) ≤ Nat.log 2 X ^ 2 * M
    rcases le_total (a * M) (q * θ.val) with hc | hc
    · have e : ((q * θ.val - a * M : ℕ) : ℝ) =
          (q : ℝ) * (θ.val : ℝ) - (a : ℝ) * (M : ℝ) := by
        rw [Nat.cast_sub hc]
        push_cast
        ring
      have hnn : (0 : ℝ) ≤ (q : ℝ) * (θ.val : ℝ) - (a : ℝ) * (M : ℝ) := by
        rw [← e]
        exact Nat.cast_nonneg _
      rw [abs_of_nonneg hnn] at key
      have hr : ((X * (q * θ.val - a * M) : ℕ) : ℝ) ≤ ((Nat.log 2 X ^ 2 * M : ℕ) : ℝ) := by
        rw [Nat.cast_mul, e, Nat.cast_mul]
        linarith
      exact Nat.cast_le.mp hr
    · rw [Nat.sub_eq_zero_of_le hc, Nat.mul_zero]
      exact Nat.zero_le _
  · show X * (a * M - q * θ.val) ≤ Nat.log 2 X ^ 2 * M
    rcases le_total (q * θ.val) (a * M) with hc | hc
    · have e : ((a * M - q * θ.val : ℕ) : ℝ) =
          (a : ℝ) * (M : ℝ) - (q : ℝ) * (θ.val : ℝ) := by
        rw [Nat.cast_sub hc]
        push_cast
        ring
      have hnn : (0 : ℝ) ≤ (a : ℝ) * (M : ℝ) - (q : ℝ) * (θ.val : ℝ) := by
        rw [← e]
        exact Nat.cast_nonneg _
      rw [abs_of_nonpos (by linarith)] at key
      have hr : ((X * (a * M - q * θ.val) : ℕ) : ℝ) ≤ ((Nat.log 2 X ^ 2 * M : ℕ) : ℝ) := by
        rw [Nat.cast_mul, e, Nat.cast_mul]
        linarith
      exact Nat.cast_le.mp hr
    · rw [Nat.sub_eq_zero_of_le hc, Nat.mul_zero]
      exact Nat.zero_le _

end
end BShift

namespace BShift
open Finset
open scoped ComplexConjugate
open BSTransferArith (Tilt potential tiltNegY)
noncomputable section

/-- The logarithm of three halves is at most five twelfths. -/
theorem ws_log32 : Real.log (3 / 2 : ℝ) ≤ 5 / 12 := by
  have h := Real.quadratic_le_exp_of_nonneg (x := (5 / 12 : ℝ)) (by norm_num)
  have h2 : (3 / 2 : ℝ) ≤ 1 + 5 / 12 + (5 / 12 : ℝ) ^ 2 / 2 := by norm_num
  rw [Real.log_le_iff_le_exp (by norm_num)]
  linarith

/-- Square of a difference against the two squares with weights five and five quarters. -/
theorem ws_sq (u v : ℂ) : ‖u - v‖ ^ 2 ≤ 5 * ‖u‖ ^ 2 + 5 / 4 * ‖v‖ ^ 2 := by
  have h1 : ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
  have h2 : ‖u - v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : 0 ≤ (2 * ‖u‖ - ‖v‖ / 2) ^ 2 := sq_nonneg _
  nlinarith [h2, h3]

/-- The coefficient of the remainder at an integer of the window. -/
theorem ws_coef (X p : ℕ) (hX : 16 ≤ X) (hp1 : X ≤ p) (hp2 : p < X + X / 2) :
    0 ≤ (Real.log (p : ℝ) - Real.log (X : ℝ)) / Real.log (X : ℝ) ∧
      (Real.log (p : ℝ) - Real.log (X : ℝ)) / Real.log (X : ℝ) ≤
        5 / 12 / Real.log (X : ℝ) := by
  have hXr : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hl : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hXp : (X : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
  have h1 : Real.log (X : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log hXr hXp
  have hp3 : (p : ℝ) ≤ 3 / 2 * (X : ℝ) := by
    have h : 2 * p ≤ 3 * X := by omega
    have h' : (2 : ℝ) * (p : ℝ) ≤ 3 * (X : ℝ) := by exact_mod_cast h
    linarith
  have hpr : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le hXr hXp
  have h2 : Real.log (p : ℝ) ≤ Real.log (3 / 2 * (X : ℝ)) := Real.log_le_log hpr hp3
  rw [Real.log_mul (by norm_num) hXr.ne'] at h2
  have h3 := ws_log32
  constructor
  · exact div_nonneg (by linarith) hl.le
  · exact div_le_div_of_nonneg_right (by linarith) hl.le

/-- The weighted sum over the window in terms of the primes of the window. -/
theorem ws_Sw_eq (X : ℕ) (hX : 1 ≤ X) (t : ℝ) :
    Sw X t = ∑ p ∈ (Finset.Ico X (X + X / 2)).filter Nat.Prime,
      ((Real.log (p : ℝ) : ℝ) : ℂ) * Packet34.ph ((p : ℝ) * t) := by
  unfold Sw Packet34.spec
  have h1 : X + X / 2 - 1 + 1 = X + X / 2 := by omega
  have h2 : X - 1 + 1 = X := by omega
  rw [h1, h2, ← Finset.sum_Ico_eq_sub _ (by omega : X ≤ X + X / 2), Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold Packet34.w
  split_ifs with hk
  · rfl
  · rw [Complex.ofReal_zero, zero_mul]

/-- The unweighted prime sum is the weighted one divided by the logarithm minus a remainder. -/
theorem ws_decomp (X : ℕ) (hX : 16 ≤ X) {M : ℕ} [NeZero M] (θ : ZMod M) :
    T62.Sf ((Finset.Ico X (X + X / 2)).filter Nat.Prime) θ =
      ((1 / Real.log (X : ℝ) : ℝ) : ℂ) * Sw X (pt θ) -
        ∑ p ∈ (Finset.Ico X (X + X / 2)).filter Nat.Prime,
          (((Real.log (p : ℝ) - Real.log (X : ℝ)) / Real.log (X : ℝ) : ℝ) : ℂ) *
            ZMod.stdAddChar ((p : ZMod M) * θ) := by
  have hl : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  rw [ws_Sw_eq X (by omega), Finset.mul_sum, ← Finset.sum_sub_distrib]
  unfold T62.Sf
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← br_char]
  have hr : 1 / Real.log (X : ℝ) * Real.log (p : ℝ) -
      (Real.log (p : ℝ) - Real.log (X : ℝ)) / Real.log (X : ℝ) = 1 := by
    field_simp
    ring
  have hc : ((1 / Real.log (X : ℝ) : ℝ) : ℂ) * ((Real.log (p : ℝ) : ℝ) : ℂ) -
      (((Real.log (p : ℝ) - Real.log (X : ℝ)) / Real.log (X : ℝ) : ℝ) : ℂ) = 1 := by
    exact_mod_cast hr
  linear_combination (-(ZMod.stdAddChar ((p : ZMod M) * θ))) * hc

/-- Mean square of the remainder over all residues. -/
theorem ws_rem (X : ℕ) (hX : 16 ≤ X) {M : ℕ} [NeZero M] (hM : M = 4 * (X + 1))
    (T : Finset (ZMod M)) :
    ∑ θ ∈ T, ‖∑ p ∈ (Finset.Ico X (X + X / 2)).filter Nat.Prime,
        (((Real.log (p : ℝ) - Real.log (X : ℝ)) / Real.log (X : ℝ) : ℝ) : ℂ) *
          ZMod.stdAddChar ((p : ZMod M) * θ)‖ ^ 2 ≤
      (M : ℝ) * ((X : ℝ) / 2 * ((5 / 12) ^ 2 / Real.log (X : ℝ) ^ 2)) := by
  have hl : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hMr : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
  have hmem : ∀ p ∈ (Finset.Ico X (X + X / 2)).filter Nat.Prime, X ≤ p ∧ p < X + X / 2 := by
    intro p hp
    exact Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
  have hinj : Set.InjOn (fun p : ℕ => (p : ZMod M))
      (((Finset.Ico X (X + X / 2)).filter Nat.Prime : Finset ℕ) : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < M := by
      have h := hmem a (Finset.mem_coe.mp ha)
      omega
    have hb' : b < M := by
      have h := hmem b (Finset.mem_coe.mp hb)
      omega
    have h := congrArg ZMod.val hab
    simp only [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at h
    exact h
  have hpar : ∑ θ : ZMod M, ‖∑ p ∈ (Finset.Ico X (X + X / 2)).filter Nat.Prime,
        (((Real.log (p : ℝ) - Real.log (X : ℝ)) / Real.log (X : ℝ) : ℝ) : ℂ) *
          ZMod.stdAddChar ((p : ZMod M) * θ)‖ ^ 2 =
      (M : ℝ) * ∑ p ∈ (Finset.Ico X (X + X / 2)).filter Nat.Prime,
        ‖(((Real.log (p : ℝ) - Real.log (X : ℝ)) / Real.log (X : ℝ) : ℝ) : ℂ)‖ ^ 2 :=
    T62.parseval ((Finset.Ico X (X + X / 2)).filter Nat.Prime) (fun p : ℕ => (p : ZMod M)) hinj
      (fun p : ℕ => (((Real.log (p : ℝ) - Real.log (X : ℝ)) / Real.log (X : ℝ) : ℝ) : ℂ))
  have hterm : ∀ p ∈ (Finset.Ico X (X + X / 2)).filter Nat.Prime,
      ‖(((Real.log (p : ℝ) - Real.log (X : ℝ)) / Real.log (X : ℝ) : ℝ) : ℂ)‖ ^ 2 ≤
        (5 / 12) ^ 2 / Real.log (X : ℝ) ^ 2 := by
    intro p hp
    have h := ws_coef X p hX (hmem p hp).1 (hmem p hp).2
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h.1, ← div_pow]
    exact pow_le_pow_left₀ h.1 h.2 2
  have hcard : (((Finset.Ico X (X + X / 2)).filter Nat.Prime).card : ℝ) ≤ (X : ℝ) / 2 := by
    have h1 : ((Finset.Ico X (X + X / 2)).filter Nat.Prime).card ≤ X / 2 := by
      have h := Finset.card_filter_le (Finset.Ico X (X + X / 2)) Nat.Prime
      rw [Nat.card_Ico] at h
      omega
    have h2 : (((Finset.Ico X (X + X / 2)).filter Nat.Prime).card : ℝ) ≤ ((X / 2 : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h3 : ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) / 2 := by
      have h := Nat.cast_div_le (α := ℝ) (m := X) (n := 2)
      exact_mod_cast h
    linarith
  have hq : (0 : ℝ) ≤ (5 / 12) ^ 2 / Real.log (X : ℝ) ^ 2 := by positivity
  calc ∑ θ ∈ T, ‖∑ p ∈ (Finset.Ico X (X + X / 2)).filter Nat.Prime,
        (((Real.log (p : ℝ) - Real.log (X : ℝ)) / Real.log (X : ℝ) : ℝ) : ℂ) *
          ZMod.stdAddChar ((p : ZMod M) * θ)‖ ^ 2
      ≤ ∑ θ : ZMod M, ‖∑ p ∈ (Finset.Ico X (X + X / 2)).filter Nat.Prime,
        (((Real.log (p : ℝ) - Real.log (X : ℝ)) / Real.log (X : ℝ) : ℝ) : ℂ) *
          ZMod.stdAddChar ((p : ZMod M) * θ)‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
          (fun _ _ _ => by positivity)
    _ = (M : ℝ) * ∑ p ∈ (Finset.Ico X (X + X / 2)).filter Nat.Prime,
        ‖(((Real.log (p : ℝ) - Real.log (X : ℝ)) / Real.log (X : ℝ) : ℝ) : ℂ)‖ ^ 2 := hpar
    _ ≤ (M : ℝ) * ∑ _p ∈ (Finset.Ico X (X + X / 2)).filter Nat.Prime,
        ((5 / 12) ^ 2 / Real.log (X : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hMr
    _ = (M : ℝ) * ((((Finset.Ico X (X + X / 2)).filter Nat.Prime).card : ℝ) *
        ((5 / 12) ^ 2 / Real.log (X : ℝ) ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ) * ((X : ℝ) / 2 * ((5 / 12) ^ 2 / Real.log (X : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hq) hMr

theorem weights_split (X : ℕ) (hX : 16 ≤ X) {M : ℕ} [NeZero M] (hM : M = 4 * (X + 1))
    (T : Finset (ZMod M)) :
    ∑ θ ∈ T, ‖T62.Sf ((Finset.Ico X (X + X / 2)).filter Nat.Prime) θ‖ ^ 2 ≤
      5 / Real.log (X : ℝ) ^ 2 * ∑ θ ∈ T, ‖Sw X (pt θ)‖ ^ 2 +
        125 / 1152 * ((M : ℝ) * (X : ℝ)) / Real.log (X : ℝ) ^ 2 := by
  have hl : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hpt : ∀ θ ∈ T, ‖T62.Sf ((Finset.Ico X (X + X / 2)).filter Nat.Prime) θ‖ ^ 2 ≤
      5 / Real.log (X : ℝ) ^ 2 * ‖Sw X (pt θ)‖ ^ 2 + 5 / 4 *
        ‖∑ p ∈ (Finset.Ico X (X + X / 2)).filter Nat.Prime,
          (((Real.log (p : ℝ) - Real.log (X : ℝ)) / Real.log (X : ℝ) : ℝ) : ℂ) *
            ZMod.stdAddChar ((p : ZMod M) * θ)‖ ^ 2 := by
    intro θ _
    rw [ws_decomp X hX θ]
    have h := ws_sq (((1 / Real.log (X : ℝ) : ℝ) : ℂ) * Sw X (pt θ))
      (∑ p ∈ (Finset.Ico X (X + X / 2)).filter Nat.Prime,
        (((Real.log (p : ℝ) - Real.log (X : ℝ)) / Real.log (X : ℝ) : ℝ) : ℂ) *
          ZMod.stdAddChar ((p : ZMod M) * θ))
    have hn : ‖((1 / Real.log (X : ℝ) : ℝ) : ℂ) * Sw X (pt θ)‖ ^ 2 =
        1 / Real.log (X : ℝ) ^ 2 * ‖Sw X (pt θ)‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr hl), mul_pow, one_div_pow]
    rw [hn] at h
    have e : 5 * (1 / Real.log (X : ℝ) ^ 2 * ‖Sw X (pt θ)‖ ^ 2) =
        5 / Real.log (X : ℝ) ^ 2 * ‖Sw X (pt θ)‖ ^ 2 := by ring
    rw [e] at h
    exact h
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hrem := ws_rem X hX hM T
  have e : 5 / 4 * ((M : ℝ) * ((X : ℝ) / 2 * ((5 / 12) ^ 2 / Real.log (X : ℝ) ^ 2))) =
      125 / 1152 * ((M : ℝ) * (X : ℝ)) / Real.log (X : ℝ) ^ 2 := by ring
  linarith

end
end BShift

namespace BShift
open Finset
open scoped ComplexConjugate
open BSTransferArith (Tilt potential tiltNegY)
noncomputable section

/-- A line of a cone: a tilt with a scaled slope and a scaled rate. -/
structure CvLine where
  c : Tilt
  k : ℤ
  h : ℤ

/-- A cone between two integer rays, with its lines and its two value tables. -/
structure CvCone where
  p1 : ℤ
  q1 : ℤ
  n1 : ℤ
  p2 : ℤ
  q2 : ℤ
  n2 : ℤ
  lines : List CvLine
  va : List ℤ
  vb : List ℤ

/-- The common scale of slopes and rates. -/
def cvS : ℤ := 1000000

def cvRay (l : CvLine) (p q n : ℤ) : Bool :=
  decide (l.k * (l.c.xDenominator * l.c.yDenominator * n) ≤
    cvS * (l.c.xNumerator * l.c.yDenominator * p + l.c.yNumerator * l.c.xDenominator * q))

def cvLineOK (C : CvCone) (l : CvLine) : Bool :=
  decide (l.c ∈ certs) && decide (0 ≤ l.k) && decide (0 < l.c.xDenominator) &&
  decide (0 < l.c.yDenominator) && decide (0 < l.c.thresholdDenominator) &&
  cvRay l C.p1 C.q1 C.n1 && cvRay l C.p2 C.q2 C.n2 &&
  decide (cvS * (l.c.thresholdNumerator * 1000 - 416 * l.c.thresholdDenominator) ≤
    l.h * (1000 * l.c.thresholdDenominator))

def cvVa (lines : List CvLine) : ℕ → List ℤ → Bool
  | _, [] => true
  | n, a :: as => decide (0 ≤ a) &&
      lines.any (fun l => decide (a ≤ l.k * (n : ℤ) - 100 * l.h)) && cvVa lines (n + 1) as

def cvVb (lines : List CvLine) : ℕ → List ℤ → Bool
  | _, [] => true
  | n, b :: bs => decide (0 ≤ b) &&
      lines.any (fun l => decide (b ≤ 50 * l.k - ((n : ℤ) + 1) * l.h)) && cvVb lines (n + 1) bs

def cvConeOK (C : CvCone) : Bool :=
  decide (0 < C.n1) && decide (0 < C.n2) && decide (C.p1 ^ 2 + C.q1 ^ 2 = C.n1 ^ 2) &&
  decide (C.p2 ^ 2 + C.q2 ^ 2 = C.n2 ^ 2) && decide (0 < C.p1 * C.q2 - C.q1 * C.p2) &&
  C.lines.all (cvLineOK C) && decide (C.va.length = 51) && decide (C.vb.length = 51) &&
  cvVa C.lines 50 C.va && cvVb C.lines 50 C.vb

def cvPos (C D : CvCone) : Bool :=
  decide (0 < C.p1 * D.p1 + C.q1 * D.q1) && decide (0 < C.p1 * D.p2 + C.q1 * D.q2) &&
  decide (0 < C.p2 * D.p1 + C.q2 * D.q1) && decide (0 < C.p2 * D.p2 + C.q2 * D.q2)

def cvPair : ℕ → List ℤ → List ℤ → Bool
  | _, [], _ => true
  | _, _ :: _, [] => true
  | n, a :: as, b :: bs =>
      decide (90 * cvS * ((n : ℤ) + 1) ≤ a * ((n : ℤ) + 1) + 100 * b) &&
      (decide (50 * cvS ≤ a) || decide (((n : ℤ) + 1) * cvS ≤ 2 * b)) && cvPair (n + 1) as bs

def cvPairOK (C D : CvCone) : Bool := cvPos C D || cvPair 50 C.va D.vb

def cvChain : CvCone → List CvCone → Bool
  | _, [] => true
  | C, D :: l => decide (C.p2 = D.p1) && decide (C.q2 = D.q1) && cvChain D l

def cvLast : CvCone → List CvCone → CvCone
  | C, [] => C
  | _, D :: l => cvLast D l

/-! Data of the covering certificate, written by cert/gen_cover.py (do not edit by hand). -/

def cvA0 : CvCone :=
  ⟨1, 0, 1, 1288, 255, 1313,
    [⟨BSTransferArith.grhTilt02, 900000, 301050⟩],
    [14895000, 15795000, 16695000, 17595000, 18495000, 19395000, 20295000, 21195000, 22095000, 22995000, 23895000, 24795000, 25695000, 26595000, 27495000, 28395000, 29295000, 30195000, 31095000, 31995000, 32895000, 33795000, 34695000, 35595000, 36495000, 37395000, 38295000, 39195000, 40095000, 40995000, 41895000, 42795000, 43695000, 44595000, 45495000, 46395000, 47295000, 48195000, 49095000, 49995000, 50895000, 51795000, 52695000, 53595000, 54495000, 55395000, 56295000, 57195000, 58095000, 58995000, 59895000],
    [29646450, 29345400, 29044350, 28743300, 28442250, 28141200, 27840150, 27539100, 27238050, 26937000, 26635950, 26334900, 26033850, 25732800, 25431750, 25130700, 24829650, 24528600, 24227550, 23926500, 23625450, 23324400, 23023350, 22722300, 22421250, 22120200, 21819150, 21518100, 21217050, 20916000, 20614950, 20313900, 20012850, 19711800, 19410750, 19109700, 18808650, 18507600, 18206550, 17905500, 17604450, 17303400, 17002350, 16701300, 16400250, 16099200, 15798150, 15497100, 15196050, 14895000, 14593950]⟩

def cvAt : List CvCone := [
  ⟨1288, 255, 1313, 12, 5, 13,
    [⟨BSTransferArith.grhTilt03, 940569, 318160⟩, ⟨BSTransferArith.grhTilt04, 1022540, 370750⟩, ⟨BSTransferArith.grhTilt05, 1284344, 588010⟩],
    [15212450, 16153019, 17093588, 18034157, 18974726, 19915295, 20855864, 21796433, 22737002, 23677571, 24618140, 25558709, 26499278, 27439847, 28380416, 29390100, 30412640, 31435180, 32457720, 33480260, 34502800, 35525340, 36547880, 37570420, 38592960, 39615500, 40638040, 41660580, 42683120, 43705660, 44728200, 45750740, 46773280, 47799552, 49083896, 50368240, 51652584, 52936928, 54221272, 55505616, 56789960, 58074304, 59358648, 60642992, 61927336, 63211680, 64496024, 65780368, 67064712, 68349056, 69633400],
    [34228690, 33640680, 33052670, 32464660, 31876650, 31288640, 30700630, 30112620, 29524610, 28936600, 28511250, 28140500, 27769750, 27399000, 27028250, 26657500, 26286750, 25916000, 25545250, 25174500, 24803750, 24433000, 24062250, 23691500, 23320750, 22950000, 22579250, 22211970, 21893810, 21575650, 21257490, 20939330, 20621170, 20303010, 19984850, 19666690, 19348530, 19030370, 18712210, 18394050, 18075890, 17757730, 17439570, 17121410, 16803250, 16485090, 16166930, 15848770, 15530610, 15212450, 14894290]⟩,
  ⟨12, 5, 13, 2847, 1904, 3425,
    [⟨BSTransferArith.grhTilt04, 1062733, 370750⟩, ⟨BSTransferArith.grhTilt05, 1429176, 588010⟩, ⟨BSTransferArith.grhTilt06, 2532192, 1515450⟩],
    [16061650, 17124383, 18187116, 19249849, 20312582, 21375315, 22438048, 23500781, 24563514, 25626247, 26949560, 28378736, 29807912, 31237088, 32666264, 34095440, 35524616, 36953792, 38382968, 39812144, 41241320, 42670496, 44099672, 45528848, 46958024, 48387200, 49816376, 51245552, 52674728, 54103904, 55533080, 56962256, 58391432, 59820608, 61249784, 63691320, 66223512, 68755704, 71287896, 73820088, 76352280, 78884472, 81416664, 83948856, 86481048, 89013240, 91545432, 94077624, 96609816, 99142008, 101674200],
    [49321650, 47806200, 46290750, 44775300, 43259850, 41744400, 40228950, 38713500, 37198050, 36178200, 35590190, 35002180, 34414170, 33826160, 33238150, 32650140, 32062130, 31474120, 30886110, 30298100, 29710090, 29122080, 28534070, 27946060, 27358050, 26770040, 26182030, 25594020, 25006010, 24418000, 23829990, 23241980, 22653970, 22065960, 21622900, 21252150, 20881400, 20510650, 20139900, 19769150, 19398400, 19027650, 18656900, 18286150, 17915400, 17544650, 17173900, 16803150, 16432400, 16061650, 15690900]⟩,
  ⟨2847, 1904, 3425, 697, 696, 985,
    [⟨BSTransferArith.grhTilt05, 1516019, 588010⟩, ⟨BSTransferArith.grhTilt06, 3016688, 1515450⟩],
    [16999950, 18515969, 20031988, 21548007, 23064026, 24580045, 26096064, 27612083, 29128102, 30644121, 32160140, 33676159, 35489656, 38506344, 41523032, 44539720, 47556408, 50573096, 53589784, 56606472, 59623160, 62639848, 65656536, 68673224, 71689912, 74706600, 77723288, 80739976, 83756664, 86773352, 89790040, 92806728, 95823416, 98840104, 101856792, 104873480, 107890168, 110906856, 113923544, 116940232, 119956920, 122973608, 125990296, 129006984, 132023672, 135040360, 138057048, 141073736, 144090424, 147107112, 150123800],
    [73546450, 72031000, 70515550, 69000100, 67484650, 65969200, 64453750, 62938300, 61422850, 59907400, 58391950, 56876500, 55361050, 53845600, 52330150, 50814700, 49299250, 47783800, 46268350, 44752900, 43237450, 41722000, 40206550, 38691100, 37175650, 35660200, 34144750, 32629300, 31113850, 29598400, 28172140, 27584130, 26996120, 26408110, 25820100, 25232090, 24644080, 24056070, 23468060, 22880050, 22292040, 21704030, 21116020, 20528010, 19940000, 19351990, 18763980, 18175970, 17587960, 16999950, 16411940]⟩,
  ⟨697, 696, 985, 2403, 3596, 4325,
    [⟨BSTransferArith.grhTilt05, 1515909, 588010⟩, ⟨BSTransferArith.grhTilt06, 3388098, 1515450⟩],
    [17859900, 21247998, 24636096, 28024194, 31412292, 34800390, 38188488, 41576586, 44964684, 48352782, 51740880, 55128978, 58517076, 61905174, 65293272, 68681370, 72069468, 75457566, 78845664, 82233762, 85621860, 89009958, 92398056, 95786154, 99174252, 102562350, 105950448, 109338546, 112726644, 116114742, 119502840, 122890938, 126279036, 129667134, 133055232, 136443330, 139831428, 143219526, 146607624, 149995722, 153383820, 156771918, 160160016, 163548114, 166936212, 170324310, 173712408, 177100506, 180488604, 183876702, 187264800],
    [92116950, 90601500, 89086050, 87570600, 86055150, 84539700, 83024250, 81508800, 79993350, 78477900, 76962450, 75447000, 73931550, 72416100, 70900650, 69385200, 67869750, 66354300, 64838850, 63323400, 61807950, 60292500, 58777050, 57261600, 55746150, 54230700, 52715250, 51199800, 49684350, 48168900, 46653450, 45138000, 43622550, 42107100, 40591650, 39076200, 37560750, 36045300, 34529850, 33014400, 31498950, 29983500, 28468050, 26952600, 25437150, 23921700, 22406250, 20890800, 19375350, 17859900, 16406440]⟩,
  ⟨2403, 3596, 4325, 5, 12, 13,
    [⟨BSTransferArith.grhTilt06, 3632402, 1515450⟩],
    [30075100, 33707502, 37339904, 40972306, 44604708, 48237110, 51869512, 55501914, 59134316, 62766718, 66399120, 70031522, 73663924, 77296326, 80928728, 84561130, 88193532, 91825934, 95458336, 99090738, 102723140, 106355542, 109987944, 113620346, 117252748, 120885150, 124517552, 128149954, 131782356, 135414758, 139047160, 142679562, 146311964, 149944366, 153576768, 157209170, 160841572, 164473974, 168106376, 171738778, 175371180, 179003582, 182635984, 186268386, 189900788, 193533190, 197165592, 200797994, 204430396, 208062798, 211695200],
    [104332150, 102816700, 101301250, 99785800, 98270350, 96754900, 95239450, 93724000, 92208550, 90693100, 89177650, 87662200, 86146750, 84631300, 83115850, 81600400, 80084950, 78569500, 77054050, 75538600, 74023150, 72507700, 70992250, 69476800, 67961350, 66445900, 64930450, 63415000, 61899550, 60384100, 58868650, 57353200, 55837750, 54322300, 52806850, 51291400, 49775950, 48260500, 46745050, 45229600, 43714150, 42198700, 40683250, 39167800, 37652350, 36136900, 34621450, 33106000, 31590550, 30075100, 28559650]⟩,
  ⟨5, 12, 13, 497, 2496, 2545,
    [⟨BSTransferArith.grhTilt06, 3696210, 1515450⟩, ⟨BSTransferArith.grhTilt07, 3563169, 1401000⟩],
    [38058450, 41621619, 45184788, 48747957, 52311126, 55874295, 59437464, 63000633, 66563802, 70126971, 73690140, 77253309, 80816478, 84379647, 87942816, 91505985, 95069154, 98632323, 102195492, 105758661, 109321830, 112884999, 116448168, 120011337, 123574506, 127137675, 130700844, 134264013, 137827182, 141390351, 144953520, 148516689, 152079858, 155643027, 159206196, 162769365, 166332534, 170025270, 173721480, 177417690, 181113900, 184810110, 188506320, 192202530, 195898740, 199594950, 203291160, 206987370, 210683580, 214379790, 218076000],
    [107522550, 106007100, 104491650, 102976200, 101460750, 99945300, 98429850, 96914400, 95499450, 94098450, 92697450, 91296450, 89895450, 88494450, 87093450, 85692450, 84291450, 82890450, 81489450, 80088450, 78687450, 77286450, 75885450, 74484450, 73083450, 71682450, 70281450, 68880450, 67479450, 66078450, 64677450, 63276450, 61875450, 60474450, 59073450, 57672450, 56271450, 54870450, 53469450, 52068450, 50667450, 49266450, 47865450, 46464450, 45063450, 43662450, 42261450, 40860450, 39459450, 38058450, 36657450]⟩,
  ⟨497, 2496, 2545, 0, 1, 1,
    [⟨BSTransferArith.grhTilt07, 3785779, 1401000⟩],
    [49188950, 52974729, 56760508, 60546287, 64332066, 68117845, 71903624, 75689403, 79475182, 83260961, 87046740, 90832519, 94618298, 98404077, 102189856, 105975635, 109761414, 113547193, 117332972, 121118751, 124904530, 128690309, 132476088, 136261867, 140047646, 143833425, 147619204, 151404983, 155190762, 158976541, 162762320, 166548099, 170333878, 174119657, 177905436, 181691215, 185476994, 189262773, 193048552, 196834331, 200620110, 204405889, 208191668, 211977447, 215763226, 219549005, 223334784, 227120563, 230906342, 234692121, 238477900],
    [117837950, 116436950, 115035950, 113634950, 112233950, 110832950, 109431950, 108030950, 106629950, 105228950, 103827950, 102426950, 101025950, 99624950, 98223950, 96822950, 95421950, 94020950, 92619950, 91218950, 89817950, 88416950, 87015950, 85614950, 84213950, 82812950, 81411950, 80010950, 78609950, 77208950, 75807950, 74406950, 73005950, 71604950, 70203950, 68802950, 67401950, 66000950, 64599950, 63198950, 61797950, 60396950, 58995950, 57594950, 56193950, 54792950, 53391950, 51990950, 50589950, 49188950, 47787950]⟩,
  ⟨0, 1, 1, -497, 2496, 2545,
    [⟨BSTransferArith.grhTilt07, 3785779, 1401000⟩],
    [49188950, 52974729, 56760508, 60546287, 64332066, 68117845, 71903624, 75689403, 79475182, 83260961, 87046740, 90832519, 94618298, 98404077, 102189856, 105975635, 109761414, 113547193, 117332972, 121118751, 124904530, 128690309, 132476088, 136261867, 140047646, 143833425, 147619204, 151404983, 155190762, 158976541, 162762320, 166548099, 170333878, 174119657, 177905436, 181691215, 185476994, 189262773, 193048552, 196834331, 200620110, 204405889, 208191668, 211977447, 215763226, 219549005, 223334784, 227120563, 230906342, 234692121, 238477900],
    [117837950, 116436950, 115035950, 113634950, 112233950, 110832950, 109431950, 108030950, 106629950, 105228950, 103827950, 102426950, 101025950, 99624950, 98223950, 96822950, 95421950, 94020950, 92619950, 91218950, 89817950, 88416950, 87015950, 85614950, 84213950, 82812950, 81411950, 80010950, 78609950, 77208950, 75807950, 74406950, 73005950, 71604950, 70203950, 68802950, 67401950, 66000950, 64599950, 63198950, 61797950, 60396950, 58995950, 57594950, 56193950, 54792950, 53391950, 51990950, 50589950, 49188950, 47787950]⟩,
  ⟨-497, 2496, 2545, -5, 12, 13,
    [⟨BSTransferArith.grhTilt08, 3370902, 1186480⟩],
    [49897100, 53268002, 56638904, 60009806, 63380708, 66751610, 70122512, 73493414, 76864316, 80235218, 83606120, 86977022, 90347924, 93718826, 97089728, 100460630, 103831532, 107202434, 110573336, 113944238, 117315140, 120686042, 124056944, 127427846, 130798748, 134169650, 137540552, 140911454, 144282356, 147653258, 151024160, 154395062, 157765964, 161136866, 164507768, 167878670, 171249572, 174620474, 177991376, 181362278, 184733180, 188104082, 191474984, 194845886, 198216788, 201587690, 204958592, 208329494, 211700396, 215071298, 218442200],
    [108034620, 106848140, 105661660, 104475180, 103288700, 102102220, 100915740, 99729260, 98542780, 97356300, 96169820, 94983340, 93796860, 92610380, 91423900, 90237420, 89050940, 87864460, 86677980, 85491500, 84305020, 83118540, 81932060, 80745580, 79559100, 78372620, 77186140, 75999660, 74813180, 73626700, 72440220, 71253740, 70067260, 68880780, 67694300, 66507820, 65321340, 64134860, 62948380, 61761900, 60575420, 59388940, 58202460, 57015980, 55829500, 54643020, 53456540, 52270060, 51083580, 49897100, 48710620]⟩,
  ⟨-5, 12, 13, -2403, 3596, 4325,
    [⟨BSTransferArith.grhTilt08, 3596846, 1186480⟩],
    [61194300, 64791146, 68387992, 71984838, 75581684, 79178530, 82775376, 86372222, 89969068, 93565914, 97162760, 100759606, 104356452, 107953298, 111550144, 115146990, 118743836, 122340682, 125937528, 129534374, 133131220, 136728066, 140324912, 143921758, 147518604, 151115450, 154712296, 158309142, 161905988, 165502834, 169099680, 172696526, 176293372, 179890218, 183487064, 187083910, 190680756, 194277602, 197874448, 201471294, 205068140, 208664986, 212261832, 215858678, 219455524, 223052370, 226649216, 230246062, 233842908, 237439754, 241036600],
    [119331820, 118145340, 116958860, 115772380, 114585900, 113399420, 112212940, 111026460, 109839980, 108653500, 107467020, 106280540, 105094060, 103907580, 102721100, 101534620, 100348140, 99161660, 97975180, 96788700, 95602220, 94415740, 93229260, 92042780, 90856300, 89669820, 88483340, 87296860, 86110380, 84923900, 83737420, 82550940, 81364460, 80177980, 78991500, 77805020, 76618540, 75432060, 74245580, 73059100, 71872620, 70686140, 69499660, 68313180, 67126700, 65940220, 64753740, 63567260, 62380780, 61194300, 60007820]⟩,
  ⟨-2403, 3596, 4325, -697, 696, 985,
    [⟨BSTransferArith.grhTilt08, 3626078, 1186480⟩],
    [62655900, 66281978, 69908056, 73534134, 77160212, 80786290, 84412368, 88038446, 91664524, 95290602, 98916680, 102542758, 106168836, 109794914, 113420992, 117047070, 120673148, 124299226, 127925304, 131551382, 135177460, 138803538, 142429616, 146055694, 149681772, 153307850, 156933928, 160560006, 164186084, 167812162, 171438240, 175064318, 178690396, 182316474, 185942552, 189568630, 193194708, 196820786, 200446864, 204072942, 207699020, 211325098, 214951176, 218577254, 222203332, 225829410, 229455488, 233081566, 236707644, 240333722, 243959800],
    [120793420, 119606940, 118420460, 117233980, 116047500, 114861020, 113674540, 112488060, 111301580, 110115100, 108928620, 107742140, 106555660, 105369180, 104182700, 102996220, 101809740, 100623260, 99436780, 98250300, 97063820, 95877340, 94690860, 93504380, 92317900, 91131420, 89944940, 88758460, 87571980, 86385500, 85199020, 84012540, 82826060, 81639580, 80453100, 79266620, 78080140, 76893660, 75707180, 74520700, 73334220, 72147740, 70961260, 69774780, 68588300, 67401820, 66215340, 65028860, 63842380, 62655900, 61469420]⟩,
  ⟨-697, 696, 985, -2847, 1904, 3425,
    [⟨BSTransferArith.grhTilt08, 3432656, 1186480⟩, ⟨BSTransferArith.grhTilt09, 3173468, 1001660⟩],
    [58507400, 61680868, 64854336, 68027804, 71201272, 74374740, 77548208, 80721676, 83895144, 87068612, 90242080, 93415548, 96589016, 99762484, 102935952, 106109420, 109282888, 112456356, 115629824, 118803292, 121976760, 125150228, 128503232, 131935888, 135368544, 138801200, 142233856, 145666512, 149099168, 152531824, 155964480, 159397136, 162829792, 166262448, 169695104, 173127760, 176560416, 179993072, 183425728, 186858384, 190291040, 193723696, 197156352, 200589008, 204021664, 207454320, 210886976, 214319632, 217752288, 221184944, 224617600],
    [111122320, 109935840, 108749360, 107562880, 106376400, 105189920, 104003440, 102816960, 101630480, 100444000, 99257520, 98071040, 96884560, 95698080, 94511600, 93325120, 92138640, 90952160, 89765680, 88579200, 87555540, 86553880, 85552220, 84550560, 83548900, 82547240, 81545580, 80543920, 79542260, 78540600, 77538940, 76537280, 75535620, 74533960, 73532300, 72530640, 71528980, 70527320, 69525660, 68524000, 67522340, 66520680, 65519020, 64517360, 63515700, 62514040, 61512380, 60510720, 59509060, 58507400, 57505740]⟩,
  ⟨-2847, 1904, 3425, -12, 5, 13,
    [⟨BSTransferArith.grhTilt09, 3257569, 1001660⟩],
    [62712450, 65970019, 69227588, 72485157, 75742726, 79000295, 82257864, 85515433, 88773002, 92030571, 95288140, 98545709, 101803278, 105060847, 108318416, 111575985, 114833554, 118091123, 121348692, 124606261, 127863830, 131121399, 134378968, 137636537, 140894106, 144151675, 147409244, 150666813, 153924382, 157181951, 160439520, 163697089, 166954658, 170212227, 173469796, 176727365, 179984934, 183242503, 186500072, 189757641, 193015210, 196272779, 199530348, 202787917, 206045486, 209303055, 212560624, 215818193, 219075762, 222333331, 225590900],
    [111793790, 110792130, 109790470, 108788810, 107787150, 106785490, 105783830, 104782170, 103780510, 102778850, 101777190, 100775530, 99773870, 98772210, 97770550, 96768890, 95767230, 94765570, 93763910, 92762250, 91760590, 90758930, 89757270, 88755610, 87753950, 86752290, 85750630, 84748970, 83747310, 82745650, 81743990, 80742330, 79740670, 78739010, 77737350, 76735690, 75734030, 74732370, 73730710, 72729050, 71727390, 70725730, 69724070, 68722410, 67720750, 66719090, 65717430, 64715770, 63714110, 62712450, 61710790]⟩,
  ⟨-12, 5, 13, -1288, 255, 1313,
    [⟨BSTransferArith.grhTilt09, 3109509, 1001660⟩],
    [55309450, 58418959, 61528468, 64637977, 67747486, 70856995, 73966504, 77076013, 80185522, 83295031, 86404540, 89514049, 92623558, 95733067, 98842576, 101952085, 105061594, 108171103, 111280612, 114390121, 117499630, 120609139, 123718648, 126828157, 129937666, 133047175, 136156684, 139266193, 142375702, 145485211, 148594720, 151704229, 154813738, 157923247, 161032756, 164142265, 167251774, 170361283, 173470792, 176580301, 179689810, 182799319, 185908828, 189018337, 192127846, 195237355, 198346864, 201456373, 204565882, 207675391, 210784900],
    [104390790, 103389130, 102387470, 101385810, 100384150, 99382490, 98380830, 97379170, 96377510, 95375850, 94374190, 93372530, 92370870, 91369210, 90367550, 89365890, 88364230, 87362570, 86360910, 85359250, 84357590, 83355930, 82354270, 81352610, 80350950, 79349290, 78347630, 77345970, 76344310, 75342650, 74340990, 73339330, 72337670, 71336010, 70334350, 69332690, 68331030, 67329370, 66327710, 65326050, 64324390, 63322730, 62321070, 61319410, 60317750, 59316090, 58314430, 57312770, 56311110, 55309450, 54307790]⟩,
  ⟨-1288, 255, 1313, -1, 0, 1,
    [⟨BSTransferArith.grhTilt09, 2844700, 1001660⟩, ⟨BSTransferArith.grhTilt10, 2589439, 747170⟩],
    [54754950, 57344389, 59933828, 62523267, 65112706, 67702145, 70291584, 72881023, 75470462, 78059901, 80649340, 83238779, 85828218, 88417657, 91007096, 93596535, 96185974, 98775413, 101364852, 103954291, 106543730, 109133169, 111722608, 114312047, 116901486, 119490925, 122080364, 124669803, 127259242, 129848681, 132438120, 135027559, 137616998, 140206437, 142795876, 145385315, 147974754, 150564193, 153153632, 155743071, 158332510, 160921949, 163511388, 166100827, 168690266, 171279705, 173869144, 176458583, 179048022, 181637461, 184304000],
    [91366280, 90619110, 89871940, 89124770, 88377600, 87630430, 86883260, 86136090, 85388920, 84641750, 83894580, 83147410, 82400240, 81653070, 80905900, 80158730, 79411560, 78664390, 77917220, 77170050, 76422880, 75675710, 74928540, 74181370, 73434200, 72687030, 71939860, 71192690, 70445520, 69698350, 68951180, 68204010, 67456840, 66709670, 65962500, 65215330, 64468160, 63720990, 62973820, 62226650, 61479480, 60732310, 59985140, 59237970, 58490800, 57743630, 56996460, 56249290, 55502120, 54754950, 54007780]⟩]

def cvB0 : CvCone :=
  ⟨-1, 0, 1, -1288, -255, 1313,
    [⟨BSTransferArith.grhTilt10, 2589439, 747170⟩, ⟨(tiltNegY BSTransferArith.grhTilt09), 2844700, 1001660⟩],
    [54754950, 57344389, 59933828, 62523267, 65112706, 67702145, 70291584, 72881023, 75470462, 78059901, 80649340, 83238779, 85828218, 88417657, 91007096, 93596535, 96185974, 98775413, 101364852, 103954291, 106543730, 109133169, 111722608, 114312047, 116901486, 119490925, 122080364, 124669803, 127259242, 129848681, 132438120, 135027559, 137616998, 140206437, 142795876, 145385315, 147974754, 150564193, 153153632, 155743071, 158332510, 160921949, 163511388, 166100827, 168690266, 171279705, 173869144, 176458583, 179048022, 181637461, 184304000],
    [91366280, 90619110, 89871940, 89124770, 88377600, 87630430, 86883260, 86136090, 85388920, 84641750, 83894580, 83147410, 82400240, 81653070, 80905900, 80158730, 79411560, 78664390, 77917220, 77170050, 76422880, 75675710, 74928540, 74181370, 73434200, 72687030, 71939860, 71192690, 70445520, 69698350, 68951180, 68204010, 67456840, 66709670, 65962500, 65215330, 64468160, 63720990, 62973820, 62226650, 61479480, 60732310, 59985140, 59237970, 58490800, 57743630, 56996460, 56249290, 55502120, 54754950, 54007780]⟩

def cvBt : List CvCone := [
  ⟨-1288, -255, 1313, -12, -5, 13,
    [⟨(tiltNegY BSTransferArith.grhTilt09), 3109509, 1001660⟩],
    [55309450, 58418959, 61528468, 64637977, 67747486, 70856995, 73966504, 77076013, 80185522, 83295031, 86404540, 89514049, 92623558, 95733067, 98842576, 101952085, 105061594, 108171103, 111280612, 114390121, 117499630, 120609139, 123718648, 126828157, 129937666, 133047175, 136156684, 139266193, 142375702, 145485211, 148594720, 151704229, 154813738, 157923247, 161032756, 164142265, 167251774, 170361283, 173470792, 176580301, 179689810, 182799319, 185908828, 189018337, 192127846, 195237355, 198346864, 201456373, 204565882, 207675391, 210784900],
    [104390790, 103389130, 102387470, 101385810, 100384150, 99382490, 98380830, 97379170, 96377510, 95375850, 94374190, 93372530, 92370870, 91369210, 90367550, 89365890, 88364230, 87362570, 86360910, 85359250, 84357590, 83355930, 82354270, 81352610, 80350950, 79349290, 78347630, 77345970, 76344310, 75342650, 74340990, 73339330, 72337670, 71336010, 70334350, 69332690, 68331030, 67329370, 66327710, 65326050, 64324390, 63322730, 62321070, 61319410, 60317750, 59316090, 58314430, 57312770, 56311110, 55309450, 54307790]⟩,
  ⟨-12, -5, 13, -2847, -1904, 3425,
    [⟨(tiltNegY BSTransferArith.grhTilt09), 3257569, 1001660⟩],
    [62712450, 65970019, 69227588, 72485157, 75742726, 79000295, 82257864, 85515433, 88773002, 92030571, 95288140, 98545709, 101803278, 105060847, 108318416, 111575985, 114833554, 118091123, 121348692, 124606261, 127863830, 131121399, 134378968, 137636537, 140894106, 144151675, 147409244, 150666813, 153924382, 157181951, 160439520, 163697089, 166954658, 170212227, 173469796, 176727365, 179984934, 183242503, 186500072, 189757641, 193015210, 196272779, 199530348, 202787917, 206045486, 209303055, 212560624, 215818193, 219075762, 222333331, 225590900],
    [111793790, 110792130, 109790470, 108788810, 107787150, 106785490, 105783830, 104782170, 103780510, 102778850, 101777190, 100775530, 99773870, 98772210, 97770550, 96768890, 95767230, 94765570, 93763910, 92762250, 91760590, 90758930, 89757270, 88755610, 87753950, 86752290, 85750630, 84748970, 83747310, 82745650, 81743990, 80742330, 79740670, 78739010, 77737350, 76735690, 75734030, 74732370, 73730710, 72729050, 71727390, 70725730, 69724070, 68722410, 67720750, 66719090, 65717430, 64715770, 63714110, 62712450, 61710790]⟩,
  ⟨-2847, -1904, 3425, -697, -696, 985,
    [⟨(tiltNegY BSTransferArith.grhTilt08), 3432656, 1186480⟩, ⟨(tiltNegY BSTransferArith.grhTilt09), 3173468, 1001660⟩],
    [58507400, 61680868, 64854336, 68027804, 71201272, 74374740, 77548208, 80721676, 83895144, 87068612, 90242080, 93415548, 96589016, 99762484, 102935952, 106109420, 109282888, 112456356, 115629824, 118803292, 121976760, 125150228, 128503232, 131935888, 135368544, 138801200, 142233856, 145666512, 149099168, 152531824, 155964480, 159397136, 162829792, 166262448, 169695104, 173127760, 176560416, 179993072, 183425728, 186858384, 190291040, 193723696, 197156352, 200589008, 204021664, 207454320, 210886976, 214319632, 217752288, 221184944, 224617600],
    [111122320, 109935840, 108749360, 107562880, 106376400, 105189920, 104003440, 102816960, 101630480, 100444000, 99257520, 98071040, 96884560, 95698080, 94511600, 93325120, 92138640, 90952160, 89765680, 88579200, 87555540, 86553880, 85552220, 84550560, 83548900, 82547240, 81545580, 80543920, 79542260, 78540600, 77538940, 76537280, 75535620, 74533960, 73532300, 72530640, 71528980, 70527320, 69525660, 68524000, 67522340, 66520680, 65519020, 64517360, 63515700, 62514040, 61512380, 60510720, 59509060, 58507400, 57505740]⟩,
  ⟨-697, -696, 985, -2403, -3596, 4325,
    [⟨(tiltNegY BSTransferArith.grhTilt08), 3626078, 1186480⟩],
    [62655900, 66281978, 69908056, 73534134, 77160212, 80786290, 84412368, 88038446, 91664524, 95290602, 98916680, 102542758, 106168836, 109794914, 113420992, 117047070, 120673148, 124299226, 127925304, 131551382, 135177460, 138803538, 142429616, 146055694, 149681772, 153307850, 156933928, 160560006, 164186084, 167812162, 171438240, 175064318, 178690396, 182316474, 185942552, 189568630, 193194708, 196820786, 200446864, 204072942, 207699020, 211325098, 214951176, 218577254, 222203332, 225829410, 229455488, 233081566, 236707644, 240333722, 243959800],
    [120793420, 119606940, 118420460, 117233980, 116047500, 114861020, 113674540, 112488060, 111301580, 110115100, 108928620, 107742140, 106555660, 105369180, 104182700, 102996220, 101809740, 100623260, 99436780, 98250300, 97063820, 95877340, 94690860, 93504380, 92317900, 91131420, 89944940, 88758460, 87571980, 86385500, 85199020, 84012540, 82826060, 81639580, 80453100, 79266620, 78080140, 76893660, 75707180, 74520700, 73334220, 72147740, 70961260, 69774780, 68588300, 67401820, 66215340, 65028860, 63842380, 62655900, 61469420]⟩,
  ⟨-2403, -3596, 4325, -5, -12, 13,
    [⟨(tiltNegY BSTransferArith.grhTilt08), 3596846, 1186480⟩],
    [61194300, 64791146, 68387992, 71984838, 75581684, 79178530, 82775376, 86372222, 89969068, 93565914, 97162760, 100759606, 104356452, 107953298, 111550144, 115146990, 118743836, 122340682, 125937528, 129534374, 133131220, 136728066, 140324912, 143921758, 147518604, 151115450, 154712296, 158309142, 161905988, 165502834, 169099680, 172696526, 176293372, 179890218, 183487064, 187083910, 190680756, 194277602, 197874448, 201471294, 205068140, 208664986, 212261832, 215858678, 219455524, 223052370, 226649216, 230246062, 233842908, 237439754, 241036600],
    [119331820, 118145340, 116958860, 115772380, 114585900, 113399420, 112212940, 111026460, 109839980, 108653500, 107467020, 106280540, 105094060, 103907580, 102721100, 101534620, 100348140, 99161660, 97975180, 96788700, 95602220, 94415740, 93229260, 92042780, 90856300, 89669820, 88483340, 87296860, 86110380, 84923900, 83737420, 82550940, 81364460, 80177980, 78991500, 77805020, 76618540, 75432060, 74245580, 73059100, 71872620, 70686140, 69499660, 68313180, 67126700, 65940220, 64753740, 63567260, 62380780, 61194300, 60007820]⟩,
  ⟨-5, -12, 13, -497, -2496, 2545,
    [⟨(tiltNegY BSTransferArith.grhTilt08), 3370902, 1186480⟩],
    [49897100, 53268002, 56638904, 60009806, 63380708, 66751610, 70122512, 73493414, 76864316, 80235218, 83606120, 86977022, 90347924, 93718826, 97089728, 100460630, 103831532, 107202434, 110573336, 113944238, 117315140, 120686042, 124056944, 127427846, 130798748, 134169650, 137540552, 140911454, 144282356, 147653258, 151024160, 154395062, 157765964, 161136866, 164507768, 167878670, 171249572, 174620474, 177991376, 181362278, 184733180, 188104082, 191474984, 194845886, 198216788, 201587690, 204958592, 208329494, 211700396, 215071298, 218442200],
    [108034620, 106848140, 105661660, 104475180, 103288700, 102102220, 100915740, 99729260, 98542780, 97356300, 96169820, 94983340, 93796860, 92610380, 91423900, 90237420, 89050940, 87864460, 86677980, 85491500, 84305020, 83118540, 81932060, 80745580, 79559100, 78372620, 77186140, 75999660, 74813180, 73626700, 72440220, 71253740, 70067260, 68880780, 67694300, 66507820, 65321340, 64134860, 62948380, 61761900, 60575420, 59388940, 58202460, 57015980, 55829500, 54643020, 53456540, 52270060, 51083580, 49897100, 48710620]⟩,
  ⟨-497, -2496, 2545, 0, -1, 1,
    [⟨(tiltNegY BSTransferArith.grhTilt07), 3785779, 1401000⟩],
    [49188950, 52974729, 56760508, 60546287, 64332066, 68117845, 71903624, 75689403, 79475182, 83260961, 87046740, 90832519, 94618298, 98404077, 102189856, 105975635, 109761414, 113547193, 117332972, 121118751, 124904530, 128690309, 132476088, 136261867, 140047646, 143833425, 147619204, 151404983, 155190762, 158976541, 162762320, 166548099, 170333878, 174119657, 177905436, 181691215, 185476994, 189262773, 193048552, 196834331, 200620110, 204405889, 208191668, 211977447, 215763226, 219549005, 223334784, 227120563, 230906342, 234692121, 238477900],
    [117837950, 116436950, 115035950, 113634950, 112233950, 110832950, 109431950, 108030950, 106629950, 105228950, 103827950, 102426950, 101025950, 99624950, 98223950, 96822950, 95421950, 94020950, 92619950, 91218950, 89817950, 88416950, 87015950, 85614950, 84213950, 82812950, 81411950, 80010950, 78609950, 77208950, 75807950, 74406950, 73005950, 71604950, 70203950, 68802950, 67401950, 66000950, 64599950, 63198950, 61797950, 60396950, 58995950, 57594950, 56193950, 54792950, 53391950, 51990950, 50589950, 49188950, 47787950]⟩,
  ⟨0, -1, 1, 497, -2496, 2545,
    [⟨(tiltNegY BSTransferArith.grhTilt07), 3785779, 1401000⟩],
    [49188950, 52974729, 56760508, 60546287, 64332066, 68117845, 71903624, 75689403, 79475182, 83260961, 87046740, 90832519, 94618298, 98404077, 102189856, 105975635, 109761414, 113547193, 117332972, 121118751, 124904530, 128690309, 132476088, 136261867, 140047646, 143833425, 147619204, 151404983, 155190762, 158976541, 162762320, 166548099, 170333878, 174119657, 177905436, 181691215, 185476994, 189262773, 193048552, 196834331, 200620110, 204405889, 208191668, 211977447, 215763226, 219549005, 223334784, 227120563, 230906342, 234692121, 238477900],
    [117837950, 116436950, 115035950, 113634950, 112233950, 110832950, 109431950, 108030950, 106629950, 105228950, 103827950, 102426950, 101025950, 99624950, 98223950, 96822950, 95421950, 94020950, 92619950, 91218950, 89817950, 88416950, 87015950, 85614950, 84213950, 82812950, 81411950, 80010950, 78609950, 77208950, 75807950, 74406950, 73005950, 71604950, 70203950, 68802950, 67401950, 66000950, 64599950, 63198950, 61797950, 60396950, 58995950, 57594950, 56193950, 54792950, 53391950, 51990950, 50589950, 49188950, 47787950]⟩,
  ⟨497, -2496, 2545, 5, -12, 13,
    [⟨(tiltNegY BSTransferArith.grhTilt06), 3696210, 1515450⟩, ⟨(tiltNegY BSTransferArith.grhTilt07), 3563169, 1401000⟩],
    [38058450, 41621619, 45184788, 48747957, 52311126, 55874295, 59437464, 63000633, 66563802, 70126971, 73690140, 77253309, 80816478, 84379647, 87942816, 91505985, 95069154, 98632323, 102195492, 105758661, 109321830, 112884999, 116448168, 120011337, 123574506, 127137675, 130700844, 134264013, 137827182, 141390351, 144953520, 148516689, 152079858, 155643027, 159206196, 162769365, 166332534, 170025270, 173721480, 177417690, 181113900, 184810110, 188506320, 192202530, 195898740, 199594950, 203291160, 206987370, 210683580, 214379790, 218076000],
    [107522550, 106007100, 104491650, 102976200, 101460750, 99945300, 98429850, 96914400, 95499450, 94098450, 92697450, 91296450, 89895450, 88494450, 87093450, 85692450, 84291450, 82890450, 81489450, 80088450, 78687450, 77286450, 75885450, 74484450, 73083450, 71682450, 70281450, 68880450, 67479450, 66078450, 64677450, 63276450, 61875450, 60474450, 59073450, 57672450, 56271450, 54870450, 53469450, 52068450, 50667450, 49266450, 47865450, 46464450, 45063450, 43662450, 42261450, 40860450, 39459450, 38058450, 36657450]⟩,
  ⟨5, -12, 13, 2403, -3596, 4325,
    [⟨(tiltNegY BSTransferArith.grhTilt06), 3632402, 1515450⟩],
    [30075100, 33707502, 37339904, 40972306, 44604708, 48237110, 51869512, 55501914, 59134316, 62766718, 66399120, 70031522, 73663924, 77296326, 80928728, 84561130, 88193532, 91825934, 95458336, 99090738, 102723140, 106355542, 109987944, 113620346, 117252748, 120885150, 124517552, 128149954, 131782356, 135414758, 139047160, 142679562, 146311964, 149944366, 153576768, 157209170, 160841572, 164473974, 168106376, 171738778, 175371180, 179003582, 182635984, 186268386, 189900788, 193533190, 197165592, 200797994, 204430396, 208062798, 211695200],
    [104332150, 102816700, 101301250, 99785800, 98270350, 96754900, 95239450, 93724000, 92208550, 90693100, 89177650, 87662200, 86146750, 84631300, 83115850, 81600400, 80084950, 78569500, 77054050, 75538600, 74023150, 72507700, 70992250, 69476800, 67961350, 66445900, 64930450, 63415000, 61899550, 60384100, 58868650, 57353200, 55837750, 54322300, 52806850, 51291400, 49775950, 48260500, 46745050, 45229600, 43714150, 42198700, 40683250, 39167800, 37652350, 36136900, 34621450, 33106000, 31590550, 30075100, 28559650]⟩,
  ⟨2403, -3596, 4325, 697, -696, 985,
    [⟨(tiltNegY BSTransferArith.grhTilt05), 1515909, 588010⟩, ⟨(tiltNegY BSTransferArith.grhTilt06), 3388098, 1515450⟩],
    [17859900, 21247998, 24636096, 28024194, 31412292, 34800390, 38188488, 41576586, 44964684, 48352782, 51740880, 55128978, 58517076, 61905174, 65293272, 68681370, 72069468, 75457566, 78845664, 82233762, 85621860, 89009958, 92398056, 95786154, 99174252, 102562350, 105950448, 109338546, 112726644, 116114742, 119502840, 122890938, 126279036, 129667134, 133055232, 136443330, 139831428, 143219526, 146607624, 149995722, 153383820, 156771918, 160160016, 163548114, 166936212, 170324310, 173712408, 177100506, 180488604, 183876702, 187264800],
    [92116950, 90601500, 89086050, 87570600, 86055150, 84539700, 83024250, 81508800, 79993350, 78477900, 76962450, 75447000, 73931550, 72416100, 70900650, 69385200, 67869750, 66354300, 64838850, 63323400, 61807950, 60292500, 58777050, 57261600, 55746150, 54230700, 52715250, 51199800, 49684350, 48168900, 46653450, 45138000, 43622550, 42107100, 40591650, 39076200, 37560750, 36045300, 34529850, 33014400, 31498950, 29983500, 28468050, 26952600, 25437150, 23921700, 22406250, 20890800, 19375350, 17859900, 16406440]⟩,
  ⟨697, -696, 985, 2847, -1904, 3425,
    [⟨(tiltNegY BSTransferArith.grhTilt05), 1516019, 588010⟩, ⟨(tiltNegY BSTransferArith.grhTilt06), 3016688, 1515450⟩],
    [16999950, 18515969, 20031988, 21548007, 23064026, 24580045, 26096064, 27612083, 29128102, 30644121, 32160140, 33676159, 35489656, 38506344, 41523032, 44539720, 47556408, 50573096, 53589784, 56606472, 59623160, 62639848, 65656536, 68673224, 71689912, 74706600, 77723288, 80739976, 83756664, 86773352, 89790040, 92806728, 95823416, 98840104, 101856792, 104873480, 107890168, 110906856, 113923544, 116940232, 119956920, 122973608, 125990296, 129006984, 132023672, 135040360, 138057048, 141073736, 144090424, 147107112, 150123800],
    [73546450, 72031000, 70515550, 69000100, 67484650, 65969200, 64453750, 62938300, 61422850, 59907400, 58391950, 56876500, 55361050, 53845600, 52330150, 50814700, 49299250, 47783800, 46268350, 44752900, 43237450, 41722000, 40206550, 38691100, 37175650, 35660200, 34144750, 32629300, 31113850, 29598400, 28172140, 27584130, 26996120, 26408110, 25820100, 25232090, 24644080, 24056070, 23468060, 22880050, 22292040, 21704030, 21116020, 20528010, 19940000, 19351990, 18763980, 18175970, 17587960, 16999950, 16411940]⟩,
  ⟨2847, -1904, 3425, 12, -5, 13,
    [⟨(tiltNegY BSTransferArith.grhTilt04), 1062733, 370750⟩, ⟨(tiltNegY BSTransferArith.grhTilt05), 1429176, 588010⟩, ⟨(tiltNegY BSTransferArith.grhTilt06), 2532192, 1515450⟩],
    [16061650, 17124383, 18187116, 19249849, 20312582, 21375315, 22438048, 23500781, 24563514, 25626247, 26949560, 28378736, 29807912, 31237088, 32666264, 34095440, 35524616, 36953792, 38382968, 39812144, 41241320, 42670496, 44099672, 45528848, 46958024, 48387200, 49816376, 51245552, 52674728, 54103904, 55533080, 56962256, 58391432, 59820608, 61249784, 63691320, 66223512, 68755704, 71287896, 73820088, 76352280, 78884472, 81416664, 83948856, 86481048, 89013240, 91545432, 94077624, 96609816, 99142008, 101674200],
    [49321650, 47806200, 46290750, 44775300, 43259850, 41744400, 40228950, 38713500, 37198050, 36178200, 35590190, 35002180, 34414170, 33826160, 33238150, 32650140, 32062130, 31474120, 30886110, 30298100, 29710090, 29122080, 28534070, 27946060, 27358050, 26770040, 26182030, 25594020, 25006010, 24418000, 23829990, 23241980, 22653970, 22065960, 21622900, 21252150, 20881400, 20510650, 20139900, 19769150, 19398400, 19027650, 18656900, 18286150, 17915400, 17544650, 17173900, 16803150, 16432400, 16061650, 15690900]⟩,
  ⟨12, -5, 13, 1288, -255, 1313,
    [⟨(tiltNegY BSTransferArith.grhTilt03), 940569, 318160⟩, ⟨(tiltNegY BSTransferArith.grhTilt04), 1022540, 370750⟩, ⟨(tiltNegY BSTransferArith.grhTilt05), 1284344, 588010⟩],
    [15212450, 16153019, 17093588, 18034157, 18974726, 19915295, 20855864, 21796433, 22737002, 23677571, 24618140, 25558709, 26499278, 27439847, 28380416, 29390100, 30412640, 31435180, 32457720, 33480260, 34502800, 35525340, 36547880, 37570420, 38592960, 39615500, 40638040, 41660580, 42683120, 43705660, 44728200, 45750740, 46773280, 47799552, 49083896, 50368240, 51652584, 52936928, 54221272, 55505616, 56789960, 58074304, 59358648, 60642992, 61927336, 63211680, 64496024, 65780368, 67064712, 68349056, 69633400],
    [34228690, 33640680, 33052670, 32464660, 31876650, 31288640, 30700630, 30112620, 29524610, 28936600, 28511250, 28140500, 27769750, 27399000, 27028250, 26657500, 26286750, 25916000, 25545250, 25174500, 24803750, 24433000, 24062250, 23691500, 23320750, 22950000, 22579250, 22211970, 21893810, 21575650, 21257490, 20939330, 20621170, 20303010, 19984850, 19666690, 19348530, 19030370, 18712210, 18394050, 18075890, 17757730, 17439570, 17121410, 16803250, 16485090, 16166930, 15848770, 15530610, 15212450, 14894290]⟩,
  ⟨1288, -255, 1313, 1, 0, 1,
    [⟨(tiltNegY BSTransferArith.grhTilt02), 900000, 301050⟩],
    [14895000, 15795000, 16695000, 17595000, 18495000, 19395000, 20295000, 21195000, 22095000, 22995000, 23895000, 24795000, 25695000, 26595000, 27495000, 28395000, 29295000, 30195000, 31095000, 31995000, 32895000, 33795000, 34695000, 35595000, 36495000, 37395000, 38295000, 39195000, 40095000, 40995000, 41895000, 42795000, 43695000, 44595000, 45495000, 46395000, 47295000, 48195000, 49095000, 49995000, 50895000, 51795000, 52695000, 53595000, 54495000, 55395000, 56295000, 57195000, 58095000, 58995000, 59895000],
    [29646450, 29345400, 29044350, 28743300, 28442250, 28141200, 27840150, 27539100, 27238050, 26937000, 26635950, 26334900, 26033850, 25732800, 25431750, 25130700, 24829650, 24528600, 24227550, 23926500, 23625450, 23324400, 23023350, 22722300, 22421250, 22120200, 21819150, 21518100, 21217050, 20916000, 20614950, 20313900, 20012850, 19711800, 19410750, 19109700, 18808650, 18507600, 18206550, 17905500, 17604450, 17303400, 17002350, 16701300, 16400250, 16099200, 15798150, 15497100, 15196050, 14895000, 14593950]⟩]

/-- All cones: two half turns. -/
def cvAll : List CvCone := cvA0 :: cvAt ++ cvB0 :: cvBt

theorem cv_chk_cone : cvAll.all cvConeOK = true := by decide +kernel

theorem cv_chk_chain : (cvChain cvA0 cvAt && cvChain cvB0 cvBt &&
    decide ((cvLast cvA0 cvAt).p2 = -cvA0.p1) && decide ((cvLast cvA0 cvAt).q2 = -cvA0.q1) &&
    decide (cvB0.p1 = -cvA0.p1) && decide (cvB0.q1 = -cvA0.q1) &&
    decide ((cvLast cvB0 cvBt).p2 = cvA0.p1) && decide ((cvLast cvB0 cvBt).q2 = cvA0.q1)) = true := by
  decide +kernel

theorem cv_chk_pair : cvAll.all (fun C => cvAll.all (fun D => cvPairOK C D)) = true := by
  decide +kernel

/-! Soundness of the walkers. -/

theorem cv_va_sound (lines : List CvLine) : ∀ (as : List ℤ) (n0 i : ℕ),
    cvVa lines n0 as = true → i < as.length →
    0 ≤ as.getD i 0 ∧ ∃ l ∈ lines, as.getD i 0 ≤ l.k * ((n0 + i : ℕ) : ℤ) - 100 * l.h := by
  intro as
  induction as with
  | nil =>
    intro n0 i _ hi
    exact absurd hi (Nat.not_lt_zero _)
  | cons a as ih =>
    intro n0 i h hi
    simp only [cvVa, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨⟨h0, l, hl, hle⟩, hrest⟩ := h
    cases i with
    | zero =>
      refine ⟨by simpa using h0, l, hl, ?_⟩
      simpa using hle
    | succ j =>
      have h2 := ih (n0 + 1) j hrest (Nat.lt_of_succ_lt_succ hi)
      have e : n0 + 1 + j = n0 + (j + 1) := by omega
      rw [e] at h2
      simpa using h2

theorem cv_vb_sound (lines : List CvLine) : ∀ (bs : List ℤ) (n0 i : ℕ),
    cvVb lines n0 bs = true → i < bs.length →
    0 ≤ bs.getD i 0 ∧
      ∃ l ∈ lines, bs.getD i 0 ≤ 50 * l.k - (((n0 + i : ℕ) : ℤ) + 1) * l.h := by
  intro bs
  induction bs with
  | nil =>
    intro n0 i _ hi
    exact absurd hi (Nat.not_lt_zero _)
  | cons b bs ih =>
    intro n0 i h hi
    simp only [cvVb, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨⟨h0, l, hl, hle⟩, hrest⟩ := h
    cases i with
    | zero =>
      refine ⟨by simpa using h0, l, hl, ?_⟩
      simpa using hle
    | succ j =>
      have h2 := ih (n0 + 1) j hrest (Nat.lt_of_succ_lt_succ hi)
      have e : n0 + 1 + j = n0 + (j + 1) := by omega
      rw [e] at h2
      simpa using h2

theorem cv_pair_sound : ∀ (as bs : List ℤ) (n0 i : ℕ), cvPair n0 as bs = true →
    i < as.length → i < bs.length →
    90 * cvS * (((n0 + i : ℕ) : ℤ) + 1) ≤
        as.getD i 0 * (((n0 + i : ℕ) : ℤ) + 1) + 100 * bs.getD i 0 ∧
      (50 * cvS ≤ as.getD i 0 ∨ (((n0 + i : ℕ) : ℤ) + 1) * cvS ≤ 2 * bs.getD i 0) := by
  intro as
  induction as with
  | nil =>
    intro bs n0 i _ hi _
    exact absurd hi (Nat.not_lt_zero _)
  | cons a as ih =>
    intro bs n0 i h hi hj
    cases bs with
    | nil => exact absurd hj (Nat.not_lt_zero _)
    | cons b bs =>
      simp only [cvPair, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, hrest⟩ := h
      cases i with
      | zero =>
        refine ⟨by simpa using h1, ?_⟩
        simpa using h2
      | succ j =>
        have h3 := ih bs (n0 + 1) j hrest (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
        have e : n0 + 1 + j = n0 + (j + 1) := by omega
        rw [e] at h3
        simpa using h3

/-! The plane is covered by the cones. -/

def cvIn (C : CvCone) (z : ℂ) : ℝ := (C.p1 : ℝ) * z.im - (C.q1 : ℝ) * z.re

def cvOut (C : CvCone) (z : ℂ) : ℝ := (C.p2 : ℝ) * z.im - (C.q2 : ℝ) * z.re

theorem cv_chain_pos (z : ℂ) : ∀ (l : List CvCone) (C : CvCone), cvChain C l = true →
    (∀ D ∈ C :: l, ¬ (0 ≤ cvIn D z ∧ cvOut D z ≤ 0)) → 0 ≤ cvIn C z →
    0 < cvOut (cvLast C l) z := by
  intro l
  induction l with
  | nil =>
    intro C _ hno hC
    simp only [cvLast]
    by_contra hcon
    exact hno C (by simp) ⟨hC, not_lt.mp hcon⟩
  | cons D l ih =>
    intro C hch hno hC
    simp only [cvChain, Bool.and_eq_true, decide_eq_true_eq] at hch
    obtain ⟨⟨hp, hq⟩, hrest⟩ := hch
    have hCout : 0 < cvOut C z := by
      by_contra hcon
      exact hno C (by simp) ⟨hC, not_lt.mp hcon⟩
    have hD : 0 ≤ cvIn D z := by
      unfold cvIn
      unfold cvOut at hCout
      rw [← hp, ← hq]
      exact hCout.le
    simp only [cvLast]
    exact ih D hrest (fun E hE => hno E (List.mem_cons_of_mem _ hE)) hD

theorem cv_plane (z : ℂ) : ∃ C ∈ cvAll, 0 ≤ cvIn C z ∧ cvOut C z ≤ 0 := by
  by_contra hcon
  have hno : ∀ C ∈ cvAll, ¬ (0 ≤ cvIn C z ∧ cvOut C z ≤ 0) := fun C hC h => hcon ⟨C, hC, h⟩
  have hchk := cv_chk_chain
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨hcA, hcB⟩, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩ := hchk
  have hA : ∀ D ∈ cvA0 :: cvAt, ¬ (0 ≤ cvIn D z ∧ cvOut D z ≤ 0) := by
    intro D hD
    apply hno
    unfold cvAll
    rcases List.mem_cons.mp hD with h | h
    · rw [h]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
  have hB : ∀ D ∈ cvB0 :: cvBt, ¬ (0 ≤ cvIn D z ∧ cvOut D z ≤ 0) := by
    intro D hD
    apply hno
    unfold cvAll
    exact List.mem_cons_of_mem _ (List.mem_append_right _ hD)
  have eA : cvOut (cvLast cvA0 cvAt) z = -cvIn cvA0 z := by
    unfold cvOut cvIn
    rw [e1, e2]
    push_cast
    ring
  have eB0 : cvIn cvB0 z = -cvIn cvA0 z := by
    unfold cvIn
    rw [e3, e4]
    push_cast
    ring
  have eB : cvOut (cvLast cvB0 cvBt) z = cvIn cvA0 z := by
    unfold cvOut cvIn
    rw [e5, e6]
  by_cases h0 : 0 ≤ cvIn cvA0 z
  · have h := cv_chain_pos z cvAt cvA0 hcA hA h0
    rw [eA] at h
    linarith
  · have hB0 : 0 ≤ cvIn cvB0 z := by
      rw [eB0]
      linarith [not_le.mp h0]
    have h := cv_chain_pos z cvBt cvB0 hcB hB hB0
    rw [eB] at h
    exact h0 h.le

/-! Real inequalities on one cone and on a pair of cones. -/

theorem cv_real (p1 q1 n1 p2 q2 n2 k h S cxr cyr lm re im ρ : ℝ) (hn1 : 0 < n1) (hn2 : 0 < n2)
    (hs1 : p1 ^ 2 + q1 ^ 2 = n1 ^ 2) (hs2 : p2 ^ 2 + q2 ^ 2 = n2 ^ 2)
    (hD : 0 < p1 * q2 - q1 * p2) (hk : 0 ≤ k)
    (hr1 : k * n1 ≤ S * (cxr * p1 + cyr * q1)) (hr2 : k * n2 ≤ S * (cxr * p2 + cyr * q2))
    (hlam : S * lm ≤ h) (hin : 0 ≤ p1 * im - q1 * re) (hout : p2 * im - q2 * re ≤ 0)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ^ 2 = re ^ 2 + im ^ 2) :
    k * ρ - h ≤ S * (cxr * re + cyr * im - lm) := by
  have ha : 0 ≤ re * q2 - im * p2 := by linarith
  have hb : 0 ≤ p1 * im - q1 * re := hin
  have hre : (p1 * q2 - q1 * p2) * re = (re * q2 - im * p2) * p1 + (p1 * im - q1 * re) * p2 := by
    ring
  have him : (p1 * q2 - q1 * p2) * im = (re * q2 - im * p2) * q1 + (p1 * im - q1 * re) * q2 := by
    ring
  have hcs : p1 * p2 + q1 * q2 ≤ n1 * n2 := by
    have h1 : (p1 * p2 + q1 * q2) ^ 2 + (p1 * q2 - q1 * p2) ^ 2 = (n1 * n2) ^ 2 := by
      have : (p1 * p2 + q1 * q2) ^ 2 + (p1 * q2 - q1 * p2) ^ 2 =
          (p1 ^ 2 + q1 ^ 2) * (p2 ^ 2 + q2 ^ 2) := by ring
      rw [this, hs1, hs2]
      ring
    have h2 : (p1 * p2 + q1 * q2) ^ 2 ≤ (n1 * n2) ^ 2 := by
      nlinarith [sq_nonneg (p1 * q2 - q1 * p2)]
    exact (abs_le_of_sq_le_sq' h2 (by positivity)).2
  have hnorm : (p1 * q2 - q1 * p2) * ρ ≤ (re * q2 - im * p2) * n1 + (p1 * im - q1 * re) * n2 := by
    have h1 : ((p1 * q2 - q1 * p2) * ρ) ^ 2 =
        ((re * q2 - im * p2) * p1 + (p1 * im - q1 * re) * p2) ^ 2 +
          ((re * q2 - im * p2) * q1 + (p1 * im - q1 * re) * q2) ^ 2 := by
      rw [← hre, ← him, mul_pow, hρ]
      ring
    have h2 : ((re * q2 - im * p2) * p1 + (p1 * im - q1 * re) * p2) ^ 2 +
          ((re * q2 - im * p2) * q1 + (p1 * im - q1 * re) * q2) ^ 2 =
        (re * q2 - im * p2) ^ 2 * (p1 ^ 2 + q1 ^ 2) + (p1 * im - q1 * re) ^ 2 * (p2 ^ 2 + q2 ^ 2) +
          2 * ((re * q2 - im * p2) * (p1 * im - q1 * re)) * (p1 * p2 + q1 * q2) := by ring
    have h3 : 2 * ((re * q2 - im * p2) * (p1 * im - q1 * re)) * (p1 * p2 + q1 * q2) ≤
        2 * ((re * q2 - im * p2) * (p1 * im - q1 * re)) * (n1 * n2) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    have h4 : ((p1 * q2 - q1 * p2) * ρ) ^ 2 ≤
        ((re * q2 - im * p2) * n1 + (p1 * im - q1 * re) * n2) ^ 2 := by
      rw [h1, h2, hs1, hs2]
      nlinarith
    exact (abs_le_of_sq_le_sq' h4 (by positivity)).2
  have hmain : k * ((p1 * q2 - q1 * p2) * ρ) ≤ (p1 * q2 - q1 * p2) * (S * (cxr * re + cyr * im)) := by
    have h1 : k * ((p1 * q2 - q1 * p2) * ρ) ≤
        k * ((re * q2 - im * p2) * n1 + (p1 * im - q1 * re) * n2) :=
      mul_le_mul_of_nonneg_left hnorm hk
    have h2 : (re * q2 - im * p2) * (k * n1) ≤ (re * q2 - im * p2) * (S * (cxr * p1 + cyr * q1)) :=
      mul_le_mul_of_nonneg_left hr1 ha
    have h3 : (p1 * im - q1 * re) * (k * n2) ≤ (p1 * im - q1 * re) * (S * (cxr * p2 + cyr * q2)) :=
      mul_le_mul_of_nonneg_left hr2 hb
    have h4 : (p1 * q2 - q1 * p2) * (S * (cxr * re + cyr * im)) =
        (re * q2 - im * p2) * (S * (cxr * p1 + cyr * q1)) +
          (p1 * im - q1 * re) * (S * (cxr * p2 + cyr * q2)) := by ring
    have h5 : k * ((re * q2 - im * p2) * n1 + (p1 * im - q1 * re) * n2) =
        (re * q2 - im * p2) * (k * n1) + (p1 * im - q1 * re) * (k * n2) := by ring
    linarith
  have hfin : k * ρ ≤ S * (cxr * re + cyr * im) := by
    have h1 : (p1 * q2 - q1 * p2) * (k * ρ) ≤ (p1 * q2 - q1 * p2) * (S * (cxr * re + cyr * im)) := by
      have : (p1 * q2 - q1 * p2) * (k * ρ) = k * ((p1 * q2 - q1 * p2) * ρ) := by ring
      linarith
    exact le_of_mul_le_mul_left h1 hD
  have hexp : S * (cxr * re + cyr * im - lm) = S * (cxr * re + cyr * im) - S * lm := by ring
  linarith

theorem cv_pos_real (p1 q1 p2 q2 P1 Q1 P2 Q2 re im RE IM : ℝ)
    (hD : 0 < p1 * q2 - q1 * p2) (hE : 0 < P1 * Q2 - Q1 * P2)
    (d11 : 0 < p1 * P1 + q1 * Q1) (d12 : 0 < p1 * P2 + q1 * Q2)
    (d21 : 0 < p2 * P1 + q2 * Q1) (d22 : 0 < p2 * P2 + q2 * Q2)
    (hin : 0 ≤ p1 * im - q1 * re) (hout : p2 * im - q2 * re ≤ 0)
    (hIN : 0 ≤ P1 * IM - Q1 * RE) (hOUT : P2 * IM - Q2 * RE ≤ 0)
    (hz : re ≠ 0 ∨ im ≠ 0) (hZ : RE ≠ 0 ∨ IM ≠ 0) : 0 < re * RE + im * IM := by
  have ha : 0 ≤ re * q2 - im * p2 := by linarith
  have hb : 0 ≤ p1 * im - q1 * re := hin
  have hA : 0 ≤ RE * Q2 - IM * P2 := by linarith
  have hB : 0 ≤ P1 * IM - Q1 * RE := hIN
  have hre : (p1 * q2 - q1 * p2) * re = (re * q2 - im * p2) * p1 + (p1 * im - q1 * re) * p2 := by
    ring
  have him : (p1 * q2 - q1 * p2) * im = (re * q2 - im * p2) * q1 + (p1 * im - q1 * re) * q2 := by
    ring
  have hRE : (P1 * Q2 - Q1 * P2) * RE = (RE * Q2 - IM * P2) * P1 + (P1 * IM - Q1 * RE) * P2 := by
    ring
  have hIM : (P1 * Q2 - Q1 * P2) * IM = (RE * Q2 - IM * P2) * Q1 + (P1 * IM - Q1 * RE) * Q2 := by
    ring
  have hab : 0 < (re * q2 - im * p2) + (p1 * im - q1 * re) := by
    by_contra hcon
    have h1 : re * q2 - im * p2 = 0 := by linarith
    have h2 : p1 * im - q1 * re = 0 := by linarith
    rw [h1, h2] at hre him
    have h3 : re = 0 := by
      have : (p1 * q2 - q1 * p2) * re = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact h
    have h4 : im = 0 := by
      have : (p1 * q2 - q1 * p2) * im = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact h
    rcases hz with h | h
    · exact h h3
    · exact h h4
  have hAB : 0 < (RE * Q2 - IM * P2) + (P1 * IM - Q1 * RE) := by
    by_contra hcon
    have h1 : RE * Q2 - IM * P2 = 0 := by linarith
    have h2 : P1 * IM - Q1 * RE = 0 := by linarith
    rw [h1, h2] at hRE hIM
    have h3 : RE = 0 := by
      have : (P1 * Q2 - Q1 * P2) * RE = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact h
    have h4 : IM = 0 := by
      have : (P1 * Q2 - Q1 * P2) * IM = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact h
    rcases hZ with h | h
    · exact h h3
    · exact h h4
  have hkey : (p1 * q2 - q1 * p2) * (P1 * Q2 - Q1 * P2) * (re * RE + im * IM) =
      (re * q2 - im * p2) * (RE * Q2 - IM * P2) * (p1 * P1 + q1 * Q1) +
      (re * q2 - im * p2) * (P1 * IM - Q1 * RE) * (p1 * P2 + q1 * Q2) +
      (p1 * im - q1 * re) * (RE * Q2 - IM * P2) * (p2 * P1 + q2 * Q1) +
      (p1 * im - q1 * re) * (P1 * IM - Q1 * RE) * (p2 * P2 + q2 * Q2) := by
    have e : (p1 * q2 - q1 * p2) * (P1 * Q2 - Q1 * P2) * (re * RE + im * IM) =
        ((p1 * q2 - q1 * p2) * re) * ((P1 * Q2 - Q1 * P2) * RE) +
          ((p1 * q2 - q1 * p2) * im) * ((P1 * Q2 - Q1 * P2) * IM) := by ring
    rw [e, hre, him, hRE, hIM]
    ring
  have t1 : 0 ≤ (re * q2 - im * p2) * (RE * Q2 - IM * P2) * (p1 * P1 + q1 * Q1) := by positivity
  have t2 : 0 ≤ (re * q2 - im * p2) * (P1 * IM - Q1 * RE) * (p1 * P2 + q1 * Q2) := by positivity
  have t3 : 0 ≤ (p1 * im - q1 * re) * (RE * Q2 - IM * P2) * (p2 * P1 + q2 * Q1) := by positivity
  have t4 : 0 ≤ (p1 * im - q1 * re) * (P1 * IM - Q1 * RE) * (p2 * P2 + q2 * Q2) := by positivity
  have hpos : 0 < (p1 * q2 - q1 * p2) * (P1 * Q2 - Q1 * P2) * (re * RE + im * IM) := by
    rw [hkey]
    rcases lt_or_eq_of_le ha with h1 | h1
    · rcases lt_or_eq_of_le hA with h2 | h2
      · have : 0 < (re * q2 - im * p2) * (RE * Q2 - IM * P2) * (p1 * P1 + q1 * Q1) := by
          positivity
        linarith
      · have h3 : 0 < P1 * IM - Q1 * RE := by linarith
        have : 0 < (re * q2 - im * p2) * (P1 * IM - Q1 * RE) * (p1 * P2 + q1 * Q2) := by
          positivity
        linarith
    · have h1' : 0 < p1 * im - q1 * re := by linarith
      rcases lt_or_eq_of_le hA with h2 | h2
      · have : 0 < (p1 * im - q1 * re) * (RE * Q2 - IM * P2) * (p2 * P1 + q2 * Q1) := by
          positivity
        linarith
      · have h3 : 0 < P1 * IM - Q1 * RE := by linarith
        have : 0 < (p1 * im - q1 * re) * (P1 * IM - Q1 * RE) * (p2 * P2 + q2 * Q2) := by
          positivity
        linarith
  exact (pos_iff_pos_of_mul_pos hpos).mp (mul_pos hD hE)

/-- A line of a checked cone bounds the gap of its tilt on the cone. -/
theorem cv_line_sound (C : CvCone) (hC : cvConeOK C = true) (l : CvLine) (hl : l ∈ C.lines)
    (z : ℂ) (h1 : 0 ≤ cvIn C z) (h2 : cvOut C z ≤ 0) :
    l.c ∈ certs ∧ 0 ≤ (l.k : ℝ) ∧ (l.k : ℝ) * ‖z‖ - (l.h : ℝ) ≤ (cvS : ℝ) * gap l.c z := by
  simp only [cvConeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hC
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn1, hn2⟩, hs1⟩, hs2⟩, hD⟩, hlines⟩, _⟩, _⟩, _⟩, _⟩ := hC
  have hlo := hlines l hl
  simp only [cvLineOK, cvRay, Bool.and_eq_true, decide_eq_true_eq] at hlo
  obtain ⟨⟨⟨⟨⟨⟨⟨hmem, hk⟩, hxd⟩, hyd⟩, htd⟩, hr1⟩, hr2⟩, hlam⟩ := hlo
  refine ⟨hmem, by exact_mod_cast hk, ?_⟩
  have hxdR : (0 : ℝ) < (l.c.xDenominator : ℝ) := by exact_mod_cast hxd
  have hydR : (0 : ℝ) < (l.c.yDenominator : ℝ) := by exact_mod_cast hyd
  have htdR : (0 : ℝ) < (l.c.thresholdDenominator : ℝ) := by exact_mod_cast htd
  have hr1R : (l.k : ℝ) * ((l.c.xDenominator : ℝ) * (l.c.yDenominator : ℝ) * (C.n1 : ℝ)) ≤
      (cvS : ℝ) * ((l.c.xNumerator : ℝ) * (l.c.yDenominator : ℝ) * (C.p1 : ℝ) +
        (l.c.yNumerator : ℝ) * (l.c.xDenominator : ℝ) * (C.q1 : ℝ)) := by exact_mod_cast hr1
  have hr2R : (l.k : ℝ) * ((l.c.xDenominator : ℝ) * (l.c.yDenominator : ℝ) * (C.n2 : ℝ)) ≤
      (cvS : ℝ) * ((l.c.xNumerator : ℝ) * (l.c.yDenominator : ℝ) * (C.p2 : ℝ) +
        (l.c.yNumerator : ℝ) * (l.c.xDenominator : ℝ) * (C.q2 : ℝ)) := by exact_mod_cast hr2
  have hlamR : (cvS : ℝ) * ((l.c.thresholdNumerator : ℝ) * 1000 -
      416 * (l.c.thresholdDenominator : ℝ)) ≤
      (l.h : ℝ) * (1000 * (l.c.thresholdDenominator : ℝ)) := by exact_mod_cast hlam
  have hρ : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  unfold gap
  apply cv_real (C.p1 : ℝ) (C.q1 : ℝ) (C.n1 : ℝ) (C.p2 : ℝ) (C.q2 : ℝ) (C.n2 : ℝ) (l.k : ℝ)
    (l.h : ℝ) (cvS : ℝ) l.c.x l.c.y (lam l.c) z.re z.im ‖z‖
  · exact_mod_cast hn1
  · exact_mod_cast hn2
  · exact_mod_cast hs1
  · exact_mod_cast hs2
  · exact_mod_cast hD
  · exact_mod_cast hk
  · have e : (cvS : ℝ) * (l.c.x * (C.p1 : ℝ) + l.c.y * (C.q1 : ℝ)) =
        (cvS : ℝ) * ((l.c.xNumerator : ℝ) * (l.c.yDenominator : ℝ) * (C.p1 : ℝ) +
          (l.c.yNumerator : ℝ) * (l.c.xDenominator : ℝ) * (C.q1 : ℝ)) /
          ((l.c.xDenominator : ℝ) * (l.c.yDenominator : ℝ)) := by
      unfold BSTransferArith.Tilt.x BSTransferArith.Tilt.y
      field_simp
    rw [e, le_div_iff₀ (mul_pos hxdR hydR)]
    have e2 : (l.k : ℝ) * (C.n1 : ℝ) * ((l.c.xDenominator : ℝ) * (l.c.yDenominator : ℝ)) =
        (l.k : ℝ) * ((l.c.xDenominator : ℝ) * (l.c.yDenominator : ℝ) * (C.n1 : ℝ)) := by ring
    rw [e2]
    exact hr1R
  · have e : (cvS : ℝ) * (l.c.x * (C.p2 : ℝ) + l.c.y * (C.q2 : ℝ)) =
        (cvS : ℝ) * ((l.c.xNumerator : ℝ) * (l.c.yDenominator : ℝ) * (C.p2 : ℝ) +
          (l.c.yNumerator : ℝ) * (l.c.xDenominator : ℝ) * (C.q2 : ℝ)) /
          ((l.c.xDenominator : ℝ) * (l.c.yDenominator : ℝ)) := by
      unfold BSTransferArith.Tilt.x BSTransferArith.Tilt.y
      field_simp
    rw [e, le_div_iff₀ (mul_pos hxdR hydR)]
    have e2 : (l.k : ℝ) * (C.n2 : ℝ) * ((l.c.xDenominator : ℝ) * (l.c.yDenominator : ℝ)) =
        (l.k : ℝ) * ((l.c.xDenominator : ℝ) * (l.c.yDenominator : ℝ) * (C.n2 : ℝ)) := by ring
    rw [e2]
    exact hr2R
  · have e : (cvS : ℝ) * lam l.c =
        (cvS : ℝ) * ((l.c.thresholdNumerator : ℝ) * 1000 - 416 * (l.c.thresholdDenominator : ℝ)) /
          (1000 * (l.c.thresholdDenominator : ℝ)) := by
      unfold lam BSTransferArith.Tilt.t
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    exact hlamR
  · exact h1
  · exact h2
  · exact norm_nonneg z
  · exact hρ

/-- The covering statement with both conclusions. -/
theorem cv_main (zA zB : ℂ) (hA : ‖zA‖ ≤ 1) (hB : ‖zB‖ ≤ 1) (hp : 1 / 2 ≤ ‖zA‖ * ‖zB‖)
    (hn : (zA * conj zB).re ≤ 0) :
    ∃ a ∈ certs, ∃ b ∈ certs, 0 ≤ gap a zA ∧ 0 ≤ gap b zB ∧ 9 / 10 ≤ gap a zA + gap b zB ∧
      (1 / 2 ≤ gap a zA ∨ 1 / 2 ≤ gap b zB) := by
  have hA0 : 0 ≤ ‖zA‖ := norm_nonneg _
  have hB0 : 0 ≤ ‖zB‖ := norm_nonneg _
  have hρ1 : 1 / 2 ≤ ‖zA‖ := by nlinarith
  have hρ2 : 1 / 2 ≤ ‖zB‖ := by nlinarith
  obtain ⟨C, hCmem, hCin, hCout⟩ := cv_plane zA
  obtain ⟨D, hDmem, hDin, hDout⟩ := cv_plane zB
  have hCok : cvConeOK C = true := (List.all_eq_true.mp cv_chk_cone) C hCmem
  have hDok : cvConeOK D = true := (List.all_eq_true.mp cv_chk_cone) D hDmem
  have hpair : cvPairOK C D = true :=
    (List.all_eq_true.mp ((List.all_eq_true.mp cv_chk_pair) C hCmem)) D hDmem
  have hCok' := hCok
  have hDok' := hDok
  simp only [cvConeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hCok' hDok'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hCD⟩, _⟩, hCla⟩, _⟩, hCva⟩, _⟩ := hCok'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hDD⟩, _⟩, _⟩, hDlb⟩, _⟩, hDvb⟩ := hDok'
  unfold cvPairOK at hpair
  rw [Bool.or_eq_true] at hpair
  rcases hpair with hpos | hgo
  · -- all four dot products positive: the real part would be positive
    exfalso
    simp only [cvPos, Bool.and_eq_true, decide_eq_true_eq] at hpos
    obtain ⟨⟨⟨d11, d12⟩, d21⟩, d22⟩ := hpos
    have hzA : zA.re ≠ 0 ∨ zA.im ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      have : zA = 0 := Complex.ext hcon.1 hcon.2
      rw [this, norm_zero] at hρ1
      norm_num at hρ1
    have hzB : zB.re ≠ 0 ∨ zB.im ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      have : zB = 0 := Complex.ext hcon.1 hcon.2
      rw [this, norm_zero] at hρ2
      norm_num at hρ2
    have h := cv_pos_real (C.p1 : ℝ) (C.q1 : ℝ) (C.p2 : ℝ) (C.q2 : ℝ) (D.p1 : ℝ) (D.q1 : ℝ)
      (D.p2 : ℝ) (D.q2 : ℝ) zA.re zA.im zB.re zB.im (by exact_mod_cast hCD) (by exact_mod_cast hDD)
      (by exact_mod_cast d11) (by exact_mod_cast d12) (by exact_mod_cast d21)
      (by exact_mod_cast d22) hCin hCout hDin hDout hzA hzB
    have hre : (zA * conj zB).re = zA.re * zB.re + zA.im * zB.im := by
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [hre] at hn
    linarith
  · -- the staircase
    have hfl0 : (0 : ℝ) ≤ 100 * ‖zA‖ := by positivity
    have hn_le : ((⌊100 * ‖zA‖⌋₊ : ℕ) : ℝ) ≤ 100 * ‖zA‖ := Nat.floor_le hfl0
    have hn_lt : 100 * ‖zA‖ < ((⌊100 * ‖zA‖⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hn50 : 50 ≤ ⌊100 * ‖zA‖⌋₊ := Nat.le_floor (by push_cast; linarith)
    have hn100 : ⌊100 * ‖zA‖⌋₊ ≤ 100 := by
      have : ((⌊100 * ‖zA‖⌋₊ : ℕ) : ℝ) ≤ ((100 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    obtain ⟨n, hn_def⟩ : ∃ n : ℕ, n = ⌊100 * ‖zA‖⌋₊ := ⟨_, rfl⟩
    rw [← hn_def] at hn_le hn_lt hn50 hn100
    obtain ⟨i, hi_def⟩ : ∃ i : ℕ, i = n - 50 := ⟨_, rfl⟩
    have hi : i < 51 := by omega
    have hni : 50 + i = n := by omega
    have hpr := cv_pair_sound C.va D.vb 50 i hgo (by rw [hCla]; exact hi) (by rw [hDlb]; exact hi)
    have hva := cv_va_sound C.lines C.va 50 i hCva (by rw [hCla]; exact hi)
    have hvb := cv_vb_sound D.lines D.vb 50 i hDvb (by rw [hDlb]; exact hi)
    rw [hni] at hpr hva hvb
    obtain ⟨hp1, hp2⟩ := hpr
    obtain ⟨hva0, la, hla, hvale⟩ := hva
    obtain ⟨hvb0, lb, hlb, hvble⟩ := hvb
    obtain ⟨hamem, hak, hal⟩ := cv_line_sound C hCok la hla zA hCin hCout
    obtain ⟨hbmem, hbk, hbl⟩ := cv_line_sound D hDok lb hlb zB hDin hDout
    -- real versions of the integer facts
    have hS : (cvS : ℝ) = 1000000 := by unfold cvS; norm_num
    have hp1R : 90 * (cvS : ℝ) * ((n : ℝ) + 1) ≤
        ((C.va.getD i 0 : ℤ) : ℝ) * ((n : ℝ) + 1) + 100 * ((D.vb.getD i 0 : ℤ) : ℝ) := by
      exact_mod_cast hp1
    have hva0R : (0 : ℝ) ≤ ((C.va.getD i 0 : ℤ) : ℝ) := by exact_mod_cast hva0
    have hvb0R : (0 : ℝ) ≤ ((D.vb.getD i 0 : ℤ) : ℝ) := by exact_mod_cast hvb0
    have hvaleR : ((C.va.getD i 0 : ℤ) : ℝ) ≤ (la.k : ℝ) * (n : ℝ) - 100 * (la.h : ℝ) := by
      exact_mod_cast hvale
    have hvbleR : ((D.vb.getD i 0 : ℤ) : ℝ) ≤ 50 * (lb.k : ℝ) - ((n : ℝ) + 1) * (lb.h : ℝ) := by
      exact_mod_cast hvble
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    -- the radius of zB
    have hρB : 50 ≤ ((n : ℝ) + 1) * ‖zB‖ := by
      have h1 : 100 * (‖zA‖ * ‖zB‖) ≤ ((n : ℝ) + 1) * ‖zB‖ := by
        have : 100 * ‖zA‖ * ‖zB‖ ≤ ((n : ℝ) + 1) * ‖zB‖ :=
          mul_le_mul_of_nonneg_right hn_lt.le hB0
        linarith
      linarith
    -- lower bounds for the two gaps
    have hgA : ((C.va.getD i 0 : ℤ) : ℝ) ≤ 100 * ((cvS : ℝ) * gap la.c zA) := by
      have h1 : (la.k : ℝ) * (n : ℝ) ≤ (la.k : ℝ) * (100 * ‖zA‖) :=
        mul_le_mul_of_nonneg_left hn_le hak
      linarith
    have hgB : ((D.vb.getD i 0 : ℤ) : ℝ) ≤ ((n : ℝ) + 1) * ((cvS : ℝ) * gap lb.c zB) := by
      have h1 : (lb.k : ℝ) * 50 ≤ (lb.k : ℝ) * (((n : ℝ) + 1) * ‖zB‖) :=
        mul_le_mul_of_nonneg_left hρB hbk
      have h2 : ((n : ℝ) + 1) * ((lb.k : ℝ) * ‖zB‖ - (lb.h : ℝ)) ≤
          ((n : ℝ) + 1) * ((cvS : ℝ) * gap lb.c zB) := mul_le_mul_of_nonneg_left hbl hn1.le
      nlinarith
    have hSpos : (0 : ℝ) < (cvS : ℝ) := by rw [hS]; norm_num
    have hga0 : 0 ≤ gap la.c zA := by
      have h1 : 0 ≤ 100 * ((cvS : ℝ) * gap la.c zA) := le_trans hva0R hgA
      by_contra hcon
      have h2 : (cvS : ℝ) * gap la.c zA < 0 := mul_neg_of_pos_of_neg hSpos (not_le.mp hcon)
      linarith
    have hgb0 : 0 ≤ gap lb.c zB := by
      have h1 : 0 ≤ ((n : ℝ) + 1) * ((cvS : ℝ) * gap lb.c zB) := le_trans hvb0R hgB
      by_contra hcon
      have h2 : (cvS : ℝ) * gap lb.c zB < 0 := mul_neg_of_pos_of_neg hSpos (not_le.mp hcon)
      have h3 : ((n : ℝ) + 1) * ((cvS : ℝ) * gap lb.c zB) < 0 := mul_neg_of_pos_of_neg hn1 h2
      linarith
    refine ⟨la.c, hamem, lb.c, hbmem, hga0, hgb0, ?_, ?_⟩
    · -- the sum
      have h1 : 90 * (cvS : ℝ) * ((n : ℝ) + 1) ≤
          100 * ((cvS : ℝ) * gap la.c zA) * ((n : ℝ) + 1) +
            100 * (((n : ℝ) + 1) * ((cvS : ℝ) * gap lb.c zB)) := by
        have h2 : ((C.va.getD i 0 : ℤ) : ℝ) * ((n : ℝ) + 1) ≤
            100 * ((cvS : ℝ) * gap la.c zA) * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hgA hn1.le
        linarith
      have h3 : 100 * ((cvS : ℝ) * gap la.c zA) * ((n : ℝ) + 1) +
            100 * (((n : ℝ) + 1) * ((cvS : ℝ) * gap lb.c zB)) =
          (100 * (cvS : ℝ) * ((n : ℝ) + 1)) * (gap la.c zA + gap lb.c zB) := by ring
      have h4 : 90 * (cvS : ℝ) * ((n : ℝ) + 1) = (100 * (cvS : ℝ) * ((n : ℝ) + 1)) * (9 / 10) := by
        ring
      rw [h3, h4] at h1
      exact le_of_mul_le_mul_left h1 (by positivity)
    · -- the maximum
      rcases hp2 with h | h
      · left
        have hR : 50 * (cvS : ℝ) ≤ ((C.va.getD i 0 : ℤ) : ℝ) := by exact_mod_cast h
        have h1 : (100 * (cvS : ℝ)) * (1 / 2) ≤ (100 * (cvS : ℝ)) * gap la.c zA := by linarith
        exact le_of_mul_le_mul_left h1 (by positivity)
      · right
        have hR : ((n : ℝ) + 1) * (cvS : ℝ) ≤ 2 * ((D.vb.getD i 0 : ℤ) : ℝ) := by exact_mod_cast h
        have h1 : (2 * ((n : ℝ) + 1) * (cvS : ℝ)) * (1 / 2) ≤
            (2 * ((n : ℝ) + 1) * (cvS : ℝ)) * gap lb.c zB := by linarith
        exact le_of_mul_le_mul_left h1 (by positivity)

theorem cover (zA zB : ℂ) (hA : ‖zA‖ ≤ 1) (hB : ‖zB‖ ≤ 1) (hp : 1 / 2 ≤ ‖zA‖ * ‖zB‖)
    (hn : (zA * conj zB).re ≤ 0) :
    ∃ a ∈ certs, ∃ b ∈ certs, 0 ≤ gap a zA ∧ 0 ≤ gap b zB ∧ 9 / 10 ≤ gap a zA + gap b zB := by
  obtain ⟨a, ha, b, hb, h1, h2, h3, _⟩ := cv_main zA zB hA hB hp hn
  exact ⟨a, ha, b, hb, h1, h2, h3⟩

theorem cover_max (zA zB : ℂ) (hA : ‖zA‖ ≤ 1) (hB : ‖zB‖ ≤ 1) (hp : 1 / 2 ≤ ‖zA‖ * ‖zB‖)
    (hn : (zA * conj zB).re ≤ 0) :
    (∃ c ∈ certs, 1 / 2 ≤ gap c zA) ∨ (∃ c ∈ certs, 1 / 2 ≤ gap c zB) := by
  obtain ⟨a, ha, b, hb, _, _, _, h4⟩ := cv_main zA zB hA hB hp hn
  rcases h4 with h | h
  · exact Or.inl ⟨a, ha, h⟩
  · exact Or.inr ⟨b, hb, h⟩

end
end BShift

namespace BShift
open Finset
open scoped ComplexConjugate
open BSTransferArith (Tilt potential tiltNegY)
noncomputable section

/-- The tilted sum of length `m` is Lipschitz with constant `8 pi 2 ^ (m + 1)`. -/
theorem jm_lip (c : Tilt) (hc : c ∈ certs) (m : ℕ) (s t : ℝ) :
    |psum c m s - psum c m t| ≤ 8 * Real.pi * (2 : ℝ) ^ (m + 1) * |s - t| := by
  induction m with
  | zero =>
    have h0 : ∀ x : ℝ, psum c 0 x = 0 := fun x => by
      unfold psum
      rw [Finset.range_zero, Finset.sum_empty]
    rw [h0 s, h0 t, sub_zero, abs_zero]
    positivity
  | succ m ih =>
    have hs : ∀ x : ℝ, psum c (m + 1) x =
        psum c m x + potential c ((2 : ℝ) ^ (m + 1) * x) := fun x => by
      unfold psum
      rw [Finset.sum_range_succ]
    have hc0 : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by positivity
    have h1 : |potential c ((2 : ℝ) ^ (m + 1) * s) - potential c ((2 : ℝ) ^ (m + 1) * t)| ≤
        8 * Real.pi * (2 : ℝ) ^ (m + 1) * |s - t| := by
      refine le_trans (cf_pot_lip c hc _ _) ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg hc0]
      exact le_of_eq (by ring)
    have h2 : psum c (m + 1) s - psum c (m + 1) t = (psum c m s - psum c m t) +
        (potential c ((2 : ℝ) ^ (m + 1) * s) - potential c ((2 : ℝ) ^ (m + 1) * t)) := by
      rw [hs s, hs t]
      ring
    rw [h2]
    calc |(psum c m s - psum c m t) +
          (potential c ((2 : ℝ) ^ (m + 1) * s) - potential c ((2 : ℝ) ^ (m + 1) * t))|
        ≤ |psum c m s - psum c m t| +
          |potential c ((2 : ℝ) ^ (m + 1) * s) - potential c ((2 : ℝ) ^ (m + 1) * t)| :=
          abs_add_le _ _
      _ ≤ 8 * Real.pi * (2 : ℝ) ^ (m + 1) * |s - t| +
          8 * Real.pi * (2 : ℝ) ^ (m + 1) * |s - t| := add_le_add ih h1
      _ = 8 * Real.pi * (2 : ℝ) ^ (m + 1 + 1) * |s - t| := by
          rw [pow_succ (2 : ℝ) (m + 1)]
          ring

/-- On the cell number `k` of level `m` the tilted sum of length `m` stays within `16 pi` of
its value at the left end. -/
theorem jm_cell (c : Tilt) (hc : c ∈ certs) (m k : ℕ) (t : ℝ)
    (h1 : (k : ℝ) / (2 : ℝ) ^ m ≤ t) (h2 : t ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ m) :
    |psum c m t - psum c m ((k : ℝ) / (2 : ℝ) ^ m)| ≤ 16 * Real.pi := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have e : ((k : ℝ) + 1) / (2 : ℝ) ^ m = (k : ℝ) / (2 : ℝ) ^ m + 1 / (2 : ℝ) ^ m := by ring
  have hinv : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ m := by positivity
  have hd : |t - (k : ℝ) / (2 : ℝ) ^ m| ≤ 1 / (2 : ℝ) ^ m := by
    rw [abs_le]
    constructor
    · linarith
    · linarith
  have h3 := jm_lip c hc m t ((k : ℝ) / (2 : ℝ) ^ m)
  have hc0 : (0 : ℝ) ≤ 8 * Real.pi * (2 : ℝ) ^ (m + 1) := by positivity
  have h4 : 8 * Real.pi * (2 : ℝ) ^ (m + 1) * |t - (k : ℝ) / (2 : ℝ) ^ m| ≤
      8 * Real.pi * (2 : ℝ) ^ (m + 1) * (1 / (2 : ℝ) ^ m) :=
    mul_le_mul_of_nonneg_left hd hc0
  have h5 : (2 : ℝ) ^ m * (1 / (2 : ℝ) ^ m) = 1 := by
    rw [mul_one_div, div_self hpow.ne']
  have h6 : 8 * Real.pi * (2 : ℝ) ^ (m + 1) * (1 / (2 : ℝ) ^ m) = 16 * Real.pi := by
    rw [pow_succ (2 : ℝ) m]
    calc 8 * Real.pi * ((2 : ℝ) ^ m * 2) * (1 / (2 : ℝ) ^ m)
        = 16 * Real.pi * ((2 : ℝ) ^ m * (1 / (2 : ℝ) ^ m)) := by ring
      _ = 16 * Real.pi := by rw [h5, mul_one]
  linarith

/-- The tilted sums have period one. -/
theorem jm_psum_add_one (c : Tilt) (n : ℕ) (x : ℝ) : psum c n (x + 1) = psum c n x := by
  unfold psum
  apply Finset.sum_congr rfl
  intro j _
  have e : (2 : ℝ) ^ (j + 1) * (x + 1) =
      (2 : ℝ) ^ (j + 1) * x + (((2 : ℤ) ^ (j + 1) : ℤ) : ℝ) := by
    push_cast
    ring
  rw [e, cf_pot_periodic]

/-- Decoupling on dyadic cells: a function that is almost constant on the cells of level `m`
against a periodic function of `2 ^ m t`. -/
theorem jm_core (F G : ℝ → ℝ) (hF : Continuous F) (hG : Continuous G)
    (hG0 : ∀ x, 0 ≤ G x) (hper : Function.Periodic G 1) (m : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hvar : ∀ k : ℕ, ∀ t : ℝ, (k : ℝ) / (2 : ℝ) ^ m ≤ t → t ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ m →
      F t ≤ D * F ((k : ℝ) / (2 : ℝ) ^ m) ∧ F ((k : ℝ) / (2 : ℝ) ^ m) ≤ D * F t) :
    (∫ t in (0 : ℝ)..1, F t * G ((2 : ℝ) ^ m * t)) ≤
      D ^ 2 * ((∫ t in (0 : ℝ)..1, F t) * ∫ t in (0 : ℝ)..1, G t) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hIG : 0 ≤ ∫ t in (0 : ℝ)..1, G t :=
    intervalIntegral.integral_nonneg zero_le_one (fun t _ => hG0 t)
  have hGc : Continuous (fun t : ℝ => G ((2 : ℝ) ^ m * t)) :=
    hG.comp (continuous_const.mul continuous_id)
  have hFG : Continuous (fun t : ℝ => F t * G ((2 : ℝ) ^ m * t)) := hF.mul hGc
  have hL := Packet34.split_dyadic m (fun t : ℝ => F t * G ((2 : ℝ) ^ m * t))
    (hFG.intervalIntegrable 0 1)
  have hR := Packet34.split_dyadic m F (hF.intervalIntegrable 0 1)
  rw [hL, hR, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have hlohi : (k : ℝ) / (2 : ℝ) ^ m ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ m :=
    div_le_div_of_nonneg_right (by linarith) hpow.le
  have hGcell : (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m),
      G ((2 : ℝ) ^ m * t)) = ((2 : ℝ) ^ m)⁻¹ * ∫ t in (0 : ℝ)..1, G t := by
    rw [intervalIntegral.integral_comp_mul_left G hpow.ne']
    have e1 : (2 : ℝ) ^ m * ((k : ℝ) / (2 : ℝ) ^ m) = (k : ℝ) :=
      mul_div_cancel₀ _ hpow.ne'
    have e2 : (2 : ℝ) ^ m * (((k : ℝ) + 1) / (2 : ℝ) ^ m) = (k : ℝ) + 1 :=
      mul_div_cancel₀ _ hpow.ne'
    rw [e1, e2, smul_eq_mul]
    have h := hper.intervalIntegral_add_eq (k : ℝ) 0
    rw [zero_add] at h
    rw [h]
  have h1 : (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m),
      F t * G ((2 : ℝ) ^ m * t)) ≤
      ∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m),
        D * F ((k : ℝ) / (2 : ℝ) ^ m) * G ((2 : ℝ) ^ m * t) := by
    apply intervalIntegral.integral_mono_on hlohi (hFG.intervalIntegrable _ _)
      ((continuous_const.mul hGc).intervalIntegrable _ _)
    intro t ht
    exact mul_le_mul_of_nonneg_right (hvar k t ht.1 ht.2).1 (hG0 _)
  have h2 : (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m),
        D * F ((k : ℝ) / (2 : ℝ) ^ m) * G ((2 : ℝ) ^ m * t)) =
      D * (F ((k : ℝ) / (2 : ℝ) ^ m) * ((2 : ℝ) ^ m)⁻¹) * ∫ t in (0 : ℝ)..1, G t := by
    rw [intervalIntegral.integral_const_mul, hGcell]
    ring
  have h3 : F ((k : ℝ) / (2 : ℝ) ^ m) * ((2 : ℝ) ^ m)⁻¹ ≤
      D * ∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), F t := by
    have h4 : (∫ _t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m),
        F ((k : ℝ) / (2 : ℝ) ^ m)) = F ((k : ℝ) / (2 : ℝ) ^ m) * ((2 : ℝ) ^ m)⁻¹ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have e : ((k : ℝ) + 1) / (2 : ℝ) ^ m - (k : ℝ) / (2 : ℝ) ^ m = ((2 : ℝ) ^ m)⁻¹ := by
        ring
      rw [e, mul_comm]
    rw [← h4, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hlohi (continuous_const.intervalIntegrable _ _)
      ((continuous_const.mul hF).intervalIntegrable _ _)
    intro t ht
    exact (hvar k t ht.1 ht.2).2
  have h5 : D * (F ((k : ℝ) / (2 : ℝ) ^ m) * ((2 : ℝ) ^ m)⁻¹) ≤
      D * (D * ∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), F t) :=
    mul_le_mul_of_nonneg_left h3 hD
  calc (∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m),
        F t * G ((2 : ℝ) ^ m * t))
      ≤ D * (F ((k : ℝ) / (2 : ℝ) ^ m) * ((2 : ℝ) ^ m)⁻¹) * ∫ t in (0 : ℝ)..1, G t := by
        rw [← h2]
        exact h1
    _ ≤ D * (D * ∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), F t) *
          ∫ t in (0 : ℝ)..1, G t := mul_le_mul_of_nonneg_right h5 hIG
    _ = D ^ 2 * ((∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), F t) *
          ∫ t in (0 : ℝ)..1, G t) := by ring

theorem joint_moment : ∀ a ∈ certs, ∀ b ∈ certs, ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ,
    (∫ t in (0 : ℝ)..1, Real.exp (psum a m t + psum b n ((2 : ℝ) ^ m * t))) ≤
      C * Real.exp ((m : ℝ) * lam a + (n : ℝ) * lam b) := by
  intro a ha b hb
  obtain ⟨Ca, hCa, hA⟩ := cf_moment a ha
  obtain ⟨Cb, hCb, hB⟩ := cf_moment b hb
  refine ⟨Real.exp (16 * Real.pi) ^ 2 * (Ca * Cb), by positivity, fun m n => ?_⟩
  have hF : Continuous (fun t : ℝ => Real.exp (psum a m t)) :=
    Real.continuous_exp.comp (cf_psum_continuous a m)
  have hG : Continuous (fun t : ℝ => Real.exp (psum b n t)) :=
    Real.continuous_exp.comp (cf_psum_continuous b n)
  have hper : Function.Periodic (fun t : ℝ => Real.exp (psum b n t)) 1 := by
    intro x
    show Real.exp (psum b n (x + 1)) = Real.exp (psum b n x)
    rw [jm_psum_add_one]
  have hvar : ∀ k : ℕ, ∀ t : ℝ, (k : ℝ) / (2 : ℝ) ^ m ≤ t →
      t ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ m →
      Real.exp (psum a m t) ≤
          Real.exp (16 * Real.pi) * Real.exp (psum a m ((k : ℝ) / (2 : ℝ) ^ m)) ∧
        Real.exp (psum a m ((k : ℝ) / (2 : ℝ) ^ m)) ≤
          Real.exp (16 * Real.pi) * Real.exp (psum a m t) := by
    intro k t h1 h2
    have h := abs_le.mp (jm_cell a ha m k t h1 h2)
    rw [← Real.exp_add, ← Real.exp_add]
    exact ⟨Real.exp_le_exp.mpr (by linarith [h.2]), Real.exp_le_exp.mpr (by linarith [h.1])⟩
  have hcore := jm_core (fun t : ℝ => Real.exp (psum a m t))
    (fun t : ℝ => Real.exp (psum b n t)) hF hG (fun x => (Real.exp_pos _).le) hper m
    (Real.exp (16 * Real.pi)) (Real.exp_pos _).le hvar
  have hint : (∫ t in (0 : ℝ)..1, Real.exp (psum a m t + psum b n ((2 : ℝ) ^ m * t))) =
      ∫ t in (0 : ℝ)..1, Real.exp (psum a m t) * Real.exp (psum b n ((2 : ℝ) ^ m * t)) := by
    apply intervalIntegral.integral_congr
    intro t _
    exact Real.exp_add _ _
  rw [hint]
  refine le_trans hcore ?_
  have hIb0 : 0 ≤ ∫ t in (0 : ℝ)..1, Real.exp (psum b n t) :=
    intervalIntegral.integral_nonneg zero_le_one (fun t _ => (Real.exp_pos _).le)
  have hCa0 : 0 ≤ Ca * Real.exp ((m : ℝ) * lam a) := by positivity
  have hprod : (∫ t in (0 : ℝ)..1, Real.exp (psum a m t)) *
        (∫ t in (0 : ℝ)..1, Real.exp (psum b n t)) ≤
      (Ca * Real.exp ((m : ℝ) * lam a)) * (Cb * Real.exp ((n : ℝ) * lam b)) :=
    mul_le_mul (hA m) (hB n) hIb0 hCa0
  calc Real.exp (16 * Real.pi) ^ 2 * ((∫ t in (0 : ℝ)..1, Real.exp (psum a m t)) *
          ∫ t in (0 : ℝ)..1, Real.exp (psum b n t))
      ≤ Real.exp (16 * Real.pi) ^ 2 *
          ((Ca * Real.exp ((m : ℝ) * lam a)) * (Cb * Real.exp ((n : ℝ) * lam b))) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = Real.exp (16 * Real.pi) ^ 2 * (Ca * Cb) *
          Real.exp ((m : ℝ) * lam a + (n : ℝ) * lam b) := by
        rw [Real.exp_add]
        ring

end
end BShift

namespace BShift
open Finset
open scoped ComplexConjugate
open BSTransferArith (Tilt potential tiltNegY)
noncomputable section

/-- The tilted sum of length `m` is Lipschitz with constant `8 pi 2 ^ (m + 1)`. -/
theorem hd_lip (c : Tilt) (hc : c ∈ certs) (m : ℕ) (s t : ℝ) :
    |psum c m s - psum c m t| ≤ 8 * Real.pi * (2 : ℝ) ^ (m + 1) * |s - t| := by
  induction m with
  | zero =>
    have h0 : ∀ x : ℝ, psum c 0 x = 0 := fun x => by
      unfold psum
      rw [Finset.range_zero, Finset.sum_empty]
    rw [h0 s, h0 t, sub_zero, abs_zero]
    positivity
  | succ m ih =>
    have hs : ∀ x : ℝ, psum c (m + 1) x =
        psum c m x + potential c ((2 : ℝ) ^ (m + 1) * x) := fun x => by
      unfold psum
      rw [Finset.sum_range_succ]
    have hc0 : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by positivity
    have h1 : |potential c ((2 : ℝ) ^ (m + 1) * s) - potential c ((2 : ℝ) ^ (m + 1) * t)| ≤
        8 * Real.pi * (2 : ℝ) ^ (m + 1) * |s - t| := by
      refine le_trans (cf_pot_lip c hc _ _) ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg hc0]
      exact le_of_eq (by ring)
    have h2 : psum c (m + 1) s - psum c (m + 1) t = (psum c m s - psum c m t) +
        (potential c ((2 : ℝ) ^ (m + 1) * s) - potential c ((2 : ℝ) ^ (m + 1) * t)) := by
      rw [hs s, hs t]
      ring
    rw [h2]
    calc |(psum c m s - psum c m t) +
          (potential c ((2 : ℝ) ^ (m + 1) * s) - potential c ((2 : ℝ) ^ (m + 1) * t))|
        ≤ |psum c m s - psum c m t| +
          |potential c ((2 : ℝ) ^ (m + 1) * s) - potential c ((2 : ℝ) ^ (m + 1) * t)| :=
          abs_add_le _ _
      _ ≤ 8 * Real.pi * (2 : ℝ) ^ (m + 1) * |s - t| +
          8 * Real.pi * (2 : ℝ) ^ (m + 1) * |s - t| := add_le_add ih h1
      _ = 8 * Real.pi * (2 : ℝ) ^ (m + 1 + 1) * |s - t| := by
          rw [pow_succ (2 : ℝ) (m + 1)]
          ring

/-- On one cell of level `KK X` the joint tilted sum varies by at most `32 pi`. -/
theorem hd_cell (a b : Tilt) (ha : a ∈ certs) (hb : b ∈ certs) (X k : ℕ) (t s : ℝ)
    (ht : t ∈ Packet34.J (KK X) k) (hs : s ∈ Packet34.J (KK X) k) :
    |jt a b X t - jt a b X s| ≤ 32 * Real.pi := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ KK X := by positivity
  rw [Packet34.mem_J] at ht hs
  have e : ((k : ℝ) + 1) / (2 : ℝ) ^ KK X =
      (k : ℝ) / (2 : ℝ) ^ KK X + 1 / (2 : ℝ) ^ KK X := by ring
  have hd : |t - s| ≤ 1 / (2 : ℝ) ^ KK X := by
    rw [abs_le]
    constructor
    · linarith [ht.1, hs.2]
    · linarith [ht.2, hs.1]
  have hK : (2 : ℝ) ^ KK X = (2 : ℝ) ^ nA X * (2 : ℝ) ^ nB X := by
    rw [← pow_add, sz_add]
  have hAK : nA X ≤ KK X := by
    have h := sz_add X
    omega
  have hApos : (0 : ℝ) < (2 : ℝ) ^ nA X := by positivity
  have hAleK : (2 : ℝ) ^ nA X ≤ (2 : ℝ) ^ KK X :=
    pow_le_pow_right₀ (by norm_num) hAK
  have h4 : (2 : ℝ) ^ KK X * |t - s| ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hd hpow.le
    rwa [mul_one_div, div_self hpow.ne'] at h
  have h5 : (2 : ℝ) ^ nA X * |t - s| ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right hAleK (abs_nonneg _)) h4
  have h1 := hd_lip a ha (nA X) t s
  have h2 := hd_lip b hb (nB X) ((2 : ℝ) ^ nA X * t) ((2 : ℝ) ^ nA X * s)
  have h3 : |(2 : ℝ) ^ nA X * t - (2 : ℝ) ^ nA X * s| = (2 : ℝ) ^ nA X * |t - s| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hApos.le]
  rw [h3] at h2
  have e1 : 8 * Real.pi * (2 : ℝ) ^ (nA X + 1) * |t - s| =
      16 * Real.pi * ((2 : ℝ) ^ nA X * |t - s|) := by
    rw [pow_succ]
    ring
  have e2 : 8 * Real.pi * (2 : ℝ) ^ (nB X + 1) * ((2 : ℝ) ^ nA X * |t - s|) =
      16 * Real.pi * ((2 : ℝ) ^ KK X * |t - s|) := by
    rw [pow_succ, hK]
    ring
  rw [e1] at h1
  rw [e2] at h2
  have hpi : (0 : ℝ) ≤ 16 * Real.pi := by positivity
  have h7 : 16 * Real.pi * ((2 : ℝ) ^ nA X * |t - s|) ≤ 16 * Real.pi :=
    mul_le_of_le_one_right hpi h5
  have h8 : 16 * Real.pi * ((2 : ℝ) ^ KK X * |t - s|) ≤ 16 * Real.pi :=
    mul_le_of_le_one_right hpi h4
  have h9 : jt a b X t - jt a b X s = (psum a (nA X) t - psum a (nA X) s) +
      (psum b (nB X) ((2 : ℝ) ^ nA X * t) - psum b (nB X) ((2 : ℝ) ^ nA X * s)) := by
    unfold jt
    ring
  rw [h9]
  have h10 := abs_add_le (psum a (nA X) t - psum a (nA X) s)
    (psum b (nB X) ((2 : ℝ) ^ nA X * t) - psum b (nB X) ((2 : ℝ) ^ nA X * s))
  linarith

/-- The counting step: a family of cells on which a nonnegative continuous function is at
least one has at most `2 ^ m` times its integral many members. -/
theorem hd_core (m : ℕ) (H : Finset ℕ) (hH : H ⊆ Finset.range (2 ^ m)) (g : ℝ → ℝ)
    (hg : Continuous g) (h0 : ∀ t, 0 ≤ g t)
    (h1 : ∀ k ∈ H, ∀ t ∈ Packet34.J m k, 1 ≤ g t) :
    (H.card : ℝ) ≤ (2 : ℝ) ^ m * ∫ t in (0 : ℝ)..1, g t := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hlohi : ∀ k : ℕ, (k : ℝ) / (2 : ℝ) ^ m ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ m := fun k =>
    div_le_div_of_nonneg_right (by linarith) hpow.le
  have hnonneg : ∀ k : ℕ,
      0 ≤ ∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), g t := fun k =>
    intervalIntegral.integral_nonneg (hlohi k) (fun t _ => h0 t)
  have hhit : ∀ k ∈ H, 1 / (2 : ℝ) ^ m ≤
      ∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), g t := by
    intro k hk
    have hc : (∫ _t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), (1 : ℝ)) =
        1 / (2 : ℝ) ^ m := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
      ring
    rw [← hc]
    apply intervalIntegral.integral_mono_on (hlohi k) (continuous_const.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)
    intro t ht
    exact h1 k hk t ht
  have hsum : (H.card : ℝ) * (1 / (2 : ℝ) ^ m) ≤
      ∑ k ∈ Finset.range (2 ^ m),
        ∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), g t := by
    calc (H.card : ℝ) * (1 / (2 : ℝ) ^ m)
        = ∑ _k ∈ H, (1 / (2 : ℝ) ^ m) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ H,
            ∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), g t :=
          Finset.sum_le_sum hhit
      _ ≤ ∑ k ∈ Finset.range (2 ^ m),
            ∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), g t :=
          Finset.sum_le_sum_of_subset_of_nonneg hH (fun k _ _ => hnonneg k)
  rw [Packet34.split_dyadic m g (hg.intervalIntegrable 0 1)]
  have hcard : (H.card : ℝ) = (2 : ℝ) ^ m * ((H.card : ℝ) * (1 / (2 : ℝ) ^ m)) := by
    rw [mul_one_div, mul_div_cancel₀ _ hpow.ne']
  rw [hcard]
  exact mul_le_mul_of_nonneg_left hsum hpow.le

/-- A constant that works for every member of a list. -/
theorem hd_list (α : Type) (l : List α) (P : α → ℝ → Prop)
    (hmono : ∀ x : α, ∀ C C' : ℝ, C ≤ C' → P x C → P x C')
    (h : ∀ x ∈ l, ∃ C : ℝ, 0 < C ∧ P x C) : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ l, P x C := by
  induction l with
  | nil => exact ⟨1, one_pos, fun x hx => by cases hx⟩
  | cons y l ih =>
    obtain ⟨C1, h1, hP1⟩ := h y (List.mem_cons.mpr (Or.inl rfl))
    obtain ⟨C2, h2, hP2⟩ := ih (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))
    refine ⟨max C1 C2, lt_max_of_lt_left h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with hxy | hx'
    · rw [hxy]
      exact hmono _ _ _ (le_max_left _ _) hP1
    · exact hmono _ _ _ (le_max_right _ _) (hP2 x hx')

/-- The joint moment bound with one constant for all pairs of certificates. -/
theorem hd_unif : ∃ C : ℝ, 0 < C ∧ ∀ a ∈ certs, ∀ b ∈ certs, ∀ m n : ℕ,
    (∫ t in (0 : ℝ)..1, Real.exp (psum a m t + psum b n ((2 : ℝ) ^ m * t))) ≤
      C * Real.exp ((m : ℝ) * lam a + (n : ℝ) * lam b) := by
  apply hd_list Tilt certs (fun a C => ∀ b ∈ certs, ∀ m n : ℕ,
    (∫ t in (0 : ℝ)..1, Real.exp (psum a m t + psum b n ((2 : ℝ) ^ m * t))) ≤
      C * Real.exp ((m : ℝ) * lam a + (n : ℝ) * lam b))
  · intro a C C' hCC h b hb m n
    exact le_trans (h b hb m n) (mul_le_mul_of_nonneg_right hCC (Real.exp_pos _).le)
  · intro a ha
    apply hd_list Tilt certs (fun b C => ∀ m n : ℕ,
      (∫ t in (0 : ℝ)..1, Real.exp (psum a m t + psum b n ((2 : ℝ) ^ m * t))) ≤
        C * Real.exp ((m : ℝ) * lam a + (n : ℝ) * lam b))
    · intro b C C' hCC h m n
      exact le_trans (h m n) (mul_le_mul_of_nonneg_right hCC (Real.exp_pos _).le)
    · intro b hb
      exact joint_moment a ha b hb

/-- The numerical inequality behind the rate `13 / 10`. -/
theorem hd_num : Real.exp (-(9 / 20 : ℝ)) ≤ 13 / 20 := by
  have h := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 20)
  have hpos : 0 < Real.exp (9 / 20 : ℝ) := Real.exp_pos _
  rw [Real.exp_neg, inv_le_comm₀ hpos (by norm_num)]
  have h2 : ((13 / 20 : ℝ))⁻¹ ≤ 1 + 9 / 20 + (9 / 20) ^ 2 / 2 := by norm_num
  linarith

/-- The decay in the lower band beats the number of cells up to the rate `13 / 10`. -/
theorem hd_rate (X : ℕ) : (2 : ℝ) ^ KK X * Real.exp (-(9 / 10 * (nA X : ℝ))) ≤
    Real.exp (9 / 20) * (13 / 10 : ℝ) ^ KK X := by
  have hK : KK X ≤ 2 * nA X + 1 := by
    unfold KK nA
    omega
  have hKR : (KK X : ℝ) ≤ 2 * (nA X : ℝ) + 1 := by exact_mod_cast hK
  have h1 : Real.exp (-(9 / 10 * (nA X : ℝ))) ≤
      Real.exp (9 / 20 + (KK X : ℝ) * (-(9 / 20))) :=
    Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (9 / 20 + (KK X : ℝ) * (-(9 / 20))) =
      Real.exp (9 / 20) * Real.exp (-(9 / 20)) ^ KK X := by
    rw [Real.exp_add, Real.exp_nat_mul]
  have h3 : Real.exp (-(9 / 20 : ℝ)) ^ KK X ≤ (13 / 20 : ℝ) ^ KK X :=
    pow_le_pow_left₀ (Real.exp_pos _).le hd_num _
  have h4 : (2 : ℝ) ^ KK X * (13 / 20 : ℝ) ^ KK X = (13 / 10 : ℝ) ^ KK X := by
    rw [← mul_pow]
    norm_num
  have h5 : Real.exp (-(9 / 10 * (nA X : ℝ))) ≤
      Real.exp (9 / 20) * (13 / 20 : ℝ) ^ KK X := by
    rw [h2] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)
  calc (2 : ℝ) ^ KK X * Real.exp (-(9 / 10 * (nA X : ℝ)))
      ≤ (2 : ℝ) ^ KK X * (Real.exp (9 / 20) * (13 / 20 : ℝ) ^ KK X) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = Real.exp (9 / 20) * ((2 : ℝ) ^ KK X * (13 / 20 : ℝ) ^ KK X) := by ring
    _ = Real.exp (9 / 20) * (13 / 10 : ℝ) ^ KK X := by rw [h4]

/-- The hit cells of one pair of certificates. -/
theorem hd_pair (C : ℝ) (hC : 0 < C)
    (hJ : ∀ a ∈ certs, ∀ b ∈ certs, ∀ m n : ℕ,
      (∫ t in (0 : ℝ)..1, Real.exp (psum a m t + psum b n ((2 : ℝ) ^ m * t))) ≤
        C * Real.exp ((m : ℝ) * lam a + (n : ℝ) * lam b))
    (a b : Tilt) (ha : a ∈ certs) (hb : b ∈ certs) (X : ℕ) (H : Finset ℕ)
    (hH : H ⊆ Finset.range (2 ^ KK X))
    (hhit : ∀ k ∈ H, ∃ t ∈ Packet34.J (KK X) k, thr a b X ≤ jt a b X t) :
    (H.card : ℝ) ≤
      C * Real.exp (32 * Real.pi) * Real.exp (9 / 20) * (13 / 10 : ℝ) ^ KK X := by
  have hjc : Continuous (fun t : ℝ => jt a b X t) := by
    unfold jt
    exact (cf_psum_continuous a (nA X)).add
      ((cf_psum_continuous b (nB X)).comp (continuous_const.mul continuous_id))
  have hg : Continuous (fun t : ℝ =>
      Real.exp (32 * Real.pi - thr a b X) * Real.exp (jt a b X t)) :=
    continuous_const.mul (Real.continuous_exp.comp hjc)
  have h1 : ∀ k ∈ H, ∀ t ∈ Packet34.J (KK X) k,
      1 ≤ Real.exp (32 * Real.pi - thr a b X) * Real.exp (jt a b X t) := by
    intro k hk t ht
    obtain ⟨s, hs, hτ⟩ := hhit k hk
    have hv := (abs_le.mp (hd_cell a b ha hb X k t s ht hs)).1
    rw [← Real.exp_add]
    apply Real.one_le_exp_iff.mpr
    linarith
  have hcore := hd_core (KK X) H hH
    (fun t : ℝ => Real.exp (32 * Real.pi - thr a b X) * Real.exp (jt a b X t)) hg
    (fun t => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) h1
  refine le_trans hcore ?_
  rw [intervalIntegral.integral_const_mul]
  have h2 : (∫ t in (0 : ℝ)..1, Real.exp (jt a b X t)) ≤
      C * Real.exp ((nA X : ℝ) * lam a + (nB X : ℝ) * lam b) := hJ a ha b hb (nA X) (nB X)
  have e : Real.exp (32 * Real.pi - thr a b X) *
      Real.exp ((nA X : ℝ) * lam a + (nB X : ℝ) * lam b) =
      Real.exp (32 * Real.pi) * Real.exp (-(9 / 10 * (nA X : ℝ))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold thr
    ring
  have hrate := hd_rate X
  have hCe : (0 : ℝ) ≤ C * Real.exp (32 * Real.pi) :=
    mul_nonneg hC.le (Real.exp_pos _).le
  calc (2 : ℝ) ^ KK X * (Real.exp (32 * Real.pi - thr a b X) *
        ∫ t in (0 : ℝ)..1, Real.exp (jt a b X t))
      ≤ (2 : ℝ) ^ KK X * (Real.exp (32 * Real.pi - thr a b X) *
          (C * Real.exp ((nA X : ℝ) * lam a + (nB X : ℝ) * lam b))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
          (by positivity)
    _ = (2 : ℝ) ^ KK X * C * (Real.exp (32 * Real.pi - thr a b X) *
          Real.exp ((nA X : ℝ) * lam a + (nB X : ℝ) * lam b)) := by ring
    _ = C * Real.exp (32 * Real.pi) *
          ((2 : ℝ) ^ KK X * Real.exp (-(9 / 10 * (nA X : ℝ)))) := by
        rw [e]
        ring
    _ ≤ C * Real.exp (32 * Real.pi) * (Real.exp (9 / 20) * (13 / 10 : ℝ) ^ KK X) :=
        mul_le_mul_of_nonneg_left hrate hCe
    _ = C * Real.exp (32 * Real.pi) * Real.exp (9 / 20) * (13 / 10 : ℝ) ^ KK X := by ring

/-- Membership in the family of hit cells. -/
theorem hd_mem (X k : ℕ) (hk : k ∈ hitc X) : k < 2 ^ KK X ∧ ∃ t ∈ Packet34.J (KK X) k,
    ∃ a ∈ certs, ∃ b ∈ certs, thr a b X ≤ jt a b X t := by
  classical
  unfold hitc at hk
  rw [Finset.mem_filter, Finset.mem_range] at hk
  exact hk

/-- Union bound over the pairs of members of a list of tilts. -/
theorem hd_union (L : List Tilt) (X : ℕ) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ a ∈ L, ∀ b ∈ L, ∀ H : Finset ℕ, H ⊆ Finset.range (2 ^ KK X) →
      (∀ k ∈ H, ∃ t ∈ Packet34.J (KK X) k, thr a b X ≤ jt a b X t) → (H.card : ℝ) ≤ B)
    (H : Finset ℕ) (hH : H ⊆ Finset.range (2 ^ KK X))
    (hhit : ∀ k ∈ H, ∃ t ∈ Packet34.J (KK X) k, ∃ a ∈ L, ∃ b ∈ L,
      thr a b X ≤ jt a b X t) :
    (H.card : ℝ) ≤ ((L.length : ℕ) : ℝ) ^ 2 * B := by
  classical
  have hsub : H ⊆ (L.toFinset ×ˢ L.toFinset).biUnion (fun p : Tilt × Tilt =>
      (Finset.range (2 ^ KK X)).filter (fun k => ∃ t ∈ Packet34.J (KK X) k,
        thr p.1 p.2 X ≤ jt p.1 p.2 X t)) := by
    intro k hk
    obtain ⟨t, ht, a, ha, b, hb, h⟩ := hhit k hk
    exact Finset.mem_biUnion.mpr ⟨(a, b),
      Finset.mem_product.mpr ⟨List.mem_toFinset.mpr ha, List.mem_toFinset.mpr hb⟩,
      Finset.mem_filter.mpr ⟨hH hk, t, ht, h⟩⟩
  have hScard : (L.toFinset ×ˢ L.toFinset).card ≤ L.length * L.length := by
    rw [Finset.card_product]
    exact Nat.mul_le_mul (List.toFinset_card_le L) (List.toFinset_card_le L)
  have hBp : ∀ p ∈ L.toFinset ×ˢ L.toFinset,
      ((((Finset.range (2 ^ KK X)).filter (fun k => ∃ t ∈ Packet34.J (KK X) k,
        thr p.1 p.2 X ≤ jt p.1 p.2 X t)).card : ℕ) : ℝ) ≤ B := by
    intro p hp
    exact hB p.1 (List.mem_toFinset.mp (Finset.mem_product.mp hp).1) p.2
      (List.mem_toFinset.mp (Finset.mem_product.mp hp).2) _
      (Finset.filter_subset _ _) (fun k hk => (Finset.mem_filter.mp hk).2)
  have h1 : (H.card : ℝ) ≤ ((((L.toFinset ×ˢ L.toFinset).biUnion (fun p : Tilt × Tilt =>
        (Finset.range (2 ^ KK X)).filter (fun k => ∃ t ∈ Packet34.J (KK X) k,
          thr p.1 p.2 X ≤ jt p.1 p.2 X t))).card : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  have h2 : ((((L.toFinset ×ˢ L.toFinset).biUnion (fun p : Tilt × Tilt =>
        (Finset.range (2 ^ KK X)).filter (fun k => ∃ t ∈ Packet34.J (KK X) k,
          thr p.1 p.2 X ≤ jt p.1 p.2 X t))).card : ℕ) : ℝ) ≤
      ∑ p ∈ L.toFinset ×ˢ L.toFinset,
        ((((Finset.range (2 ^ KK X)).filter (fun k => ∃ t ∈ Packet34.J (KK X) k,
          thr p.1 p.2 X ≤ jt p.1 p.2 X t)).card : ℕ) : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr Finset.card_biUnion_le
  have h3 := Finset.sum_le_sum hBp
  rw [Finset.sum_const, nsmul_eq_mul] at h3
  have h4 : (((L.toFinset ×ˢ L.toFinset).card : ℕ) : ℝ) ≤ ((L.length : ℕ) : ℝ) ^ 2 := by
    rw [pow_two]
    exact_mod_cast hScard
  calc (H.card : ℝ) ≤ (((L.toFinset ×ˢ L.toFinset).card : ℕ) : ℝ) * B :=
        le_trans h1 (le_trans h2 h3)
    _ ≤ ((L.length : ℕ) : ℝ) ^ 2 * B := mul_le_mul_of_nonneg_right h4 hB0

theorem hit_card : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, ((hitc X).card : ℝ) ≤ C * (13 / 10 : ℝ) ^ KK X := by
  obtain ⟨C, hC, hJ⟩ := hd_unif
  refine ⟨441 * (C * Real.exp (32 * Real.pi) * Real.exp (9 / 20)), by positivity, fun X => ?_⟩
  have h5 : (0 : ℝ) ≤
      C * Real.exp (32 * Real.pi) * Real.exp (9 / 20) * (13 / 10 : ℝ) ^ KK X := by positivity
  have hsubr : hitc X ⊆ Finset.range (2 ^ KK X) := fun k hk =>
    Finset.mem_range.mpr (hd_mem X k hk).1
  have h := hd_union certs X
    (C * Real.exp (32 * Real.pi) * Real.exp (9 / 20) * (13 / 10 : ℝ) ^ KK X) h5
    (fun a ha b hb H hH hhit => hd_pair C hC hJ a b ha hb X H hH hhit) (hitc X) hsubr
    (fun k hk => (hd_mem X k hk).2)
  rw [cf_card] at h
  calc ((hitc X).card : ℝ)
      ≤ ((21 : ℕ) : ℝ) ^ 2 *
          (C * Real.exp (32 * Real.pi) * Real.exp (9 / 20) * (13 / 10 : ℝ) ^ KK X) := h
    _ = 441 * (C * Real.exp (32 * Real.pi) * Real.exp (9 / 20)) * (13 / 10 : ℝ) ^ KK X := by
        push_cast
        ring

end
end BShift

namespace BShift
open Finset
open scoped ComplexConjugate
open BSTransferArith (Tilt potential tiltNegY)
noncomputable section

/-- The tilted sum of length `m` is Lipschitz with constant `8 pi 2 ^ (m + 1)`. -/
theorem th_lip (c : Tilt) (hc : c ∈ certs) (m : ℕ) (s t : ℝ) :
    |psum c m s - psum c m t| ≤ 8 * Real.pi * (2 : ℝ) ^ (m + 1) * |s - t| := by
  induction m with
  | zero =>
    have h0 : ∀ x : ℝ, psum c 0 x = 0 := fun x => by
      unfold psum
      rw [Finset.range_zero, Finset.sum_empty]
    rw [h0 s, h0 t, sub_zero, abs_zero]
    positivity
  | succ m ih =>
    have hs : ∀ x : ℝ, psum c (m + 1) x =
        psum c m x + potential c ((2 : ℝ) ^ (m + 1) * x) := fun x => by
      unfold psum
      rw [Finset.sum_range_succ]
    have hc0 : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by positivity
    have h1 : |potential c ((2 : ℝ) ^ (m + 1) * s) - potential c ((2 : ℝ) ^ (m + 1) * t)| ≤
        8 * Real.pi * (2 : ℝ) ^ (m + 1) * |s - t| := by
      refine le_trans (cf_pot_lip c hc _ _) ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg hc0]
      exact le_of_eq (by ring)
    have h2 : psum c (m + 1) s - psum c (m + 1) t = (psum c m s - psum c m t) +
        (potential c ((2 : ℝ) ^ (m + 1) * s) - potential c ((2 : ℝ) ^ (m + 1) * t)) := by
      rw [hs s, hs t]
      ring
    rw [h2]
    calc |(psum c m s - psum c m t) +
          (potential c ((2 : ℝ) ^ (m + 1) * s) - potential c ((2 : ℝ) ^ (m + 1) * t))|
        ≤ |psum c m s - psum c m t| +
          |potential c ((2 : ℝ) ^ (m + 1) * s) - potential c ((2 : ℝ) ^ (m + 1) * t)| :=
          abs_add_le _ _
      _ ≤ 8 * Real.pi * (2 : ℝ) ^ (m + 1) * |s - t| +
          8 * Real.pi * (2 : ℝ) ^ (m + 1) * |s - t| := add_le_add ih h1
      _ = 8 * Real.pi * (2 : ℝ) ^ (m + 1 + 1) * |s - t| := by
          rw [pow_succ (2 : ℝ) (m + 1)]
          ring

/-- On one cell of level `m` the tilted sum of length `m` varies by at most `16 pi`. -/
theorem th_cell (c : Tilt) (hc : c ∈ certs) (m k : ℕ) (t s : ℝ)
    (ht : t ∈ Packet34.J m k) (hs : s ∈ Packet34.J m k) :
    |psum c m t - psum c m s| ≤ 16 * Real.pi := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [Packet34.mem_J] at ht hs
  have e : ((k : ℝ) + 1) / (2 : ℝ) ^ m = (k : ℝ) / (2 : ℝ) ^ m + 1 / (2 : ℝ) ^ m := by ring
  have hd : |t - s| ≤ 1 / (2 : ℝ) ^ m := by
    rw [abs_le]
    constructor
    · linarith [ht.1, hs.2]
    · linarith [ht.2, hs.1]
  have h1 := th_lip c hc m t s
  have hc0 : (0 : ℝ) ≤ 8 * Real.pi * (2 : ℝ) ^ (m + 1) := by positivity
  have h2 : 8 * Real.pi * (2 : ℝ) ^ (m + 1) * |t - s| ≤
      8 * Real.pi * (2 : ℝ) ^ (m + 1) * (1 / (2 : ℝ) ^ m) :=
    mul_le_mul_of_nonneg_left hd hc0
  have h3 : (2 : ℝ) ^ m * (1 / (2 : ℝ) ^ m) = 1 := by
    rw [mul_one_div, div_self hpow.ne']
  have h4 : 8 * Real.pi * (2 : ℝ) ^ (m + 1) * (1 / (2 : ℝ) ^ m) = 16 * Real.pi := by
    rw [pow_succ (2 : ℝ) m]
    calc 8 * Real.pi * ((2 : ℝ) ^ m * 2) * (1 / (2 : ℝ) ^ m)
        = 16 * Real.pi * ((2 : ℝ) ^ m * (1 / (2 : ℝ) ^ m)) := by ring
      _ = 16 * Real.pi := by rw [h3, mul_one]
  linarith

/-- The counting step: a family of cells on which a nonnegative continuous function is at
least one has at most `2 ^ m` times its integral many members. -/
theorem th_core (m : ℕ) (H : Finset ℕ) (hH : H ⊆ Finset.range (2 ^ m)) (g : ℝ → ℝ)
    (hg : Continuous g) (h0 : ∀ t, 0 ≤ g t)
    (h1 : ∀ k ∈ H, ∀ t ∈ Packet34.J m k, 1 ≤ g t) :
    (H.card : ℝ) ≤ (2 : ℝ) ^ m * ∫ t in (0 : ℝ)..1, g t := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hlohi : ∀ k : ℕ, (k : ℝ) / (2 : ℝ) ^ m ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ m := fun k =>
    div_le_div_of_nonneg_right (by linarith) hpow.le
  have hnonneg : ∀ k : ℕ,
      0 ≤ ∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), g t := fun k =>
    intervalIntegral.integral_nonneg (hlohi k) (fun t _ => h0 t)
  have hhit : ∀ k ∈ H, 1 / (2 : ℝ) ^ m ≤
      ∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), g t := by
    intro k hk
    have hc : (∫ _t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), (1 : ℝ)) =
        1 / (2 : ℝ) ^ m := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
      ring
    rw [← hc]
    apply intervalIntegral.integral_mono_on (hlohi k) (continuous_const.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)
    intro t ht
    exact h1 k hk t ht
  have hsum : (H.card : ℝ) * (1 / (2 : ℝ) ^ m) ≤
      ∑ k ∈ Finset.range (2 ^ m),
        ∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), g t := by
    calc (H.card : ℝ) * (1 / (2 : ℝ) ^ m)
        = ∑ _k ∈ H, (1 / (2 : ℝ) ^ m) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ H,
            ∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), g t :=
          Finset.sum_le_sum hhit
      _ ≤ ∑ k ∈ Finset.range (2 ^ m),
            ∫ t in ((k : ℝ) / (2 : ℝ) ^ m)..(((k : ℝ) + 1) / (2 : ℝ) ^ m), g t :=
          Finset.sum_le_sum_of_subset_of_nonneg hH (fun k _ _ => hnonneg k)
  rw [Packet34.split_dyadic m g (hg.intervalIntegrable 0 1)]
  have hcard : (H.card : ℝ) = (2 : ℝ) ^ m * ((H.card : ℝ) * (1 / (2 : ℝ) ^ m)) := by
    rw [mul_one_div, mul_div_cancel₀ _ hpow.ne']
  rw [hcard]
  exact mul_le_mul_of_nonneg_left hsum hpow.le

/-- Membership in the family of hit cells of one tilt. -/
theorem th_mem (c : Tilt) (l : ℕ) (τ : ℝ) (k : ℕ) (hk : k ∈ hitT c l τ) :
    k < 2 ^ l ∧ ∃ t ∈ Packet34.J l k, τ ≤ psum c l t := by
  classical
  unfold hitT at hk
  rw [Finset.mem_filter, Finset.mem_range] at hk
  exact hk

theorem tilt_hit : ∀ c ∈ certs, ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) (ρ : ℝ), 0 ≤ ρ → ρ ≤ 1 →
    ((hitT c l ((l : ℝ) * (lam c + ρ))).card : ℝ) ≤
      C * (2 : ℝ) ^ l * Real.exp (-(ρ * (l : ℝ))) := by
  intro c hc
  obtain ⟨C, hC, hM⟩ := cf_moment c hc
  refine ⟨C * Real.exp (16 * Real.pi), mul_pos hC (Real.exp_pos _), fun l ρ _ _ => ?_⟩
  have hsub : hitT c l ((l : ℝ) * (lam c + ρ)) ⊆ Finset.range (2 ^ l) := fun k hk =>
    Finset.mem_range.mpr (th_mem c l _ k hk).1
  have hg : Continuous (fun t : ℝ =>
      Real.exp (16 * Real.pi - (l : ℝ) * (lam c + ρ)) * Real.exp (psum c l t)) :=
    continuous_const.mul (Real.continuous_exp.comp (cf_psum_continuous c l))
  have h1 : ∀ k ∈ hitT c l ((l : ℝ) * (lam c + ρ)), ∀ t ∈ Packet34.J l k,
      1 ≤ Real.exp (16 * Real.pi - (l : ℝ) * (lam c + ρ)) * Real.exp (psum c l t) := by
    intro k hk t ht
    obtain ⟨s, hs, hτ⟩ := (th_mem c l _ k hk).2
    have hv := (abs_le.mp (th_cell c hc l k t s ht hs)).1
    rw [← Real.exp_add]
    apply Real.one_le_exp_iff.mpr
    linarith
  have hcore := th_core l (hitT c l ((l : ℝ) * (lam c + ρ))) hsub
    (fun t : ℝ => Real.exp (16 * Real.pi - (l : ℝ) * (lam c + ρ)) * Real.exp (psum c l t)) hg
    (fun t => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) h1
  refine le_trans hcore ?_
  rw [intervalIntegral.integral_const_mul]
  have h2 := hM l
  have e : Real.exp (16 * Real.pi - (l : ℝ) * (lam c + ρ)) * Real.exp ((l : ℝ) * lam c) =
      Real.exp (16 * Real.pi) * Real.exp (-(ρ * (l : ℝ))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc (2 : ℝ) ^ l * (Real.exp (16 * Real.pi - (l : ℝ) * (lam c + ρ)) *
        ∫ t in (0 : ℝ)..1, Real.exp (psum c l t))
      ≤ (2 : ℝ) ^ l * (Real.exp (16 * Real.pi - (l : ℝ) * (lam c + ρ)) *
          (C * Real.exp ((l : ℝ) * lam c))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
          (by positivity)
    _ = (2 : ℝ) ^ l * C * (Real.exp (16 * Real.pi - (l : ℝ) * (lam c + ρ)) *
          Real.exp ((l : ℝ) * lam c)) := by ring
    _ = C * Real.exp (16 * Real.pi) * (2 : ℝ) ^ l * Real.exp (-(ρ * (l : ℝ))) := by
        rw [e]
        ring

end
end BShift

namespace BShift
open Finset
open scoped ComplexConjugate
open BSTransferArith (Tilt potential tiltNegY)
noncomputable section

/-- A tilted sum of `w` blocks of length `l` is the sum of the dilated tilted sums of its
blocks. -/
theorem tp_block (c : Tilt) (w l : ℕ) (t : ℝ) :
    psum c (w * l) t = ∑ i ∈ Finset.range w, psum c l ((2 : ℝ) ^ (i * l) * t) := by
  induction w with
  | zero =>
    rw [Nat.zero_mul, Finset.range_zero, Finset.sum_empty]
    unfold psum
    rw [Finset.range_zero, Finset.sum_empty]
  | succ w ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h : (w + 1) * l = w * l + l := by ring
    rw [h]
    have h2 : psum c (w * l + l) t = psum c (w * l) t + ∑ j ∈ Finset.range l,
        potential c ((2 : ℝ) ^ (w * l + j + 1) * t) := by
      unfold psum
      exact Finset.sum_range_add _ _ _
    rw [h2]
    have h3 : (∑ j ∈ Finset.range l, potential c ((2 : ℝ) ^ (w * l + j + 1) * t)) =
        psum c l ((2 : ℝ) ^ (w * l) * t) := by
      unfold psum
      apply Finset.sum_congr rfl
      intro j _
      have h4 : (2 : ℝ) ^ (w * l + j + 1) * t =
          (2 : ℝ) ^ (j + 1) * ((2 : ℝ) ^ (w * l) * t) := by
        rw [show w * l + j + 1 = (j + 1) + w * l by ring, pow_add]
        ring
      rw [h4]
    rw [h3]

/-- Each further term adds at most four. -/
theorem tp_tail (c : Tilt) (hc : c ∈ certs) (a r : ℕ) (t : ℝ) :
    psum c (a + r) t ≤ psum c a t + 4 * (r : ℝ) := by
  unfold psum
  rw [Finset.sum_range_add]
  have h1 := Finset.sum_le_card_nsmul (Finset.range r)
    (fun x => potential c ((2 : ℝ) ^ (a + x + 1) * t)) 4
    (fun x _ => (abs_le.mp (cf_pot_abs c hc _)).2)
  rw [Finset.card_range, nsmul_eq_mul] at h1
  linarith

theorem tilt_pigeon : ∀ c ∈ certs, ∀ (n l : ℕ) (t : ℝ), 1 ≤ l → 200 * l ≤ n → 200 ≤ n →
    (n : ℝ) * (lam c + 1 / 2) - 4 ≤ psum c n t →
    ∃ i : ℕ, i < n / l ∧ (l : ℝ) * (lam c + 23 / 50) ≤ psum c l ((2 : ℝ) ^ (i * l) * t) := by
  intro c hc n l t hl h200 _ ht
  by_contra hcon
  have hall : ∀ i ∈ Finset.range (n / l),
      psum c l ((2 : ℝ) ^ (i * l) * t) ≤ (l : ℝ) * (lam c + 23 / 50) := by
    intro i hi
    by_contra hlt
    exact hcon ⟨i, Finset.mem_range.mp hi, (not_le.mp hlt).le⟩
  have hl0 : 0 < l := by omega
  have hdm : (n / l) * l + n % l = n := by
    rw [mul_comm]
    exact Nat.div_add_mod n l
  have hr : n % l < l := Nat.mod_lt _ hl0
  have h1 : psum c n t ≤ psum c ((n / l) * l) t + 4 * ((n % l : ℕ) : ℝ) := by
    have h := tp_tail c hc ((n / l) * l) (n % l) t
    rwa [hdm] at h
  have h2 : psum c ((n / l) * l) t ≤ ((n / l : ℕ) : ℝ) * ((l : ℝ) * (lam c + 23 / 50)) := by
    rw [tp_block]
    have h := Finset.sum_le_card_nsmul _ _ _ hall
    rwa [Finset.card_range, nsmul_eq_mul] at h
  have hN : 200 ≤ n / l := (Nat.le_div_iff_mul_le hl0).mpr h200
  have hNR : (200 : ℝ) ≤ ((n / l : ℕ) : ℝ) := by exact_mod_cast hN
  have hdmR : ((n / l : ℕ) : ℝ) * (l : ℝ) + ((n % l : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast hdm
  have hrR : ((n % l : ℕ) : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast hr
  have hlR : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hr0 : (0 : ℝ) ≤ ((n % l : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlam0 : 0 ≤ lam c := (cf_lam c hc).1
  have hp1 : 200 * (l : ℝ) ≤ ((n / l : ℕ) : ℝ) * (l : ℝ) :=
    mul_le_mul_of_nonneg_right hNR (by linarith)
  have hp2 : 0 ≤ ((n % l : ℕ) : ℝ) * lam c := mul_nonneg hr0 hlam0
  rw [← hdmR] at ht
  have hexp : (((n / l : ℕ) : ℝ) * (l : ℝ) + ((n % l : ℕ) : ℝ)) * (lam c + 1 / 2) =
      ((n / l : ℕ) : ℝ) * ((l : ℝ) * (lam c + 23 / 50)) +
        (((n / l : ℕ) : ℝ) * (l : ℝ)) / 25 + ((n % l : ℕ) : ℝ) * lam c +
        ((n % l : ℕ) : ℝ) / 2 := by ring
  rw [hexp] at ht
  linarith

end
end BShift

namespace BShift
open Finset
open scoped ComplexConjugate
open BSTransferArith (Tilt potential tiltNegY)
noncomputable section

/-- The tilted sum has period one. -/
theorem ct_psum_add_nat (c : Tilt) (m : ℕ) (t : ℝ) (d : ℕ) :
    psum c m (t + (d : ℝ)) = psum c m t := by
  unfold psum
  apply Finset.sum_congr rfl
  intro j _
  have h : (2 : ℝ) ^ (j + 1) * (t + (d : ℝ)) =
      (2 : ℝ) ^ (j + 1) * t + ((2 ^ (j + 1) * d : ℕ) : ℝ) * 1 := by
    push_cast
    ring
  rw [h]
  exact (BSTransferArith.potential_periodic c).nat_mul (2 ^ (j + 1) * d) _

/-- A dilated fraction may be reduced modulo its denominator. -/
theorem ct_psum_mod (c : Tilt) (l q k a : ℕ) (hq : 0 < q) :
    psum c l ((2 : ℝ) ^ k * ((a : ℝ) / (q : ℝ))) =
      psum c l ((((2 ^ k * a) % q : ℕ) : ℝ) / (q : ℝ)) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h := Nat.div_add_mod (2 ^ k * a) q
  have h' : (q : ℝ) * (((2 ^ k * a) / q : ℕ) : ℝ) + (((2 ^ k * a) % q : ℕ) : ℝ) =
      (2 : ℝ) ^ k * (a : ℝ) := by exact_mod_cast h
  have h2 : (2 : ℝ) ^ k * ((a : ℝ) / (q : ℝ)) =
      (((2 ^ k * a) % q : ℕ) : ℝ) / (q : ℝ) + (((2 ^ k * a) / q : ℕ) : ℝ) := by
    field_simp
    linarith
  rw [h2, ct_psum_add_nat]

/-- A grid point at which the tilted sum reaches the threshold lies in a hit cell. -/
theorem ct_maps (c : Tilt) (q m : ℕ) (τ : ℝ) (hq : 1 ≤ q) (b : ℕ) (hbq : b < q)
    (hcb : τ ≤ psum c m ((b : ℝ) / (q : ℝ))) : b * 2 ^ m / q ∈ hitT c m τ := by
  classical
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  unfold hitT
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, (b : ℝ) / (q : ℝ), ?_, hcb⟩
  · rw [Nat.div_lt_iff_lt_mul hq]
    calc b * 2 ^ m < q * 2 ^ m := Nat.mul_lt_mul_of_pos_right hbq (Nat.two_pow_pos m)
      _ = 2 ^ m * q := Nat.mul_comm _ _
  · rw [Packet34.mem_J]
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

/-- Points of the grid of mesh `1 / q` at which the tilted sum reaches the threshold. -/
theorem ct_grid (c : Tilt) (q m : ℕ) (τ : ℝ) (hq : 1 ≤ q) (S : Finset ℕ)
    (hS : ∀ b ∈ S, b < q ∧ τ ≤ psum c m ((b : ℝ) / (q : ℝ))) :
    (S.card : ℝ) ≤ ((q : ℝ) / (2 : ℝ) ^ m + 1) * ((hitT c m τ).card : ℝ) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h1 : S.card ≤ ((q - 1) / 2 ^ m + 1) *
      (Finset.image (fun b : ℕ => b * 2 ^ m / q) S).card :=
    Finset.card_le_mul_card_image (f := fun b : ℕ => b * 2 ^ m / q) S ((q - 1) / 2 ^ m + 1)
      (fun k _ => Packet34.gc_fibre q m k hq _ (fun b hb => (Finset.mem_filter.mp hb).2))
  have h2 : (Finset.image (fun b : ℕ => b * 2 ^ m / q) S).card ≤ (hitT c m τ).card := by
    apply Finset.card_le_card
    intro k hk
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
    exact ct_maps c q m τ hq b (hS b hb).1 (hS b hb).2
  have h3 : S.card ≤ ((q - 1) / 2 ^ m + 1) * (hitT c m τ).card :=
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
  have h8 : (S.card : ℝ) ≤ (((q - 1) / 2 ^ m + 1 : ℕ) : ℝ) * ((hitT c m τ).card : ℝ) := by
    exact_mod_cast h3
  exact le_trans h8 (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _))

/-- The numerical inequality behind the base `13 / 20`. -/
theorem ct_num : Real.exp (-(23 / 50 : ℝ)) ≤ 13 / 20 := by
  have h1 := Real.quadratic_le_exp_of_nonneg (x := (23 / 50 : ℝ)) (by norm_num)
  have h2 : (20 / 13 : ℝ) ≤ Real.exp (23 / 50 : ℝ) := by
    have h3 : (20 / 13 : ℝ) ≤ 1 + 23 / 50 + (23 / 50 : ℝ) ^ 2 / 2 := by norm_num
    linarith
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  have h6 : ((13 / 20 : ℝ))⁻¹ = 20 / 13 := by norm_num
  rw [h6]
  exact h2

/-- One constant for the hit cells of all the certificates, at the excess `23 / 50`. -/
theorem ct_hit : ∃ C : ℝ, 0 < C ∧ ∀ c ∈ certs, ∀ l : ℕ,
    ((hitT c l ((l : ℝ) * (lam c + 23 / 50))).card : ℝ) ≤
      C * ((2 : ℝ) ^ l * (13 / 20 : ℝ) ^ l) := by
  classical
  choose! Cf hCf using tilt_hit
  have hnn : ∀ c ∈ certs.toFinset, 0 ≤ Cf c :=
    fun c hc => (hCf c (List.mem_toFinset.mp hc)).1.le
  refine ⟨1 + ∑ c ∈ certs.toFinset, Cf c, ?_, fun c hc l => ?_⟩
  · have h : 0 ≤ ∑ c ∈ certs.toFinset, Cf c := Finset.sum_nonneg hnn
    linarith
  · have h1 := (hCf c hc).2 l (23 / 50) (by norm_num) (by norm_num)
    have h2 : Cf c ≤ 1 + ∑ c ∈ certs.toFinset, Cf c := by
      have h := Finset.single_le_sum hnn (List.mem_toFinset.mpr hc)
      linarith
    have e : Real.exp (-((23 / 50 : ℝ) * (l : ℝ))) = Real.exp (-(23 / 50 : ℝ)) ^ l := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have h3 : Real.exp (-(23 / 50 : ℝ)) ^ l ≤ (13 / 20 : ℝ) ^ l :=
      pow_le_pow_left₀ (Real.exp_pos _).le ct_num l
    calc ((hitT c l ((l : ℝ) * (lam c + 23 / 50))).card : ℝ)
        ≤ Cf c * (2 : ℝ) ^ l * Real.exp (-((23 / 50 : ℝ) * (l : ℝ))) := h1
      _ = Cf c * ((2 : ℝ) ^ l * Real.exp (-(23 / 50 : ℝ)) ^ l) := by
          rw [e]
          ring
      _ ≤ Cf c * ((2 : ℝ) ^ l * (13 / 20 : ℝ) ^ l) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity))
            (hCf c hc).1.le
      _ ≤ (1 + ∑ c ∈ certs.toFinset, Cf c) * ((2 : ℝ) ^ l * (13 / 20 : ℝ) ^ l) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)

theorem ct_KK_large (X : ℕ) (hX : 2 ^ 800 ≤ X) : 400 ≤ KK X := by
  have h := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hX
  unfold KK
  clear hX
  omega

/-- Few reduced numerators of one denominator have a band with a large tilted sum. -/
theorem cntT_le : ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℕ, ∀ X ≥ X0, ∀ q : ℕ, 2 ≤ q → ¬ (4 ∣ q) →
    (cntT X q : ℝ) ≤
      C * (KK X : ℝ) * (q : ℝ) * (13 / 20 : ℝ) ^ (min (Nat.log 2 q) (KK X / 400)) := by
  classical
  obtain ⟨C0, hC0, hhit⟩ := ct_hit
  have hCpos : 0 < 2 * ((certs.length : ℝ) + 1) * C0 := by
    have h : (0 : ℝ) ≤ (certs.length : ℝ) := Nat.cast_nonneg _
    have h' : (0 : ℝ) < (certs.length : ℝ) + 1 := by linarith
    exact mul_pos (mul_pos (by norm_num) h') hC0
  refine ⟨2 * ((certs.length : ℝ) + 1) * C0, hCpos, 2 ^ 800, fun X hX q hq h4 => ?_⟩
  have hK : 400 ≤ KK X := ct_KK_large X hX
  have hnAdef : nA X = KK X / 2 := rfl
  have hnBdef : nB X = KK X - KK X / 2 := rfl
  obtain ⟨l, hl⟩ : ∃ l : ℕ, l = min (Nat.log 2 q) (KK X / 400) := ⟨_, rfl⟩
  rw [← hl]
  have hlog1 : 1 ≤ Nat.log 2 q := Nat.le_log_of_pow_le (by norm_num) (by simpa using hq)
  have hl1 : 1 ≤ l := by
    rw [hl]
    exact le_min hlog1 (by omega)
  have hl400 : 400 * l ≤ KK X := by
    have h1 : l ≤ KK X / 400 := by rw [hl]; exact min_le_right _ _
    have h2 := Nat.mul_div_le (KK X) 400
    omega
  have hA200 : 200 * l ≤ nA X := by rw [hnAdef]; omega
  have hB200 : 200 * l ≤ nB X := by rw [hnBdef]; omega
  have hnA : 200 ≤ nA X := by rw [hnAdef]; omega
  have hnB : 200 ≤ nB X := by rw [hnBdef]; omega
  have hsumK : nA X + nB X = KK X := by rw [hnAdef, hnBdef]; omega
  have h2l : 2 ^ l ≤ q := by
    have h1 : l ≤ Nat.log 2 q := by rw [hl]; exact min_le_left _ _
    exact le_trans (Nat.pow_le_pow_right (by norm_num) h1) (Nat.pow_log_le_self 2 (by omega))
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  unfold cntT
  obtain ⟨A, hAdef⟩ : ∃ A : Finset ℕ, A = (Finset.range (q + 1)).filter (fun a : ℕ =>
      a.Coprime q ∧ ∃ c ∈ certs,
        ((nA X : ℝ) * (lam c + 1 / 2) - 4 ≤ psum c (nA X) ((a : ℝ) / (q : ℝ))) ∨
        ((nB X : ℝ) * (lam c + 1 / 2) - 4 ≤
          psum c (nB X) ((2 : ℝ) ^ nA X * ((a : ℝ) / (q : ℝ))))) := ⟨_, rfl⟩
  rw [← hAdef]
  have hA : ∀ a ∈ A, a < q ∧ a.Coprime q ∧ ∃ c ∈ certs,
      ((nA X : ℝ) * (lam c + 1 / 2) - 4 ≤ psum c (nA X) ((a : ℝ) / (q : ℝ))) ∨
      ((nB X : ℝ) * (lam c + 1 / 2) - 4 ≤
        psum c (nB X) ((2 : ℝ) ^ nA X * ((a : ℝ) / (q : ℝ)))) := by
    intro a ha
    rw [hAdef, Finset.mem_filter, Finset.mem_range] at ha
    obtain ⟨hlt, hc, hP⟩ := ha
    refine ⟨?_, hc, hP⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
    · exact h
    · rw [h, Nat.coprime_self] at hc
      omega
  -- the pieces: one certificate and one shift
  obtain ⟨Ai, hAi⟩ : ∃ Ai : Tilt → ℕ → Finset ℕ, ∀ c s, Ai c s = A.filter (fun a : ℕ =>
      (l : ℝ) * (lam c + 23 / 50) ≤ psum c l ((((2 ^ s * a) % q : ℕ) : ℝ) / (q : ℝ))) :=
    ⟨_, fun _ _ => rfl⟩
  -- the shifts: the windows of the lower band, then those of the upper band
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = (Finset.range (nA X / l)).image (fun i => i * l) ∪
      (Finset.range (nB X / l)).image (fun i => i * l + nA X) := ⟨_, rfl⟩
  have hScard : S.card ≤ KK X := by
    rw [hS]
    have h1 := Finset.card_union_le ((Finset.range (nA X / l)).image (fun i => i * l))
      ((Finset.range (nB X / l)).image (fun i => i * l + nA X))
    have h2 : ((Finset.range (nA X / l)).image (fun i => i * l)).card ≤ nA X / l := by
      have h := Finset.card_image_le (s := Finset.range (nA X / l)) (f := fun i => i * l)
      rwa [Finset.card_range] at h
    have h3 : ((Finset.range (nB X / l)).image (fun i => i * l + nA X)).card ≤ nB X / l := by
      have h := Finset.card_image_le (s := Finset.range (nB X / l))
        (f := fun i => i * l + nA X)
      rwa [Finset.card_range] at h
    have h4 : nA X / l ≤ nA X := Nat.div_le_self _ _
    have h5 : nB X / l ≤ nB X := Nat.div_le_self _ _
    omega
  have hcover : A ⊆ certs.toFinset.biUnion (fun c => S.biUnion (fun s => Ai c s)) := by
    intro a ha
    obtain ⟨_, _, c, hc, hP⟩ := hA a ha
    rcases hP with hP | hP
    · obtain ⟨i, hi, hPi⟩ := tilt_pigeon c hc (nA X) l ((a : ℝ) / (q : ℝ)) hl1 hA200 hnA hP
      rw [ct_psum_mod c l q (i * l) a hq0] at hPi
      refine Finset.mem_biUnion.mpr ⟨c, List.mem_toFinset.mpr hc,
        Finset.mem_biUnion.mpr ⟨i * l, ?_, ?_⟩⟩
      · rw [hS]
        exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
      · rw [hAi c (i * l)]
        exact Finset.mem_filter.mpr ⟨ha, hPi⟩
    · obtain ⟨i, hi, hPi⟩ := tilt_pigeon c hc (nB X) l
        ((2 : ℝ) ^ nA X * ((a : ℝ) / (q : ℝ))) hl1 hB200 hnB hP
      have e : (2 : ℝ) ^ (i * l) * ((2 : ℝ) ^ nA X * ((a : ℝ) / (q : ℝ))) =
          (2 : ℝ) ^ (i * l + nA X) * ((a : ℝ) / (q : ℝ)) := by
        rw [pow_add, mul_assoc]
      rw [e, ct_psum_mod c l q (i * l + nA X) a hq0] at hPi
      refine Finset.mem_biUnion.mpr ⟨c, List.mem_toFinset.mpr hc,
        Finset.mem_biUnion.mpr ⟨i * l + nA X, ?_, ?_⟩⟩
      · rw [hS]
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
      · rw [hAi c (i * l + nA X)]
        exact Finset.mem_filter.mpr ⟨ha, hPi⟩
  have hcardAi : ∀ c ∈ certs, ∀ s : ℕ,
      ((Ai c s).card : ℝ) ≤ 2 * C0 * (q : ℝ) * (13 / 20 : ℝ) ^ l := by
    intro c hc s
    have hsub : ∀ a ∈ Ai c s, a ∈ A ∧
        (l : ℝ) * (lam c + 23 / 50) ≤ psum c l ((((2 ^ s * a) % q : ℕ) : ℝ) / (q : ℝ)) := by
      intro a ha
      rw [hAi c s] at ha
      exact Finset.mem_filter.mp ha
    have hinj : Set.InjOn (fun a : ℕ => (2 ^ s * a) % q) (Ai c s : Set ℕ) := by
      intro a ha b hb hab
      have ha1 := hA a (hsub a (Finset.mem_coe.mp ha)).1
      have hb1 := hA b (hsub b (Finset.mem_coe.mp hb)).1
      exact Packet34.cn_inj q s a b hq h4 ha1.1 hb1.1 ha1.2.1 hb1.2.1 hab
    have hcard : ((Ai c s).image (fun a : ℕ => (2 ^ s * a) % q)).card = (Ai c s).card :=
      Finset.card_image_of_injOn hinj
    have hg := ct_grid c q l ((l : ℝ) * (lam c + 23 / 50)) (by omega)
      ((Ai c s).image (fun a : ℕ => (2 ^ s * a) % q)) (by
        intro b hb
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        exact ⟨Nat.mod_lt _ hq0, (hsub a ha).2⟩)
    rw [hcard] at hg
    have hh := hhit c hc l
    have hpow : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
    have h2lR : (2 : ℝ) ^ l ≤ (q : ℝ) := by exact_mod_cast h2l
    have h65 : (0 : ℝ) < (13 / 20 : ℝ) ^ l := by positivity
    have h3 : ((q : ℝ) / (2 : ℝ) ^ l + 1) * (C0 * ((2 : ℝ) ^ l * (13 / 20 : ℝ) ^ l)) ≤
        2 * C0 * (q : ℝ) * (13 / 20 : ℝ) ^ l := by
      have h4' : ((q : ℝ) / (2 : ℝ) ^ l + 1) * (C0 * ((2 : ℝ) ^ l * (13 / 20 : ℝ) ^ l)) =
          C0 * (13 / 20 : ℝ) ^ l * ((q : ℝ) + (2 : ℝ) ^ l) := by
        field_simp
      rw [h4']
      have h5 : C0 * (13 / 20 : ℝ) ^ l * ((q : ℝ) + (2 : ℝ) ^ l) ≤
          C0 * (13 / 20 : ℝ) ^ l * ((q : ℝ) + (q : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    exact le_trans hg (le_trans (mul_le_mul_of_nonneg_left hh (by positivity)) h3)
  have h1 : A.card ≤ ∑ c ∈ certs.toFinset, ∑ s ∈ S, (Ai c s).card := by
    refine (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans ?_)
    exact Finset.sum_le_sum (fun c _ => Finset.card_biUnion_le)
  have h1R : (A.card : ℝ) ≤ ∑ c ∈ certs.toFinset, ∑ s ∈ S, ((Ai c s).card : ℝ) := by
    exact_mod_cast h1
  have h2 : (∑ c ∈ certs.toFinset, ∑ s ∈ S, ((Ai c s).card : ℝ)) ≤
      (certs.toFinset.card : ℝ) * ((S.card : ℝ) * (2 * C0 * (q : ℝ) * (13 / 20 : ℝ) ^ l)) := by
    have hin : ∀ c ∈ certs.toFinset, (∑ s ∈ S, ((Ai c s).card : ℝ)) ≤
        (S.card : ℝ) * (2 * C0 * (q : ℝ) * (13 / 20 : ℝ) ^ l) := by
      intro c hc
      have h := Finset.sum_le_card_nsmul S (fun s => ((Ai c s).card : ℝ)) _
        (fun s _ => hcardAi c (List.mem_toFinset.mp hc) s)
      rwa [nsmul_eq_mul] at h
    have h := Finset.sum_le_card_nsmul certs.toFinset
      (fun c => ∑ s ∈ S, ((Ai c s).card : ℝ)) _ hin
    rwa [nsmul_eq_mul] at h
  have hB0 : (0 : ℝ) ≤ 2 * C0 * (q : ℝ) * (13 / 20 : ℝ) ^ l := by positivity
  have hc1 : (certs.toFinset.card : ℝ) ≤ (certs.length : ℝ) + 1 := by
    have h := List.toFinset_card_le certs
    have h' : (certs.toFinset.card : ℝ) ≤ (certs.length : ℝ) := by exact_mod_cast h
    linarith
  have hS1 : (S.card : ℝ) ≤ (KK X : ℝ) := by exact_mod_cast hScard
  have hN0 : (0 : ℝ) ≤ (certs.length : ℝ) + 1 := by
    have h : (0 : ℝ) ≤ (certs.length : ℝ) := Nat.cast_nonneg _
    linarith
  calc (A.card : ℝ)
      ≤ (certs.toFinset.card : ℝ) * ((S.card : ℝ) * (2 * C0 * (q : ℝ) * (13 / 20 : ℝ) ^ l)) :=
        h1R.trans h2
    _ ≤ ((certs.length : ℝ) + 1) * ((KK X : ℝ) * (2 * C0 * (q : ℝ) * (13 / 20 : ℝ) ^ l)) :=
        mul_le_mul hc1 (mul_le_mul_of_nonneg_right hS1 hB0)
          (mul_nonneg (Nat.cast_nonneg _) hB0) hN0
    _ = 2 * ((certs.length : ℝ) + 1) * C0 * (KK X : ℝ) * (q : ℝ) * (13 / 20 : ℝ) ^ l := by ring

end
end BShift

namespace BShift
open Finset
open scoped ComplexConjugate
open BSTransferArith (Tilt potential tiltNegY)
noncomputable section

/-- A square times the geometric factor of the count is dominated by a slower geometric
sequence, still below the inverse square root of two. -/
theorem cc_poly_geo : ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ,
    ((j : ℝ) + 1) ^ 2 * (13 / 20 : ℝ) ^ j ≤ K * (2 / 3 : ℝ) ^ j := by
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := (39 / 40 : ℝ))
    (by rw [abs_of_pos (by norm_num)]; norm_num)
  obtain ⟨K0, hK0⟩ := ht.bddAbove_range
  have hK : ∀ j : ℕ, (j : ℝ) ^ 2 * (39 / 40 : ℝ) ^ j ≤ K0 := fun j => hK0 ⟨j, rfl⟩
  have hK00 : 0 ≤ K0 := by
    have h := hK 0
    simpa using h
  refine ⟨4 * K0 + 1, by linarith, fun j => ?_⟩
  have hsplit : (13 / 20 : ℝ) ^ j = (39 / 40 : ℝ) ^ j * (2 / 3 : ℝ) ^ j := by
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
    have h2 : (0 : ℝ) ≤ (39 / 40 : ℝ) ^ j := by positivity
    calc ((j : ℝ) + 1) ^ 2 * (39 / 40 : ℝ) ^ j
        ≤ 4 * (j : ℝ) ^ 2 * (39 / 40 : ℝ) ^ j := mul_le_mul_of_nonneg_right h1 h2
      _ = 4 * ((j : ℝ) ^ 2 * (39 / 40 : ℝ) ^ j) := by ring
      _ ≤ 4 * K0 + 1 := by linarith [hK j]

theorem cc_geo (m : ℕ) :
    (∑ i ∈ Finset.range m, (2 / 3 : ℝ) ^ i) = 3 * (1 - (2 / 3 : ℝ) ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem cc_geo_Icc (a b : ℕ) :
    (∑ j ∈ Finset.Icc a b, (2 / 3 : ℝ) ^ j) ≤ 3 * (2 / 3 : ℝ) ^ a := by
  have hsub : Finset.Icc a b ⊆ Finset.Ico a (a + (b + 1)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_Ico]
    omega
  have h1 : (∑ j ∈ Finset.Icc a b, (2 / 3 : ℝ) ^ j) ≤
      ∑ j ∈ Finset.Ico a (a + (b + 1)), (2 / 3 : ℝ) ^ j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h2 : (∑ j ∈ Finset.Ico a (a + (b + 1)), (2 / 3 : ℝ) ^ j) =
      (2 / 3 : ℝ) ^ a * ∑ k ∈ Finset.range (b + 1), (2 / 3 : ℝ) ^ k := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_add]
  rw [h2, cc_geo] at h1
  have h3 : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ (b + 1) := by positivity
  have h4 : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ a := by positivity
  have h5 : (2 / 3 : ℝ) ^ a * (3 * (1 - (2 / 3 : ℝ) ^ (b + 1))) ≤ (2 / 3 : ℝ) ^ a * 3 :=
    mul_le_mul_of_nonneg_left (by linarith) h4
  linarith

/-- A product with the reciprocal of its double. -/
theorem cc_half (x ε : ℝ) (hx : 0 < x) : x * (ε / (2 * x)) = ε / 2 := by
  have hx' : x ≠ 0 := hx.ne'
  rw [mul_div_assoc', mul_comm x ε, mul_div_mul_right _ _ hx']

/-- The binary logarithm of `QQ X` is large when `X` is. -/
theorem cc_logQ_ge (X J0 : ℕ) (hX : 2 ^ (2 ^ J0) ≤ X) : J0 ≤ Nat.log 2 (QQ X) := by
  have h1 : 2 ^ J0 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by norm_num) hX
  have h2 : 1 ≤ Nat.log 2 X := le_trans (Nat.one_le_pow _ _ (by norm_num)) h1
  have h3 : Nat.log 2 X ≤ QQ X := by
    unfold QQ
    calc Nat.log 2 X = Nat.log 2 X ^ 1 := (pow_one _).symm
      _ ≤ Nat.log 2 X ^ 2 := Nat.pow_le_pow_right h2 (by norm_num)
  exact Nat.le_log_of_pow_le (by norm_num) (le_trans h1 h3)

/-- The level is below the square root of `QQ X`, in dyadic form: this is where the exponent
of the count has to exceed one half. -/
theorem cc_K_le (X : ℕ) : KK X ≤ 2 ^ (Nat.log 2 (QQ X) / 2) := by
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = Nat.log 2 (QQ X) := ⟨_, rfl⟩
  rw [← hJ]
  by_contra hcon
  have hlt : 2 ^ (J / 2) ≤ KK X := le_of_lt (not_le.mp hcon)
  have h2K : 2 * KK X ≤ Nat.log 2 X := by
    unfold KK
    omega
  have h1 : 2 ^ (J + 1) ≤ 2 ^ (2 * (J / 2) + 2) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (2 * (J / 2) + 2) = (2 * 2 ^ (J / 2)) ^ 2 := by ring
  have h3 : (2 * 2 ^ (J / 2)) ^ 2 ≤ (2 * KK X) ^ 2 :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hlt) 2
  have h4 : (2 * KK X) ^ 2 ≤ QQ X := by
    unfold QQ
    exact Nat.pow_le_pow_left h2K 2
  have h5 : QQ X < 2 ^ (J + 1) := by
    rw [hJ]
    exact Nat.lt_pow_succ_log_self (by norm_num) _
  have h6 : 2 ^ (J + 1) ≤ QQ X := h1.trans (h2.le.trans (h3.trans h4))
  exact absurd h5 (not_lt.mpr h6)

/-- The binary logarithm of the fourth root is of the size of the level. -/
theorem cc_logR_le (X n : ℕ) (hn : n < X + X / 2) :
    Nat.log 2 (Packet34.R n) ≤ 2 * KK X + 2 := by
  have hR : Packet34.R n ≤ n := by
    unfold Packet34.R
    exact le_trans (Nat.sqrt_le_self _) (Nat.sqrt_le_self _)
  have h1 : Nat.log 2 (Packet34.R n) ≤ Nat.log 2 n := Nat.log_mono_right hR
  have hX2 : X < 2 ^ (Nat.log 2 X + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
  have hn2 : n < 2 ^ (Nat.log 2 X + 1) * 2 := by omega
  have h2 : Nat.log 2 n ≤ Nat.log 2 X + 1 := by
    by_cases h0 : n = 0
    · rw [h0, Nat.log_zero_right]
      exact Nat.zero_le _
    · have h := Nat.log_lt_of_lt_pow (b := 2) (x := Nat.log 2 X + 1 + 1) h0 (by
        rw [pow_succ]
        exact hn2)
      omega
  have h3 : Nat.log 2 X ≤ 2 * KK X + 1 := by
    unfold KK
    omega
  omega

/-- The term of the denominator one. -/
theorem cc_one (X : ℕ) (hQ : 1 ≤ QQ X) :
    ((ArithmeticFunction.moebius 1 : ℤ) : ℝ) ^ 2 * (cntT X 1 : ℝ) * ((1 : ℕ) : ℝ) /
      ((QQ X : ℝ) * (((1 : ℕ).totient : ℕ) : ℝ) ^ 2) ≤ 2 / (QQ X : ℝ) := by
  classical
  have hQr : (0 : ℝ) < (QQ X : ℝ) := by exact_mod_cast hQ
  have hc : cntT X 1 ≤ 2 := by
    unfold cntT
    exact le_trans (Finset.card_filter_le _ _) (Finset.card_range 2).le
  have hcR : (cntT X 1 : ℝ) ≤ 2 := by exact_mod_cast hc
  have hμ1 : ((ArithmeticFunction.moebius 1 : ℤ) : ℝ) ^ 2 ≤ 1 := by
    have h := ArithmeticFunction.abs_moebius_le_one (n := 1)
    have h' : |((ArithmeticFunction.moebius 1 : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast h
    exact (sq_le_one_iff_abs_le_one _).mpr h'
  have hnum : ((ArithmeticFunction.moebius 1 : ℤ) : ℝ) ^ 2 * (cntT X 1 : ℝ) ≤ 1 * 2 :=
    mul_le_mul hμ1 hcR (Nat.cast_nonneg _) (by norm_num)
  simp only [Nat.totient_one, Nat.cast_one, one_pow, mul_one]
  exact div_le_div_of_nonneg_right (by linarith) hQr.le

/-- One term of the count, by the bound for the numerators and the lower bound for the
totient. -/
theorem cc_term (D : ℝ) (hD : 0 ≤ D) (X : ℕ)
    (hcnt : ∀ q : ℕ, 2 ≤ q → ¬ (4 ∣ q) →
      (cntT X q : ℝ) ≤ D * (q : ℝ) * (13 / 20 : ℝ) ^ (min (Nat.log 2 q) (KK X / 400)))
    (q : ℕ) (hq : 2 ≤ q) :
    ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cntT X q : ℝ) / ((q.totient : ℕ) : ℝ) ^ 2 ≤
      D * (((13 / 20 : ℝ) ^ (Nat.log 2 q) + (13 / 20 : ℝ) ^ (KK X / 400)) *
        ((Nat.log 2 q : ℝ) + 1) ^ 2) / (q : ℝ) := by
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  have hφ : (0 : ℝ) < ((q.totient : ℕ) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
  have hsum0 : (0 : ℝ) ≤ (13 / 20 : ℝ) ^ (Nat.log 2 q) + (13 / 20 : ℝ) ^ (KK X / 400) := by
    positivity
  by_cases hμ : ArithmeticFunction.moebius q = 0
  · have h0 : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cntT X q : ℝ) /
        ((q.totient : ℕ) : ℝ) ^ 2 = 0 := by
      rw [hμ]
      simp
    rw [h0]
    exact div_nonneg (mul_nonneg hD (mul_nonneg hsum0 (by positivity))) hqR.le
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
    have hmin : (13 / 20 : ℝ) ^ (min (Nat.log 2 q) (KK X / 400)) ≤
        (13 / 20 : ℝ) ^ (Nat.log 2 q) + (13 / 20 : ℝ) ^ (KK X / 400) := by
      have ha : (0 : ℝ) ≤ (13 / 20 : ℝ) ^ (Nat.log 2 q) := by positivity
      have hb : (0 : ℝ) ≤ (13 / 20 : ℝ) ^ (KK X / 400) := by positivity
      rcases min_cases (Nat.log 2 q) (KK X / 400) with ⟨h, _⟩ | ⟨h, _⟩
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
    have hDq : 0 ≤ D * (q : ℝ) := mul_nonneg hD hqR.le
    have hc2 : (cntT X q : ℝ) ≤ D * (q : ℝ) *
        ((13 / 20 : ℝ) ^ (Nat.log 2 q) + (13 / 20 : ℝ) ^ (KK X / 400)) :=
      le_trans hc (mul_le_mul_of_nonneg_left hmin hDq)
    have hnum : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cntT X q : ℝ) ≤
        1 * (D * (q : ℝ) *
          ((13 / 20 : ℝ) ^ (Nat.log 2 q) + (13 / 20 : ℝ) ^ (KK X / 400))) :=
      mul_le_mul hμ1 hc2 (Nat.cast_nonneg _) (by norm_num)
    have hD2 : 0 ≤ D * ((13 / 20 : ℝ) ^ (Nat.log 2 q) + (13 / 20 : ℝ) ^ (KK X / 400)) :=
      mul_nonneg hD hsum0
    calc ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cntT X q : ℝ) /
          ((q.totient : ℕ) : ℝ) ^ 2
        ≤ 1 * (D * (q : ℝ) *
            ((13 / 20 : ℝ) ^ (Nat.log 2 q) + (13 / 20 : ℝ) ^ (KK X / 400))) /
            ((q.totient : ℕ) : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = D * ((13 / 20 : ℝ) ^ (Nat.log 2 q) + (13 / 20 : ℝ) ^ (KK X / 400)) *
            ((q : ℝ) / ((q.totient : ℕ) : ℝ) ^ 2) := by ring
      _ ≤ D * ((13 / 20 : ℝ) ^ (Nat.log 2 q) + (13 / 20 : ℝ) ^ (KK X / 400)) *
            (((Nat.log 2 q : ℝ) + 1) ^ 2 / (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv hD2
      _ = D * (((13 / 20 : ℝ) ^ (Nat.log 2 q) + (13 / 20 : ℝ) ^ (KK X / 400)) *
            ((Nat.log 2 q : ℝ) + 1) ^ 2) / (q : ℝ) := by ring

/-- The dyadic majorant of the weighted count over the denominators up to `QQ X` tends to
zero: the level times the count at `QQ X` is small because `2 * (13 / 20) ^ 2 < 1`. -/
theorem cc_limit1 (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) : ∃ X0 : ℕ, ∀ X ≥ X0,
    (∑ j ∈ Finset.Icc (Nat.log 2 1) (Nat.log 2 (QQ X)),
      2 * (C * (KK X : ℝ)) / (QQ X : ℝ) * ((2 : ℝ) ^ j *
        (((13 / 20 : ℝ) ^ j + (13 / 20 : ℝ) ^ (KK X / 400)) * ((j : ℝ) + 1) ^ 2))) ≤ ε := by
  have habs1 : |(169 / 200 : ℝ)| < 1 := by
    rw [abs_of_pos (by norm_num)]
    norm_num
  have habs2 : |(13 / 20 : ℝ)| < 1 := by
    rw [abs_of_pos (by norm_num)]
    norm_num
  have hv3 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 3 habs1
  have hv7 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 7 habs2
  have he1 : 0 < ε / (2 * (128 * C)) := by positivity
  have he2 : 0 < ε / (2 * (2 * C * (800 * (1600 : ℝ) ^ 6))) := by positivity
  obtain ⟨m0, hm0⟩ := Filter.eventually_atTop.mp (hv3.eventually_lt_const he1)
  obtain ⟨M0, hM0⟩ := Filter.eventually_atTop.mp (hv7.eventually_lt_const he2)
  refine ⟨max (2 ^ (2 ^ (2 * m0 + 2))) (2 ^ (800 * M0 + 800)), fun X hX => ?_⟩
  have hXJ : 2 ^ (2 ^ (2 * m0 + 2)) ≤ X := le_trans (le_max_left _ _) hX
  have hXL : 2 ^ (800 * M0 + 800) ≤ X := le_trans (le_max_right _ _) hX
  have hlog : 800 * M0 + 800 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by norm_num) hXL
  have hQ1 : 1 ≤ QQ X := by
    unfold QQ
    exact Nat.one_le_pow _ _ (by omega)
  have hQr : (0 : ℝ) < (QQ X : ℝ) := by exact_mod_cast hQ1
  obtain ⟨J, hJdef⟩ : ∃ J : ℕ, J = Nat.log 2 (QQ X) := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = KK X / 400 := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = KK X := ⟨_, rfl⟩
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = J / 2 := ⟨_, rfl⟩
  rw [← hJdef, ← hMdef, ← hKdef]
  have hJge : 2 * m0 + 2 ≤ J := by
    rw [hJdef]
    exact cc_logQ_ge X _ hXJ
  have hmge : m0 + 1 ≤ m := by
    rw [hmdef]
    omega
  have h2m : 2 * m ≤ J := by
    rw [hmdef]
    omega
  have hJm : J + 1 ≤ 4 * m := by
    rw [hmdef]
    omega
  have hKlog : Nat.log 2 X ≤ 2 * K + 1 := by
    rw [hKdef]
    unfold KK
    omega
  have hMK : M = K / 400 := by rw [hMdef, hKdef]
  have hMge : M0 + 1 ≤ M := by omega
  have hK800 : K ≤ 800 * M := by omega
  have h2J : (2 : ℝ) ^ J ≤ (QQ X : ℝ) := by
    have h : 2 ^ J ≤ QQ X := by
      rw [hJdef]
      exact Nat.pow_log_le_self 2 (by omega)
    exact_mod_cast h
  have hJQ : J + 1 ≤ (1600 * M) ^ 2 := by
    have h1 : J ≤ QQ X := by
      rw [hJdef]
      exact Nat.log_le_self 2 (QQ X)
    have h2 : QQ X ≤ (2 * K + 1) ^ 2 := by
      unfold QQ
      exact Nat.pow_le_pow_left hKlog 2
    have h3 : 2 * K + 2 ≤ 1600 * M := by omega
    have h5 : (2 * K + 2) ^ 2 = (2 * K + 1) ^ 2 + (4 * K + 3) := by ring
    calc J + 1 ≤ (2 * K + 2) ^ 2 := by omega
      _ ≤ (1600 * M) ^ 2 := Nat.pow_le_pow_left h3 2
  have hJQr : (J : ℝ) + 1 ≤ (1600 * (M : ℝ)) ^ 2 := by exact_mod_cast hJQ
  have hK800r : (K : ℝ) ≤ 800 * (M : ℝ) := by exact_mod_cast hK800
  have hKle : (K : ℝ) ≤ (2 : ℝ) ^ m := by
    have h : K ≤ 2 ^ m := by
      rw [hKdef, hmdef, hJdef]
      exact cc_K_le X
    exact_mod_cast h
  have hKr : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ (13 / 20 : ℝ) ^ M := by positivity
  have ha0 : (0 : ℝ) ≤ (13 / 20 : ℝ) ^ J := by positivity
  have hterm : ∀ j ∈ Finset.Icc (Nat.log 2 1) J,
      2 * (C * (K : ℝ)) / (QQ X : ℝ) * ((2 : ℝ) ^ j *
        (((13 / 20 : ℝ) ^ j + (13 / 20 : ℝ) ^ M) * ((j : ℝ) + 1) ^ 2)) ≤
      2 * (C * (K : ℝ)) * (((13 / 20 : ℝ) ^ J + (13 / 20 : ℝ) ^ M) * ((J : ℝ) + 1) ^ 2) := by
    intro j hj
    have hjJ : j ≤ J := (Finset.mem_Icc.mp hj).2
    have hjJr : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast hjJ
    have h1 : (2 : ℝ) ^ j * (13 / 20 : ℝ) ^ j ≤ (2 : ℝ) ^ J * (13 / 20 : ℝ) ^ J := by
      rw [← mul_pow, ← mul_pow]
      exact pow_le_pow_right₀ (by norm_num) hjJ
    have h2 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ J := pow_le_pow_right₀ (by norm_num) hjJ
    have h3 : (2 : ℝ) ^ j * ((13 / 20 : ℝ) ^ j + (13 / 20 : ℝ) ^ M) ≤
        (QQ X : ℝ) * ((13 / 20 : ℝ) ^ J + (13 / 20 : ℝ) ^ M) := by
      calc (2 : ℝ) ^ j * ((13 / 20 : ℝ) ^ j + (13 / 20 : ℝ) ^ M)
          = (2 : ℝ) ^ j * (13 / 20 : ℝ) ^ j + (2 : ℝ) ^ j * (13 / 20 : ℝ) ^ M := by ring
        _ ≤ (2 : ℝ) ^ J * (13 / 20 : ℝ) ^ J + (2 : ℝ) ^ J * (13 / 20 : ℝ) ^ M :=
            (add_le_add h1 (mul_le_mul_of_nonneg_right h2 hb0))
        _ = (2 : ℝ) ^ J * ((13 / 20 : ℝ) ^ J + (13 / 20 : ℝ) ^ M) := by ring
        _ ≤ (QQ X : ℝ) * ((13 / 20 : ℝ) ^ J + (13 / 20 : ℝ) ^ M) :=
            mul_le_mul_of_nonneg_right h2J (by positivity)
    have h4 : ((j : ℝ) + 1) ^ 2 ≤ ((J : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h5 : (2 : ℝ) ^ j * (((13 / 20 : ℝ) ^ j + (13 / 20 : ℝ) ^ M) * ((j : ℝ) + 1) ^ 2) ≤
        (QQ X : ℝ) * (((13 / 20 : ℝ) ^ J + (13 / 20 : ℝ) ^ M) * ((J : ℝ) + 1) ^ 2) := by
      calc (2 : ℝ) ^ j * (((13 / 20 : ℝ) ^ j + (13 / 20 : ℝ) ^ M) * ((j : ℝ) + 1) ^ 2)
          = ((2 : ℝ) ^ j * ((13 / 20 : ℝ) ^ j + (13 / 20 : ℝ) ^ M)) * ((j : ℝ) + 1) ^ 2 := by
            ring
        _ ≤ ((QQ X : ℝ) * ((13 / 20 : ℝ) ^ J + (13 / 20 : ℝ) ^ M)) *
              ((J : ℝ) + 1) ^ 2 :=
            mul_le_mul h3 h4 (by positivity) (by positivity)
        _ = (QQ X : ℝ) *
              (((13 / 20 : ℝ) ^ J + (13 / 20 : ℝ) ^ M) * ((J : ℝ) + 1) ^ 2) := by ring
    calc 2 * (C * (K : ℝ)) / (QQ X : ℝ) * ((2 : ℝ) ^ j *
          (((13 / 20 : ℝ) ^ j + (13 / 20 : ℝ) ^ M) * ((j : ℝ) + 1) ^ 2))
        ≤ 2 * (C * (K : ℝ)) / (QQ X : ℝ) * ((QQ X : ℝ) *
          (((13 / 20 : ℝ) ^ J + (13 / 20 : ℝ) ^ M) * ((J : ℝ) + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = 2 * (C * (K : ℝ)) * (((13 / 20 : ℝ) ^ J + (13 / 20 : ℝ) ^ M) * ((J : ℝ) + 1) ^ 2) := by
          field_simp
  have hsum : (∑ j ∈ Finset.Icc (Nat.log 2 1) J,
      2 * (C * (K : ℝ)) / (QQ X : ℝ) * ((2 : ℝ) ^ j *
        (((13 / 20 : ℝ) ^ j + (13 / 20 : ℝ) ^ M) * ((j : ℝ) + 1) ^ 2))) ≤
      ((J : ℝ) + 1) *
        (2 * (C * (K : ℝ)) *
          (((13 / 20 : ℝ) ^ J + (13 / 20 : ℝ) ^ M) * ((J : ℝ) + 1) ^ 2)) := by
    have h := Finset.sum_le_card_nsmul _ _ _ hterm
    rw [nsmul_eq_mul] at h
    have hcard : ((Finset.Icc (Nat.log 2 1) J).card : ℝ) ≤ (J : ℝ) + 1 := by
      rw [Nat.card_Icc]
      have h' : J + 1 - Nat.log 2 1 ≤ J + 1 := Nat.sub_le _ _
      exact_mod_cast h'
    have hnn : (0 : ℝ) ≤ 2 * (C * (K : ℝ)) *
        (((13 / 20 : ℝ) ^ J + (13 / 20 : ℝ) ^ M) * ((J : ℝ) + 1) ^ 2) := by positivity
    exact le_trans h (mul_le_mul_of_nonneg_right hcard hnn)
  -- the level against the count at the top of the range
  have hA : (K : ℝ) * (((J : ℝ) + 1) ^ 3 * (13 / 20 : ℝ) ^ J) ≤
      64 * ((m : ℝ) ^ 3 * (169 / 200 : ℝ) ^ m) := by
    have h1 : (13 / 20 : ℝ) ^ J ≤ (13 / 20 : ℝ) ^ (2 * m) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h2m
    have h2 : (13 / 20 : ℝ) ^ (2 * m) = (169 / 400 : ℝ) ^ m := by
      rw [pow_mul]
      norm_num
    have h3 : (2 : ℝ) ^ m * (169 / 400 : ℝ) ^ m = (169 / 200 : ℝ) ^ m := by
      rw [← mul_pow]
      norm_num
    have h4 : ((J : ℝ) + 1) ^ 3 ≤ (4 * (m : ℝ)) ^ 3 := by
      have h : (J : ℝ) + 1 ≤ 4 * (m : ℝ) := by exact_mod_cast hJm
      exact pow_le_pow_left₀ (by positivity) h 3
    have h6 : (13 / 20 : ℝ) ^ J ≤ (169 / 400 : ℝ) ^ m := by
      rw [← h2]
      exact h1
    have h7 : ((J : ℝ) + 1) ^ 3 * (13 / 20 : ℝ) ^ J ≤
        (4 * (m : ℝ)) ^ 3 * (169 / 400 : ℝ) ^ m :=
      mul_le_mul h4 h6 ha0 (by positivity)
    calc (K : ℝ) * (((J : ℝ) + 1) ^ 3 * (13 / 20 : ℝ) ^ J)
        ≤ (2 : ℝ) ^ m * ((4 * (m : ℝ)) ^ 3 * (169 / 400 : ℝ) ^ m) :=
          mul_le_mul hKle h7 (by positivity) (by positivity)
      _ = 64 * ((m : ℝ) ^ 3 * ((2 : ℝ) ^ m * (169 / 400 : ℝ) ^ m)) := by ring
      _ = 64 * ((m : ℝ) ^ 3 * (169 / 200 : ℝ) ^ m) := by rw [h3]
  have hB : (K : ℝ) * (((J : ℝ) + 1) ^ 3 * (13 / 20 : ℝ) ^ M) ≤
      800 * (1600 : ℝ) ^ 6 * ((M : ℝ) ^ 7 * (13 / 20 : ℝ) ^ M) := by
    have h : ((J : ℝ) + 1) ^ 3 ≤ ((1600 * (M : ℝ)) ^ 2) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hJQr 3
    calc (K : ℝ) * (((J : ℝ) + 1) ^ 3 * (13 / 20 : ℝ) ^ M)
        ≤ (800 * (M : ℝ)) * (((1600 * (M : ℝ)) ^ 2) ^ 3 * (13 / 20 : ℝ) ^ M) :=
          mul_le_mul hK800r (mul_le_mul_of_nonneg_right h hb0) (by positivity) (by positivity)
      _ = 800 * (1600 : ℝ) ^ 6 * ((M : ℝ) ^ 7 * (13 / 20 : ℝ) ^ M) := by ring
  have hms : (m : ℝ) ^ 3 * (169 / 200 : ℝ) ^ m < ε / (2 * (128 * C)) := hm0 m (by omega)
  have hMs : (M : ℝ) ^ 7 * (13 / 20 : ℝ) ^ M < ε / (2 * (2 * C * (800 * (1600 : ℝ) ^ 6))) :=
    hM0 M (by omega)
  have hms' : 2 * C * (64 * ((m : ℝ) ^ 3 * (169 / 200 : ℝ) ^ m)) ≤ ε / 2 := by
    calc 2 * C * (64 * ((m : ℝ) ^ 3 * (169 / 200 : ℝ) ^ m))
        = 128 * C * ((m : ℝ) ^ 3 * (169 / 200 : ℝ) ^ m) := by ring
      _ ≤ 128 * C * (ε / (2 * (128 * C))) := mul_le_mul_of_nonneg_left hms.le (by positivity)
      _ = ε / 2 := cc_half _ _ (by positivity)
  have hMs' : 2 * C * (800 * (1600 : ℝ) ^ 6 * ((M : ℝ) ^ 7 * (13 / 20 : ℝ) ^ M)) ≤ ε / 2 := by
    calc 2 * C * (800 * (1600 : ℝ) ^ 6 * ((M : ℝ) ^ 7 * (13 / 20 : ℝ) ^ M))
        = 2 * C * (800 * (1600 : ℝ) ^ 6) * ((M : ℝ) ^ 7 * (13 / 20 : ℝ) ^ M) := by ring
      _ ≤ 2 * C * (800 * (1600 : ℝ) ^ 6) * (ε / (2 * (2 * C * (800 * (1600 : ℝ) ^ 6)))) :=
          mul_le_mul_of_nonneg_left hMs.le (by positivity)
      _ = ε / 2 := cc_half _ _ (by positivity)
  calc (∑ j ∈ Finset.Icc (Nat.log 2 1) J,
        2 * (C * (K : ℝ)) / (QQ X : ℝ) * ((2 : ℝ) ^ j *
          (((13 / 20 : ℝ) ^ j + (13 / 20 : ℝ) ^ M) * ((j : ℝ) + 1) ^ 2)))
      ≤ ((J : ℝ) + 1) *
          (2 * (C * (K : ℝ)) *
            (((13 / 20 : ℝ) ^ J + (13 / 20 : ℝ) ^ M) * ((J : ℝ) + 1) ^ 2)) := hsum
    _ = 2 * C * ((K : ℝ) * (((J : ℝ) + 1) ^ 3 * (13 / 20 : ℝ) ^ J)) +
          2 * C * ((K : ℝ) * (((J : ℝ) + 1) ^ 3 * (13 / 20 : ℝ) ^ M)) := by ring
    _ ≤ 2 * C * (64 * ((m : ℝ) ^ 3 * (169 / 200 : ℝ) ^ m)) +
          2 * C * (800 * (1600 : ℝ) ^ 6 * ((M : ℝ) ^ 7 * (13 / 20 : ℝ) ^ M)) :=
        (add_le_add (mul_le_mul_of_nonneg_left hA (by positivity))
          (mul_le_mul_of_nonneg_left hB (by positivity)))
    _ ≤ ε / 2 + ε / 2 := (add_le_add hms' hMs')
    _ = ε := by ring

/-- The dyadic majorant of the count over the denominators between `QQ X` and the fourth root
tends to zero. -/
theorem cc_limit2 (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) : ∃ X0 : ℕ, ∀ X ≥ X0, ∀ n : ℕ,
    n < X + X / 2 →
    (∑ j ∈ Finset.Icc (Nat.log 2 (QQ X)) (Nat.log 2 (Packet34.R n)),
      C * (KK X : ℝ) *
        (((13 / 20 : ℝ) ^ j + (13 / 20 : ℝ) ^ (KK X / 400)) * ((j : ℝ) + 1) ^ 2)) ≤ ε := by
  obtain ⟨Kp, hKp0, hKp⟩ := cc_poly_geo
  have hu : Filter.Tendsto (fun m : ℕ => (8 / 9 : ℝ) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have habs : |(13 / 20 : ℝ)| < 1 := by
    rw [abs_of_pos (by norm_num)]
    norm_num
  have hv := tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 habs
  have he1 : 0 < ε / (2 * (3 * C * Kp)) := by positivity
  have he2 : 0 < ε / (2 * (C * (800 * (2000 : ℝ) ^ 3))) := by positivity
  obtain ⟨m0, hm0⟩ := Filter.eventually_atTop.mp (hu.eventually_lt_const he1)
  obtain ⟨M0, hM0⟩ := Filter.eventually_atTop.mp (hv.eventually_lt_const he2)
  refine ⟨max (2 ^ (2 ^ (2 * m0))) (2 ^ (800 * M0 + 800)), fun X hX n hn => ?_⟩
  have hXJ : 2 ^ (2 ^ (2 * m0)) ≤ X := le_trans (le_max_left _ _) hX
  have hXL : 2 ^ (800 * M0 + 800) ≤ X := le_trans (le_max_right _ _) hX
  have hlog : 800 * M0 + 800 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by norm_num) hXL
  obtain ⟨J, hJdef⟩ : ∃ J : ℕ, J = Nat.log 2 (QQ X) := ⟨_, rfl⟩
  obtain ⟨JR, hJRdef⟩ : ∃ JR : ℕ, JR = Nat.log 2 (Packet34.R n) := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = KK X / 400 := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = KK X := ⟨_, rfl⟩
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = J / 2 := ⟨_, rfl⟩
  rw [← hJdef, ← hJRdef, ← hMdef, ← hKdef]
  have hJge : 2 * m0 ≤ J := by
    rw [hJdef]
    exact cc_logQ_ge X _ hXJ
  have hmge : m0 ≤ m := by
    rw [hmdef]
    omega
  have h2m : 2 * m ≤ J := by
    rw [hmdef]
    omega
  have hKlog : Nat.log 2 X ≤ 2 * K + 1 := by
    rw [hKdef]
    unfold KK
    omega
  have hMK : M = K / 400 := by rw [hMdef, hKdef]
  have hMge : M0 + 1 ≤ M := by omega
  have hK800 : K ≤ 800 * M := by omega
  have hJR : JR ≤ 2 * K + 2 := by
    rw [hJRdef, hKdef]
    exact cc_logR_le X n hn
  have hJR1 : JR + 1 ≤ 2000 * M := by omega
  have hJR1r : (JR : ℝ) + 1 ≤ 2000 * (M : ℝ) := by exact_mod_cast hJR1
  have hK800r : (K : ℝ) ≤ 800 * (M : ℝ) := by exact_mod_cast hK800
  have hKle : (K : ℝ) ≤ (2 : ℝ) ^ m := by
    have h : K ≤ 2 ^ m := by
      rw [hKdef, hmdef, hJdef]
      exact cc_K_le X
    exact_mod_cast h
  have hKr : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ (13 / 20 : ℝ) ^ M := by positivity
  have hsplit : (∑ j ∈ Finset.Icc J JR,
      C * (K : ℝ) * (((13 / 20 : ℝ) ^ j + (13 / 20 : ℝ) ^ M) * ((j : ℝ) + 1) ^ 2)) =
      C * (K : ℝ) * (∑ j ∈ Finset.Icc J JR, ((j : ℝ) + 1) ^ 2 * (13 / 20 : ℝ) ^ j) +
      C * (K : ℝ) * (13 / 20 : ℝ) ^ M * (∑ j ∈ Finset.Icc J JR, ((j : ℝ) + 1) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hp1 : (∑ j ∈ Finset.Icc J JR, ((j : ℝ) + 1) ^ 2 * (13 / 20 : ℝ) ^ j) ≤
      Kp * (3 * (2 / 3 : ℝ) ^ J) := by
    calc (∑ j ∈ Finset.Icc J JR, ((j : ℝ) + 1) ^ 2 * (13 / 20 : ℝ) ^ j)
        ≤ ∑ j ∈ Finset.Icc J JR, Kp * (2 / 3 : ℝ) ^ j :=
          Finset.sum_le_sum (fun j _ => hKp j)
      _ = Kp * ∑ j ∈ Finset.Icc J JR, (2 / 3 : ℝ) ^ j := by
          rw [Finset.mul_sum]
      _ ≤ Kp * (3 * (2 / 3 : ℝ) ^ J) :=
          mul_le_mul_of_nonneg_left (cc_geo_Icc _ _) hKp0.le
  have hK23 : (K : ℝ) * (2 / 3 : ℝ) ^ J ≤ (8 / 9 : ℝ) ^ m := by
    have h1 : (2 / 3 : ℝ) ^ J ≤ (2 / 3 : ℝ) ^ (2 * m) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h2m
    have h2 : (2 / 3 : ℝ) ^ (2 * m) = (4 / 9 : ℝ) ^ m := by
      rw [pow_mul]
      norm_num
    have h3 : (2 : ℝ) ^ m * (4 / 9 : ℝ) ^ m = (8 / 9 : ℝ) ^ m := by
      rw [← mul_pow]
      norm_num
    have h6 : (2 / 3 : ℝ) ^ J ≤ (4 / 9 : ℝ) ^ m := by
      rw [← h2]
      exact h1
    calc (K : ℝ) * (2 / 3 : ℝ) ^ J ≤ (2 : ℝ) ^ m * (4 / 9 : ℝ) ^ m :=
          mul_le_mul hKle h6 (by positivity) (by positivity)
      _ = (8 / 9 : ℝ) ^ m := h3
  have hms : (8 / 9 : ℝ) ^ m < ε / (2 * (3 * C * Kp)) := hm0 m hmge
  have hfirst : C * (K : ℝ) * (∑ j ∈ Finset.Icc J JR,
      ((j : ℝ) + 1) ^ 2 * (13 / 20 : ℝ) ^ j) ≤ ε / 2 := by
    calc C * (K : ℝ) * (∑ j ∈ Finset.Icc J JR, ((j : ℝ) + 1) ^ 2 * (13 / 20 : ℝ) ^ j)
        ≤ C * (K : ℝ) * (Kp * (3 * (2 / 3 : ℝ) ^ J)) :=
          mul_le_mul_of_nonneg_left hp1 (mul_nonneg hC.le hKr)
      _ = 3 * C * Kp * ((K : ℝ) * (2 / 3 : ℝ) ^ J) := by ring
      _ ≤ 3 * C * Kp * (8 / 9 : ℝ) ^ m := mul_le_mul_of_nonneg_left hK23 (by positivity)
      _ ≤ 3 * C * Kp * (ε / (2 * (3 * C * Kp))) :=
          mul_le_mul_of_nonneg_left hms.le (by positivity)
      _ = ε / 2 := cc_half _ _ (by positivity)
  have hp2 : (∑ j ∈ Finset.Icc J JR, ((j : ℝ) + 1) ^ 2) ≤ ((JR : ℝ) + 1) ^ 3 := by
    have h1 : ∀ j ∈ Finset.Icc J JR, ((j : ℝ) + 1) ^ 2 ≤ ((JR : ℝ) + 1) ^ 2 := by
      intro j hj
      have h : j ≤ JR := (Finset.mem_Icc.mp hj).2
      have h' : (j : ℝ) ≤ (JR : ℝ) := by exact_mod_cast h
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 := Finset.sum_le_card_nsmul _ _ _ h1
    rw [nsmul_eq_mul] at h2
    have hcard : ((Finset.Icc J JR).card : ℝ) ≤ (JR : ℝ) + 1 := by
      rw [Nat.card_Icc]
      have h : JR + 1 - J ≤ JR + 1 := Nat.sub_le _ _
      exact_mod_cast h
    have hnn : (0 : ℝ) ≤ ((JR : ℝ) + 1) ^ 2 := by positivity
    calc (∑ j ∈ Finset.Icc J JR, ((j : ℝ) + 1) ^ 2)
        ≤ ((Finset.Icc J JR).card : ℝ) * ((JR : ℝ) + 1) ^ 2 := h2
      _ ≤ ((JR : ℝ) + 1) * ((JR : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_right hcard hnn
      _ = ((JR : ℝ) + 1) ^ 3 := by ring
  have hMs : (M : ℝ) ^ 4 * (13 / 20 : ℝ) ^ M < ε / (2 * (C * (800 * (2000 : ℝ) ^ 3))) :=
    hM0 M (by omega)
  have hsecond : C * (K : ℝ) * (13 / 20 : ℝ) ^ M *
      (∑ j ∈ Finset.Icc J JR, ((j : ℝ) + 1) ^ 2) ≤ ε / 2 := by
    have hB : (∑ j ∈ Finset.Icc J JR, ((j : ℝ) + 1) ^ 2) ≤ (2000 * (M : ℝ)) ^ 3 :=
      le_trans hp2 (pow_le_pow_left₀ (by positivity) hJR1r 3)
    have hA : C * (K : ℝ) * (13 / 20 : ℝ) ^ M ≤ C * (800 * (M : ℝ)) * (13 / 20 : ℝ) ^ M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK800r hC.le) hb0
    have hs0 : (0 : ℝ) ≤ ∑ j ∈ Finset.Icc J JR, ((j : ℝ) + 1) ^ 2 :=
      Finset.sum_nonneg (fun j _ => by positivity)
    have hA0 : (0 : ℝ) ≤ C * (800 * (M : ℝ)) * (13 / 20 : ℝ) ^ M := by positivity
    calc C * (K : ℝ) * (13 / 20 : ℝ) ^ M * (∑ j ∈ Finset.Icc J JR, ((j : ℝ) + 1) ^ 2)
        ≤ C * (800 * (M : ℝ)) * (13 / 20 : ℝ) ^ M * (2000 * (M : ℝ)) ^ 3 :=
          mul_le_mul hA hB hs0 hA0
      _ = C * (800 * (2000 : ℝ) ^ 3) * ((M : ℝ) ^ 4 * (13 / 20 : ℝ) ^ M) := by ring
      _ ≤ C * (800 * (2000 : ℝ) ^ 3) * (ε / (2 * (C * (800 * (2000 : ℝ) ^ 3)))) :=
          mul_le_mul_of_nonneg_left hMs.le (by positivity)
      _ = ε / 2 := cc_half _ _ (by positivity)
  rw [hsplit]
  linarith

/-- The weighted number of near centres tends to zero: denominators up to `QQ X` with the arc
weight `q / QQ X`, denominators between `QQ X` and the fourth root with weight one. -/
theorem centre_count (ε : ℝ) (hε : 0 < ε) : ∃ X0 : ℕ, ∀ X ≥ X0, ∀ n : ℕ, X - 1 ≤ n →
    n < X + X / 2 →
    (∑ q ∈ Finset.Icc 1 (QQ X), ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 *
        (cntT X q : ℝ) * (q : ℝ) / ((QQ X : ℝ) * ((q.totient : ℕ) : ℝ) ^ 2)) +
      (∑ q ∈ Finset.Ioc (QQ X) (Packet34.R n), ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 *
        (cntT X q : ℝ) / ((q.totient : ℕ) : ℝ) ^ 2) ≤ ε := by
  obtain ⟨C, hC, X1, hcnt⟩ := cntT_le
  obtain ⟨X2, hlim1⟩ := cc_limit1 C (ε / 3) hC (by positivity)
  obtain ⟨X3, hlim2⟩ := cc_limit2 C (ε / 3) hC (by positivity)
  obtain ⟨N0, hN0⟩ := exists_nat_ge (6 / ε)
  refine ⟨max (max X1 X2) (max X3 (2 ^ (N0 + 1))), fun X hX n _ hn => ?_⟩
  have hX1 : X1 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX2 : X2 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX3 : X3 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX4 : 2 ^ (N0 + 1) ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hlogN : N0 + 1 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by norm_num) hX4
  have hQN : N0 + 1 ≤ QQ X := by
    unfold QQ
    calc N0 + 1 ≤ Nat.log 2 X := hlogN
      _ = Nat.log 2 X ^ 1 := (pow_one _).symm
      _ ≤ Nat.log 2 X ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hQ1 : 1 ≤ QQ X := by omega
  have hQr : (0 : ℝ) < (QQ X : ℝ) := by exact_mod_cast hQ1
  have hD : 0 ≤ C * (KK X : ℝ) := mul_nonneg hC.le (Nat.cast_nonneg _)
  have hcnt' : ∀ q : ℕ, 2 ≤ q → ¬ (4 ∣ q) →
      (cntT X q : ℝ) ≤ C * (KK X : ℝ) * (q : ℝ) *
        (13 / 20 : ℝ) ^ (min (Nat.log 2 q) (KK X / 400)) := hcnt X hX1
  obtain ⟨g2, hg2⟩ : ∃ g : ℕ → ℝ, ∀ j, g j = C * (KK X : ℝ) *
      (((13 / 20 : ℝ) ^ j + (13 / 20 : ℝ) ^ (KK X / 400)) * ((j : ℝ) + 1) ^ 2) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g : ℕ → ℝ, ∀ j, g j = 2 * (C * (KK X : ℝ)) / (QQ X : ℝ) *
      ((2 : ℝ) ^ j *
        (((13 / 20 : ℝ) ^ j + (13 / 20 : ℝ) ^ (KK X / 400)) * ((j : ℝ) + 1) ^ 2)) :=
    ⟨_, fun _ => rfl⟩
  have hg20 : ∀ j, 0 ≤ g2 j := by
    intro j
    rw [hg2 j]
    positivity
  have hg10 : ∀ j, 0 ≤ g1 j := by
    intro j
    rw [hg1 j]
    positivity
  have hterm2 : ∀ q ∈ Finset.Ioc (QQ X) (Packet34.R n),
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cntT X q : ℝ) /
        ((q.totient : ℕ) : ℝ) ^ 2 ≤ g2 (Nat.log 2 q) / (q : ℝ) := by
    intro q hq
    obtain ⟨hq1, _⟩ := Finset.mem_Ioc.mp hq
    rw [hg2]
    exact cc_term (C * (KK X : ℝ)) hD X hcnt' q (by omega)
  have hterm1 : ∀ q ∈ Finset.Ioc 1 (QQ X),
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cntT X q : ℝ) * (q : ℝ) /
        ((QQ X : ℝ) * ((q.totient : ℕ) : ℝ) ^ 2) ≤ g1 (Nat.log 2 q) / (q : ℝ) := by
    intro q hq
    obtain ⟨hq1, _⟩ := Finset.mem_Ioc.mp hq
    have hq0 : 0 < q := by omega
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
    have hφ : (0 : ℝ) < ((q.totient : ℕ) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
    have h1 := cc_term (C * (KK X : ℝ)) hD X hcnt' q (by omega)
    have hlt : q < 2 ^ (Nat.log 2 q + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
    have hltR : (q : ℝ) ≤ 2 * (2 : ℝ) ^ (Nat.log 2 q) := by
      have h : (q : ℝ) < ((2 ^ (Nat.log 2 q + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast at h
      rw [pow_succ] at h
      linarith
    obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y =
        ((13 / 20 : ℝ) ^ (Nat.log 2 q) + (13 / 20 : ℝ) ^ (KK X / 400)) *
          ((Nat.log 2 q : ℝ) + 1) ^ 2 := ⟨_, rfl⟩
    have hY0 : 0 ≤ Y := by
      rw [hY]
      positivity
    rw [← hY] at h1
    rw [hg1, ← hY]
    have hCY : 0 ≤ C * (KK X : ℝ) * Y / (QQ X : ℝ) := div_nonneg (mul_nonneg hD hY0) hQr.le
    calc ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cntT X q : ℝ) * (q : ℝ) /
          ((QQ X : ℝ) * ((q.totient : ℕ) : ℝ) ^ 2)
        = (q : ℝ) / (QQ X : ℝ) *
            (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cntT X q : ℝ) /
              ((q.totient : ℕ) : ℝ) ^ 2) := by
          field_simp
      _ ≤ (q : ℝ) / (QQ X : ℝ) * (C * (KK X : ℝ) * Y / (q : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg hqR.le hQr.le)
      _ = C * (KK X : ℝ) * Y / (QQ X : ℝ) := by
          field_simp
      _ ≤ 2 * (C * (KK X : ℝ)) / (QQ X : ℝ) * ((2 : ℝ) ^ (Nat.log 2 q) * Y) / (q : ℝ) := by
          rw [le_div_iff₀ hqR]
          calc C * (KK X : ℝ) * Y / (QQ X : ℝ) * (q : ℝ)
              ≤ C * (KK X : ℝ) * Y / (QQ X : ℝ) * (2 * (2 : ℝ) ^ (Nat.log 2 q)) :=
                mul_le_mul_of_nonneg_left hltR hCY
            _ = 2 * (C * (KK X : ℝ)) / (QQ X : ℝ) * ((2 : ℝ) ^ (Nat.log 2 q) * Y) := by ring
  -- the denominator one
  have hone : ((ArithmeticFunction.moebius 1 : ℤ) : ℝ) ^ 2 * (cntT X 1 : ℝ) * ((1 : ℕ) : ℝ) /
      ((QQ X : ℝ) * (((1 : ℕ).totient : ℕ) : ℝ) ^ 2) ≤ ε / 3 := by
    have h6 : 6 ≤ (N0 : ℝ) * ε := (div_le_iff₀ hε).mp hN0
    have hQN' : (N0 : ℝ) ≤ (QQ X : ℝ) := by
      have h : N0 ≤ QQ X := by omega
      exact_mod_cast h
    have h7 : (N0 : ℝ) * ε ≤ (QQ X : ℝ) * ε := mul_le_mul_of_nonneg_right hQN' hε.le
    have h8 : 2 / (QQ X : ℝ) ≤ ε / 3 := by
      rw [div_le_div_iff₀ hQr (by norm_num)]
      linarith
    exact le_trans (cc_one X hQ1) h8
  have hs1 : (∑ q ∈ Finset.Ioc 1 (QQ X),
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cntT X q : ℝ) * (q : ℝ) /
        ((QQ X : ℝ) * ((q.totient : ℕ) : ℝ) ^ 2)) ≤ ε / 3 := by
    calc (∑ q ∈ Finset.Ioc 1 (QQ X),
          ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cntT X q : ℝ) * (q : ℝ) /
            ((QQ X : ℝ) * ((q.totient : ℕ) : ℝ) ^ 2))
        ≤ ∑ q ∈ Finset.Ioc 1 (QQ X), g1 (Nat.log 2 q) / (q : ℝ) := Finset.sum_le_sum hterm1
      _ ≤ ∑ j ∈ Finset.Icc (Nat.log 2 1) (Nat.log 2 (QQ X)), g1 j :=
          Packet34.dyadic_harmonic _ _ (le_refl 1) g1 hg10
      _ ≤ ε / 3 := by
          rw [Finset.sum_congr rfl (fun j _ => hg1 j)]
          exact hlim1 X hX2
  have hs2 : (∑ q ∈ Finset.Ioc (QQ X) (Packet34.R n),
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cntT X q : ℝ) /
        ((q.totient : ℕ) : ℝ) ^ 2) ≤ ε / 3 := by
    calc (∑ q ∈ Finset.Ioc (QQ X) (Packet34.R n),
          ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cntT X q : ℝ) /
            ((q.totient : ℕ) : ℝ) ^ 2)
        ≤ ∑ q ∈ Finset.Ioc (QQ X) (Packet34.R n), g2 (Nat.log 2 q) / (q : ℝ) :=
          Finset.sum_le_sum hterm2
      _ ≤ ∑ j ∈ Finset.Icc (Nat.log 2 (QQ X)) (Nat.log 2 (Packet34.R n)), g2 j :=
          Packet34.dyadic_harmonic _ _ hQ1 g2 hg20
      _ ≤ ε / 3 := by
          rw [Finset.sum_congr rfl (fun j _ => hg2 j)]
          exact hlim2 X hX3 n hn
  have hsplit : (∑ q ∈ Finset.Icc 1 (QQ X),
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cntT X q : ℝ) * (q : ℝ) /
        ((QQ X : ℝ) * ((q.totient : ℕ) : ℝ) ^ 2)) =
      ((ArithmeticFunction.moebius 1 : ℤ) : ℝ) ^ 2 * (cntT X 1 : ℝ) * ((1 : ℕ) : ℝ) /
        ((QQ X : ℝ) * (((1 : ℕ).totient : ℕ) : ℝ) ^ 2) +
      ∑ q ∈ Finset.Ioc 1 (QQ X),
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (cntT X q : ℝ) * (q : ℝ) /
          ((QQ X : ℝ) * ((q.totient : ℕ) : ℝ) ^ 2) :=
    (Finset.add_sum_Ioc_eq_sum_Icc hQ1).symm
  rw [hsplit]
  linarith

end
end BShift

namespace BShift
open Finset
open scoped ComplexConjugate
open BSTransferArith (Tilt potential tiltNegY)
noncomputable section

/-- Normalised band sums at a bad point: both in the unit disc, product of moduli at least one half,
nonpositive real part of the product, and the tilted sums are the gaps. -/
theorem bh_setup (X : ℕ) (hX : 1 ≤ nA X) (t : ℝ) (ht : badR X t) :
    ∃ zA zB : ℂ, ‖zA‖ ≤ 1 ∧ ‖zB‖ ≤ 1 ∧ 1 / 2 ≤ ‖zA‖ * ‖zB‖ ∧ (zA * conj zB).re ≤ 0 ∧
      (∀ c : Tilt, psum c (nA X) t = (nA X : ℝ) * (gap c zA + lam c)) ∧
      (∀ c : Tilt, psum c (nB X) ((2 : ℝ) ^ nA X * t) = (nB X : ℝ) * (gap c zB + lam c)) := by
  obtain ⟨hres, hneg⟩ := ht
  have hAB := sz_le X
  have hnA : (0 : ℝ) < (nA X : ℝ) := by exact_mod_cast hX
  have hnB : (0 : ℝ) < (nB X : ℝ) := by exact_mod_cast (lt_of_lt_of_le hX hAB.1)
  have hiA : (0 : ℝ) < (nA X : ℝ)⁻¹ := inv_pos.mpr hnA
  have hiB : (0 : ℝ) < (nB X : ℝ)⁻¹ := inv_pos.mpr hnB
  refine ⟨(((nA X : ℝ)⁻¹ : ℝ) : ℂ) * GA X t, (((nB X : ℝ)⁻¹ : ℝ) : ℂ) * GB X t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hiA]
    have h := cf_dy_norm (nA X) t
    have h2 : (nA X : ℝ)⁻¹ * ‖GA X t‖ ≤ (nA X : ℝ)⁻¹ * (nA X : ℝ) :=
      mul_le_mul_of_nonneg_left h hiA.le
    rwa [inv_mul_cancel₀ hnA.ne'] at h2
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hiB]
    have h := cf_dy_norm (nB X) ((2 : ℝ) ^ nA X * t)
    have h2 : (nB X : ℝ)⁻¹ * ‖GB X t‖ ≤ (nB X : ℝ)⁻¹ * (nB X : ℝ) :=
      mul_le_mul_of_nonneg_left h hiB.le
    rwa [inv_mul_cancel₀ hnB.ne'] at h2
  · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hiA, abs_of_pos hiB]
    have h1 : (nA X : ℝ)⁻¹ * ‖GA X t‖ * ((nB X : ℝ)⁻¹ * ‖GB X t‖) =
        (nA X : ℝ)⁻¹ * (nB X : ℝ)⁻¹ * (‖GA X t‖ * ‖GB X t‖) := by ring
    rw [h1]
    have h2 : (nA X : ℝ)⁻¹ * (nB X : ℝ)⁻¹ * ((nA X : ℝ) * (nB X : ℝ) / 2) ≤
        (nA X : ℝ)⁻¹ * (nB X : ℝ)⁻¹ * (‖GA X t‖ * ‖GB X t‖) :=
      mul_le_mul_of_nonneg_left hres.le (by positivity)
    have h3 : (nA X : ℝ)⁻¹ * (nB X : ℝ)⁻¹ * ((nA X : ℝ) * (nB X : ℝ) / 2) = 1 / 2 := by
      field_simp
    linarith
  · have h1 : (((nA X : ℝ)⁻¹ : ℝ) : ℂ) * GA X t * conj ((((nB X : ℝ)⁻¹ : ℝ) : ℂ) * GB X t) =
        ((((nA X : ℝ)⁻¹ * (nB X : ℝ)⁻¹ : ℝ)) : ℂ) * (GA X t * conj (GB X t)) := by
      rw [map_mul, Complex.conj_ofReal]
      push_cast
      ring
    rw [h1, Complex.re_ofReal_mul]
    have h2 : (0 : ℝ) ≤ (nA X : ℝ)⁻¹ * (nB X : ℝ)⁻¹ := by positivity
    nlinarith
  · intro c
    rw [cf_psum_eq]
    unfold gap
    rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    change c.x * (GA X t).re + c.y * (GA X t).im = _
    field_simp
    ring
  · intro c
    rw [cf_psum_eq]
    unfold gap
    rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    change c.x * (GB X t).re + c.y * (GB X t).im = _
    field_simp
    ring

theorem bad_hit_real (X : ℕ) (hX : 1 ≤ nA X) (t : ℝ) (ht : badR X t) :
    ∃ a ∈ certs, ∃ b ∈ certs, thr a b X ≤ jt a b X t := by
  obtain ⟨zA, zB, hA, hB, hp, hn, hpa, hpb⟩ := bh_setup X hX t ht
  obtain ⟨a, ha, b, hb, hga, hgb, hsum⟩ := cover zA zB hA hB hp hn
  refine ⟨a, ha, b, hb, ?_⟩
  unfold thr jt
  rw [hpa a, hpb b]
  have hAB := sz_le X
  have hnA : (0 : ℝ) ≤ (nA X : ℝ) := Nat.cast_nonneg _
  have hle : (nA X : ℝ) ≤ (nB X : ℝ) := by exact_mod_cast hAB.1
  have h1 : (nA X : ℝ) * gap b zB ≤ (nB X : ℝ) * gap b zB :=
    mul_le_mul_of_nonneg_right hle hgb
  have h2 : (nA X : ℝ) * (9 / 10) ≤ (nA X : ℝ) * (gap a zA + gap b zB) :=
    mul_le_mul_of_nonneg_left hsum hnA
  nlinarith

theorem bad_hit (X : ℕ) (hX : 1 ≤ nA X) {M : ℕ} [NeZero M] (θ : ZMod M) (hθ : θ ∈ BadZ X M) :
    cell X θ ∈ hitc X := by
  classical
  unfold BadZ at hθ
  rw [Finset.mem_filter] at hθ
  obtain ⟨a, ha, b, hb, h⟩ := bad_hit_real X hX (pt θ) hθ.2.2
  have hc := br_cell X θ
  unfold hitc
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨hc.1, pt θ, hc.2, a, ha, b, hb, h⟩

end
end BShift

namespace BShift
open Finset
open scoped ComplexConjugate
open BSTransferArith (Tilt potential tiltNegY)
noncomputable section

theorem nc_geom (m : ℕ) : ∑ j ∈ Finset.range m, (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have : (2 : ℝ) ^ (k + 1 + 1) = 2 * (2 : ℝ) ^ (k + 1) := by ring
    linarith

/-- Lipschitz bound for a tilted dyadic sum. -/
theorem nc_psum_lip (c : Tilt) (hc : c ∈ certs) (m : ℕ) (s t : ℝ) :
    |psum c m s - psum c m t| ≤ 8 * Real.pi * (2 : ℝ) ^ (m + 1) * |s - t| := by
  unfold psum
  rw [← Finset.sum_sub_distrib]
  have h1 : |∑ j ∈ Finset.range m, (potential c ((2 : ℝ) ^ (j + 1) * s) -
      potential c ((2 : ℝ) ^ (j + 1) * t))| ≤
      ∑ j ∈ Finset.range m, 8 * Real.pi * ((2 : ℝ) ^ (j + 1) * |s - t|) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
    have h := cf_pot_lip c hc ((2 : ℝ) ^ (j + 1) * s) ((2 : ℝ) ^ (j + 1) * t)
    have h2 : |(2 : ℝ) ^ (j + 1) * s - (2 : ℝ) ^ (j + 1) * t| = (2 : ℝ) ^ (j + 1) * |s - t| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j + 1))]
    rw [h2] at h
    exact h
  have h3 : ∑ j ∈ Finset.range m, 8 * Real.pi * ((2 : ℝ) ^ (j + 1) * |s - t|) =
      8 * Real.pi * |s - t| * ∑ j ∈ Finset.range m, (2 : ℝ) ^ (j + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h4 : ∑ j ∈ Finset.range m, (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ (m + 1) := nc_geom m
  have h5 : 0 ≤ 8 * Real.pi * |s - t| := by positivity
  calc |∑ j ∈ Finset.range m, (potential c ((2 : ℝ) ^ (j + 1) * s) -
      potential c ((2 : ℝ) ^ (j + 1) * t))|
      ≤ 8 * Real.pi * |s - t| * ∑ j ∈ Finset.range m, (2 : ℝ) ^ (j + 1) := by rw [← h3]; exact h1
    _ ≤ 8 * Real.pi * |s - t| * (2 : ℝ) ^ (m + 1) := mul_le_mul_of_nonneg_left h4 h5
    _ = 8 * Real.pi * (2 : ℝ) ^ (m + 1) * |s - t| := by ring

theorem near_centre (X : ℕ) (hX : 1 ≤ nA X) (t : ℝ) (ht : badR X t) (q a : ℕ) (hq : 1 ≤ q)
    (hnear : |t - (a : ℝ) / (q : ℝ)| ≤ 1 / (16 * (2 : ℝ) ^ KK X)) :
    ∃ c ∈ certs, ((nA X : ℝ) * (lam c + 1 / 2) - 4 ≤ psum c (nA X) ((a : ℝ) / (q : ℝ))) ∨
      ((nB X : ℝ) * (lam c + 1 / 2) - 4 ≤
        psum c (nB X) ((2 : ℝ) ^ nA X * ((a : ℝ) / (q : ℝ)))) := by
  obtain ⟨zA, zB, hA, hB, hp, hn, hpa, hpb⟩ := bh_setup X hX t ht
  have hK : nA X + nB X = KK X := sz_add X
  have hpowK : (0 : ℝ) < (2 : ℝ) ^ KK X := by positivity
  have hpi := Real.pi_le_four
  have hpi0 := Real.pi_pos
  have hd0 : 0 ≤ |t - (a : ℝ) / (q : ℝ)| := abs_nonneg _
  rcases cover_max zA zB hA hB hp hn with ⟨c, hc, hg⟩ | ⟨c, hc, hg⟩
  · refine ⟨c, hc, Or.inl ?_⟩
    have h1 := nc_psum_lip c hc (nA X) t ((a : ℝ) / (q : ℝ))
    have h2 : (2 : ℝ) ^ (nA X + 1) ≤ 2 * (2 : ℝ) ^ KK X := by
      rw [pow_succ, mul_comm]
      have : (2 : ℝ) ^ nA X ≤ (2 : ℝ) ^ KK X :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have h3 : 8 * Real.pi * (2 : ℝ) ^ (nA X + 1) * |t - (a : ℝ) / (q : ℝ)| ≤ 4 := by
      have h4 : 8 * Real.pi * (2 : ℝ) ^ (nA X + 1) * |t - (a : ℝ) / (q : ℝ)| ≤
          8 * 4 * (2 * (2 : ℝ) ^ KK X) * (1 / (16 * (2 : ℝ) ^ KK X)) := by
        apply mul_le_mul _ hnear hd0 (by positivity)
        apply mul_le_mul _ h2 (by positivity) (by positivity)
        linarith
      have h5 : 8 * 4 * (2 * (2 : ℝ) ^ KK X) * (1 / (16 * (2 : ℝ) ^ KK X)) = 4 := by
        field_simp
        ring
      linarith
    have h6 := (abs_le.mp (le_trans h1 h3)).2
    have h7 : (nA X : ℝ) * (lam c + 1 / 2) ≤ psum c (nA X) t := by
      rw [hpa c]
      have hnA : (0 : ℝ) ≤ (nA X : ℝ) := Nat.cast_nonneg _
      nlinarith
    linarith
  · refine ⟨c, hc, Or.inr ?_⟩
    have h1 := nc_psum_lip c hc (nB X) ((2 : ℝ) ^ nA X * t) ((2 : ℝ) ^ nA X * ((a : ℝ) / (q : ℝ)))
    have h2 : |(2 : ℝ) ^ nA X * t - (2 : ℝ) ^ nA X * ((a : ℝ) / (q : ℝ))| =
        (2 : ℝ) ^ nA X * |t - (a : ℝ) / (q : ℝ)| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ nA X)]
    rw [h2] at h1
    have h2' : (2 : ℝ) ^ (nB X + 1) * (2 : ℝ) ^ nA X = 2 * (2 : ℝ) ^ KK X := by
      rw [← hK, pow_succ, pow_add]
      ring
    have h3 : 8 * Real.pi * (2 : ℝ) ^ (nB X + 1) * ((2 : ℝ) ^ nA X * |t - (a : ℝ) / (q : ℝ)|) ≤
        4 := by
      have h4 : 8 * Real.pi * (2 : ℝ) ^ (nB X + 1) * ((2 : ℝ) ^ nA X * |t - (a : ℝ) / (q : ℝ)|) =
          8 * Real.pi * (2 * (2 : ℝ) ^ KK X) * |t - (a : ℝ) / (q : ℝ)| := by
        rw [← h2']
        ring
      rw [h4]
      have h5 : 8 * Real.pi * (2 * (2 : ℝ) ^ KK X) * |t - (a : ℝ) / (q : ℝ)| ≤
          8 * 4 * (2 * (2 : ℝ) ^ KK X) * (1 / (16 * (2 : ℝ) ^ KK X)) := by
        apply mul_le_mul _ hnear hd0 (by positivity)
        apply mul_le_mul _ (le_refl _) (by positivity) (by positivity)
        linarith
      have h6 : 8 * 4 * (2 * (2 : ℝ) ^ KK X) * (1 / (16 * (2 : ℝ) ^ KK X)) = 4 := by
        field_simp
        ring
      linarith
    have h6 := (abs_le.mp (le_trans h1 h3)).2
    have h7 : (nB X : ℝ) * (lam c + 1 / 2) ≤ psum c (nB X) ((2 : ℝ) ^ nA X * t) := by
      rw [hpb c]
      have hnB : (0 : ℝ) ≤ (nB X : ℝ) := Nat.cast_nonneg _
      nlinarith
    linarith

end
end BShift

namespace BShift
open Finset
open scoped ComplexConjugate
open BSTransferArith (Tilt potential tiltNegY)
noncomputable section

/-- Arithmetic of the scale: a fourth root `R` of a length below `3 X / 2` with `X < 4 P ^ 2`
has `q (R + 1) ≤ 4 P` for every `q ≤ R`. -/
theorem ck_arith (R P n X q : ℕ) (hP : 1 ≤ P) (hR : R ^ 4 ≤ n) (hn : n < X + X / 2)
    (hX : X < 4 * P ^ 2) (hq : q ≤ R) : q * (R + 1) ≤ 4 * P := by
  have h5 : R ^ 4 < 6 * P ^ 2 := by omega
  have h6 : R ^ 2 < 3 * P := by
    by_contra hc
    have hc' : 3 * P ≤ R ^ 2 := Nat.le_of_not_lt hc
    have h7 : (3 * P) * (3 * P) ≤ R ^ 2 * R ^ 2 := Nat.mul_le_mul hc' hc'
    have h8 : R ^ 2 * R ^ 2 = R ^ 4 := by ring
    have h9 : (3 * P) * (3 * P) = 9 * P ^ 2 := by ring
    have h10 : 1 ≤ P ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have h11 : R ≤ P := by
    by_contra hc
    have hc' : P + 1 ≤ R := by omega
    have h7 : (P + 1) * (P + 1) ≤ R * R := Nat.mul_le_mul hc' hc'
    have h8 : R * R = R ^ 2 := by ring
    have h9 : (P + 1) * (P + 1) = P * P + 2 * P + 1 := by ring
    have h10 : P ≤ P * P := Nat.le_mul_self P
    omega
  have h12 : q * (R + 1) ≤ R * (R + 1) := Nat.mul_le_mul_right _ hq
  have h13 : R * (R + 1) = R ^ 2 + R := by ring
  omega

/-- The scale comparison at level `KK X`: `q (R n + 1)` is at most four cell lengths inverted. -/
theorem ck_scale (X n q : ℕ) (hn : n < X + X / 2) (hq : q ≤ Packet34.R n) :
    (q : ℝ) * ((Packet34.R n : ℝ) + 1) ≤ (2 : ℝ) ^ (KK X + 2) := by
  have h1 : Packet34.R n ^ 4 ≤ n := Packet34.ctr_R_pow_le n
  have h2 : X < 4 ^ (KK X + 1) := sz_lt_pow X
  have h3 : (4 : ℕ) ^ (KK X + 1) = (2 ^ (KK X + 1)) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h4 : (2 : ℕ) ^ (KK X + 1) = 2 * 2 ^ KK X := by ring
  have h5 : (2 * 2 ^ KK X) ^ 2 = 4 * (2 ^ KK X) ^ 2 := by ring
  have hX : X < 4 * (2 ^ KK X) ^ 2 := by
    rw [h3, h4, h5] at h2
    exact h2
  have hP : 1 ≤ 2 ^ KK X := Nat.one_le_two_pow
  have h6 : q * (Packet34.R n + 1) ≤ 4 * 2 ^ KK X :=
    ck_arith (Packet34.R n) (2 ^ KK X) n X q hP h1 hn hX hq
  have h7 : (2 : ℕ) ^ (KK X + 2) = 4 * 2 ^ KK X := by ring
  have h8 : q * (Packet34.R n + 1) ≤ 2 ^ (KK X + 2) := by
    rw [h7]
    exact h6
  exact_mod_cast h8

/-- Every cell of level `KK X` lies close to a reduced fraction of height at most `R n`. -/
theorem centresK : ∃ X0 : ℕ, ∀ X ≥ X0, ∀ n : ℕ, X - 1 ≤ n → n < X + X / 2 → ∀ k : ℕ,
    k < 2 ^ KK X → ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Packet34.R n ∧ a ≤ q ∧ a.Coprime q ∧
      ∀ t ∈ Packet34.J (KK X) k,
        |t - (a : ℝ) / (q : ℝ)| ≤ 3 / ((q : ℝ) * ((Packet34.R n : ℝ) + 1)) := by
  refine ⟨2, fun X hX n hn1 hn2 k hk => ?_⟩
  have hn : 1 ≤ n := by omega
  have hR1 : 1 ≤ Packet34.R n := Packet34.ctr_R_pos n hn
  have hpow : (0 : ℝ) < (2 : ℝ) ^ KK X := by positivity
  have hk' : (k : ℝ) + 1 ≤ (2 : ℝ) ^ KK X := by exact_mod_cast hk
  have hξ0 : 0 < ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ KK X := by positivity
  have hξ1 : ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ KK X < 1 := by
    rw [div_lt_one hpow]
    linarith
  obtain ⟨q, a, hq1, hqR, haq, hcop, happ⟩ := Packet34.ctr_rat _ hξ0 hξ1 (Packet34.R n) hR1
  refine ⟨q, a, hq1, hqR, haq, hcop, fun t ht => ?_⟩
  rw [Packet34.mem_J] at ht
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hR0 : (0 : ℝ) ≤ (Packet34.R n : ℝ) := Nat.cast_nonneg _
  have hden : 0 < (q : ℝ) * ((Packet34.R n : ℝ) + 1) := by positivity
  have hsc := ck_scale X n q hn2 hqR
  have e : 1 / (2 : ℝ) ^ (KK X + 1) = (1 / 2) / (2 : ℝ) ^ KK X := by
    rw [pow_succ]
    field_simp
  have hhalf : |t - ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ KK X| ≤ 1 / (2 : ℝ) ^ (KK X + 1) := by
    rw [abs_le, e]
    constructor
    · have h3 : ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ KK X - (1 / 2) / (2 : ℝ) ^ KK X =
          (k : ℝ) / (2 : ℝ) ^ KK X := by ring
      linarith [ht.1]
    · have h3 : ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ KK X + (1 / 2) / (2 : ℝ) ^ KK X =
          ((k : ℝ) + 1) / (2 : ℝ) ^ KK X := by ring
      linarith [ht.2]
  have h2 : 1 / (2 : ℝ) ^ (KK X + 1) ≤ 2 / ((q : ℝ) * ((Packet34.R n : ℝ) + 1)) := by
    rw [div_le_div_iff₀ (by positivity) hden]
    have h3 : (2 : ℝ) ^ (KK X + 2) = 2 * (2 : ℝ) ^ (KK X + 1) := by ring
    linarith
  have h3 : 1 / (((Packet34.R n : ℝ) + 1) * (q : ℝ)) =
      1 / ((q : ℝ) * ((Packet34.R n : ℝ) + 1)) := by
    rw [mul_comm]
  have h4 : t - (a : ℝ) / (q : ℝ) = (t - ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ KK X) +
      (((k : ℝ) + 1 / 2) / (2 : ℝ) ^ KK X - (a : ℝ) / (q : ℝ)) := by ring
  calc |t - (a : ℝ) / (q : ℝ)|
      = |(t - ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ KK X) +
          (((k : ℝ) + 1 / 2) / (2 : ℝ) ^ KK X - (a : ℝ) / (q : ℝ))| := congrArg abs h4
    _ ≤ |t - ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ KK X| +
          |((k : ℝ) + 1 / 2) / (2 : ℝ) ^ KK X - (a : ℝ) / (q : ℝ)| := abs_add_le _ _
    _ ≤ 1 / (2 : ℝ) ^ (KK X + 1) + 1 / (((Packet34.R n : ℝ) + 1) * (q : ℝ)) := by
        exact add_le_add hhalf happ
    _ ≤ 2 / ((q : ℝ) * ((Packet34.R n : ℝ) + 1)) +
          1 / ((q : ℝ) * ((Packet34.R n : ℝ) + 1)) := by
        rw [h3]
        linarith
    _ = 3 / ((q : ℝ) * ((Packet34.R n : ℝ) + 1)) := by ring

end
end BShift

namespace BShift
open Finset
open scoped ComplexConjugate
open BSTransferArith (Tilt potential tiltNegY)
noncomputable section

/-! ### The character -/

theorem tr_ph_add (s t : ℝ) : Packet34.ph (s + t) = Packet34.ph s * Packet34.ph t :=
  T62.ee_add s t

theorem tr_ph_norm (t : ℝ) : ‖Packet34.ph t‖ = 1 := T62.norm_ee t

theorem tr_ph_zero : Packet34.ph 0 = 1 := T62.ee_zero

theorem tr_ph_nat (n : ℕ) : Packet34.ph (n : ℝ) = 1 := T62.ee_nat n

theorem tr_ph_pow (k : ℕ) (u : ℝ) : Packet34.ph ((k : ℝ) * u) = Packet34.ph u ^ k := by
  unfold Packet34.ph
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem tr_ph_conj (t : ℝ) : conj (Packet34.ph t) = Packet34.ph (-t) := by
  unfold Packet34.ph
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-! ### The trigonometric polynomial, the kernel and the weight -/

/-- The trigonometric polynomial with the coefficients `c` and frequencies `0, ..., D`. -/
def tr_pol (D : ℕ) (c : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (D + 1), c k * Packet34.ph ((k : ℝ) * u)

/-- The Dirichlet kernel with the frequencies `0, ..., H - 1`. -/
def tr_ker (H : ℕ) (v : ℝ) : ℂ := ∑ h ∈ Finset.range H, Packet34.ph ((h : ℝ) * v)

/-- The kernel weight of a set of residues. -/
def tr_wt {M : ℕ} (H : ℕ) (T : Finset (ZMod M)) (u : ℝ) : ℝ :=
  ∑ θ ∈ T, ‖tr_ker H (u - pt θ)‖ ^ 2

theorem tr_pol_continuous (D : ℕ) (c : ℕ → ℂ) : Continuous (tr_pol D c) := by
  unfold tr_pol Packet34.ph
  fun_prop

theorem tr_ker_continuous (H : ℕ) : Continuous (tr_ker H) := by
  unfold tr_ker Packet34.ph
  fun_prop

theorem tr_pol_periodic (D : ℕ) (c : ℕ → ℂ) (u : ℝ) : tr_pol D c (u + 1) = tr_pol D c u := by
  unfold tr_pol
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_add, mul_one, tr_ph_add, tr_ph_nat, mul_one]

theorem tr_ker_periodic (H : ℕ) (v : ℝ) : tr_ker H (v + 1) = tr_ker H v := by
  unfold tr_ker
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_add, mul_one, tr_ph_add, tr_ph_nat, mul_one]

theorem tr_ker_zero (H : ℕ) : tr_ker H 0 = (H : ℂ) := by
  unfold tr_ker
  simp only [mul_zero, tr_ph_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

theorem tr_term_continuous (D : ℕ) (c : ℕ → ℂ) (H : ℕ) (p : ℝ) :
    Continuous (fun u : ℝ => ‖tr_pol D c u‖ ^ 2 * ‖tr_ker H (u - p)‖ ^ 2) :=
  (((tr_pol_continuous D c).norm).pow 2).mul
    ((((tr_ker_continuous H).comp (continuous_id.sub continuous_const)).norm).pow 2)

theorem tr_wt_continuous {M : ℕ} (H : ℕ) (T : Finset (ZMod M)) : Continuous (tr_wt H T) := by
  unfold tr_wt
  exact continuous_finsetSum _ (fun θ _ =>
    (((tr_ker_continuous H).comp (continuous_id.sub continuous_const)).norm).pow 2)

theorem tr_wt_periodic {M : ℕ} (H : ℕ) (T : Finset (ZMod M)) (u : ℝ) :
    tr_wt H T (u + 1) = tr_wt H T u := by
  unfold tr_wt
  apply Finset.sum_congr rfl
  intro θ _
  rw [show u + 1 - pt θ = (u - pt θ) + 1 by ring, tr_ker_periodic]

/-! ### The product of the polynomial and the kernel -/

/-- The product of the polynomial and a shifted kernel is a trigonometric polynomial with the
frequencies `0, ..., D + H - 1`. -/
theorem tr_prod (c : ℕ → ℂ) (D H : ℕ) (hH : 1 ≤ H) (p : ℝ) :
    ∃ γ : ℕ → ℂ, ∀ u : ℝ, tr_pol D c u * tr_ker H (u - p) =
      ∑ m ∈ Finset.range (D + H), γ m * Packet34.ph ((m : ℝ) * u) := by
  classical
  obtain ⟨P, hPdef⟩ : ∃ P : Polynomial ℂ,
      P = ∑ k ∈ Finset.range (D + 1), Polynomial.C (c k) * Polynomial.X ^ k := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : Polynomial ℂ,
      Q = ∑ h ∈ Finset.range H,
        Polynomial.C (Packet34.ph (-((h : ℝ) * p))) * Polynomial.X ^ h := ⟨_, rfl⟩
  have hP : P.natDegree ≤ D := by
    rw [hPdef]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro k hk
    have hk' := Finset.mem_range.mp hk
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hQ : Q.natDegree ≤ H - 1 := by
    rw [hQdef]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro h hh
    have hh' := Finset.mem_range.mp hh
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hPQ : (P * Q).natDegree < D + H := by
    have h := Polynomial.natDegree_mul_le (p := P) (q := Q)
    omega
  refine ⟨fun m => (P * Q).coeff m, fun u => ?_⟩
  have h1 : tr_pol D c u = P.eval (Packet34.ph u) := by
    rw [hPdef]
    unfold tr_pol
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact Finset.sum_congr rfl (fun k _ => by rw [tr_ph_pow])
  have h2 : tr_ker H (u - p) = Q.eval (Packet34.ph u) := by
    rw [hQdef]
    unfold tr_ker
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [← tr_ph_pow, ← tr_ph_add]
    congr 1
    ring
  rw [h1, h2, ← Polynomial.eval_mul, Polynomial.eval_eq_sum_range' hPQ]
  exact Finset.sum_congr rfl (fun m _ => by rw [tr_ph_pow])

/-- The value at one point against the mean square of the product with the kernel. -/
theorem tr_point (c : ℕ → ℂ) (D H : ℕ) (hH : 1 ≤ H) (p : ℝ) :
    (H : ℝ) ^ 2 * ‖tr_pol D c p‖ ^ 2 ≤ ((D + H : ℕ) : ℝ) *
      ∫ u in (0 : ℝ)..1, ‖tr_pol D c u‖ ^ 2 * ‖tr_ker H (u - p)‖ ^ 2 := by
  obtain ⟨γ, hγ⟩ := tr_prod c D H hH p
  have hpar := GoldbachWindow.parseval (D + H) γ
  have hint : (∫ u in (0 : ℝ)..1, ‖tr_pol D c u‖ ^ 2 * ‖tr_ker H (u - p)‖ ^ 2) =
      ∑ m ∈ Finset.range (D + H), ‖γ m‖ ^ 2 := by
    rw [← hpar]
    apply intervalIntegral.integral_congr
    intro u _
    show ‖tr_pol D c u‖ ^ 2 * ‖tr_ker H (u - p)‖ ^ 2 = ‖GoldbachWindow.poly (D + H) γ u‖ ^ 2
    have e : GoldbachWindow.poly (D + H) γ u = tr_pol D c u * tr_ker H (u - p) := by
      rw [hγ u]
      rfl
    rw [e, norm_mul, mul_pow]
  have hval := hγ p
  rw [sub_self, tr_ker_zero] at hval
  have hnorm : (H : ℝ) * ‖tr_pol D c p‖ ≤ ∑ m ∈ Finset.range (D + H), ‖γ m‖ := by
    have h1 : ‖tr_pol D c p * (H : ℂ)‖ = (H : ℝ) * ‖tr_pol D c p‖ := by
      rw [norm_mul, Complex.norm_natCast, mul_comm]
    rw [← h1, hval]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro m _
    rw [norm_mul, tr_ph_norm, mul_one]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (D + H)) (f := fun m => ‖γ m‖)
  rw [Finset.card_range] at hcs
  have h0 : 0 ≤ (H : ℝ) * ‖tr_pol D c p‖ := by positivity
  calc (H : ℝ) ^ 2 * ‖tr_pol D c p‖ ^ 2 = ((H : ℝ) * ‖tr_pol D c p‖) ^ 2 := by ring
    _ ≤ (∑ m ∈ Finset.range (D + H), ‖γ m‖) ^ 2 := pow_le_pow_left₀ h0 hnorm 2
    _ ≤ ((D + H : ℕ) : ℝ) * ∑ m ∈ Finset.range (D + H), ‖γ m‖ ^ 2 := hcs
    _ = ((D + H : ℕ) : ℝ) *
          ∫ u in (0 : ℝ)..1, ‖tr_pol D c u‖ ^ 2 * ‖tr_ker H (u - p)‖ ^ 2 := by rw [hint]

/-- The sum over a set of residues against the integral with the kernel weight. -/
theorem tr_sum_point {M : ℕ} [NeZero M] (c : ℕ → ℂ) (D H : ℕ) (hH : 1 ≤ H) (hDH : D + H ≤ M)
    (T : Finset (ZMod M)) :
    (H : ℝ) ^ 2 * ∑ θ ∈ T, ‖tr_pol D c (pt θ)‖ ^ 2 ≤
      (M : ℝ) * ∫ u in (0 : ℝ)..1, ‖tr_pol D c u‖ ^ 2 * tr_wt H T u := by
  have hint : ∀ θ ∈ T, IntervalIntegrable
      (fun u : ℝ => ‖tr_pol D c u‖ ^ 2 * ‖tr_ker H (u - pt θ)‖ ^ 2) MeasureTheory.volume 0 1 := by
    intro θ _
    exact (tr_term_continuous D c H (pt θ)).intervalIntegrable 0 1
  have e : (∫ u in (0 : ℝ)..1, ‖tr_pol D c u‖ ^ 2 * tr_wt H T u) =
      ∑ θ ∈ T, ∫ u in (0 : ℝ)..1, ‖tr_pol D c u‖ ^ 2 * ‖tr_ker H (u - pt θ)‖ ^ 2 := by
    rw [← intervalIntegral.integral_finsetSum hint]
    apply intervalIntegral.integral_congr
    intro u _
    show ‖tr_pol D c u‖ ^ 2 * tr_wt H T u =
      ∑ θ ∈ T, ‖tr_pol D c u‖ ^ 2 * ‖tr_ker H (u - pt θ)‖ ^ 2
    unfold tr_wt
    rw [Finset.mul_sum]
  rw [e, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro θ _
  have h := tr_point c D H hH (pt θ)
  have hnn : 0 ≤ ∫ u in (0 : ℝ)..1, ‖tr_pol D c u‖ ^ 2 * ‖tr_ker H (u - pt θ)‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun u _ => by positivity)
  have hc : ((D + H : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hDH
  exact h.trans (mul_le_mul_of_nonneg_right hc hnn)

/-! ### The weight: the bound on the whole circle -/

/-- Over all residues the squared kernels sum to `M H`. -/
theorem tr_ker_sum {M : ℕ} [NeZero M] (H : ℕ) (hH : H ≤ M) (u : ℝ) :
    ∑ θ : ZMod M, ‖tr_ker H (u - pt θ)‖ ^ 2 = (M : ℝ) * (H : ℝ) := by
  have hinj : Set.InjOn (fun h : ℕ => (h : ZMod M)) (Finset.range H : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < M := lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_coe.mp ha)) hH
    have hb' : b < M := lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_coe.mp hb)) hH
    have h := (ZMod.natCast_eq_natCast_iff' a b M).mp hab
    rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h
    exact h
  have hpar := T62.parseval (N := M) (Finset.range H) (fun h : ℕ => (h : ZMod M)) hinj
    (fun h : ℕ => conj (Packet34.ph ((h : ℝ) * u)))
  have e : ∀ θ : ZMod M, ‖tr_ker H (u - pt θ)‖ ^ 2 =
      ‖∑ h ∈ Finset.range H, conj (Packet34.ph ((h : ℝ) * u)) *
        ZMod.stdAddChar ((h : ZMod M) * θ)‖ ^ 2 := by
    intro θ
    have e1 : tr_ker H (u - pt θ) = conj (∑ h ∈ Finset.range H,
        conj (Packet34.ph ((h : ℝ) * u)) * ZMod.stdAddChar ((h : ZMod M) * θ)) := by
      unfold tr_ker
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro h _
      rw [map_mul (starRingEnd ℂ), Complex.conj_conj, br_char, tr_ph_conj, ← tr_ph_add]
      congr 1
      ring
    rw [e1, Complex.norm_conj]
  have hone : ∑ h ∈ Finset.range H, ‖conj (Packet34.ph ((h : ℝ) * u))‖ ^ 2 = (H : ℝ) := by
    have h1 : ∀ h ∈ Finset.range H, ‖conj (Packet34.ph ((h : ℝ) * u))‖ ^ 2 = (1 : ℝ) := by
      intro h _
      rw [Complex.norm_conj, tr_ph_norm, one_pow]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  calc ∑ θ : ZMod M, ‖tr_ker H (u - pt θ)‖ ^ 2
      = ∑ θ : ZMod M, ‖∑ h ∈ Finset.range H, conj (Packet34.ph ((h : ℝ) * u)) *
          ZMod.stdAddChar ((h : ZMod M) * θ)‖ ^ 2 := Finset.sum_congr rfl (fun θ _ => e θ)
    _ = (M : ℝ) * ∑ h ∈ Finset.range H, ‖conj (Packet34.ph ((h : ℝ) * u))‖ ^ 2 := hpar
    _ = (M : ℝ) * (H : ℝ) := by rw [hone]

theorem tr_wt_le {M : ℕ} [NeZero M] (H : ℕ) (hH : H ≤ M) (T : Finset (ZMod M)) (u : ℝ) :
    tr_wt H T u ≤ (M : ℝ) * (H : ℝ) := by
  rw [← tr_ker_sum H hH u]
  unfold tr_wt
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun θ _ _ => by positivity)

/-! ### The weight: the bound away from the points -/

/-- The geometric sum bound on the open unit interval. -/
theorem tr_ker_far (H : ℕ) (v : ℝ) (h0 : 0 < v) (h1 : v < 1) :
    ‖tr_ker H v‖ ^ 2 ≤ 1 / (2 * v) ^ 2 + 1 / (2 * (1 - v)) ^ 2 := by
  have heq : tr_ker H v = ∑ j ∈ Finset.range H,
      Complex.exp (((2 * Real.pi * (j : ℝ) * v : ℝ) : ℂ) * Complex.I) := by
    unfold tr_ker Packet34.ph
    apply Finset.sum_congr rfl
    intro k _
    have hk : (2 : ℝ) * Real.pi * ((k : ℝ) * v) = 2 * Real.pi * (k : ℝ) * v := by ring
    rw [hk]
  have hnn : 0 ≤ ‖tr_ker H v‖ := norm_nonneg _
  have hw : 0 < 1 - v := by linarith
  rcases lt_or_ge v (1 / 2) with hv | hv
  · have hr : round v = 0 := by
      rw [round_eq_zero_iff]
      exact ⟨by linarith, hv⟩
    have hpos : 0 < |v - (round v : ℝ)| := by
      rw [hr, Int.cast_zero, sub_zero]
      exact abs_pos.mpr h0.ne'
    have h := goldbach_geometric_sum_le_inv_twice_round_distance v H hpos
    rw [hr, Int.cast_zero, sub_zero, abs_of_pos h0, ← heq] at h
    have h2 : ‖tr_ker H v‖ ^ 2 ≤ (1 / (2 * v)) ^ 2 := pow_le_pow_left₀ hnn h 2
    have h3 : (1 / (2 * v)) ^ 2 = 1 / (2 * v) ^ 2 := by rw [div_pow, one_pow]
    have h4 : 0 ≤ 1 / (2 * (1 - v)) ^ 2 := by positivity
    linarith
  · have hr : round v = 1 := by
      rw [round_eq_iff, Int.cast_one]
      exact ⟨by linarith, by linarith⟩
    have hneg : v - 1 < 0 := by linarith
    have hpos : 0 < |v - (round v : ℝ)| := by
      rw [hr, Int.cast_one]
      exact abs_pos.mpr hneg.ne
    have h := goldbach_geometric_sum_le_inv_twice_round_distance v H hpos
    rw [hr, Int.cast_one, abs_of_neg hneg, ← heq] at h
    have e : -(v - 1) = 1 - v := by ring
    rw [e] at h
    have h2 : ‖tr_ker H v‖ ^ 2 ≤ (1 / (2 * (1 - v))) ^ 2 := pow_le_pow_left₀ hnn h 2
    have h3 : (1 / (2 * (1 - v))) ^ 2 = 1 / (2 * (1 - v)) ^ 2 := by rw [div_pow, one_pow]
    have h4 : 0 ≤ 1 / (2 * v) ^ 2 := by positivity
    linarith

theorem tr_step (b : ℝ) (hb : 0 < b) : 1 / (b + 1) ^ 2 ≤ 1 / b - 1 / (b + 1) := by
  have h1 : 0 < b + 1 := by linarith
  have e : 1 / b - 1 / (b + 1) = 1 / (b * (b + 1)) := by
    rw [div_sub_div _ _ hb.ne' h1.ne']
    congr 1
    ring
  rw [e]
  apply one_div_le_one_div_of_le (mul_pos hb h1)
  have h2 : (b + 1) ^ 2 = b * (b + 1) + (b + 1) := by ring
  linarith

/-- The telescoping bound for the inverse squares of an arithmetic progression. -/
theorem tr_tele (a : ℝ) (ha : 0 < a) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), 1 / (a + (n : ℝ)) ^ 2 ≤
      1 / a ^ 2 + 1 / a - 1 / (a + (N : ℝ)) := by
  induction N with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, add_zero]
    linarith
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hc : a + ((N + 1 : ℕ) : ℝ) = (a + (N : ℝ)) + 1 := by
      push_cast
      ring
    rw [hc]
    have hs := tr_step (a + (N : ℝ)) (by linarith)
    linarith

theorem tr_tele_set (a : ℝ) (ha : 0 < a) (B : Finset ℕ) :
    ∑ n ∈ B, 1 / (a + (n : ℝ)) ^ 2 ≤ 1 / a ^ 2 + 1 / a := by
  have hsub : B ⊆ Finset.range (B.sup id + 1) := Finset.subset_range_sup_succ B
  have h1 : ∑ n ∈ B, 1 / (a + (n : ℝ)) ^ 2 ≤
      ∑ n ∈ Finset.range (B.sup id + 1), 1 / (a + (n : ℝ)) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)
  have h2 := tr_tele a ha (B.sup id)
  have h3 : (0 : ℝ) ≤ ((B.sup id : ℕ) : ℝ) := Nat.cast_nonneg _
  have h4 : 0 ≤ 1 / (a + ((B.sup id : ℕ) : ℝ)) := by positivity
  linarith

/-- Inverse squares of the distances from a real number to distinct integers on one side of it,
all at distance at least `a`. -/
theorem tr_shell {ι : Type*} (A : Finset ι) (g : ι → ℤ) (hg : Set.InjOn g (A : Set ι))
    (a b : ℝ) (ha : 0 < a) (h : ∀ i ∈ A, a ≤ (g i : ℝ) - b) :
    ∑ i ∈ A, 1 / ((g i : ℝ) - b) ^ 2 ≤ 4 * (1 / a ^ 2 + 1 / a) := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : ι → ℕ, ∀ i, f i = (g i - ⌈b⌉).toNat :=
    ⟨fun i => (g i - ⌈b⌉).toNat, fun i => rfl⟩
  have hfi : ∀ i ∈ A, ((f i : ℕ) : ℝ) = (g i : ℝ) - ((⌈b⌉ : ℤ) : ℝ) := by
    intro i hi
    have h1 : b ≤ (g i : ℝ) := by linarith [h i hi]
    have h2 : ⌈b⌉ ≤ g i := Int.ceil_le.mpr h1
    have h3 : ((f i : ℕ) : ℤ) = g i - ⌈b⌉ := by
      rw [hf i]
      exact Int.toNat_of_nonneg (by omega)
    have h4 : (((f i : ℕ) : ℤ) : ℝ) = ((g i - ⌈b⌉ : ℤ) : ℝ) := by rw [h3]
    push_cast at h4
    exact h4
  have hterm : ∀ i ∈ A, 1 / ((g i : ℝ) - b) ^ 2 ≤ 4 * (1 / (a + (f i : ℝ)) ^ 2) := by
    intro i hi
    have h1 := h i hi
    have h2 := hfi i hi
    have h3 : b ≤ ((⌈b⌉ : ℤ) : ℝ) := Int.le_ceil b
    have h4 : (0 : ℝ) ≤ (f i : ℝ) := Nat.cast_nonneg _
    have h5 : a + (f i : ℝ) ≤ 2 * ((g i : ℝ) - b) := by linarith
    have h6 : (a + (f i : ℝ)) ^ 2 ≤ (2 * ((g i : ℝ) - b)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h5 2
    have h7 : (2 * ((g i : ℝ) - b)) ^ 2 = 4 * ((g i : ℝ) - b) ^ 2 := by ring
    have hp1 : 0 < ((g i : ℝ) - b) ^ 2 := pow_pos (by linarith) 2
    have hp2 : 0 < (a + (f i : ℝ)) ^ 2 := pow_pos (by linarith) 2
    rw [mul_one_div, div_le_div_iff₀ hp1 hp2]
    linarith
  have hinj : Set.InjOn f (A : Set ι) := by
    intro i hi j hj hij
    have hi' := hfi i (Finset.mem_coe.mp hi)
    have hj' := hfi j (Finset.mem_coe.mp hj)
    rw [hij] at hi'
    have h1 : (g i : ℝ) = (g j : ℝ) := by linarith
    exact hg hi hj (by exact_mod_cast h1)
  calc ∑ i ∈ A, 1 / ((g i : ℝ) - b) ^ 2
      ≤ ∑ i ∈ A, 4 * (1 / (a + (f i : ℝ)) ^ 2) := Finset.sum_le_sum hterm
    _ = 4 * ∑ i ∈ A, 1 / (a + (f i : ℝ)) ^ 2 := by rw [Finset.mul_sum]
    _ = 4 * ∑ n ∈ A.image f, 1 / (a + (n : ℝ)) ^ 2 := by rw [Finset.sum_image hinj]
    _ ≤ 4 * (1 / a ^ 2 + 1 / a) := by
        have h1 := tr_tele_set a ha (A.image f)
        linarith

/-- Away from the points of `T` the weight is small. -/
theorem tr_wt_far {M : ℕ} [NeZero M] (H : ℕ) (T : Finset (ZMod M)) (x y δ : ℝ) (hδ : 0 < δ)
    (hT : ∀ θ ∈ T, x + δ ≤ pt θ ∧ pt θ ≤ y - δ) (u : ℝ) (hu1 : y ≤ u) (hu2 : u ≤ x + 1) :
    tr_wt H T u ≤ 2 * (M : ℝ) ^ 2 * (1 / ((M : ℝ) * δ) ^ 2 + 1 / ((M : ℝ) * δ)) := by
  have hM : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have ha : 0 < (M : ℝ) * δ := mul_pos hM hδ
  have hpt : ∀ θ : ZMod M, pt θ * (M : ℝ) = (θ.val : ℝ) := by
    intro θ
    unfold pt
    exact div_mul_cancel₀ _ hM.ne'
  have e1 : ∀ θ : ZMod M, ((-(θ.val : ℤ) : ℤ) : ℝ) - (-((M : ℝ) * u)) =
      (M : ℝ) * (u - pt θ) := by
    intro θ
    push_cast
    linear_combination hpt θ
  have e2 : ∀ θ : ZMod M, (((θ.val : ℤ) : ℤ) : ℝ) - ((M : ℝ) * u - (M : ℝ)) =
      (M : ℝ) * (1 - (u - pt θ)) := by
    intro θ
    push_cast
    linear_combination -hpt θ
  have e3 : ∀ v : ℝ, v ≠ 0 → (M : ℝ) ^ 2 / 4 * (1 / ((M : ℝ) * v) ^ 2) = 1 / (2 * v) ^ 2 := by
    intro v hv
    have hMv : ((M : ℝ) * v) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hM.ne' hv)
    have h2v : (2 * v) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero two_ne_zero hv)
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero four_ne_zero hMv) h2v]
    ring
  have hinj1 : Set.InjOn (fun θ : ZMod M => -(θ.val : ℤ)) (T : Set (ZMod M)) := by
    intro θ _ θ' _ h
    apply ZMod.val_injective M
    have h' : (θ.val : ℤ) = (θ'.val : ℤ) := neg_injective h
    exact_mod_cast h'
  have hinj2 : Set.InjOn (fun θ : ZMod M => (θ.val : ℤ)) (T : Set (ZMod M)) := by
    intro θ _ θ' _ h
    apply ZMod.val_injective M
    have h' : (θ.val : ℤ) = (θ'.val : ℤ) := h
    exact_mod_cast h'
  have hh1 : ∀ θ ∈ T, (M : ℝ) * δ ≤ ((-(θ.val : ℤ) : ℤ) : ℝ) - (-((M : ℝ) * u)) := by
    intro θ hθ
    rw [e1 θ]
    exact mul_le_mul_of_nonneg_left (by linarith [(hT θ hθ).2]) hM.le
  have hh2 : ∀ θ ∈ T, (M : ℝ) * δ ≤ (((θ.val : ℤ) : ℤ) : ℝ) - ((M : ℝ) * u - (M : ℝ)) := by
    intro θ hθ
    rw [e2 θ]
    exact mul_le_mul_of_nonneg_left (by linarith [(hT θ hθ).1]) hM.le
  have s1 : ∑ θ ∈ T, 1 / (((-(θ.val : ℤ) : ℤ) : ℝ) - (-((M : ℝ) * u))) ^ 2 ≤
      4 * (1 / ((M : ℝ) * δ) ^ 2 + 1 / ((M : ℝ) * δ)) :=
    tr_shell T (fun θ : ZMod M => -(θ.val : ℤ)) hinj1 ((M : ℝ) * δ) (-((M : ℝ) * u)) ha hh1
  have s2 : ∑ θ ∈ T, 1 / ((((θ.val : ℤ) : ℤ) : ℝ) - ((M : ℝ) * u - (M : ℝ))) ^ 2 ≤
      4 * (1 / ((M : ℝ) * δ) ^ 2 + 1 / ((M : ℝ) * δ)) :=
    tr_shell T (fun θ : ZMod M => (θ.val : ℤ)) hinj2 ((M : ℝ) * δ) ((M : ℝ) * u - (M : ℝ)) ha hh2
  have hterm : ∀ θ ∈ T, ‖tr_ker H (u - pt θ)‖ ^ 2 ≤
      (M : ℝ) ^ 2 / 4 * (1 / (((-(θ.val : ℤ) : ℤ) : ℝ) - (-((M : ℝ) * u))) ^ 2) +
      (M : ℝ) ^ 2 / 4 * (1 / ((((θ.val : ℤ) : ℤ) : ℝ) - ((M : ℝ) * u - (M : ℝ))) ^ 2) := by
    intro θ hθ
    obtain ⟨h1, h2⟩ := hT θ hθ
    have hv0 : 0 < u - pt θ := by linarith
    have hv1 : 0 < 1 - (u - pt θ) := by linarith
    have hk := tr_ker_far H (u - pt θ) hv0 (by linarith)
    rw [e1 θ, e2 θ, e3 _ hv0.ne', e3 _ hv1.ne']
    exact hk
  have hq : (0 : ℝ) ≤ (M : ℝ) ^ 2 / 4 := by positivity
  unfold tr_wt
  calc ∑ θ ∈ T, ‖tr_ker H (u - pt θ)‖ ^ 2
      ≤ ∑ θ ∈ T, ((M : ℝ) ^ 2 / 4 * (1 / (((-(θ.val : ℤ) : ℤ) : ℝ) - (-((M : ℝ) * u))) ^ 2) +
          (M : ℝ) ^ 2 / 4 * (1 / ((((θ.val : ℤ) : ℤ) : ℝ) - ((M : ℝ) * u - (M : ℝ))) ^ 2)) :=
        Finset.sum_le_sum hterm
    _ = (M : ℝ) ^ 2 / 4 * ∑ θ ∈ T, 1 / (((-(θ.val : ℤ) : ℤ) : ℝ) - (-((M : ℝ) * u))) ^ 2 +
          (M : ℝ) ^ 2 / 4 *
            ∑ θ ∈ T, 1 / ((((θ.val : ℤ) : ℤ) : ℝ) - ((M : ℝ) * u - (M : ℝ))) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (M : ℝ) ^ 2 / 4 * (4 * (1 / ((M : ℝ) * δ) ^ 2 + 1 / ((M : ℝ) * δ))) +
          (M : ℝ) ^ 2 / 4 * (4 * (1 / ((M : ℝ) * δ) ^ 2 + 1 / ((M : ℝ) * δ))) := by
        exact add_le_add (mul_le_mul_of_nonneg_left s1 hq) (mul_le_mul_of_nonneg_left s2 hq)
    _ = 2 * (M : ℝ) ^ 2 * (1 / ((M : ℝ) * δ) ^ 2 + 1 / ((M : ℝ) * δ)) := by ring

/-! ### The integral with the weight -/

/-- The integral against the weight: the interval `[x, y]` with the bound `M H`, the rest of the
circle with the bound away from the points. -/
theorem tr_split {M : ℕ} [NeZero M] (c : ℕ → ℂ) (D H : ℕ) (hH : H ≤ M) (T : Finset (ZMod M))
    (x y δ : ℝ) (hδ : 0 < δ) (hx : x ≤ y) (hxy : y ≤ x + 1)
    (hT : ∀ θ ∈ T, x + δ ≤ pt θ ∧ pt θ ≤ y - δ) :
    (∫ u in (0 : ℝ)..1, ‖tr_pol D c u‖ ^ 2 * tr_wt H T u) ≤
      (M : ℝ) * (H : ℝ) * (∫ u in x..y, ‖tr_pol D c u‖ ^ 2) +
        2 * (M : ℝ) ^ 2 * (1 / ((M : ℝ) * δ) ^ 2 + 1 / ((M : ℝ) * δ)) *
          ∫ u in (0 : ℝ)..1, ‖tr_pol D c u‖ ^ 2 := by
  have hUc : Continuous (fun u : ℝ => ‖tr_pol D c u‖ ^ 2) := ((tr_pol_continuous D c).norm).pow 2
  have hFc : Continuous (fun u : ℝ => ‖tr_pol D c u‖ ^ 2 * tr_wt H T u) :=
    hUc.mul (tr_wt_continuous H T)
  have hUp : Function.Periodic (fun u : ℝ => ‖tr_pol D c u‖ ^ 2) 1 := by
    intro u
    show ‖tr_pol D c (u + 1)‖ ^ 2 = ‖tr_pol D c u‖ ^ 2
    rw [tr_pol_periodic]
  have hFp : Function.Periodic (fun u : ℝ => ‖tr_pol D c u‖ ^ 2 * tr_wt H T u) 1 := by
    intro u
    show ‖tr_pol D c (u + 1)‖ ^ 2 * tr_wt H T (u + 1) = ‖tr_pol D c u‖ ^ 2 * tr_wt H T u
    rw [tr_pol_periodic, tr_wt_periodic]
  have hB : 0 ≤ 2 * (M : ℝ) ^ 2 * (1 / ((M : ℝ) * δ) ^ 2 + 1 / ((M : ℝ) * δ)) := by positivity
  have a1 := hFp.intervalIntegral_add_eq 0 x
  rw [zero_add] at a1
  have a2 : (∫ u in x..y, ‖tr_pol D c u‖ ^ 2 * tr_wt H T u) +
      (∫ u in y..(x + 1), ‖tr_pol D c u‖ ^ 2 * tr_wt H T u) =
      ∫ u in x..(x + 1), ‖tr_pol D c u‖ ^ 2 * tr_wt H T u :=
    intervalIntegral.integral_add_adjacent_intervals
      (hFc.intervalIntegrable x y) (hFc.intervalIntegrable y (x + 1))
  have a3 : (∫ u in x..y, ‖tr_pol D c u‖ ^ 2 * tr_wt H T u) ≤
      ∫ u in x..y, (M : ℝ) * (H : ℝ) * ‖tr_pol D c u‖ ^ 2 := by
    apply intervalIntegral.integral_mono_on hx (hFc.intervalIntegrable x y)
      ((continuous_const.mul hUc).intervalIntegrable x y)
    intro u _
    show ‖tr_pol D c u‖ ^ 2 * tr_wt H T u ≤ (M : ℝ) * (H : ℝ) * ‖tr_pol D c u‖ ^ 2
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (tr_wt_le H hH T u) (by positivity)
  have a4 : (∫ u in y..(x + 1), ‖tr_pol D c u‖ ^ 2 * tr_wt H T u) ≤
      ∫ u in y..(x + 1), (2 * (M : ℝ) ^ 2 * (1 / ((M : ℝ) * δ) ^ 2 + 1 / ((M : ℝ) * δ))) *
        ‖tr_pol D c u‖ ^ 2 := by
    apply intervalIntegral.integral_mono_on hxy (hFc.intervalIntegrable y (x + 1))
      ((continuous_const.mul hUc).intervalIntegrable y (x + 1))
    intro u hu
    show ‖tr_pol D c u‖ ^ 2 * tr_wt H T u ≤
      (2 * (M : ℝ) ^ 2 * (1 / ((M : ℝ) * δ) ^ 2 + 1 / ((M : ℝ) * δ))) * ‖tr_pol D c u‖ ^ 2
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (tr_wt_far H T x y δ hδ hT u hu.1 hu.2) (by positivity)
  rw [intervalIntegral.integral_const_mul] at a3 a4
  have b1 := hUp.intervalIntegral_add_eq 0 x
  rw [zero_add] at b1
  have b2 : (∫ u in x..y, ‖tr_pol D c u‖ ^ 2) + (∫ u in y..(x + 1), ‖tr_pol D c u‖ ^ 2) =
      ∫ u in x..(x + 1), ‖tr_pol D c u‖ ^ 2 :=
    intervalIntegral.integral_add_adjacent_intervals
      (hUc.intervalIntegrable x y) (hUc.intervalIntegrable y (x + 1))
  have b3 : 0 ≤ ∫ u in x..y, ‖tr_pol D c u‖ ^ 2 :=
    intervalIntegral.integral_nonneg hx (fun u _ => by positivity)
  have b4 : (∫ u in y..(x + 1), ‖tr_pol D c u‖ ^ 2) ≤ ∫ u in (0 : ℝ)..1, ‖tr_pol D c u‖ ^ 2 := by
    linarith
  have b5 := mul_le_mul_of_nonneg_left b4 hB
  linarith

/-! ### The transfer -/

theorem transfer (D M : ℕ) [NeZero M] (hD : 2 * D + 4 ≤ M) (c : ℕ → ℂ) (T : Finset (ZMod M))
    (x y δ : ℝ) (hδ : 0 < δ) (hx : x ≤ y) (hxy : y ≤ x + 1)
    (hT : ∀ θ ∈ T, x + δ ≤ pt θ ∧ pt θ ≤ y - δ) :
    ∑ θ ∈ T, ‖∑ k ∈ Finset.range (D + 1), c k * Packet34.ph ((k : ℝ) * pt θ)‖ ^ 2 ≤
      (M : ℝ) * (4 * (∫ u in x..y,
          ‖∑ k ∈ Finset.range (D + 1), c k * Packet34.ph ((k : ℝ) * u)‖ ^ 2) +
        8 * (1 / ((M : ℝ) * δ) ^ 2 + 1 / ((M : ℝ) * δ)) *
          ∫ u in (0 : ℝ)..1,
            ‖∑ k ∈ Finset.range (D + 1), c k * Packet34.ph ((k : ℝ) * u)‖ ^ 2) := by
  show ∑ θ ∈ T, ‖tr_pol D c (pt θ)‖ ^ 2 ≤
      (M : ℝ) * (4 * (∫ u in x..y, ‖tr_pol D c u‖ ^ 2) +
        8 * (1 / ((M : ℝ) * δ) ^ 2 + 1 / ((M : ℝ) * δ)) *
          ∫ u in (0 : ℝ)..1, ‖tr_pol D c u‖ ^ 2)
  obtain ⟨H, hH1, hH2, hH3⟩ : ∃ H : ℕ, 1 ≤ H ∧ M ≤ 2 * H ∧ D + H ≤ M :=
    ⟨M - D - 2, by omega, by omega, by omega⟩
  have hm : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hh : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have hmh : (M : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast hH2
  have k1 := tr_sum_point c D H hH1 hH3 T
  have k2 := tr_split c D H (by omega) T x y δ hδ hx hxy hT
  have k3 := mul_le_mul_of_nonneg_left k2 hm.le
  have hI1 : 0 ≤ ∫ u in x..y, ‖tr_pol D c u‖ ^ 2 :=
    intervalIntegral.integral_nonneg hx (fun u _ => by positivity)
  have hI0 : 0 ≤ ∫ u in (0 : ℝ)..1, ‖tr_pol D c u‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun u _ => by positivity)
  have hE : 0 ≤ 1 / ((M : ℝ) * δ) ^ 2 + 1 / ((M : ℝ) * δ) := by positivity
  -- the two terms after the choice of H
  have t1 : (M : ℝ) * ((M : ℝ) * (H : ℝ) * ∫ u in x..y, ‖tr_pol D c u‖ ^ 2) ≤
      (H : ℝ) ^ 2 * ((M : ℝ) * (2 * ∫ u in x..y, ‖tr_pol D c u‖ ^ 2)) := by
    have h1 : (M : ℝ) * ((M : ℝ) * (H : ℝ) * ∫ u in x..y, ‖tr_pol D c u‖ ^ 2) ≤
        2 * (H : ℝ) * ((M : ℝ) * (H : ℝ) * ∫ u in x..y, ‖tr_pol D c u‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hmh (by positivity)
    have h2 : 2 * (H : ℝ) * ((M : ℝ) * (H : ℝ) * ∫ u in x..y, ‖tr_pol D c u‖ ^ 2) =
        (H : ℝ) ^ 2 * ((M : ℝ) * (2 * ∫ u in x..y, ‖tr_pol D c u‖ ^ 2)) := by ring
    linarith
  have t2 : (M : ℝ) * (2 * (M : ℝ) ^ 2 * (1 / ((M : ℝ) * δ) ^ 2 + 1 / ((M : ℝ) * δ)) *
        ∫ u in (0 : ℝ)..1, ‖tr_pol D c u‖ ^ 2) ≤
      (H : ℝ) ^ 2 * ((M : ℝ) * (8 * (1 / ((M : ℝ) * δ) ^ 2 + 1 / ((M : ℝ) * δ)) *
        ∫ u in (0 : ℝ)..1, ‖tr_pol D c u‖ ^ 2)) := by
    have h1 : (M : ℝ) ^ 2 ≤ (2 * (H : ℝ)) ^ 2 := pow_le_pow_left₀ hm.le hmh 2
    have h2 : (M : ℝ) ^ 2 * (2 * (M : ℝ) * ((1 / ((M : ℝ) * δ) ^ 2 + 1 / ((M : ℝ) * δ)) *
          ∫ u in (0 : ℝ)..1, ‖tr_pol D c u‖ ^ 2)) ≤
        (2 * (H : ℝ)) ^ 2 * (2 * (M : ℝ) * ((1 / ((M : ℝ) * δ) ^ 2 + 1 / ((M : ℝ) * δ)) *
          ∫ u in (0 : ℝ)..1, ‖tr_pol D c u‖ ^ 2)) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : (M : ℝ) * (2 * (M : ℝ) ^ 2 * (1 / ((M : ℝ) * δ) ^ 2 + 1 / ((M : ℝ) * δ)) *
          ∫ u in (0 : ℝ)..1, ‖tr_pol D c u‖ ^ 2) =
        (M : ℝ) ^ 2 * (2 * (M : ℝ) * ((1 / ((M : ℝ) * δ) ^ 2 + 1 / ((M : ℝ) * δ)) *
          ∫ u in (0 : ℝ)..1, ‖tr_pol D c u‖ ^ 2)) := by ring
    have h4 : (2 * (H : ℝ)) ^ 2 * (2 * (M : ℝ) * ((1 / ((M : ℝ) * δ) ^ 2 + 1 / ((M : ℝ) * δ)) *
          ∫ u in (0 : ℝ)..1, ‖tr_pol D c u‖ ^ 2)) =
        (H : ℝ) ^ 2 * ((M : ℝ) * (8 * (1 / ((M : ℝ) * δ) ^ 2 + 1 / ((M : ℝ) * δ)) *
          ∫ u in (0 : ℝ)..1, ‖tr_pol D c u‖ ^ 2)) := by ring
    linarith
  have t3 : (H : ℝ) ^ 2 * ∑ θ ∈ T, ‖tr_pol D c (pt θ)‖ ^ 2 ≤
      (H : ℝ) ^ 2 * ((M : ℝ) * (2 * (∫ u in x..y, ‖tr_pol D c u‖ ^ 2) +
        8 * (1 / ((M : ℝ) * δ) ^ 2 + 1 / ((M : ℝ) * δ)) *
          ∫ u in (0 : ℝ)..1, ‖tr_pol D c u‖ ^ 2)) := by
    have h1 : (M : ℝ) * ((M : ℝ) * (H : ℝ) * (∫ u in x..y, ‖tr_pol D c u‖ ^ 2) +
        2 * (M : ℝ) ^ 2 * (1 / ((M : ℝ) * δ) ^ 2 + 1 / ((M : ℝ) * δ)) *
          ∫ u in (0 : ℝ)..1, ‖tr_pol D c u‖ ^ 2) =
        (M : ℝ) * ((M : ℝ) * (H : ℝ) * ∫ u in x..y, ‖tr_pol D c u‖ ^ 2) +
        (M : ℝ) * (2 * (M : ℝ) ^ 2 * (1 / ((M : ℝ) * δ) ^ 2 + 1 / ((M : ℝ) * δ)) *
          ∫ u in (0 : ℝ)..1, ‖tr_pol D c u‖ ^ 2) := by ring
    have h2 : (H : ℝ) ^ 2 * ((M : ℝ) * (2 * (∫ u in x..y, ‖tr_pol D c u‖ ^ 2) +
        8 * (1 / ((M : ℝ) * δ) ^ 2 + 1 / ((M : ℝ) * δ)) *
          ∫ u in (0 : ℝ)..1, ‖tr_pol D c u‖ ^ 2)) =
        (H : ℝ) ^ 2 * ((M : ℝ) * (2 * ∫ u in x..y, ‖tr_pol D c u‖ ^ 2)) +
        (H : ℝ) ^ 2 * ((M : ℝ) * (8 * (1 / ((M : ℝ) * δ) ^ 2 + 1 / ((M : ℝ) * δ)) *
          ∫ u in (0 : ℝ)..1, ‖tr_pol D c u‖ ^ 2)) := by ring
    linarith
  have t4 := le_of_mul_le_mul_left t3 (pow_pos hh 2)
  have t5 : (M : ℝ) * (2 * (∫ u in x..y, ‖tr_pol D c u‖ ^ 2) +
        8 * (1 / ((M : ℝ) * δ) ^ 2 + 1 / ((M : ℝ) * δ)) *
          ∫ u in (0 : ℝ)..1, ‖tr_pol D c u‖ ^ 2) ≤
      (M : ℝ) * (4 * (∫ u in x..y, ‖tr_pol D c u‖ ^ 2) +
        8 * (1 / ((M : ℝ) * δ) ^ 2 + 1 / ((M : ℝ) * δ)) *
          ∫ u in (0 : ℝ)..1, ‖tr_pol D c u‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hm.le
  exact t4.trans t5

end
end BShift

namespace BShift
open Finset
open scoped ComplexConjugate
open BSTransferArith (Tilt potential tiltNegY)
noncomputable section

/-- The character is multiplicative. -/
theorem gc_ph_add (s t : ℝ) : Packet34.ph (s + t) = Packet34.ph s * Packet34.ph t :=
  T62.ee_add s t

/-- The character has modulus one. -/
theorem gc_ph_norm (s : ℝ) : ‖Packet34.ph s‖ = 1 := T62.norm_ee s

/-- Coefficients of the prime sum minus its local model at `a / q`. -/
def gc_coef (q a j : ℕ) : ℂ :=
  ((Packet34.w j : ℝ) : ℂ) - (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) *
    Packet34.ph (-((j : ℝ) * ((a : ℝ) / (q : ℝ))))

/-- The prime sum minus its local model is a finite Fourier series with frequencies up to `n`. -/
theorem gc_poly (n q a : ℕ) (u : ℝ) :
    Packet34.spec n Packet34.w u - Packet34.mdl n q a u =
      ∑ j ∈ Finset.range (n + 1), gc_coef q a j * Packet34.ph ((j : ℝ) * u) := by
  unfold Packet34.spec Packet34.mdl Packet34.kern
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have e : (j : ℝ) * (u - (a : ℝ) / (q : ℝ)) =
      -((j : ℝ) * ((a : ℝ) / (q : ℝ))) + (j : ℝ) * u := by ring
  rw [e, gc_ph_add]
  unfold gc_coef
  ring

/-- The prime weight is at most the logarithm of the length. -/
theorem gc_w_le (n j : ℕ) (hj : j ≤ n) (hn : 1 ≤ n) : |Packet34.w j| ≤ Real.log (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  unfold Packet34.w
  by_cases hp : Nat.Prime j
  · simp only [hp, ite_true]
    have hj2 : 2 ≤ j := hp.two_le
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
    have hjn : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj
    rw [abs_of_nonneg (Real.log_nonneg hj1)]
    exact Real.log_le_log (by linarith) hjn
  · simp only [hp, ite_false]
    rw [abs_zero]
    exact hn0

/-- The coefficient of the local model has modulus at most one. -/
theorem gc_mu_le (q : ℕ) (hq : 1 ≤ q) :
    ‖(ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)‖ ≤ 1 := by
  rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
  have hφ : (1 : ℝ) ≤ ((q.totient : ℕ) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hμ : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))
  rw [div_le_one (by linarith)]
  linarith

/-- Size of the coefficients. -/
theorem gc_coef_norm (n q a j : ℕ) (hq : 1 ≤ q) (hj : j ≤ n) (hn : 1 ≤ n) :
    ‖gc_coef q a j‖ ≤ Real.log (n : ℝ) + 1 := by
  unfold gc_coef
  have h1 : ‖((Packet34.w j : ℝ) : ℂ)‖ ≤ Real.log (n : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact gc_w_le n j hj hn
  have h2 : ‖(ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) *
      Packet34.ph (-((j : ℝ) * ((a : ℝ) / (q : ℝ))))‖ ≤ 1 := by
    rw [norm_mul, gc_ph_norm, mul_one]
    exact gc_mu_le q hq
  exact le_trans (norm_sub_le _ _) (by linarith)

/-- Parseval on the circle for a finite Fourier series. -/
theorem gc_parseval (n : ℕ) (c : ℕ → ℂ) :
    (∫ u in (0 : ℝ)..1,
        ‖∑ j ∈ Finset.range (n + 1), c j * Packet34.ph ((j : ℝ) * u)‖ ^ 2) =
      ∑ j ∈ Finset.range (n + 1), ‖c j‖ ^ 2 := by
  have h := GoldbachWindow.parseval (n + 1) c
  have e1 : (∫ u in (0 : ℝ)..1,
        ‖∑ j ∈ Finset.range (n + 1), c j * Packet34.ph ((j : ℝ) * u)‖ ^ 2) =
      ∫ t in (0 : ℝ)..1, ‖GoldbachWindow.poly (n + 1) c t‖ ^ 2 := rfl
  rw [e1, h]

/-- The logarithm of a length from three on is at least one. -/
theorem gc_log_ge (n : ℕ) (hn : 3 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Real.le_log_iff_exp_le (by linarith)]
  have he := Real.exp_one_lt_d9
  linarith

/-- The mass of the difference on the full circle. -/
theorem gc_full (n q a : ℕ) (hn : 3 ≤ n) (hq : 1 ≤ q) :
    (∫ u in (0 : ℝ)..1,
        ‖∑ j ∈ Finset.range (n + 1), gc_coef q a j * Packet34.ph ((j : ℝ) * u)‖ ^ 2) ≤
      4 * ((n : ℝ) + 1) * Real.log (n : ℝ) ^ 2 := by
  rw [gc_parseval]
  have hL := gc_log_ge n hn
  have hterm : ∀ j ∈ Finset.range (n + 1), ‖gc_coef q a j‖ ^ 2 ≤ 4 * Real.log (n : ℝ) ^ 2 := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 := gc_coef_norm n q a j hq hjn (by omega)
    have h2 : ‖gc_coef q a j‖ ≤ 2 * Real.log (n : ℝ) := by linarith
    have h3 : ‖gc_coef q a j‖ ^ 2 ≤ (2 * Real.log (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    have e : (2 * Real.log (n : ℝ)) ^ 2 = 4 * Real.log (n : ℝ) ^ 2 := by ring
    linarith
  calc ∑ j ∈ Finset.range (n + 1), ‖gc_coef q a j‖ ^ 2
      ≤ ∑ _j ∈ Finset.range (n + 1), 4 * Real.log (n : ℝ) ^ 2 := Finset.sum_le_sum hterm
    _ = 4 * ((n : ℝ) + 1) * Real.log (n : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring

/-- A bound on an interval persists, with a loss of `δ`, on the interval enlarged by `δ`. -/
theorem gc_enlarge (lo hi δ c B : ℝ) (hδ : 0 ≤ δ) (hlohi : lo ≤ hi)
    (hcen : ∀ t ∈ Set.Icc lo hi, |t - c| ≤ B) :
    ∀ t ∈ Set.Icc (lo - δ) (hi + δ), |t - c| ≤ B + δ := by
  intro t ht
  have ht' := Set.mem_Icc.mp ht
  by_cases h1 : t < lo
  · have h := abs_le.mp (hcen lo (Set.mem_Icc.mpr ⟨le_refl lo, hlohi⟩))
    rw [abs_le]
    constructor
    · linarith [h.1, ht'.1]
    · linarith [h.2]
  · by_cases h2 : hi < t
    · have h := abs_le.mp (hcen hi (Set.mem_Icc.mpr ⟨hlohi, le_refl hi⟩))
      rw [abs_le]
      constructor
      · linarith [h.1]
      · linarith [h.2, ht'.2]
    · have h := hcen t (Set.mem_Icc.mpr ⟨not_lt.mp h1, not_lt.mp h2⟩)
      linarith

/-- The numerical assembly of the two integrals of the transfer inequality. -/
theorem gc_num (C1 M ρ L ν I1 I2 : ℝ) (hM : 0 < M) (hρ : 2 ≤ ρ) (hL : 1 ≤ L) (hν : 0 ≤ ν)
    (hρ4 : ρ ^ 4 ≤ 16 * ν) (hνM : 2 * (ν + 1) ≤ M)
    (hI1 : I1 ≤ C1 * ρ ^ 3 * L ^ 4) (hI2 : I2 ≤ 4 * (ν + 1) * L ^ 2) :
    M * (4 * I1 + 8 * (1 / (M * (1 / ρ ^ 2)) ^ 2 + 1 / (M * (1 / ρ ^ 2))) * I2) ≤
      (4 * C1 + 24) * M * (ρ ^ 3 * L ^ 4) := by
  have hρ0 : 0 < ρ := by linarith
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hκ : 1 / (M * (1 / ρ ^ 2)) = ρ ^ 2 / M := by
    rw [mul_one_div, one_div_div]
  have hκ2 : 1 / (M * (1 / ρ ^ 2)) ^ 2 = (ρ ^ 2 / M) ^ 2 := by
    rw [← hκ, one_div_pow]
  rw [hκ2, hκ]
  have hκ0 : 0 ≤ ρ ^ 2 / M := by positivity
  have ha : ρ ^ 2 / M * (ν + 1) ≤ ρ ^ 2 / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hM (by norm_num : (0 : ℝ) < 2)]
    have h1 : ρ ^ 2 * (2 * (ν + 1)) ≤ ρ ^ 2 * M := mul_le_mul_of_nonneg_left hνM hρ2.le
    linarith
  have hb : (ρ ^ 2 / M) ^ 2 * (ν + 1) ≤ 4 := by
    have hM2 : 0 < M ^ 2 := by positivity
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ hM2]
    have h1 : (ρ ^ 2) ^ 2 = ρ ^ 4 := by ring
    rw [h1]
    have h2 : ρ ^ 4 * (ν + 1) ≤ 16 * ν * (ν + 1) :=
      mul_le_mul_of_nonneg_right hρ4 (by linarith)
    have h4 : ν * (ν + 1) ≤ M / 2 * (M / 2) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have h5 : 16 * ν * (ν + 1) = 16 * (ν * (ν + 1)) := by ring
    have h6 : 4 * M ^ 2 = 16 * (M / 2 * (M / 2)) := by ring
    linarith
  have hcoef : 0 ≤ 8 * ((ρ ^ 2 / M) ^ 2 + ρ ^ 2 / M) := by positivity
  have hL2 : 0 ≤ L ^ 2 := by positivity
  have h5 : 8 * ((ρ ^ 2 / M) ^ 2 + ρ ^ 2 / M) * I2 ≤
      8 * ((ρ ^ 2 / M) ^ 2 + ρ ^ 2 / M) * (4 * (ν + 1) * L ^ 2) :=
    mul_le_mul_of_nonneg_left hI2 hcoef
  have h6 : 8 * ((ρ ^ 2 / M) ^ 2 + ρ ^ 2 / M) * (4 * (ν + 1) * L ^ 2) =
      32 * L ^ 2 * ((ρ ^ 2 / M) ^ 2 * (ν + 1) + ρ ^ 2 / M * (ν + 1)) := by ring
  have h7 : 32 * L ^ 2 * ((ρ ^ 2 / M) ^ 2 * (ν + 1) + ρ ^ 2 / M * (ν + 1)) ≤
      32 * L ^ 2 * (4 + ρ ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hL1 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hL24 : L ^ 2 ≤ L ^ 4 := by
    have e : L ^ 4 = L ^ 2 * L ^ 2 := by ring
    rw [e]
    calc L ^ 2 = L ^ 2 * 1 := (mul_one _).symm
      _ ≤ L ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_left hL1 hL2
  have hρ24 : 4 ≤ ρ ^ 2 := by
    have h : 2 * 2 ≤ ρ * ρ := mul_le_mul hρ hρ (by norm_num) hρ0.le
    have e : ρ ^ 2 = ρ * ρ := by ring
    linarith
  have hρ3 : 2 * ρ ^ 2 ≤ ρ ^ 3 := by
    have e : ρ ^ 3 = ρ * ρ ^ 2 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hρ hρ2.le
  have hρ30 : 0 ≤ ρ ^ 3 := by positivity
  have h8 : 32 * L ^ 2 * (4 + ρ ^ 2 / 2) ≤ 24 * (ρ ^ 3 * L ^ 4) := by
    have h9 : 32 * (4 + ρ ^ 2 / 2) ≤ 24 * ρ ^ 3 := by linarith
    have h10 : 32 * (4 + ρ ^ 2 / 2) * L ^ 2 ≤ 24 * ρ ^ 3 * L ^ 2 :=
      mul_le_mul_of_nonneg_right h9 hL2
    have h11 : ρ ^ 3 * L ^ 2 ≤ ρ ^ 3 * L ^ 4 := mul_le_mul_of_nonneg_left hL24 hρ30
    have e1 : 32 * L ^ 2 * (4 + ρ ^ 2 / 2) = 32 * (4 + ρ ^ 2 / 2) * L ^ 2 := by ring
    have e2 : 24 * ρ ^ 3 * L ^ 2 = 24 * (ρ ^ 3 * L ^ 2) := by ring
    linarith
  have h12 : 4 * I1 + 8 * ((ρ ^ 2 / M) ^ 2 + ρ ^ 2 / M) * I2 ≤
      (4 * C1 + 24) * (ρ ^ 3 * L ^ 4) := by
    have e : (4 * C1 + 24) * (ρ ^ 3 * L ^ 4) =
        4 * (C1 * ρ ^ 3 * L ^ 4) + 24 * (ρ ^ 3 * L ^ 4) := by ring
    linarith
  calc M * (4 * I1 + 8 * ((ρ ^ 2 / M) ^ 2 + ρ ^ 2 / M) * I2)
      ≤ M * ((4 * C1 + 24) * (ρ ^ 3 * L ^ 4)) := mul_le_mul_of_nonneg_left h12 hM.le
    _ = (4 * C1 + 24) * M * (ρ ^ 3 * L ^ 4) := by ring

/-- The discrete energy on an interval from the transfer inequality and a mean square bound on
the enlarged interval. -/
theorem gc_core (C1 : ℝ) (n : ℕ) {M : ℕ} [NeZero M] (q a : ℕ) (hn3 : 3 ≤ n)
    (hnM : 2 * n + 4 ≤ M) (hq : 1 ≤ q) (hqR : q ≤ Packet34.R n) (lo hi : ℝ) (hlohi : lo ≤ hi)
    (hlen : hi - lo ≤ 1 / 2)
    (hcen : ∀ t ∈ Set.Icc lo hi,
      |t - (a : ℝ) / (q : ℝ)| ≤ 3 / ((q : ℝ) * ((Packet34.R n : ℝ) + 1)))
    (hI : ∀ x y : ℝ, x ≤ y →
      (∀ t ∈ Set.Icc x y,
        |t - (a : ℝ) / (q : ℝ)| ≤ 4 / ((q : ℝ) * ((Packet34.R n : ℝ) + 1))) →
      (∫ t in x..y, ‖Packet34.spec n Packet34.w t - Packet34.mdl n q a t‖ ^ 2) ≤
        C1 * ((Packet34.R n : ℝ) + 1) ^ 3 * Real.log (n : ℝ) ^ 4)
    (T : Finset (ZMod M)) (hT : ∀ θ ∈ T, lo ≤ pt θ ∧ pt θ ≤ hi) :
    ∑ θ ∈ T, ‖Packet34.spec n Packet34.w (pt θ) - Packet34.mdl n q a (pt θ)‖ ^ 2 ≤
      (4 * C1 + 24) * (M : ℝ) * (((Packet34.R n : ℝ) + 1) ^ 3 * Real.log (n : ℝ) ^ 4) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hR1 : 1 ≤ Packet34.R n := Packet34.gl_R_pos n (by omega)
  have hRr : (1 : ℝ) ≤ (Packet34.R n : ℝ) := by exact_mod_cast hR1
  have hρ : (2 : ℝ) ≤ (Packet34.R n : ℝ) + 1 := by linarith
  have hρ0 : (0 : ℝ) < (Packet34.R n : ℝ) + 1 := by linarith
  have hρ2 : (0 : ℝ) < ((Packet34.R n : ℝ) + 1) ^ 2 := by positivity
  have hρ24 : (4 : ℝ) ≤ ((Packet34.R n : ℝ) + 1) ^ 2 := by
    have h : (2 : ℝ) * 2 ≤ ((Packet34.R n : ℝ) + 1) * ((Packet34.R n : ℝ) + 1) :=
      mul_le_mul hρ hρ (by norm_num) hρ0.le
    have e : ((Packet34.R n : ℝ) + 1) ^ 2 =
        ((Packet34.R n : ℝ) + 1) * ((Packet34.R n : ℝ) + 1) := by ring
    linarith
  have hqr : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hqRr : (q : ℝ) ≤ (Packet34.R n : ℝ) := by exact_mod_cast hqR
  -- the enlargement
  have hδ : 0 < 1 / ((Packet34.R n : ℝ) + 1) ^ 2 := by positivity
  have hδ4 : 1 / ((Packet34.R n : ℝ) + 1) ^ 2 ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) hρ24
  have hδq : 1 / ((Packet34.R n : ℝ) + 1) ^ 2 ≤ 1 / ((q : ℝ) * ((Packet34.R n : ℝ) + 1)) := by
    apply one_div_le_one_div_of_le (mul_pos hq0 hρ0)
    have e : ((Packet34.R n : ℝ) + 1) ^ 2 =
        ((Packet34.R n : ℝ) + 1) * ((Packet34.R n : ℝ) + 1) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) hρ0.le
  have hxy1 : lo - 1 / ((Packet34.R n : ℝ) + 1) ^ 2 ≤ hi + 1 / ((Packet34.R n : ℝ) + 1) ^ 2 := by
    linarith
  have hxy2 : hi + 1 / ((Packet34.R n : ℝ) + 1) ^ 2 ≤
      lo - 1 / ((Packet34.R n : ℝ) + 1) ^ 2 + 1 := by linarith
  have hT' : ∀ θ ∈ T, lo - 1 / ((Packet34.R n : ℝ) + 1) ^ 2 + 1 / ((Packet34.R n : ℝ) + 1) ^ 2 ≤
      pt θ ∧ pt θ ≤ hi + 1 / ((Packet34.R n : ℝ) + 1) ^ 2 - 1 / ((Packet34.R n : ℝ) + 1) ^ 2 := by
    intro θ hθ
    obtain ⟨h1, h2⟩ := hT θ hθ
    constructor
    · linarith
    · linarith
  have hclose : ∀ t ∈ Set.Icc (lo - 1 / ((Packet34.R n : ℝ) + 1) ^ 2)
      (hi + 1 / ((Packet34.R n : ℝ) + 1) ^ 2),
      |t - (a : ℝ) / (q : ℝ)| ≤ 4 / ((q : ℝ) * ((Packet34.R n : ℝ) + 1)) := by
    intro t ht
    have h1 := gc_enlarge lo hi (1 / ((Packet34.R n : ℝ) + 1) ^ 2) ((a : ℝ) / (q : ℝ))
      (3 / ((q : ℝ) * ((Packet34.R n : ℝ) + 1))) hδ.le hlohi hcen t ht
    have e : 4 / ((q : ℝ) * ((Packet34.R n : ℝ) + 1)) =
        3 / ((q : ℝ) * ((Packet34.R n : ℝ) + 1)) +
          1 / ((q : ℝ) * ((Packet34.R n : ℝ) + 1)) := by ring
    rw [e]
    linarith
  -- the transfer inequality
  have htr := transfer n M hnM (gc_coef q a) T (lo - 1 / ((Packet34.R n : ℝ) + 1) ^ 2)
    (hi + 1 / ((Packet34.R n : ℝ) + 1) ^ 2) (1 / ((Packet34.R n : ℝ) + 1) ^ 2) hδ hxy1 hxy2 hT'
  have hsumeq : ∑ θ ∈ T, ‖Packet34.spec n Packet34.w (pt θ) - Packet34.mdl n q a (pt θ)‖ ^ 2 =
      ∑ θ ∈ T, ‖∑ j ∈ Finset.range (n + 1),
        gc_coef q a j * Packet34.ph ((j : ℝ) * pt θ)‖ ^ 2 :=
    Finset.sum_congr rfl (fun θ _ => by rw [gc_poly])
  have hI1eq : (∫ u in (lo - 1 / ((Packet34.R n : ℝ) + 1) ^ 2)..(hi +
        1 / ((Packet34.R n : ℝ) + 1) ^ 2),
        ‖∑ j ∈ Finset.range (n + 1), gc_coef q a j * Packet34.ph ((j : ℝ) * u)‖ ^ 2) =
      ∫ u in (lo - 1 / ((Packet34.R n : ℝ) + 1) ^ 2)..(hi + 1 / ((Packet34.R n : ℝ) + 1) ^ 2),
        ‖Packet34.spec n Packet34.w u - Packet34.mdl n q a u‖ ^ 2 :=
    intervalIntegral.integral_congr (fun u _ => by simp only [gc_poly])
  have hI1 : (∫ u in (lo - 1 / ((Packet34.R n : ℝ) + 1) ^ 2)..(hi +
        1 / ((Packet34.R n : ℝ) + 1) ^ 2),
        ‖∑ j ∈ Finset.range (n + 1), gc_coef q a j * Packet34.ph ((j : ℝ) * u)‖ ^ 2) ≤
      C1 * ((Packet34.R n : ℝ) + 1) ^ 3 * Real.log (n : ℝ) ^ 4 := by
    rw [hI1eq]
    exact hI _ _ hxy1 hclose
  have hI2 := gc_full n q a hn3 hq
  have hνM : 2 * ((n : ℝ) + 1) ≤ (M : ℝ) := by
    have h : ((2 * n + 4 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hnM
    rw [Nat.cast_add, Nat.cast_mul] at h
    have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    rw [h2, h4] at h
    linarith
  have hnum := gc_num C1 (M : ℝ) ((Packet34.R n : ℝ) + 1) (Real.log (n : ℝ)) (n : ℝ) _ _ hMpos hρ
    (gc_log_ge n hn3) (Nat.cast_nonneg n) (Packet34.gl_R_four n (by omega)) hνM hI1 hI2
  rw [hsumeq]
  exact le_trans htr hnum

theorem grh_cell : ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℕ, ∀ X ≥ X0, ∀ n : ℕ, X - 1 ≤ n → n < X + X / 2 →
    ∀ (M : ℕ) [NeZero M], M = 4 * (X + 1) → ∀ k : ℕ, k < 2 ^ KK X → ∀ q a : ℕ, 1 ≤ q →
    q ≤ Packet34.R n → a ≤ q → a.Coprime q →
    (∀ t ∈ Packet34.J (KK X) k,
      |t - (a : ℝ) / (q : ℝ)| ≤ 3 / ((q : ℝ) * ((Packet34.R n : ℝ) + 1))) →
    ∀ T : Finset (ZMod M), (∀ θ ∈ T, pt θ ∈ Packet34.J (KK X) k) →
    ∑ θ ∈ T, ‖Packet34.spec n Packet34.w (pt θ) - Packet34.mdl n q a (pt θ)‖ ^ 2 ≤
      C * (M : ℝ) * (((Packet34.R n : ℝ) + 1) ^ 3 * Real.log (n : ℝ) ^ 4) := by
  obtain ⟨C1, hC1, N1, h1⟩ := Packet34.interval_l2
  refine ⟨4 * C1 + 24, by linarith, N1 + 16, ?_⟩
  intro X hX n hn1 hn2 M _ hM k _ q a hq hqR _ hcop hcen T hT
  have hnN : n ≥ N1 := by omega
  have hn3 : 3 ≤ n := by omega
  have hnM : 2 * n + 4 ≤ M := by omega
  have hK1 : 1 ≤ KK X := sz_KK_ge X 1 (by rw [pow_one]; omega)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ KK X := by positivity
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ KK X := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (2 : ℝ) ^ KK X := pow_le_pow_right₀ (by norm_num) hK1
  have hlohi : (k : ℝ) / (2 : ℝ) ^ KK X ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ KK X :=
    div_le_div_of_nonneg_right (by linarith) hpos.le
  have hlen : ((k : ℝ) + 1) / (2 : ℝ) ^ KK X - (k : ℝ) / (2 : ℝ) ^ KK X ≤ 1 / 2 := by
    have e : ((k : ℝ) + 1) / (2 : ℝ) ^ KK X - (k : ℝ) / (2 : ℝ) ^ KK X =
        1 / (2 : ℝ) ^ KK X := by ring
    rw [e]
    exact one_div_le_one_div_of_le (by norm_num) hpow
  exact gc_core C1 n q a hn3 hnM hq hqR _ _ hlohi hlen hcen
    (fun x y hxy hclose => h1 n hnN q a x y hq hqR hcop hxy hclose) T
    (fun θ hθ => Packet34.mem_J.mp (hT θ hθ))

end
end BShift

namespace BShift
open Finset
open scoped ComplexConjugate
open BSTransferArith (Tilt potential tiltNegY)
noncomputable section

/-- One step of the telescoping bound for inverse squares. -/
theorem mp_step (x d : ℝ) (hx : 0 < x) (hd : 0 < d) :
    1 / (x + d) ^ 2 ≤ 1 / d * (1 / x - 1 / (x + d)) := by
  have hxd : 0 < x + d := by linarith
  have e : 1 / d * (1 / x - 1 / (x + d)) = 1 / (x * (x + d)) := by
    rw [div_sub_div _ _ hx.ne' hxd.ne', div_mul_div_comm,
      div_eq_div_iff (mul_pos hd (mul_pos hx hxd)).ne' (mul_pos hx hxd).ne']
    ring
  rw [e]
  apply one_div_le_one_div_of_le (mul_pos hx hxd)
  nlinarith

/-- Telescoping bound: inverse squares along an arithmetic progression that starts at `r`. -/
theorem mp_tele (M r : ℝ) (hM : 0 < M) (hr : 0 < r) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), 1 / (r + (k : ℝ) / M) ^ 2 ≤
      1 / r ^ 2 + M * (1 / r - 1 / (r + (N : ℝ) / M)) := by
  induction N with
  | zero =>
    have e : ∑ k ∈ Finset.range (0 + 1), 1 / (r + (k : ℝ) / M) ^ 2 = 1 / r ^ 2 := by
      rw [zero_add, Finset.sum_range_one, Nat.cast_zero, zero_div, add_zero]
    have e2 : 1 / r ^ 2 + M * (1 / r - 1 / (r + ((0 : ℕ) : ℝ) / M)) = 1 / r ^ 2 := by
      rw [Nat.cast_zero, zero_div, add_zero, sub_self, mul_zero, add_zero]
    exact le_of_eq (e.trans e2.symm)
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hx : 0 < r + (N : ℝ) / M := by positivity
    have hd : 0 < 1 / M := by positivity
    have hs := mp_step (r + (N : ℝ) / M) (1 / M) hx hd
    have e1 : r + ((N + 1 : ℕ) : ℝ) / M = r + (N : ℝ) / M + 1 / M := by
      rw [Nat.cast_add, Nat.cast_one]
      ring
    have e2 : 1 / (1 / M) = M := one_div_one_div M
    rw [e1]
    rw [e2] at hs
    have e3 : M * (1 / r - 1 / (r + (N : ℝ) / M + 1 / M)) =
        M * (1 / r - 1 / (r + (N : ℝ) / M)) +
          M * (1 / (r + (N : ℝ) / M) - 1 / (r + (N : ℝ) / M + 1 / M)) := by ring
    linarith

/-- Inverse squares over points that lie beyond `r` and are indexed injectively by multiples of
`1 / M`. -/
theorem mp_tail {ι : Type*} (M r : ℝ) (hM : 0 < M) (hr : 0 < r) (S : Finset ι) (j : ι → ℕ)
    (hj : Set.InjOn j (S : Set ι)) (g : ι → ℝ)
    (hg : ∀ i ∈ S, r + (j i : ℝ) / M ≤ g i) :
    ∑ i ∈ S, 1 / (g i) ^ 2 ≤ 1 / r ^ 2 + M / r := by
  classical
  have h1 : ∑ i ∈ S, 1 / (g i) ^ 2 ≤ ∑ i ∈ S, 1 / (r + (j i : ℝ) / M) ^ 2 := by
    apply Finset.sum_le_sum
    intro i hi
    have h0 : 0 < r + (j i : ℝ) / M := by positivity
    exact one_div_le_one_div_of_le (pow_pos h0 2) (pow_le_pow_left₀ h0.le (hg i hi) 2)
  have h2 : ∑ k ∈ S.image j, 1 / (r + (k : ℝ) / M) ^ 2 =
      ∑ i ∈ S, 1 / (r + (j i : ℝ) / M) ^ 2 :=
    Finset.sum_image (f := fun k : ℕ => 1 / (r + (k : ℝ) / M) ^ 2) hj
  have h3 : S.image j ⊆ Finset.range (S.sup j + 1) := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hi))
  have h4 : ∑ k ∈ S.image j, 1 / (r + (k : ℝ) / M) ^ 2 ≤
      ∑ k ∈ Finset.range (S.sup j + 1), 1 / (r + (k : ℝ) / M) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg h3 (fun k _ _ => by positivity)
  have h5 := mp_tele M r hM hr (S.sup j)
  have h6 : M * (1 / r - 1 / (r + ((S.sup j : ℕ) : ℝ) / M)) ≤ M / r := by
    have h7 : 0 < 1 / (r + ((S.sup j : ℕ) : ℝ) / M) := by positivity
    have e : M / r = M * (1 / r) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) hM.le
  linarith

/-- A residue point to the right of `c + r` exceeds `c + r` by a counted multiple of `1 / M`. -/
theorem mp_right {M : ℕ} [NeZero M] (c r : ℝ) (hc : 0 ≤ c + r) (θ : ZMod M)
    (h : r < pt θ - c) :
    ⌊(c + r) * (M : ℝ)⌋₊ + 1 ≤ θ.val ∧
      r + ((θ.val - (⌊(c + r) * (M : ℝ)⌋₊ + 1) : ℕ) : ℝ) / (M : ℝ) ≤ pt θ - c := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have h0 : 0 ≤ (c + r) * (M : ℝ) := mul_nonneg hc hMpos.le
  have h1 : (c + r) * (M : ℝ) < (θ.val : ℝ) := by
    have h2 : c + r < (θ.val : ℝ) / (M : ℝ) := by
      unfold pt at h
      linarith
    exact (lt_div_iff₀ hMpos).mp h2
  have h3 : ((⌊(c + r) * (M : ℝ)⌋₊ : ℕ) : ℝ) ≤ (c + r) * (M : ℝ) := Nat.floor_le h0
  have h4 : ⌊(c + r) * (M : ℝ)⌋₊ < θ.val := by
    have h8 : ((⌊(c + r) * (M : ℝ)⌋₊ : ℕ) : ℝ) < (θ.val : ℝ) := lt_of_le_of_lt h3 h1
    exact Nat.cast_lt.mp h8
  have h5 : ⌊(c + r) * (M : ℝ)⌋₊ + 1 ≤ θ.val := h4
  refine ⟨h5, ?_⟩
  have h6 : (c + r) * (M : ℝ) < ((⌊(c + r) * (M : ℝ)⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [Nat.cast_sub h5, Nat.cast_add, Nat.cast_one]
  unfold pt
  have h7 : c + r < (((⌊(c + r) * (M : ℝ)⌋₊ : ℕ) : ℝ) + 1) / (M : ℝ) :=
    (lt_div_iff₀ hMpos).mpr h6
  have e : ((θ.val : ℝ) - (((⌊(c + r) * (M : ℝ)⌋₊ : ℕ) : ℝ) + 1)) / (M : ℝ) =
      (θ.val : ℝ) / (M : ℝ) - (((⌊(c + r) * (M : ℝ)⌋₊ : ℕ) : ℝ) + 1) / (M : ℝ) := sub_div _ _ _
  rw [e]
  linarith

/-- A residue point to the left of `c - r` stays below `c - r` by a counted multiple of
`1 / M`. -/
theorem mp_left {M : ℕ} [NeZero M] (c r : ℝ) (θ : ZMod M) (h : pt θ - c < -r) :
    θ.val + 1 ≤ ⌈(c - r) * (M : ℝ)⌉₊ ∧
      r + ((⌈(c - r) * (M : ℝ)⌉₊ - (θ.val + 1) : ℕ) : ℝ) / (M : ℝ) ≤ -(pt θ - c) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have h1 : (θ.val : ℝ) < (c - r) * (M : ℝ) := by
    have h2 : (θ.val : ℝ) / (M : ℝ) < c - r := by
      unfold pt at h
      linarith
    exact (div_lt_iff₀ hMpos).mp h2
  have h0 : 0 ≤ (c - r) * (M : ℝ) := le_trans (Nat.cast_nonneg _) h1.le
  have h3 : (c - r) * (M : ℝ) ≤ ((⌈(c - r) * (M : ℝ)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have h4 : θ.val < ⌈(c - r) * (M : ℝ)⌉₊ := by
    have h8 : (θ.val : ℝ) < ((⌈(c - r) * (M : ℝ)⌉₊ : ℕ) : ℝ) := lt_of_lt_of_le h1 h3
    exact Nat.cast_lt.mp h8
  have h5 : θ.val + 1 ≤ ⌈(c - r) * (M : ℝ)⌉₊ := h4
  refine ⟨h5, ?_⟩
  have h6 : ((⌈(c - r) * (M : ℝ)⌉₊ : ℕ) : ℝ) < (c - r) * (M : ℝ) + 1 := Nat.ceil_lt_add_one h0
  rw [Nat.cast_sub h5, Nat.cast_add, Nat.cast_one]
  unfold pt
  have h7 : (((⌈(c - r) * (M : ℝ)⌉₊ : ℕ) : ℝ) - 1) / (M : ℝ) < c - r :=
    (div_lt_iff₀ hMpos).mpr (by linarith)
  have e : (((⌈(c - r) * (M : ℝ)⌉₊ : ℕ) : ℝ) - ((θ.val : ℝ) + 1)) / (M : ℝ) =
      (((⌈(c - r) * (M : ℝ)⌉₊ : ℕ) : ℝ) - 1) / (M : ℝ) - (θ.val : ℝ) / (M : ℝ) := by ring
  rw [e]
  linarith

/-- The squared Dirichlet kernel summed over residue points at distance more than `r` from
`c`. -/
theorem mp_kern_far (n : ℕ) {M : ℕ} [NeZero M] (c r : ℝ) (hc : 0 ≤ c) (hr : 0 < r)
    (T : Finset (ZMod M)) (hT : ∀ θ ∈ T, r < |pt θ - c| ∧ |pt θ - c| ≤ 1 / 2) :
    ∑ θ ∈ T, ‖Packet34.kern n (pt θ - c)‖ ^ 2 ≤ 1 / 2 * (1 / r ^ 2 + (M : ℝ) / r) := by
  classical
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hcr : 0 ≤ c + r := by linarith
  have hk : ∀ θ ∈ T, ‖Packet34.kern n (pt θ - c)‖ ^ 2 ≤ 1 / 4 * (1 / |pt θ - c| ^ 2) := by
    intro θ hθ
    obtain ⟨h1, h2⟩ := hT θ hθ
    have h0 : 0 < |pt θ - c| := lt_trans hr h1
    have h3 := Packet34.mg_kern_inv n (pt θ - c) h0 h2
    have h4 : ‖Packet34.kern n (pt θ - c)‖ ^ 2 ≤ (1 / (2 * |pt θ - c|)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h3 2
    have e : (1 / (2 * |pt θ - c|)) ^ 2 = 1 / 4 * (1 / |pt θ - c| ^ 2) := by ring
    linarith
  have hpos : ∑ θ ∈ T.filter (fun θ => 0 < pt θ - c), 1 / |pt θ - c| ^ 2 ≤
      1 / r ^ 2 + (M : ℝ) / r := by
    refine mp_tail (M : ℝ) r hMpos hr _
      (fun θ : ZMod M => θ.val - (⌊(c + r) * (M : ℝ)⌋₊ + 1)) ?_
      (fun θ : ZMod M => |pt θ - c|) ?_
    · intro θ hθ θ' hθ' hjj
      have hθ1 := Finset.mem_filter.mp (Finset.mem_coe.mp hθ)
      have hθ2 := Finset.mem_filter.mp (Finset.mem_coe.mp hθ')
      have ha1 : r < pt θ - c := by
        have h9 := (hT θ hθ1.1).1
        rwa [abs_of_pos hθ1.2] at h9
      have ha2 : r < pt θ' - c := by
        have h9 := (hT θ' hθ2.1).1
        rwa [abs_of_pos hθ2.2] at h9
      have hb1 := (mp_right c r hcr θ ha1).1
      have hb2 := (mp_right c r hcr θ' ha2).1
      have hjj' : θ.val - (⌊(c + r) * (M : ℝ)⌋₊ + 1) =
          θ'.val - (⌊(c + r) * (M : ℝ)⌋₊ + 1) := hjj
      apply ZMod.val_injective M
      omega
    · intro θ hθ
      have hθ1 := Finset.mem_filter.mp hθ
      have ha1 : r < pt θ - c := by
        have h9 := (hT θ hθ1.1).1
        rwa [abs_of_pos hθ1.2] at h9
      show r + ((θ.val - (⌊(c + r) * (M : ℝ)⌋₊ + 1) : ℕ) : ℝ) / (M : ℝ) ≤ |pt θ - c|
      rw [abs_of_pos hθ1.2]
      exact (mp_right c r hcr θ ha1).2
  have hneg : ∑ θ ∈ T.filter (fun θ => ¬ 0 < pt θ - c), 1 / |pt θ - c| ^ 2 ≤
      1 / r ^ 2 + (M : ℝ) / r := by
    refine mp_tail (M : ℝ) r hMpos hr _
      (fun θ : ZMod M => ⌈(c - r) * (M : ℝ)⌉₊ - (θ.val + 1)) ?_
      (fun θ : ZMod M => |pt θ - c|) ?_
    · intro θ hθ θ' hθ' hjj
      have hθ1 := Finset.mem_filter.mp (Finset.mem_coe.mp hθ)
      have hθ2 := Finset.mem_filter.mp (Finset.mem_coe.mp hθ')
      have ha1 : pt θ - c < -r := by
        have h9 := (hT θ hθ1.1).1
        rw [abs_of_nonpos (not_lt.mp hθ1.2)] at h9
        linarith
      have ha2 : pt θ' - c < -r := by
        have h9 := (hT θ' hθ2.1).1
        rw [abs_of_nonpos (not_lt.mp hθ2.2)] at h9
        linarith
      have hb1 := (mp_left c r θ ha1).1
      have hb2 := (mp_left c r θ' ha2).1
      have hjj' : ⌈(c - r) * (M : ℝ)⌉₊ - (θ.val + 1) =
          ⌈(c - r) * (M : ℝ)⌉₊ - (θ'.val + 1) := hjj
      apply ZMod.val_injective M
      omega
    · intro θ hθ
      have hθ1 := Finset.mem_filter.mp hθ
      have ha1 : pt θ - c < -r := by
        have h9 := (hT θ hθ1.1).1
        rw [abs_of_nonpos (not_lt.mp hθ1.2)] at h9
        linarith
      show r + ((⌈(c - r) * (M : ℝ)⌉₊ - (θ.val + 1) : ℕ) : ℝ) / (M : ℝ) ≤ |pt θ - c|
      rw [abs_of_nonpos (not_lt.mp hθ1.2)]
      exact (mp_left c r θ ha1).2
  have hsplit : ∑ θ ∈ T, 1 / |pt θ - c| ^ 2 =
      ∑ θ ∈ T.filter (fun θ => 0 < pt θ - c), 1 / |pt θ - c| ^ 2 +
        ∑ θ ∈ T.filter (fun θ => ¬ 0 < pt θ - c), 1 / |pt θ - c| ^ 2 :=
    (Finset.sum_filter_add_sum_filter_not T (fun θ => 0 < pt θ - c)
      (fun θ => 1 / |pt θ - c| ^ 2)).symm
  calc ∑ θ ∈ T, ‖Packet34.kern n (pt θ - c)‖ ^ 2
      ≤ ∑ θ ∈ T, 1 / 4 * (1 / |pt θ - c| ^ 2) := Finset.sum_le_sum hk
    _ = 1 / 4 * ∑ θ ∈ T, 1 / |pt θ - c| ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 1 / 2 * (1 / r ^ 2 + (M : ℝ) / r) := by
        rw [hsplit]
        linarith

/-- The numerical step of the minor arc bound. -/
theorem mp_num (s M : ℝ) (hs : 0 ≤ s) (hsM : s ≤ M) : 1 / 2 * (s ^ 2 + M * s) ≤ M * s := by
  have h : s * s ≤ M * s := mul_le_mul_of_nonneg_right hsM hs
  nlinarith [h]

/-- Parseval on the residues for a shifted Dirichlet kernel. -/
theorem mp_kern_all (n : ℕ) {M : ℕ} [NeZero M] (hnM : n + 1 ≤ M) (c : ℝ) :
    ∑ θ : ZMod M, ‖Packet34.kern n (pt θ - c)‖ ^ 2 = (M : ℝ) * ((n : ℝ) + 1) := by
  have hpar := T62.parseval (N := M) (Finset.range (n + 1)) (fun k : ℕ => (k : ZMod M))
    (T62.cast_injOn (n + 1) hnM) (fun k : ℕ => T62.ee (-((k : ℝ) * c)))
  have hterm : ∀ θ : ZMod M, Packet34.kern n (pt θ - c) =
      ∑ k ∈ Finset.range (n + 1),
        T62.ee (-((k : ℝ) * c)) * ZMod.stdAddChar ((k : ZMod M) * θ) := by
    intro θ
    unfold Packet34.kern
    apply Finset.sum_congr rfl
    intro k _
    rw [T62.psi_mul_val, ← T62.ee_add]
    have e : (k : ℝ) * (pt θ - c) = -((k : ℝ) * c) + (k : ℝ) * (θ.val : ℝ) / (M : ℝ) := by
      unfold pt
      ring
    show T62.ee ((k : ℝ) * (pt θ - c)) = _
    rw [e]
  have hnorm : ∑ k ∈ Finset.range (n + 1), ‖T62.ee (-((k : ℝ) * c))‖ ^ 2 = (n : ℝ) + 1 := by
    have h1 : ∀ k ∈ Finset.range (n + 1), ‖T62.ee (-((k : ℝ) * c))‖ ^ 2 = 1 := by
      intro k _
      rw [T62.norm_ee, one_pow]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one]
  have h2 : ∑ θ : ZMod M, ‖Packet34.kern n (pt θ - c)‖ ^ 2 =
      ∑ θ : ZMod M, ‖∑ k ∈ Finset.range (n + 1),
        T62.ee (-((k : ℝ) * c)) * ZMod.stdAddChar ((k : ZMod M) * θ)‖ ^ 2 :=
    Finset.sum_congr rfl (fun θ _ => by rw [hterm θ])
  have h3 : ∑ θ : ZMod M, ‖∑ k ∈ Finset.range (n + 1),
        T62.ee (-((k : ℝ) * c)) * ZMod.stdAddChar ((k : ZMod M) * θ)‖ ^ 2 =
      (M : ℝ) * ∑ k ∈ Finset.range (n + 1), ‖T62.ee (-((k : ℝ) * c))‖ ^ 2 := hpar
  rw [h2, h3, hnorm]

theorem model_point_minor (X n : ℕ) (hX : 16 ≤ X) (hn : n < X + X / 2) {M : ℕ} [NeZero M]
    (hM : M = 4 * (X + 1)) (q a : ℕ) (hq : 1 ≤ q) (hqQ : q ≤ QQ X) (T : Finset (ZMod M))
    (hT : ∀ θ ∈ T, (QQ X : ℝ) / ((q : ℝ) * (X : ℝ)) < |pt θ - (a : ℝ) / (q : ℝ)| ∧
      |pt θ - (a : ℝ) / (q : ℝ)| ≤ 1 / 2) :
    ∑ θ ∈ T, ‖Packet34.mdl n q a (pt θ)‖ ^ 2 ≤
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * ((M : ℝ) * (X : ℝ)) * (q : ℝ) /
        ((QQ X : ℝ) * ((q.totient : ℕ) : ℝ) ^ 2) := by
  have hXr : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hMr : (M : ℝ) = 4 * ((X : ℝ) + 1) := by
    rw [hM]
    push_cast
    ring
  have hqr : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hqQr : (q : ℝ) ≤ (QQ X : ℝ) := by exact_mod_cast hqQ
  have hQpos : (0 : ℝ) < (QQ X : ℝ) := by linarith
  have hc0 : (0 : ℝ) ≤ (a : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hrpos : 0 < (QQ X : ℝ) / ((q : ℝ) * (X : ℝ)) := div_pos hQpos (mul_pos hqpos hXpos)
  have hs : 1 / ((QQ X : ℝ) / ((q : ℝ) * (X : ℝ))) = (q : ℝ) * (X : ℝ) / (QQ X : ℝ) :=
    one_div_div _ _
  have hs0 : 0 ≤ (q : ℝ) * (X : ℝ) / (QQ X : ℝ) :=
    div_nonneg (mul_nonneg hqpos.le hXpos.le) hQpos.le
  have hsM : (q : ℝ) * (X : ℝ) / (QQ X : ℝ) ≤ (M : ℝ) := by
    rw [div_le_iff₀ hQpos]
    have h1 : (q : ℝ) * (X : ℝ) ≤ (QQ X : ℝ) * (X : ℝ) :=
      mul_le_mul_of_nonneg_right hqQr hXpos.le
    have h2 : (QQ X : ℝ) * (X : ℝ) ≤ (QQ X : ℝ) * (M : ℝ) :=
      mul_le_mul_of_nonneg_left (by rw [hMr]; linarith) hQpos.le
    linarith
  have hkern := mp_kern_far n ((a : ℝ) / (q : ℝ)) ((QQ X : ℝ) / ((q : ℝ) * (X : ℝ))) hc0 hrpos
    T hT
  have e1 : 1 / ((QQ X : ℝ) / ((q : ℝ) * (X : ℝ))) ^ 2 =
      ((q : ℝ) * (X : ℝ) / (QQ X : ℝ)) ^ 2 := by
    rw [← hs, one_div_pow]
  have e2 : (M : ℝ) / ((QQ X : ℝ) / ((q : ℝ) * (X : ℝ))) =
      (M : ℝ) * ((q : ℝ) * (X : ℝ) / (QQ X : ℝ)) := by
    rw [← hs]
    ring
  rw [e1, e2] at hkern
  have hbound : ∑ θ ∈ T, ‖Packet34.kern n (pt θ - (a : ℝ) / (q : ℝ))‖ ^ 2 ≤
      (M : ℝ) * ((q : ℝ) * (X : ℝ) / (QQ X : ℝ)) :=
    le_trans hkern (mp_num _ _ hs0 hsM)
  have hsum : ∑ θ ∈ T, ‖Packet34.mdl n q a (pt θ)‖ ^ 2 =
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 *
        ∑ θ ∈ T, ‖Packet34.kern n (pt θ - (a : ℝ) / (q : ℝ))‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun θ _ => Packet34.ml_mdl_sq n q a (pt θ))
  have hcoef : 0 ≤ ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 := by
    positivity
  rw [hsum]
  calc ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 *
        ∑ θ ∈ T, ‖Packet34.kern n (pt θ - (a : ℝ) / (q : ℝ))‖ ^ 2
      ≤ ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 *
        ((M : ℝ) * ((q : ℝ) * (X : ℝ) / (QQ X : ℝ))) :=
        mul_le_mul_of_nonneg_left hbound hcoef
    _ = ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * ((M : ℝ) * (X : ℝ)) * (q : ℝ) /
        ((QQ X : ℝ) * ((q.totient : ℕ) : ℝ) ^ 2) := by ring

theorem model_point_all (X n : ℕ) (hX : 16 ≤ X) (hn : n < X + X / 2) {M : ℕ} [NeZero M]
    (hM : M = 4 * (X + 1)) (q a : ℕ) (hq : 1 ≤ q) (T : Finset (ZMod M))
    (hT : ∀ θ ∈ T, |pt θ - (a : ℝ) / (q : ℝ)| ≤ 1 / 2) :
    ∑ θ ∈ T, ‖Packet34.mdl n q a (pt θ)‖ ^ 2 ≤
      6 * ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * ((M : ℝ) * (X : ℝ)) /
        ((q.totient : ℕ) : ℝ) ^ 2 := by
  have hnM : n + 1 ≤ M := by omega
  have hn2 : n + 1 ≤ 2 * X := by omega
  have hn2r : (n : ℝ) + 1 ≤ 2 * (X : ℝ) := by exact_mod_cast hn2
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
  have hX0 : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg _
  have hsum : ∑ θ ∈ T, ‖Packet34.mdl n q a (pt θ)‖ ^ 2 =
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 *
        ∑ θ ∈ T, ‖Packet34.kern n (pt θ - (a : ℝ) / (q : ℝ))‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun θ _ => Packet34.ml_mdl_sq n q a (pt θ))
  have hsub : ∑ θ ∈ T, ‖Packet34.kern n (pt θ - (a : ℝ) / (q : ℝ))‖ ^ 2 ≤
      ∑ θ : ZMod M, ‖Packet34.kern n (pt θ - (a : ℝ) / (q : ℝ))‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun θ _ _ => by positivity)
  have hall := mp_kern_all n hnM ((a : ℝ) / (q : ℝ))
  have hbound : ∑ θ ∈ T, ‖Packet34.kern n (pt θ - (a : ℝ) / (q : ℝ))‖ ^ 2 ≤
      6 * ((M : ℝ) * (X : ℝ)) := by
    have h1 : (M : ℝ) * ((n : ℝ) + 1) ≤ (M : ℝ) * (2 * (X : ℝ)) :=
      mul_le_mul_of_nonneg_left hn2r hM0
    have h2 : 0 ≤ (M : ℝ) * (X : ℝ) := mul_nonneg hM0 hX0
    linarith
  have hcoef : 0 ≤ ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 := by
    positivity
  rw [hsum]
  calc ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 *
        ∑ θ ∈ T, ‖Packet34.kern n (pt θ - (a : ℝ) / (q : ℝ))‖ ^ 2
      ≤ ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 *
        (6 * ((M : ℝ) * (X : ℝ))) := mul_le_mul_of_nonneg_left hbound hcoef
    _ = 6 * ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * ((M : ℝ) * (X : ℝ)) /
        ((q.totient : ℕ) : ℝ) ^ 2 := by ring

end
end BShift

namespace BShift
open Finset
open scoped ComplexConjugate
open BSTransferArith (Tilt potential tiltNegY)
noncomputable section

/-! ### The local models summed over the bad set

Grouping. Every bad residue `θ` has its cell `k = cell X θ` and the centre `a / q` of that cell
(`q = qf k`, `a = af k`). The bad set is cut into three pieces.
* far: `1 / (16 * 2 ^ K) < |pt θ - a / q|`. The squared model is at most `64 * 4 ^ K` there, and
  the bad set has at most `(M / 2 ^ K + 2) * card (hitc X)` residues (each bad cell is a hit cell,
  a cell holds at most `M / 2 ^ K + 2` residues).
* near, `q ≤ QQ X`: the centre `a` is counted by `cntT X q` (`near_centre`); the residues with the
  same centre `(q, a)` form one fibre, they are minor, so `model_point_minor` bounds the fibre.
* near, `QQ X < q`: same grouping, `model_point_all` bounds the fibre.
The sum over the centres is the left side of `centre_count`. -/

open Classical in
/-- The numerators counted by `cntT X q`. -/
def ms_cset (X q : ℕ) : Finset ℕ :=
  (Finset.range (q + 1)).filter (fun a : ℕ => a.Coprime q ∧ ∃ c ∈ certs,
    ((nA X : ℝ) * (lam c + 1 / 2) - 4 ≤ psum c (nA X) ((a : ℝ) / (q : ℝ))) ∨
    ((nB X : ℝ) * (lam c + 1 / 2) - 4 ≤
      psum c (nB X) ((2 : ℝ) ^ nA X * ((a : ℝ) / (q : ℝ)))))

/-- The set `ms_cset X q` has `cntT X q` elements. -/
theorem ms_cset_card (X q : ℕ) : (ms_cset X q).card = cntT X q := rfl

/-- A reduced numerator close to a bad point is counted. -/
theorem ms_mem_cset (X : ℕ) (hX : 1 ≤ nA X) (t : ℝ) (ht : badR X t) (q a : ℕ) (hq : 1 ≤ q)
    (haq : a ≤ q) (hcop : a.Coprime q)
    (hnear : |t - (a : ℝ) / (q : ℝ)| ≤ 1 / (16 * (2 : ℝ) ^ KK X)) : a ∈ ms_cset X q := by
  classical
  unfold ms_cset
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, hcop, near_centre X hX t ht q a hq hnear⟩

/-- Counted numerators are reduced and at most the denominator. -/
theorem ms_cset_le (X q a : ℕ) (h : a ∈ ms_cset X q) : a ≤ q ∧ a.Coprime q := by
  classical
  unfold ms_cset at h
  rw [Finset.mem_filter, Finset.mem_range] at h
  exact ⟨by omega, h.2.1⟩

/-- Membership in the bad set. -/
theorem ms_mem_bad {X M : ℕ} [NeZero M] {θ : ZMod M} (h : θ ∈ BadZ X M) :
    minorR X (pt θ) ∧ badR X (pt θ) := by
  classical
  unfold BadZ at h
  exact (Finset.mem_filter.mp h).2

/-- A sixteenth of a cell is at most one half. -/
theorem ms_near_half (K : ℕ) : 1 / (16 * (2 : ℝ) ^ K) ≤ 1 / 2 := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- The radius of a Dirichlet centre is at most one half. -/
theorem ms_half (q R : ℝ) (hq : 1 ≤ q) (hR : 5 ≤ R) : 3 / (q * (R + 1)) ≤ 1 / 2 := by
  have hq0 : 0 < q := by linarith
  have hR0 : 0 < R + 1 := by linarith
  have h0 : 0 ≤ (q - 1) * (R - 5) := mul_nonneg (by linarith) (by linarith)
  have h1 : 6 ≤ q * (R + 1) := by nlinarith
  rw [div_le_div_iff₀ (mul_pos hq0 hR0) (by norm_num)]
  linarith

/-- Both components of an equality of pairs. -/
theorem ms_sigma_eq (q a : ℕ) (j : Σ _ : ℕ, ℕ) (h : (⟨q, a⟩ : Σ _ : ℕ, ℕ) = j) :
    q = j.1 ∧ a = j.2 := by
  subst h
  exact ⟨rfl, rfl⟩

/-- At most `M / 2 ^ K + 2` residues have their point in one cell. -/
theorem ms_fibre_card {M : ℕ} [NeZero M] (X k : ℕ) (S : Finset (ZMod M))
    (hS : ∀ θ ∈ S, cell X θ = k) : S.card ≤ M / 2 ^ KK X + 2 := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hp : 0 < 2 ^ KK X := Nat.pos_of_ne_zero (by positivity)
  have hmap : Set.MapsTo (ZMod.val : ZMod M → ℕ) (S : Set (ZMod M))
      (Finset.Icc (k * M / 2 ^ KK X) ((k * M + M) / 2 ^ KK X) : Set ℕ) := by
    intro θ hθ
    have h := hS θ (Finset.mem_coe.mp hθ)
    unfold cell at h
    have h1 : θ.val * 2 ^ KK X / M * M ≤ θ.val * 2 ^ KK X := Nat.div_mul_le_self _ _
    have h2 : θ.val * 2 ^ KK X < θ.val * 2 ^ KK X / M * M + M := Nat.lt_div_mul_add hM
    rw [h] at h1 h2
    have h3 : k * M ≤ 2 ^ KK X * θ.val := by
      rw [Nat.mul_comm (2 ^ KK X) θ.val]
      exact h1
    have h4 : k * M / 2 ^ KK X ≤ θ.val := Nat.div_le_of_le_mul h3
    have h5 : θ.val ≤ (k * M + M) / 2 ^ KK X := (Nat.le_div_iff_mul_le hp).mpr h2.le
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨h4, h5⟩)
  have hinj : Set.InjOn (ZMod.val : ZMod M → ℕ) (S : Set (ZMod M)) :=
    (ZMod.val_injective M).injOn
  have hc := Finset.card_le_card_of_injOn (ZMod.val : ZMod M → ℕ) hmap hinj
  rw [Nat.card_Icc] at hc
  have h3 := Nat.add_div_le_div_add_div_add_one (k * M) M (2 ^ KK X)
  have key : ∀ A B C s : ℕ, s ≤ A + 1 - B → A ≤ B + C + 1 → s ≤ C + 2 := by
    intro A B C s h1 h2
    omega
  exact key _ _ _ _ hc h3

/-- The bad residues: at most `M / 2 ^ K + 2` for each hit cell. -/
theorem ms_bad_card (X : ℕ) (hX : 1 ≤ nA X) {M : ℕ} [NeZero M] :
    (BadZ X M).card ≤ (M / 2 ^ KK X + 2) * (hitc X).card :=
  Finset.card_le_mul_card_image_of_maps_to (f := fun θ : ZMod M => cell X θ)
    (fun θ hθ => bad_hit X hX θ hθ) (M / 2 ^ KK X + 2)
    (fun k _ => ms_fibre_card X k _ (fun _ hθ => (Finset.mem_filter.mp hθ).2))

/-- Away from the centre the squared model is at most `64 * 4 ^ K`. -/
theorem ms_far_point (n q a K : ℕ) (hq : 1 ≤ q) (t : ℝ)
    (h1 : 1 / (16 * (2 : ℝ) ^ K) < |t - (a : ℝ) / (q : ℝ)|)
    (h2 : |t - (a : ℝ) / (q : ℝ)| ≤ 1 / 2) :
    ‖Packet34.mdl n q a t‖ ^ 2 ≤ 64 * (4 : ℝ) ^ K := by
  have hd0 : (0 : ℝ) < 1 / (16 * (2 : ℝ) ^ K) := by positivity
  have hb0 : 0 < |t - (a : ℝ) / (q : ℝ)| := lt_trans hd0 h1
  have hk1 := Packet34.mg_kern_inv n (t - (a : ℝ) / (q : ℝ)) hb0 h2
  have h3 : 1 < |t - (a : ℝ) / (q : ℝ)| * (16 * (2 : ℝ) ^ K) :=
    (div_lt_iff₀ (by positivity)).mp h1
  have hk2 : ‖Packet34.kern n (t - (a : ℝ) / (q : ℝ))‖ ≤ 8 * (2 : ℝ) ^ K := by
    refine le_trans hk1 ?_
    rw [div_le_iff₀ (mul_pos (by norm_num) hb0)]
    linarith
  have hk3 : ‖Packet34.kern n (t - (a : ℝ) / (q : ℝ))‖ ^ 2 ≤ (8 * (2 : ℝ) ^ K) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hk2 2
  have e4 : (8 * (2 : ℝ) ^ K) ^ 2 = 64 * (4 : ℝ) ^ K := by
    rw [mul_pow, ← pow_mul, mul_comm K 2, pow_mul]
    norm_num
  rw [Packet34.ml_mdl_sq]
  calc ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((q.totient : ℕ) : ℝ) ^ 2 *
        ‖Packet34.kern n (t - (a : ℝ) / (q : ℝ))‖ ^ 2
      ≤ 1 * (8 * (2 : ℝ) ^ K) ^ 2 :=
        mul_le_mul (Packet34.ml_coef_le q hq) hk3 (by positivity) (by norm_num)
    _ = 64 * (4 : ℝ) ^ K := by rw [one_mul, e4]

/-- The far points of the bad set. -/
theorem ms_far_sum (X n : ℕ) (hX : 1 ≤ nA X) {M : ℕ} [NeZero M] (qf af : ℕ → ℕ)
    (S : Finset (ZMod M))
    (hfar : ∀ θ ∈ S, θ ∈ BadZ X M ∧ 1 ≤ qf (cell X θ) ∧
      1 / (16 * (2 : ℝ) ^ KK X) < |pt θ - (af (cell X θ) : ℝ) / (qf (cell X θ) : ℝ)| ∧
      |pt θ - (af (cell X θ) : ℝ) / (qf (cell X θ) : ℝ)| ≤ 1 / 2) :
    ∑ θ ∈ S, ‖Packet34.mdl n (qf (cell X θ)) (af (cell X θ)) (pt θ)‖ ^ 2 ≤
      (((M / 2 ^ KK X : ℕ) : ℝ) + 2) * ((hitc X).card : ℝ) * (64 * (4 : ℝ) ^ KK X) := by
  have h1 : ∀ θ ∈ S, ‖Packet34.mdl n (qf (cell X θ)) (af (cell X θ)) (pt θ)‖ ^ 2 ≤
      64 * (4 : ℝ) ^ KK X := by
    intro θ hθ
    obtain ⟨_, hq, hlo, hhi⟩ := hfar θ hθ
    exact ms_far_point n _ _ (KK X) hq (pt θ) hlo hhi
  have h2 := Finset.sum_le_card_nsmul S _ _ h1
  rw [nsmul_eq_mul] at h2
  have h3 : S.card ≤ (M / 2 ^ KK X + 2) * (hitc X).card :=
    le_trans (Finset.card_le_card (fun θ hθ => (hfar θ hθ).1)) (ms_bad_card X hX)
  have h4 : (S.card : ℝ) ≤ (((M / 2 ^ KK X : ℕ) : ℝ) + 2) * ((hitc X).card : ℝ) := by
    exact_mod_cast h3
  exact le_trans h2 (mul_le_mul_of_nonneg_right h4 (by positivity))

/-- The far part is a small share of `M X` once `(13 / 20) ^ K` is small. -/
theorem ms_far_num (ε Ch D c : ℝ) (hCh : 0 < Ch) (X M K : ℕ) (hD0 : 0 ≤ D)
    (hDP : D * (2 : ℝ) ^ K ≤ (M : ℝ)) (h2K : (2 : ℝ) ^ K ≤ (M : ℝ))
    (h4K : (4 : ℝ) ^ K ≤ (X : ℝ)) (hc : c ≤ Ch * (13 / 10 : ℝ) ^ K)
    (hK : (13 / 20 : ℝ) ^ K < ε / (384 * Ch)) :
    (D + 2) * c * (64 * (4 : ℝ) ^ K) ≤ ε / 2 * ((M : ℝ) * (X : ℝ)) := by
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (2 : ℝ) ^ K := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (13 / 20 : ℝ) ^ K := ⟨_, rfl⟩
  have hP0 : 0 < P := by
    rw [hP]
    positivity
  have hr0 : 0 ≤ r := by
    rw [hr]
    positivity
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hX0 : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hPP : 0 ≤ P * P := mul_nonneg hP0.le hP0.le
  have e4 : (4 : ℝ) ^ K = P * P := by
    rw [hP, ← mul_pow]
    norm_num
  have e13 : (13 / 10 : ℝ) ^ K = r * P := by
    rw [hr, hP, ← mul_pow]
    norm_num
  rw [e4]
  rw [e13] at hc
  rw [← hP] at h2K hDP
  rw [e4] at h4K
  rw [← hr] at hK
  have hr2 : r * (384 * Ch) < ε := (lt_div_iff₀ (by positivity)).mp hK
  have s1 : (D + 2) * c * (64 * (P * P)) ≤ (D + 2) * (Ch * (r * P)) * (64 * (P * P)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by linarith)) (by linarith)
  have s2 : (D + 2) * (Ch * (r * P)) * (64 * (P * P)) =
      64 * Ch * r * ((D * P + 2 * P) * (P * P)) := by ring
  have s3 : (D * P + 2 * P) * (P * P) ≤ (3 * (M : ℝ)) * (X : ℝ) :=
    mul_le_mul (by linarith) h4K hPP (by linarith)
  have hcr : 0 ≤ 64 * Ch * r := mul_nonneg (by linarith) hr0
  have s4 : 64 * Ch * r * ((D * P + 2 * P) * (P * P)) ≤
      64 * Ch * r * ((3 * (M : ℝ)) * (X : ℝ)) := mul_le_mul_of_nonneg_left s3 hcr
  have s5 : 64 * Ch * r * ((3 * (M : ℝ)) * (X : ℝ)) =
      r * (384 * Ch) / 2 * ((M : ℝ) * (X : ℝ)) := by ring
  have s6 : r * (384 * Ch) / 2 * ((M : ℝ) * (X : ℝ)) ≤ ε / 2 * ((M : ℝ) * (X : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hM0 hX0)
  linarith

/-- Grouping by a pair: a sum over `S` is at most the sum over the pairs of the fibre bounds. -/
theorem ms_group {α : Type} (S : Finset α) (g : α → (Σ _ : ℕ, ℕ)) (f : α → ℝ)
    (Q : Finset ℕ) (Cs : ℕ → Finset ℕ) (W : ℕ → ℝ)
    (hmaps : ∀ θ ∈ S, g θ ∈ Q.sigma Cs)
    (hfib : ∀ j ∈ Q.sigma Cs, (∑ θ ∈ S.filter (fun θ => g θ = j), f θ) ≤ W j.1) :
    ∑ θ ∈ S, f θ ≤ ∑ q ∈ Q, ((Cs q).card : ℝ) * W q := by
  rw [← Finset.sum_fiberwise_of_maps_to hmaps f]
  refine le_trans (Finset.sum_le_sum hfib) ?_
  rw [Finset.sum_sigma]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro q _
  show (∑ _s ∈ Cs q, W q) = ((Cs q).card : ℝ) * W q
  rw [Finset.sum_const, nsmul_eq_mul]

/-- One centre with a denominator up to `QQ X`: the minor arc bound. -/
theorem ms_centre_low (X n : ℕ) (hX : 16 ≤ X) (hn : n < X + X / 2) {M : ℕ} [NeZero M]
    (hM : M = 4 * (X + 1)) (q a : ℕ) (hq : 1 ≤ q) (hqQ : q ≤ QQ X) (haq : a ≤ q)
    (hcop : a.Coprime q) (T : Finset (ZMod M))
    (hT : ∀ θ ∈ T, θ ∈ BadZ X M ∧
      |pt θ - (a : ℝ) / (q : ℝ)| ≤ 1 / (16 * (2 : ℝ) ^ KK X)) :
    ∑ θ ∈ T, ‖Packet34.mdl n q a (pt θ)‖ ^ 2 ≤
      (M : ℝ) * (X : ℝ) * (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (q : ℝ) /
        ((QQ X : ℝ) * ((q.totient : ℕ) : ℝ) ^ 2)) := by
  have h := model_point_minor X n hX hn hM q a hq hqQ T (fun θ hθ =>
    ⟨(ms_mem_bad (hT θ hθ).1).1 q a hq hqQ haq hcop,
      le_trans (hT θ hθ).2 (ms_near_half (KK X))⟩)
  refine le_trans h (le_of_eq ?_)
  ring

/-- One centre with any denominator. -/
theorem ms_centre_high (X n : ℕ) (hX : 16 ≤ X) (hn : n < X + X / 2) {M : ℕ} [NeZero M]
    (hM : M = 4 * (X + 1)) (q a : ℕ) (hq : 1 ≤ q) (T : Finset (ZMod M))
    (hT : ∀ θ ∈ T, θ ∈ BadZ X M ∧
      |pt θ - (a : ℝ) / (q : ℝ)| ≤ 1 / (16 * (2 : ℝ) ^ KK X)) :
    ∑ θ ∈ T, ‖Packet34.mdl n q a (pt θ)‖ ^ 2 ≤
      (M : ℝ) * (X : ℝ) * (6 * (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 /
        ((q.totient : ℕ) : ℝ) ^ 2)) := by
  have h := model_point_all X n hX hn hM q a hq T (fun θ hθ =>
    le_trans (hT θ hθ).2 (ms_near_half (KK X)))
  refine le_trans h (le_of_eq ?_)
  ring

/-- Near points grouped by the centre of their cell, for a set `Q` of denominators and a bound
`W q` for the residues near one centre with denominator `q`. -/
theorem ms_near_group (X n : ℕ) (hnA : 1 ≤ nA X) {M : ℕ} [NeZero M] (qf af : ℕ → ℕ)
    (Q : Finset ℕ) (W : ℕ → ℝ) (S : Finset (ZMod M))
    (hS : ∀ θ ∈ S, θ ∈ BadZ X M ∧ qf (cell X θ) ∈ Q ∧ 1 ≤ qf (cell X θ) ∧
      af (cell X θ) ≤ qf (cell X θ) ∧ (af (cell X θ)).Coprime (qf (cell X θ)) ∧
      |pt θ - (af (cell X θ) : ℝ) / (qf (cell X θ) : ℝ)| ≤ 1 / (16 * (2 : ℝ) ^ KK X))
    (hW : ∀ q ∈ Q, ∀ a : ℕ, a ≤ q → a.Coprime q → ∀ T : Finset (ZMod M),
      (∀ θ ∈ T, θ ∈ BadZ X M ∧
        |pt θ - (a : ℝ) / (q : ℝ)| ≤ 1 / (16 * (2 : ℝ) ^ KK X)) →
      ∑ θ ∈ T, ‖Packet34.mdl n q a (pt θ)‖ ^ 2 ≤ W q) :
    ∑ θ ∈ S, ‖Packet34.mdl n (qf (cell X θ)) (af (cell X θ)) (pt θ)‖ ^ 2 ≤
      ∑ q ∈ Q, (cntT X q : ℝ) * W q := by
  obtain ⟨g, hg⟩ : ∃ g : ZMod M → (Σ _ : ℕ, ℕ),
      ∀ θ, g θ = ⟨qf (cell X θ), af (cell X θ)⟩ := ⟨_, fun _ => rfl⟩
  have hmaps : ∀ θ ∈ S, g θ ∈ Q.sigma (ms_cset X) := by
    intro θ hθ
    obtain ⟨hbad, hQ, h1, h3, h4, h5⟩ := hS θ hθ
    rw [hg θ, Finset.mem_sigma]
    exact ⟨hQ, ms_mem_cset X hnA (pt θ) (ms_mem_bad hbad).2 _ _ h1 h3 h4 h5⟩
  have hfib : ∀ j ∈ Q.sigma (ms_cset X),
      (∑ θ ∈ S.filter (fun θ => g θ = j),
        ‖Packet34.mdl n (qf (cell X θ)) (af (cell X θ)) (pt θ)‖ ^ 2) ≤ W j.1 := by
    intro j hj
    obtain ⟨hjq, hja⟩ := Finset.mem_sigma.mp hj
    obtain ⟨haq, hcop⟩ := ms_cset_le X j.1 j.2 hja
    have hprop : ∀ θ ∈ S.filter (fun θ => g θ = j),
        qf (cell X θ) = j.1 ∧ af (cell X θ) = j.2 := by
      intro θ hθ
      have hgθ := (Finset.mem_filter.mp hθ).2
      rw [hg θ] at hgθ
      exact ms_sigma_eq _ _ j hgθ
    have e : (∑ θ ∈ S.filter (fun θ => g θ = j),
        ‖Packet34.mdl n (qf (cell X θ)) (af (cell X θ)) (pt θ)‖ ^ 2) =
        ∑ θ ∈ S.filter (fun θ => g θ = j), ‖Packet34.mdl n j.1 j.2 (pt θ)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro θ hθ
      rw [(hprop θ hθ).1, (hprop θ hθ).2]
    rw [e]
    apply hW j.1 hjq j.2 haq hcop
    intro θ hθ
    obtain ⟨hbad, _, _, _, _, h5⟩ := hS θ (Finset.mem_filter.mp hθ).1
    rw [(hprop θ hθ).1, (hprop θ hθ).2] at h5
    exact ⟨hbad, h5⟩
  have hgr := ms_group S g
    (fun θ => ‖Packet34.mdl n (qf (cell X θ)) (af (cell X θ)) (pt θ)‖ ^ 2) Q (ms_cset X) W
    hmaps hfib
  refine le_trans hgr (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro q _
  rw [ms_cset_card]

/-- Near points whose centre has a denominator up to `QQ X`. -/
theorem ms_low_sum (X n : ℕ) (hX : 16 ≤ X) (hnA : 1 ≤ nA X) (hn : n < X + X / 2) {M : ℕ}
    [NeZero M] (hM : M = 4 * (X + 1)) (qf af : ℕ → ℕ) (S : Finset (ZMod M))
    (hS : ∀ θ ∈ S, θ ∈ BadZ X M ∧ qf (cell X θ) ∈ Finset.Icc 1 (QQ X) ∧ 1 ≤ qf (cell X θ) ∧
      af (cell X θ) ≤ qf (cell X θ) ∧ (af (cell X θ)).Coprime (qf (cell X θ)) ∧
      |pt θ - (af (cell X θ) : ℝ) / (qf (cell X θ) : ℝ)| ≤ 1 / (16 * (2 : ℝ) ^ KK X)) :
    ∑ θ ∈ S, ‖Packet34.mdl n (qf (cell X θ)) (af (cell X θ)) (pt θ)‖ ^ 2 ≤
      (M : ℝ) * (X : ℝ) *
        ∑ q ∈ Finset.Icc 1 (QQ X), ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 *
          (cntT X q : ℝ) * (q : ℝ) / ((QQ X : ℝ) * ((q.totient : ℕ) : ℝ) ^ 2) := by
  have h : ∑ θ ∈ S, ‖Packet34.mdl n (qf (cell X θ)) (af (cell X θ)) (pt θ)‖ ^ 2 ≤
      ∑ q ∈ Finset.Icc 1 (QQ X), (cntT X q : ℝ) *
        ((M : ℝ) * (X : ℝ) * (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (q : ℝ) /
          ((QQ X : ℝ) * ((q.totient : ℕ) : ℝ) ^ 2))) :=
    ms_near_group X n hnA qf af (Finset.Icc 1 (QQ X))
      (fun q => (M : ℝ) * (X : ℝ) * (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (q : ℝ) /
        ((QQ X : ℝ) * ((q.totient : ℕ) : ℝ) ^ 2))) S hS
      (fun q hq a haq hcop T hT => ms_centre_low X n hX hn hM q a (Finset.mem_Icc.mp hq).1
        (Finset.mem_Icc.mp hq).2 haq hcop T hT)
  refine le_trans h (le_of_eq ?_)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- Near points whose centre has a denominator above `QQ X`. -/
theorem ms_high_sum (X n : ℕ) (hX : 16 ≤ X) (hnA : 1 ≤ nA X) (hn : n < X + X / 2) {M : ℕ}
    [NeZero M] (hM : M = 4 * (X + 1)) (qf af : ℕ → ℕ) (S : Finset (ZMod M))
    (hS : ∀ θ ∈ S, θ ∈ BadZ X M ∧ qf (cell X θ) ∈ Finset.Ioc (QQ X) (Packet34.R n) ∧
      1 ≤ qf (cell X θ) ∧
      af (cell X θ) ≤ qf (cell X θ) ∧ (af (cell X θ)).Coprime (qf (cell X θ)) ∧
      |pt θ - (af (cell X θ) : ℝ) / (qf (cell X θ) : ℝ)| ≤ 1 / (16 * (2 : ℝ) ^ KK X)) :
    ∑ θ ∈ S, ‖Packet34.mdl n (qf (cell X θ)) (af (cell X θ)) (pt θ)‖ ^ 2 ≤
      (M : ℝ) * (X : ℝ) *
        (6 * ∑ q ∈ Finset.Ioc (QQ X) (Packet34.R n),
          ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 *
            (cntT X q : ℝ) / ((q.totient : ℕ) : ℝ) ^ 2) := by
  have h : ∑ θ ∈ S, ‖Packet34.mdl n (qf (cell X θ)) (af (cell X θ)) (pt θ)‖ ^ 2 ≤
      ∑ q ∈ Finset.Ioc (QQ X) (Packet34.R n), (cntT X q : ℝ) *
        ((M : ℝ) * (X : ℝ) * (6 * (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 /
          ((q.totient : ℕ) : ℝ) ^ 2))) :=
    ms_near_group X n hnA qf af (Finset.Ioc (QQ X) (Packet34.R n))
      (fun q => (M : ℝ) * (X : ℝ) * (6 * (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 /
        ((q.totient : ℕ) : ℝ) ^ 2))) S hS
      (fun q hq a _ _ T hT => ms_centre_high X n hX hn hM q a
        (le_trans (Nat.succ_le_succ (Nat.zero_le _)) (Finset.mem_Ioc.mp hq).1) T hT)
  refine le_trans h (le_of_eq ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- The bad set cut into the far points and the near points with small and large denominators. -/
theorem ms_split (X n : ℕ) (hX : 16 ≤ X) (hnA : 1 ≤ nA X) (hR : 5 ≤ Packet34.R n)
    (hn : n < X + X / 2) {M : ℕ} [NeZero M] (hM : M = 4 * (X + 1)) (qf af : ℕ → ℕ)
    (hqa : ∀ k : ℕ, k < 2 ^ KK X → 1 ≤ qf k ∧ qf k ≤ Packet34.R n ∧ af k ≤ qf k ∧
      (af k).Coprime (qf k) ∧ ∀ t ∈ Packet34.J (KK X) k,
        |t - (af k : ℝ) / (qf k : ℝ)| ≤ 3 / ((qf k : ℝ) * ((Packet34.R n : ℝ) + 1))) :
    ∑ θ ∈ BadZ X M, ‖Packet34.mdl n (qf (cell X θ)) (af (cell X θ)) (pt θ)‖ ^ 2 ≤
      (((M / 2 ^ KK X : ℕ) : ℝ) + 2) * ((hitc X).card : ℝ) * (64 * (4 : ℝ) ^ KK X) +
      (M : ℝ) * (X : ℝ) *
        ((∑ q ∈ Finset.Icc 1 (QQ X), ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 *
            (cntT X q : ℝ) * (q : ℝ) / ((QQ X : ℝ) * ((q.totient : ℕ) : ℝ) ^ 2)) +
          6 * ∑ q ∈ Finset.Ioc (QQ X) (Packet34.R n),
            ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 *
              (cntT X q : ℝ) / ((q.totient : ℕ) : ℝ) ^ 2) := by
  classical
  have hcell : ∀ θ : ZMod M, 1 ≤ qf (cell X θ) ∧ qf (cell X θ) ≤ Packet34.R n ∧
      af (cell X θ) ≤ qf (cell X θ) ∧ (af (cell X θ)).Coprime (qf (cell X θ)) ∧
      |pt θ - (af (cell X θ) : ℝ) / (qf (cell X θ) : ℝ)| ≤ 1 / 2 := by
    intro θ
    obtain ⟨hk, hJ⟩ := br_cell X θ
    obtain ⟨h1, h2, h3, h4, h5⟩ := hqa (cell X θ) hk
    have h6 : (1 : ℝ) ≤ (qf (cell X θ) : ℝ) := by exact_mod_cast h1
    have h7 : (5 : ℝ) ≤ (Packet34.R n : ℝ) := by exact_mod_cast hR
    exact ⟨h1, h2, h3, h4, le_trans (h5 (pt θ) hJ) (ms_half _ _ h6 h7)⟩
  obtain ⟨f, hf⟩ : ∃ f : ZMod M → ℝ, ∀ θ, f θ =
      ‖Packet34.mdl n (qf (cell X θ)) (af (cell X θ)) (pt θ)‖ ^ 2 := ⟨_, fun _ => rfl⟩
  obtain ⟨near, hnear⟩ : ∃ near : ZMod M → Prop, ∀ θ, near θ ↔
      |pt θ - (af (cell X θ) : ℝ) / (qf (cell X θ) : ℝ)| ≤ 1 / (16 * (2 : ℝ) ^ KK X) :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨low, hlow⟩ : ∃ low : ZMod M → Prop, ∀ θ, low θ ↔ qf (cell X θ) ≤ QQ X :=
    ⟨_, fun _ => Iff.rfl⟩
  have hA : (∑ θ ∈ ((BadZ X M).filter (fun θ => near θ)).filter (fun θ => low θ), f θ) ≤
      (M : ℝ) * (X : ℝ) *
        ∑ q ∈ Finset.Icc 1 (QQ X), ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 *
          (cntT X q : ℝ) * (q : ℝ) / ((QQ X : ℝ) * ((q.totient : ℕ) : ℝ) ^ 2) := by
    rw [Finset.sum_congr rfl (fun θ _ => hf θ)]
    apply ms_low_sum X n hX hnA hn hM qf af
    intro θ hθ
    obtain ⟨hθ1, hl⟩ := Finset.mem_filter.mp hθ
    obtain ⟨hbad, hnr⟩ := Finset.mem_filter.mp hθ1
    obtain ⟨h1, _, h3, h4, _⟩ := hcell θ
    exact ⟨hbad, Finset.mem_Icc.mpr ⟨h1, (hlow θ).mp hl⟩, h1, h3, h4, (hnear θ).mp hnr⟩
  have hB : (∑ θ ∈ ((BadZ X M).filter (fun θ => near θ)).filter (fun θ => ¬ low θ), f θ) ≤
      (M : ℝ) * (X : ℝ) *
        (6 * ∑ q ∈ Finset.Ioc (QQ X) (Packet34.R n),
          ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 *
            (cntT X q : ℝ) / ((q.totient : ℕ) : ℝ) ^ 2) := by
    rw [Finset.sum_congr rfl (fun θ _ => hf θ)]
    apply ms_high_sum X n hX hnA hn hM qf af
    intro θ hθ
    obtain ⟨hθ1, hl⟩ := Finset.mem_filter.mp hθ
    obtain ⟨hbad, hnr⟩ := Finset.mem_filter.mp hθ1
    obtain ⟨h1, h2, h3, h4, _⟩ := hcell θ
    have hl' : QQ X < qf (cell X θ) := not_le.mp (fun h => hl ((hlow θ).mpr h))
    exact ⟨hbad, Finset.mem_Ioc.mpr ⟨hl', h2⟩, h1, h3, h4, (hnear θ).mp hnr⟩
  have hC : (∑ θ ∈ (BadZ X M).filter (fun θ => ¬ near θ), f θ) ≤
      (((M / 2 ^ KK X : ℕ) : ℝ) + 2) * ((hitc X).card : ℝ) * (64 * (4 : ℝ) ^ KK X) := by
    rw [Finset.sum_congr rfl (fun θ _ => hf θ)]
    apply ms_far_sum X n hnA qf af
    intro θ hθ
    obtain ⟨hbad, hnn⟩ := Finset.mem_filter.mp hθ
    obtain ⟨h1, _, _, _, h5⟩ := hcell θ
    exact ⟨hbad, h1, not_le.mp (fun h => hnn ((hnear θ).mpr h)), h5⟩
  rw [Finset.sum_congr rfl (fun θ _ => (hf θ).symm)]
  rw [← Finset.sum_filter_add_sum_filter_not (BadZ X M) (fun θ => near θ) f]
  rw [← Finset.sum_filter_add_sum_filter_not ((BadZ X M).filter (fun θ => near θ))
    (fun θ => low θ) f]
  rw [mul_add]
  linarith

theorem model_sum (ε : ℝ) (hε : 0 < ε) : ∃ X0 : ℕ, ∀ X ≥ X0, ∀ n : ℕ, X - 1 ≤ n →
    n < X + X / 2 → ∀ (M : ℕ) [NeZero M], M = 4 * (X + 1) → ∀ qf af : ℕ → ℕ,
    (∀ k : ℕ, k < 2 ^ KK X → 1 ≤ qf k ∧ qf k ≤ Packet34.R n ∧ af k ≤ qf k ∧
      (af k).Coprime (qf k) ∧ ∀ t ∈ Packet34.J (KK X) k,
        |t - (af k : ℝ) / (qf k : ℝ)| ≤ 3 / ((qf k : ℝ) * ((Packet34.R n : ℝ) + 1))) →
    ∑ θ ∈ BadZ X M, ‖Packet34.mdl n (qf (cell X θ)) (af (cell X θ)) (pt θ)‖ ^ 2 ≤
      ε * ((M : ℝ) * (X : ℝ)) := by
  obtain ⟨Ch, hCh, hcard⟩ := hit_card
  obtain ⟨X1, hcc⟩ := centre_count (ε / 12) (by positivity)
  have hu : Filter.Tendsto (fun m : ℕ => (13 / 20 : ℝ) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨m0, hm0⟩ := Filter.eventually_atTop.mp
    (hu.eventually_lt_const (show (0 : ℝ) < ε / (384 * Ch) by positivity))
  refine ⟨max (max X1 (4 ^ m0)) 1296, fun X hX n hn1 hn2 M _ hM qf af hqa => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hX
  obtain ⟨⟨hX1, hXm⟩, hX1296⟩ := hX
  have hX16 : 16 ≤ X := by omega
  have hXpos : 1 ≤ X := by omega
  have hlog4 : 4 ≤ Nat.log 2 X := sz_log_ge X 4 (by norm_num; exact hX16)
  have hnA : 1 ≤ nA X := by
    unfold nA
    omega
  have hR5 : 5 ≤ Packet34.R n := by
    unfold Packet34.R
    rw [Nat.le_sqrt, Nat.le_sqrt]
    omega
  have hKm : m0 ≤ KK X := sz_KK_ge X m0 hXm
  have hr := hm0 (KK X) hKm
  have h4K : (4 : ℝ) ^ KK X ≤ (X : ℝ) := by exact_mod_cast sz_pow_le X hXpos
  have hMr : (M : ℝ) = 4 * ((X : ℝ) + 1) := by
    rw [hM]
    push_cast
    ring
  have hX0 : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have h2K : (2 : ℝ) ^ KK X ≤ (M : ℝ) := by
    have h1 : (2 : ℝ) ^ KK X ≤ (4 : ℝ) ^ KK X :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    linarith
  have hDP : ((M / 2 ^ KK X : ℕ) : ℝ) * (2 : ℝ) ^ KK X ≤ (M : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self M (2 ^ KK X)
  have hsplit := ms_split X n hX16 hnA hR5 hn2 hM qf af hqa
  have hfar := ms_far_num ε Ch ((M / 2 ^ KK X : ℕ) : ℝ) ((hitc X).card : ℝ) hCh X M (KK X)
    (Nat.cast_nonneg _) hDP h2K h4K (hcard X) hr
  have hc := hcc X hX1 n hn1 hn2
  obtain ⟨S1, hS1⟩ : ∃ S1 : ℝ, S1 =
      ∑ q ∈ Finset.Icc 1 (QQ X), ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 *
        (cntT X q : ℝ) * (q : ℝ) / ((QQ X : ℝ) * ((q.totient : ℕ) : ℝ) ^ 2) := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S2 : ℝ, S2 =
      ∑ q ∈ Finset.Ioc (QQ X) (Packet34.R n), ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 *
        (cntT X q : ℝ) / ((q.totient : ℕ) : ℝ) ^ 2 := ⟨_, rfl⟩
  rw [← hS1, ← hS2] at hsplit hc
  have hS1n : 0 ≤ S1 := by
    rw [hS1]
    exact Finset.sum_nonneg (fun q _ => by positivity)
  have hS2n : 0 ≤ S2 := by
    rw [hS2]
    exact Finset.sum_nonneg (fun q _ => by positivity)
  have hMX : 0 ≤ (M : ℝ) * (X : ℝ) := mul_nonneg (Nat.cast_nonneg M) hX0
  have hnear : (M : ℝ) * (X : ℝ) * (S1 + 6 * S2) ≤ (M : ℝ) * (X : ℝ) * (ε / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hMX
  linarith

end
end BShift

namespace BShift
open Finset
open scoped ComplexConjugate
open BSTransferArith (Tilt potential tiltNegY)
noncomputable section

theorem se_sq (u v : ℂ) : ‖u‖ ^ 2 ≤ 2 * ‖u - v‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 : ‖u‖ ≤ ‖u - v‖ + ‖v‖ := by
    have h := norm_add_le (u - v) v
    rwa [sub_add_cancel] at h
  have h2 : 0 ≤ ‖u‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖u - v‖ - ‖v‖), norm_nonneg (u - v), norm_nonneg v]

/-- The level of the cells is at most one more than the packet length of the engine. -/
theorem se_level (X n : ℕ) (hX : 2 ≤ X) (hn : X - 1 ≤ n) : KK X ≤ Packet34.L n + 1 := by
  have hn1 : n ≠ 0 := by omega
  have h1 : Nat.log 2 X ≤ Nat.log 2 (n * 2) := Nat.log_mono_right (by omega)
  rw [Nat.log_mul_base (by norm_num) hn1] at h1
  have h2 : Nat.log 2 n / 2 ≤ Packet34.L n := by
    unfold Packet34.L
    exact le_max_right _ _
  unfold KK
  omega

theorem spec_energy (ε : ℝ) (hε : 0 < ε) : ∃ X0 : ℕ, ∀ X ≥ X0, ∀ n : ℕ, X - 1 ≤ n →
    n < X + X / 2 → ∀ (M : ℕ) [NeZero M], M = 4 * (X + 1) →
    ∑ θ ∈ BadZ X M, ‖Packet34.spec n Packet34.w (pt θ)‖ ^ 2 ≤ ε * ((M : ℝ) * (X : ℝ)) := by
  obtain ⟨Xc, hcen⟩ := centresK
  obtain ⟨Cg, hCg, Xg, hgrh⟩ := grh_cell
  obtain ⟨Ch, hCh, hcard⟩ := hit_card
  obtain ⟨Xm, hmod⟩ := model_sum (ε / 4) (by positivity)
  obtain ⟨Nl, hlim⟩ := Packet34.grh_limit (Cg * Ch * (13 / 10)) (ε / 6) (by positivity)
    (by positivity)
  refine ⟨Xc + Xg + Xm + Nl + 17, fun X hX n hn1 hn2 M _ hM => ?_⟩
  classical
  have hXc : Xc ≤ X := by omega
  have hXg : Xg ≤ X := by omega
  have hXm : Xm ≤ X := by omega
  have hnN : Nl ≤ n := by omega
  have hX16 : 16 ≤ X := by omega
  have hnA : 1 ≤ nA X := by
    have h := sz_log_ge X 4 (by norm_num; omega)
    unfold nA
    omega
  have hc := hcen X hXc n hn1 hn2
  choose! qf af hqa using hc
  have hm := hmod X hXm n hn1 hn2 M hM qf af hqa
  have hMX : 0 ≤ (M : ℝ) * (X : ℝ) := by positivity
  -- the GRH part, cell by cell
  have hcellsum : ∀ k ∈ hitc X,
      ∑ θ ∈ (BadZ X M).filter (fun θ => cell X θ = k),
        ‖Packet34.spec n Packet34.w (pt θ) -
          Packet34.mdl n (qf (cell X θ)) (af (cell X θ)) (pt θ)‖ ^ 2 ≤
      Cg * (M : ℝ) * (((Packet34.R n : ℝ) + 1) ^ 3 * Real.log (n : ℝ) ^ 4) := by
    intro k hk
    have hk2 : k < 2 ^ KK X := by
      unfold hitc at hk
      exact Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    obtain ⟨h1, h2, h3, h4, h5⟩ := hqa k hk2
    have hT : ∀ θ ∈ (BadZ X M).filter (fun θ => cell X θ = k), pt θ ∈ Packet34.J (KK X) k := by
      intro θ hθ
      have h := (br_cell X θ).2
      rw [(Finset.mem_filter.mp hθ).2] at h
      exact h
    have hg := hgrh X hXg n hn1 hn2 M hM k hk2 (qf k) (af k) h1 h2 h3 h4 h5
      ((BadZ X M).filter (fun θ => cell X θ = k)) hT
    refine le_of_eq_of_le (Finset.sum_congr rfl fun θ hθ => ?_) hg
    rw [(Finset.mem_filter.mp hθ).2]
  have hgr : ∑ θ ∈ BadZ X M, ‖Packet34.spec n Packet34.w (pt θ) -
        Packet34.mdl n (qf (cell X θ)) (af (cell X θ)) (pt θ)‖ ^ 2 ≤
      ((hitc X).card : ℝ) *
        (Cg * (M : ℝ) * (((Packet34.R n : ℝ) + 1) ^ 3 * Real.log (n : ℝ) ^ 4)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun θ => cell X θ) (t := hitc X)
      (fun θ hθ => bad_hit X hnA θ hθ)]
    calc ∑ k ∈ hitc X, ∑ θ ∈ (BadZ X M).filter (fun θ => cell X θ = k),
          ‖Packet34.spec n Packet34.w (pt θ) -
            Packet34.mdl n (qf (cell X θ)) (af (cell X θ)) (pt θ)‖ ^ 2
        ≤ ∑ k ∈ hitc X, Cg * (M : ℝ) * (((Packet34.R n : ℝ) + 1) ^ 3 * Real.log (n : ℝ) ^ 4) :=
          Finset.sum_le_sum hcellsum
      _ = ((hitc X).card : ℝ) *
          (Cg * (M : ℝ) * (((Packet34.R n : ℝ) + 1) ^ 3 * Real.log (n : ℝ) ^ 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- the limit
  have hY : 0 ≤ ((Packet34.R n : ℝ) + 1) ^ 3 * Real.log (n : ℝ) ^ 4 := by positivity
  have hlev := se_level X n (by omega) hn1
  have hpow : (13 / 10 : ℝ) ^ KK X ≤ 13 / 10 * (7 / 5 : ℝ) ^ Packet34.L n := by
    calc (13 / 10 : ℝ) ^ KK X ≤ (13 / 10 : ℝ) ^ (Packet34.L n + 1) :=
          pow_le_pow_right₀ (by norm_num) hlev
      _ = 13 / 10 * (13 / 10 : ℝ) ^ Packet34.L n := by rw [pow_succ]; ring
      _ ≤ 13 / 10 * (7 / 5 : ℝ) ^ Packet34.L n := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hcardX := hcard X
  have hl := hlim n hnN
  have hnX : (n : ℝ) ≤ 3 / 2 * (X : ℝ) := by
    have h : 2 * n ≤ 3 * X := by omega
    have h' : (2 : ℝ) * (n : ℝ) ≤ 3 * (X : ℝ) := by exact_mod_cast h
    linarith
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
  have hfirst : ((hitc X).card : ℝ) *
        (Cg * (M : ℝ) * (((Packet34.R n : ℝ) + 1) ^ 3 * Real.log (n : ℝ) ^ 4)) ≤
      ε / 4 * ((M : ℝ) * (X : ℝ)) := by
    have h1 : ((hitc X).card : ℝ) ≤ Ch * (13 / 10 * (7 / 5 : ℝ) ^ Packet34.L n) :=
      le_trans hcardX (mul_le_mul_of_nonneg_left hpow hCh.le)
    have h2 : 0 ≤ Cg * (M : ℝ) * (((Packet34.R n : ℝ) + 1) ^ 3 * Real.log (n : ℝ) ^ 4) := by
      positivity
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    have h4 : Ch * (13 / 10 * (7 / 5 : ℝ) ^ Packet34.L n) *
        (Cg * (M : ℝ) * (((Packet34.R n : ℝ) + 1) ^ 3 * Real.log (n : ℝ) ^ 4)) =
        (M : ℝ) * (Cg * Ch * (13 / 10) * (7 / 5 : ℝ) ^ Packet34.L n *
          (((Packet34.R n : ℝ) + 1) ^ 3 * Real.log (n : ℝ) ^ 4)) := by ring
    have h5 : (M : ℝ) * (Cg * Ch * (13 / 10) * (7 / 5 : ℝ) ^ Packet34.L n *
          (((Packet34.R n : ℝ) + 1) ^ 3 * Real.log (n : ℝ) ^ 4)) ≤ (M : ℝ) * (ε / 6 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hl hM0
    have h6 : (M : ℝ) * (ε / 6 * (n : ℝ)) ≤ (M : ℝ) * (ε / 6 * (3 / 2 * (X : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ hM0
      exact mul_le_mul_of_nonneg_left hnX (by positivity)
    have h7 : (M : ℝ) * (ε / 6 * (3 / 2 * (X : ℝ))) = ε / 4 * ((M : ℝ) * (X : ℝ)) := by ring
    linarith
  -- assemble
  have hpt : ∀ θ ∈ BadZ X M, ‖Packet34.spec n Packet34.w (pt θ)‖ ^ 2 ≤
      2 * ‖Packet34.spec n Packet34.w (pt θ) -
        Packet34.mdl n (qf (cell X θ)) (af (cell X θ)) (pt θ)‖ ^ 2 +
      2 * ‖Packet34.mdl n (qf (cell X θ)) (af (cell X θ)) (pt θ)‖ ^ 2 :=
    fun θ _ => se_sq _ _
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  linarith

end
end BShift

namespace BShift
open Finset
open scoped ComplexConjugate
open BSTransferArith (Tilt potential tiltNegY)
noncomputable section

theorem be_sq (u v : ℂ) : ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 : ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
  have h2 : 0 ≤ ‖u - v‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg u, norm_nonneg v]

theorem bad_energy (ε : ℝ) (hε : 0 < ε) : ∃ X0 : ℕ, ∀ X ≥ X0, ∀ (M : ℕ) [NeZero M],
    M = 4 * (X + 1) →
    ∑ θ ∈ BadZ X M, ‖Sw X (pt θ)‖ ^ 2 ≤ ε * ((M : ℝ) * (X : ℝ)) := by
  obtain ⟨X1, h1⟩ := spec_energy (ε / 4) (by positivity)
  refine ⟨X1 + 2, fun X hX M _ hM => ?_⟩
  have hX1 : X1 ≤ X := by omega
  have ha := h1 X hX1 (X + X / 2 - 1) (by omega) (by omega) M hM
  have hb := h1 X hX1 (X - 1) (le_refl _) (by omega) M hM
  have hpt : ∀ θ ∈ BadZ X M, ‖Sw X (pt θ)‖ ^ 2 ≤
      2 * ‖Packet34.spec (X + X / 2 - 1) Packet34.w (pt θ)‖ ^ 2 +
        2 * ‖Packet34.spec (X - 1) Packet34.w (pt θ)‖ ^ 2 :=
    fun θ _ => be_sq _ _
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  linarith

end
end BShift

namespace BShift
open Finset
open scoped ComplexConjugate
open BSTransferArith (Tilt potential tiltNegY)
noncomputable section

/-- The band product is bounded below by minus the product of the band lengths. -/
theorem core_re (X : ℕ) (t : ℝ) :
    -((nA X : ℝ) * (nB X : ℝ)) ≤ (GA X t * conj (GB X t)).re := by
  have h1 : |(GA X t * conj (GB X t)).re| ≤ ‖GA X t * conj (GB X t)‖ := Complex.abs_re_le_norm _
  have h2 : ‖GA X t * conj (GB X t)‖ = ‖GA X t‖ * ‖GB X t‖ := by
    rw [norm_mul, Complex.norm_conj]
  have hA : ‖GA X t‖ ≤ (nA X : ℝ) := cf_dy_norm _ _
  have hB : ‖GB X t‖ ≤ (nB X : ℝ) := cf_dy_norm _ _
  have h3 : ‖GA X t‖ * ‖GB X t‖ ≤ (nA X : ℝ) * (nB X : ℝ) :=
    mul_le_mul hA hB (norm_nonneg _) (Nat.cast_nonneg _)
  have h4 := neg_abs_le ((GA X t * conj (GB X t)).re)
  linarith

/-- The final numerical inequality: the bad set may carry `(1/80 + 125/1152) / log^2 X` of `M X`. -/
theorem core_num (a b Lr lg E MX : ℝ) (hL : 16 ≤ Lr) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : a ≤ Lr / 4) (hb : b ≤ Lr / 4 + 1 / 2) (hlg : Lr * (6931 / 10000) ≤ lg)
    (hMX : 0 ≤ MX) (hE0 : 0 ≤ E) (hE : E * lg ^ 2 ≤ (1 / 80 + 125 / 1152) * MX) :
    a * b * E ≤ MX / 50 := by
  have hLpos : 0 < Lr := by linarith
  have hlgpos : 0 < lg := by linarith
  have hab : a * b ≤ 9 / 128 * Lr ^ 2 := by
    have h1 : a * b ≤ Lr / 4 * (Lr / 4 + 1 / 2) :=
      mul_le_mul ha hb hb0 (by linarith)
    have h2 : 0 ≤ Lr * (Lr - 16) := mul_nonneg hLpos.le (by linarith)
    nlinarith
  have hlg2 : (6931 / 10000) ^ 2 * Lr ^ 2 ≤ lg ^ 2 := by
    have h1 : (Lr * (6931 / 10000)) ^ 2 ≤ lg ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlg 2
    have h2 : (Lr * (6931 / 10000)) ^ 2 = (6931 / 10000) ^ 2 * Lr ^ 2 := by ring
    linarith
  have hlg2pos : 0 < lg ^ 2 := by positivity
  have habE : a * b * (E * lg ^ 2) ≤ 9 / 128 * Lr ^ 2 * ((1 / 80 + 125 / 1152) * MX) := by
    have hab0 : 0 ≤ a * b := mul_nonneg ha0 hb0
    have hE2 : 0 ≤ E * lg ^ 2 := mul_nonneg hE0 hlg2pos.le
    exact mul_le_mul hab hE hE2 (by positivity)
  have hfin : 9 / 128 * Lr ^ 2 * ((1 / 80 + 125 / 1152) * MX) ≤ MX / 50 * lg ^ 2 := by
    have h1 : 9 / 128 * ((1 / 80 + 125 / 1152) * MX) * Lr ^ 2 ≤
        MX / 50 * ((6931 / 10000) ^ 2 * Lr ^ 2) := by
      have h2 : 9 / 128 * ((1 / 80 + 125 / 1152) * MX) ≤ MX / 50 * (6931 / 10000) ^ 2 := by
        norm_num
        linarith
      have h3 : 0 ≤ Lr ^ 2 := by positivity
      have h5 := mul_le_mul_of_nonneg_right h2 h3
      have h6 : MX / 50 * (6931 / 10000) ^ 2 * Lr ^ 2 =
          MX / 50 * ((6931 / 10000) ^ 2 * Lr ^ 2) := by ring
      linarith
    have h4 : MX / 50 * ((6931 / 10000) ^ 2 * Lr ^ 2) ≤ MX / 50 * lg ^ 2 :=
      mul_le_mul_of_nonneg_left hlg2 (by positivity)
    linarith
  have hkey : a * b * E * lg ^ 2 ≤ MX / 50 * lg ^ 2 := by
    have : a * b * E * lg ^ 2 = a * b * (E * lg ^ 2) := by ring
    linarith
  exact le_of_mul_le_mul_right hkey hlg2pos

/-- The statement in terms of the real band sums, for an arbitrary selected set of minor resonant
residues. -/
theorem core : ∃ X0 : ℕ, ∀ X ≥ X0, ∀ (M : ℕ) [NeZero M], M = 4 * (X + 1) →
    ∀ sel : Finset (ZMod M),
    (∀ θ ∈ sel, minorR X (pt θ) ∧
      (nA X : ℝ) * (nB X : ℝ) / 2 < ‖GA X (pt θ)‖ * ‖GB X (pt θ)‖) →
    -((M : ℝ) * (X : ℝ) / 50) ≤
      ∑ θ ∈ sel, ‖T62.Sf ((Finset.Ico X (X + X / 2)).filter Nat.Prime) θ‖ ^ 2 *
        (GA X (pt θ) * conj (GB X (pt θ))).re := by
  obtain ⟨X1, h1⟩ := bad_energy (1 / 400) (by norm_num)
  refine ⟨X1 + 65536, fun X hX M _ hM sel hsel => ?_⟩
  classical
  have hX1 : X1 ≤ X := by omega
  have hX65 : 65536 ≤ X := by omega
  have hX16 : 2 ^ 16 ≤ X := by norm_num; exact hX65
  have hXpos : 1 ≤ X := by omega
  have hXge : 16 ≤ X := by omega
  have hbad := h1 X hX1 M hM
  have hw := weights_split X hXge hM (BadZ X M)
  -- pointwise lower bound
  have hpt : ∀ θ ∈ sel,
      -((nA X : ℝ) * (nB X : ℝ)) *
          (if θ ∈ BadZ X M then
            ‖T62.Sf ((Finset.Ico X (X + X / 2)).filter Nat.Prime) θ‖ ^ 2 else 0) ≤
        ‖T62.Sf ((Finset.Ico X (X + X / 2)).filter Nat.Prime) θ‖ ^ 2 *
          (GA X (pt θ) * conj (GB X (pt θ))).re := by
    intro θ hθ
    have hS : 0 ≤ ‖T62.Sf ((Finset.Ico X (X + X / 2)).filter Nat.Prime) θ‖ ^ 2 := by positivity
    have hab : 0 ≤ (nA X : ℝ) * (nB X : ℝ) := by positivity
    by_cases hneg : (GA X (pt θ) * conj (GB X (pt θ))).re < 0
    · have hmem : θ ∈ BadZ X M := by
        unfold BadZ
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (hsel θ hθ).1, (hsel θ hθ).2, hneg⟩
      rw [ite_eq_left_iff.mpr (fun h => absurd hmem h)]
      have hre := core_re X (pt θ)
      have h3 := mul_le_mul_of_nonneg_left hre hS
      linarith
    · have hre : 0 ≤ (GA X (pt θ) * conj (GB X (pt θ))).re := not_lt.mp hneg
      have hite : 0 ≤ (if θ ∈ BadZ X M then
          ‖T62.Sf ((Finset.Ico X (X + X / 2)).filter Nat.Prime) θ‖ ^ 2 else 0) := by
        split_ifs
        · exact hS
        · exact le_refl _
      have h1 : -((nA X : ℝ) * (nB X : ℝ)) *
          (if θ ∈ BadZ X M then
            ‖T62.Sf ((Finset.Ico X (X + X / 2)).filter Nat.Prime) θ‖ ^ 2 else 0) ≤ 0 := by
        nlinarith
      have h2 : 0 ≤ ‖T62.Sf ((Finset.Ico X (X + X / 2)).filter Nat.Prime) θ‖ ^ 2 *
          (GA X (pt θ) * conj (GB X (pt θ))).re := mul_nonneg hS hre
      linarith
  have hsum := Finset.sum_le_sum hpt
  rw [← Finset.mul_sum] at hsum
  -- the selected bad residues lie in the bad set
  have hsub : ∑ θ ∈ sel, (if θ ∈ BadZ X M then
        ‖T62.Sf ((Finset.Ico X (X + X / 2)).filter Nat.Prime) θ‖ ^ 2 else 0) ≤
      ∑ θ ∈ BadZ X M, ‖T62.Sf ((Finset.Ico X (X + X / 2)).filter Nat.Prime) θ‖ ^ 2 := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro θ hθ
      exact (Finset.mem_filter.mp hθ).2
    · intro θ _ _
      positivity
  -- sizes
  have hLn : 16 ≤ Nat.log 2 X := sz_log_ge X 16 hX16
  have hLr : (16 : ℝ) ≤ (Nat.log 2 X : ℝ) := by exact_mod_cast hLn
  have ha : (nA X : ℝ) ≤ (Nat.log 2 X : ℝ) / 4 := by
    have h : 4 * nA X ≤ Nat.log 2 X := by unfold nA; omega
    have h' : (4 : ℝ) * (nA X : ℝ) ≤ (Nat.log 2 X : ℝ) := by exact_mod_cast h
    linarith
  have hb : (nB X : ℝ) ≤ (Nat.log 2 X : ℝ) / 4 + 1 / 2 := by
    have h : 4 * nB X ≤ Nat.log 2 X + 2 := by unfold nB; omega
    have h' : (4 : ℝ) * (nB X : ℝ) ≤ (Nat.log 2 X : ℝ) + 2 := by exact_mod_cast h
    linarith
  have hlog := sz_log_real X hXpos
  have hl2 := Real.log_two_gt_d9
  have hlg : (Nat.log 2 X : ℝ) * (6931 / 10000) ≤ Real.log (X : ℝ) := by
    have h : (Nat.log 2 X : ℝ) * (6931 / 10000) ≤ (Nat.log 2 X : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hlgpos : 0 < Real.log (X : ℝ) := by linarith
  have hlgne : Real.log (X : ℝ) ≠ 0 := ne_of_gt hlgpos
  have hMX : 0 ≤ (M : ℝ) * (X : ℝ) := by positivity
  have hE0 : 0 ≤ ∑ θ ∈ BadZ X M,
      ‖T62.Sf ((Finset.Ico X (X + X / 2)).filter Nat.Prime) θ‖ ^ 2 :=
    Finset.sum_nonneg (fun θ _ => by positivity)
  have hE : (∑ θ ∈ BadZ X M,
      ‖T62.Sf ((Finset.Ico X (X + X / 2)).filter Nat.Prime) θ‖ ^ 2) * Real.log (X : ℝ) ^ 2 ≤
      (1 / 80 + 125 / 1152) * ((M : ℝ) * (X : ℝ)) := by
    have hl2pos : 0 < Real.log (X : ℝ) ^ 2 := by positivity
    have h5 : 5 / Real.log (X : ℝ) ^ 2 * ∑ θ ∈ BadZ X M, ‖Sw X (pt θ)‖ ^ 2 ≤
        5 / Real.log (X : ℝ) ^ 2 * (1 / 400 * ((M : ℝ) * (X : ℝ))) :=
      mul_le_mul_of_nonneg_left hbad (by positivity)
    have h6 : (∑ θ ∈ BadZ X M,
        ‖T62.Sf ((Finset.Ico X (X + X / 2)).filter Nat.Prime) θ‖ ^ 2) ≤
        5 / Real.log (X : ℝ) ^ 2 * (1 / 400 * ((M : ℝ) * (X : ℝ))) +
          125 / 1152 * ((M : ℝ) * (X : ℝ)) / Real.log (X : ℝ) ^ 2 := by linarith
    have h7 : (5 / Real.log (X : ℝ) ^ 2 * (1 / 400 * ((M : ℝ) * (X : ℝ))) +
          125 / 1152 * ((M : ℝ) * (X : ℝ)) / Real.log (X : ℝ) ^ 2) * Real.log (X : ℝ) ^ 2 =
        (1 / 80 + 125 / 1152) * ((M : ℝ) * (X : ℝ)) := by
      field_simp
      ring
    calc (∑ θ ∈ BadZ X M,
          ‖T62.Sf ((Finset.Ico X (X + X / 2)).filter Nat.Prime) θ‖ ^ 2) * Real.log (X : ℝ) ^ 2
        ≤ (5 / Real.log (X : ℝ) ^ 2 * (1 / 400 * ((M : ℝ) * (X : ℝ))) +
          125 / 1152 * ((M : ℝ) * (X : ℝ)) / Real.log (X : ℝ) ^ 2) * Real.log (X : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right h6 hl2pos.le
      _ = (1 / 80 + 125 / 1152) * ((M : ℝ) * (X : ℝ)) := h7
  have hnum := core_num (nA X : ℝ) (nB X : ℝ) (Nat.log 2 X : ℝ) (Real.log (X : ℝ))
    (∑ θ ∈ BadZ X M, ‖T62.Sf ((Finset.Ico X (X + X / 2)).filter Nat.Prime) θ‖ ^ 2)
    ((M : ℝ) * (X : ℝ)) hLr (Nat.cast_nonneg _) (Nat.cast_nonneg _) ha hb hlg hMX hE0 hE
  have hab : 0 ≤ (nA X : ℝ) * (nB X : ℝ) := by positivity
  have hstep : (nA X : ℝ) * (nB X : ℝ) * ∑ θ ∈ sel, (if θ ∈ BadZ X M then
        ‖T62.Sf ((Finset.Ico X (X + X / 2)).filter Nat.Prime) θ‖ ^ 2 else 0) ≤
      (nA X : ℝ) * (nB X : ℝ) * ∑ θ ∈ BadZ X M,
        ‖T62.Sf ((Finset.Ico X (X + X / 2)).filter Nat.Prime) θ‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hsub hab
  linarith

end
end BShift

theorem Conjectures.Cuts.Task0fd259722c38628d1a0550f9 : (∃ (x1 : ℕ),   ∀ x2 ≥ x1,     let x4 : ℕ := (4 : ℕ) * (x2 + (1 : ℕ));     have x5 : Finset ℕ := Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x2 / (2 : ℕ) / (2 : ℕ));     have x6 : Finset ℕ := Finset.Icc (Nat.log (2 : ℕ) x2 / (2 : ℕ) / (2 : ℕ) + (1 : ℕ)) (Nat.log (2 : ℕ) x2 / (2 : ℕ));     have x7 : Finset ℕ := Finset.filter Nat.Prime (Finset.Ico x2 (x2 + x2 / (2 : ℕ)));     have x8 : ZMod x4 → ℕ → ℂ := fun (x8 : ZMod x4) (x9 : ℕ) => (ZMod.stdAddChar : ZMod x4 → ℂ) ((↑x9 : ZMod x4) * x8);     have x9 : ZMod x4 → ℝ := fun (x9 : ZMod x4) => ((∑ x10 ∈ x5, ∑ x11 ∈ x7, x8 x9 (x11 + (2 : ℕ) ^ x10)) * ∑ x10 ∈ x6, ∑ x11 ∈ x7, x8 (-x9) (x11 + (2 : ℕ) ^ x10)).re;     let x10 : ℕ := Nat.log (2 : ℕ) x2 ^ (2 : ℕ);     have x11 : Finset (ZMod x4) := {x11 : ZMod x4 | ∃ (x12 : Fin (x10 + (1 : ℕ))) (x13 : Fin (x10 + (1 : ℕ))), (0 : ℕ) < (↑x12 : ℕ) ∧ (↑x13 : ℕ) ≤ (↑x12 : ℕ) ∧ (↑x13 : ℕ).Coprime (↑x12 : ℕ) ∧ x2 * ((↑x12 : ℕ) * x11.val - (↑x13 : ℕ) * x4) ≤ x10 * x4 ∧ x2 * ((↑x13 : ℕ) * x4 - (↑x12 : ℕ) * x11.val) ≤ x10 * x4};     let x12 : ZMod x4 → Prop := fun (x12 : ZMod x4) => (↑x5.card : ℝ) * (↑x6.card : ℝ) / (2 : ℝ) < ‖∑ x13 ∈ x5, x8 x12 ((2 : ℕ) ^ x13)‖ * ‖∑ x13 ∈ x6, x8 (-x12) ((2 : ℕ) ^ x13)‖;     have x13 : Finset (ZMod x4) := Finset.univ \ x11;     have x14 : Finset (ZMod x4) := Finset.filter x12 x13;     -((↑x4 : ℝ) * (↑x2 : ℝ) / (50 : ℝ)) ≤ ∑ x15 ∈ x14, x9 x15) := by
  obtain ⟨X0, h0⟩ := BShift.core
  refine ⟨X0 + 1, fun X hX => ?_⟩
  intro M lo hi P ψ F Q major res minor sel
  have hMne : NeZero M := ⟨by omega⟩
  have key := h0 X (by omega) M rfl sel (by
    intro θ hθ
    have h1 := Finset.mem_filter.mp hθ
    have h2 := (Finset.mem_sdiff.mp h1.1).2
    exact ⟨BShift.br_minor X (by omega) θ
      (fun hex => h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩)),
      BShift.br_res X θ h1.2⟩)
  refine le_of_le_of_eq key (Finset.sum_congr rfl fun θ _ => ?_)
  rw [← BShift.br_Gf_lo X θ, ← BShift.br_Gf_hi X θ]
  exact (T62.w_eq lo hi P θ).symm
