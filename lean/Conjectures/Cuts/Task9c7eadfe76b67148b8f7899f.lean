import Main
import Mathlib
import Conjectures.Cuts.Task8fe25714b63de2437f183bdc
import Conjectures.Cuts.Task284100d9f8e404f0f310b33e

/- The 13 cumulative zero moments use the Selberg mollifier and boundary
estimates of Band2500. The stronger zero-free regions at heights 10^5, 10^6
and 10^7 are due to the separate verified Task284100d9 source. The rational
certificate below checks a new horizontal line and logarithmic interval. -/

namespace Goldbach9c7eDensity

open Real Complex Finset Band2500 Band2500.Cert

abbrev T := GoldbachPsi1500.Psi1500Cert.T

def jq : Fin 13 → ℚ := ![244,311,371,419,475,530,591,677,791,940,1200,1731,6412]
def dq : Fin 13 → ℚ := fun i =>
  ![0,0,70732,208374,279462,208993,157816,121636,74100,35161,14102,3027,234] i / 1e18
def lowerLogT : Fin 13 → ℚ :=
  ![13.1570,15.8347,17.6199,18.9588,20.2976,21.4133,22.5291,23.8679,25.4299,27.2151,29.6696,33.2399,46.0517]
def J (i : Fin 13) : ℝ := jq i
def d (i : Fin 13) : ℝ := dq i

private theorem lift_q {a b : ℚ} (h : a ≤ b) : (a:ℝ) ≤ b := by exact_mod_cast h
theorem d_nonneg (i : Fin 13) : 0 ≤ d i := by
  change (0 : ℝ) ≤ (dq i : ℝ)
  exact_mod_cast (show 0 ≤ dq i by fin_cases i <;> decide +kernel)

theorem budget : (∑ i : Fin 13, d i * J i) ≤ 6.481e-10 := by
  have h := lift_q (show (∑ i : Fin 13, dq i * jq i) ≤ 6.481e-10 by decide +kernel)
  push_cast at h
  exact h

private theorem t_cast (i : Fin 13) : ((schedule i).t : ℝ) = T i :=
  GoldbachPsi1500.Psi1500Cert.t_cast i

private theorem checked_log (i : Fin 13) :
    lowerLogT i < radix ∧ expHi (lowerLogT i) ≤ (schedule i).t := by
  fin_cases i <;> decide +kernel

theorem threshold_exp (i : Fin 13) : Real.exp (lowerLogT i : ℝ) ≤ T i := by
  have hx := le_expHi _ (checked_log i).1
  have hy := lift_q (checked_log i).2
  push_cast at hy
  exact hx.trans (hy.trans_eq (t_cast i))

def mix (r : Row) : ℚ := (r.b/2+0.026)/((1+r.b)/2)
def interp (r : Row) : ℚ := mix r*r.a+(1-mix r)*r.c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows_ok (i : Fin 13) :
    interp (schedule i) < radix ∧
    (1.651*expHi (interp (schedule i))+8*(schedule i).l+60)/6.28 ≤ jq i := by
  fin_cases i <;> decide +kernel

theorem moment_row (i : Fin 13) (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ 1000 < z.im ∧ z.im ≤ T i ∧ riemannZeta z = 0) :
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z:ℝ) * max (z.re-0.974) 0) ≤ J i := by
  let r := schedule i
  obtain ⟨geo,edge,_⟩ := schedule_valid i
  have original : r.Geometry := geo
  obtain ⟨hTX,hfloor,hlog,hsize,hl,_⟩ := Row.geometry_bounds geo
  obtain ⟨ht,_,_,hb,hb',_,_,_,_,_,_,_,_,_,_⟩ := geo
  have htpos : (0:ℝ) < r.t := by exact_mod_cast (show 0 < r.t by dsimp [r]; omega)
  have bp : (0:ℝ) < r.b := by exact_mod_cast hb
  have hx1 : 1 ≤ (r.x:ℝ) := by exact_mod_cast (show 1 ≤ r.x by dsimp [r]; omega)
  have lp : (0:ℝ) < leftBound r.t r.x := by
    have logx := Real.log_nonneg hx1
    unfold leftBound
    positivity
  have rp : (0:ℝ) < rightBound r.t r.x r.b := by
    have h : 0 ≤ longBound r.t r.x (r.t/100) r.b := sq_nonneg _
    have htr : 0 < (r.t:ℝ) := htpos
    have gx : (0:ℝ) < StageTwoBand.Row28.H r.x - StageTwoBand.Row28.H r.t := by
      obtain ⟨_,_,_,_,_,hg⟩ := Row.geometry_bounds original
      have h3 : (3:ℚ) ≤ r.g := original.2.2.2.2.2.2.2.2.1
      have hh := lift_q h3
      push_cast at hh
      linarith
    unfold rightBound
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) h) (by positivity)
  have line : (mix r:ℝ) = ((r.b:ℝ)/2+0.026)/((1+(r.b:ℝ))/2) := by
    unfold mix
    push_cast
    ring
  have hθ : 0 ≤ (mix r:ℝ) ∧ (mix r:ℝ) ≤ 1 := by
    rw [line]
    constructor
    · positivity
    · apply (div_le_one (by linarith)).mpr
      linarith
  have logL := (Real.log_le_iff_le_exp lp).mpr (Row.left_bound original edge)
  have logR := (Real.log_le_iff_le_exp rp).mpr (Row.right_bound original edge)
  have cap : energyCap r.t r.x 0.974 r.b ≤ 1.651*(expHi (interp r):ℝ) := by
    have eq : (1+(r.b:ℝ)/2-0.974)/(1+(r.b:ℝ)/2-1/2) = (mix r:ℝ) := by rw [line]; ring
    dsimp only [energyCap]
    rw [eq]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply le_trans _ (le_expHi _ (rows_ok i).1)
    apply Real.exp_le_exp.mpr
    unfold interp
    push_cast
    exact add_le_add (mul_le_mul_of_nonneg_left logL hθ.1)
      (mul_le_mul_of_nonneg_left logR (sub_nonneg.mpr hθ.2))
  have h := littlewood_moment ht hTX hfloor hlog hsize
    (m := (0.974:ℝ)) (by norm_num) bp (by exact_mod_cast hb') S
    (fun z hz => ⟨(hs z hz).2.1,by linarith [(hs z hz).2.2.1],
      by rw [t_cast]; exact (hs z hz).2.2.2.1⟩)
  apply h.trans
  apply le_trans (div_le_div_of_nonneg_right
    (add_le_add_left (add_le_add cap (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 8))) 60)
    (by norm_num : (0:ℝ) ≤ 6.28))
  have hj := lift_q (rows_ok i).2
  push_cast at hj
  exact hj


def edge (k : ℕ) : ℚ := 6 + (k : ℚ)/50

def rate (a : ℕ) : ℚ :=
  if 16.119 ≤ edge a then 5.74 else if 13.816 ≤ edge a then 5.77
  else if 11.513 ≤ edge a then 5.82 else 6.36

def offset (a : ℕ) : ℚ := if 11.513 ≤ edge a then 2.25 else 2.4

def cellGap (a b : ℕ) : ℚ := min 0.024 (1/(rate a*(edge b-offset a)))

def allowance (b : ℕ) : ℚ :=
  ∑ i : Fin 13, if i = 12 ∨ edge b ≤ lowerLogT i then dq i else 0

def pairOK (a b : ℕ) : Bool := decide
  ((-1310*cellGap a b-edge a < radix) ∧
    2.000001*expHi (-1310*cellGap a b-edge a)/(0.026-cellGap a b) ≤ allowance b)

def treeCheck : ℕ → ℕ → Bool
  | 0, a => pairOK a (a+1)
  | n+1, a => if pairOK a (a+2^(n+1)) = true then true
    else treeCheck n a && treeCheck n (a+2^n)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tree_pass : treeCheck 11 0 = true := by decide +kernel

private theorem covered {n a k : ℕ} (ok : treeCheck n a = true)
    (lo : a ≤ k) (hi : k < a+2^n) :
    ∃ i j : ℕ, i ≤ k ∧ k < j ∧ pairOK i j = true := by
  induction n generalizing a with
  | zero => exact ⟨a,a+1,lo,by simpa using hi,ok⟩
  | succ n ih =>
    by_cases good : pairOK a (a+2^(n+1)) = true
    · exact ⟨a,a+2^(n+1),lo,hi,good⟩
    · simp only [treeCheck, ite_eq_right good, Bool.and_eq_true] at ok
      by_cases cut : k < a+2^n
      · exact ih ok.1 lo cut
      · apply ih ok.2 (le_of_not_gt cut)
        rw [pow_succ] at hi
        omega

theorem locate {t : ℝ} (ht : 1000 < t) (hV : t ≤ (10:ℝ)^20) :
    ∃ a b : ℕ, (edge a : ℝ) ≤ Real.log t ∧ Real.log t ≤ (edge b : ℝ) ∧ pairOK a b = true := by
  let k := ⌊50*(Real.log t-6)⌋₊
  have tp : 0 < t := by linarith
  have low : 6 ≤ Real.log t := by
    apply (Real.le_log_iff_exp_le tp).2
    have h : Real.exp (6:ℝ) ≤ 3^6 := by
      rw [show (6:ℝ) = (6:ℕ)*1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 6
    linarith only [h,ht]
  have up := Real.log_le_log tp hV
  rw [Real.log_pow, Real.log_ten_eq] at up
  norm_num only [Nat.cast_ofNat] at up
  have k0 : (k:ℝ) ≤ 50*(Real.log t-6) := Nat.floor_le (by linarith)
  have k1 : 50*(Real.log t-6) < k+1 := Nat.lt_floor_add_one _
  have kmax : k < 0+2^11 := by
    have h : (k:ℝ) < 2048 := by
      linarith only [k0,up,Real.log_two_lt_d9,Real.log_five_lt_d9]
    exact_mod_cast h
  obtain ⟨a,b,ha,hb,hc⟩ := covered tree_pass (Nat.zero_le k) kmax
  have ha' : (a:ℝ) ≤ (k:ℝ) := by exact_mod_cast ha
  have hb' : (k:ℝ)+1 ≤ (b:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hb)
  refine ⟨a,b,?_,?_,hc⟩ <;> unfold edge <;> push_cast
  · linarith only [ha',k0]
  · linarith only [hb',k1]

end Goldbach9c7eDensity

namespace Goldbach9c7eDensity

open Real Complex Finset Band2500 Band2500.Cert GoldbachPsi1500

private theorem asReal {a b : ℚ} (h : a ≤ b) : (a:ℝ) ≤ (b:ℝ) := by exact_mod_cast h

private theorem constrained_gap {z : ℂ} {a b : ℕ} (hz₀ : 0 < z.re) (hz₁ : z.re < 1)
    (ht : 1000 < z.im) (hz : riemannZeta z = 0)
    (ha : (edge a : ℝ) ≤ Real.log z.im) (hb : Real.log z.im ≤ (edge b : ℝ)) :
    (cellGap a b : ℝ) ≤ 1-z.re := by
  have hi : 0 < z.im := by linarith only [ht]
  have xi := Task284100d9Impl.ZfrModA.riemannXi_eq_zero_of_riemannZeta_eq_zero hz₀ hz₁ hz
  have l10 : Real.log 10 ≤ 2.302586 := by
    rw [Real.log_ten_eq]
    linarith only [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have starts (n : ℕ) (h : (n:ℝ)*2.302586 ≤ (edge a:ℝ)) : (10:ℝ)^n ≤ |z.im| := by
    rw [abs_of_pos hi]
    apply (Real.log_le_log_iff (by positivity) hi).mp
    rw [Real.log_pow]
    exact ((mul_le_mul_of_nonneg_left l10 (Nat.cast_nonneg n)).trans h).trans ha
  have hreg : 1/((rate a:ℝ)*(Real.log z.im-(offset a:ℝ))) ≤ 1-z.re := by
    by_cases h7 : (16.119:ℚ) ≤ edge a
    · have h5 := (by norm_num : (11.513:ℚ) ≤ 16.119).trans h7
      have hr : (rate a:ℝ) = 574/100 := calc
        _ = ((5.74:ℚ):ℝ) := by rw [rate, ite_eq_left h7]
        _ = _ := by norm_num
      have hc : (offset a:ℝ) = 225/100 := calc
        _ = ((2.25:ℚ):ℝ) := by rw [offset, ite_eq_left h5]
        _ = _ := by norm_num
      rw [hr,hc]
      have h7r : (16.119:ℝ) ≤ (edge a:ℝ) := by simpa only [Rat.cast_ofScientific] using asReal h7
      have h := Task284100d9Impl.ZfrBoost.zeta_zfr_1e7 xi
        (starts 7 ((by norm_num : (7:ℝ)*2.302586 ≤ 16.119).trans h7r))
      simpa only [abs_of_pos hi] using h
    by_cases h6 : (13.816:ℚ) ≤ edge a
    · have h5 := (by norm_num : (11.513:ℚ) ≤ 13.816).trans h6
      have hr : (rate a:ℝ) = 577/100 := calc
        _ = ((5.77:ℚ):ℝ) := by rw [rate, ite_eq_right h7, ite_eq_left h6]
        _ = _ := by norm_num
      have hc : (offset a:ℝ) = 225/100 := calc
        _ = ((2.25:ℚ):ℝ) := by rw [offset, ite_eq_left h5]
        _ = _ := by norm_num
      rw [hr,hc]
      have h6r : (13.816:ℝ) ≤ (edge a:ℝ) := by simpa only [Rat.cast_ofScientific] using asReal h6
      have h := Task284100d9Impl.ZfrBoost.zeta_zfr_1e6 xi
        (starts 6 ((by norm_num : (6:ℝ)*2.302586 ≤ 13.816).trans h6r))
      simpa only [abs_of_pos hi] using h
    by_cases h5 : (11.513:ℚ) ≤ edge a
    · have hr : (rate a:ℝ) = 582/100 := calc
        _ = ((5.82:ℚ):ℝ) := by rw [rate, ite_eq_right h7, ite_eq_right h6, ite_eq_left h5]
        _ = _ := by norm_num
      have hc : (offset a:ℝ) = 225/100 := calc
        _ = ((2.25:ℚ):ℝ) := by rw [offset, ite_eq_left h5]
        _ = _ := by norm_num
      rw [hr,hc]
      have h5r : (11.513:ℝ) ≤ (edge a:ℝ) := by simpa only [Rat.cast_ofScientific] using asReal h5
      have h := Task284100d9Impl.ZfrBoost.zeta_zfr_1e5 xi
        (starts 5 ((by norm_num : (5:ℝ)*2.302586 ≤ 11.513).trans h5r))
      simpa only [abs_of_pos hi] using h
    · have hr : (rate a:ℝ) = 636/100 := calc
        _ = ((6.36:ℚ):ℝ) := by rw [rate, ite_eq_right h7, ite_eq_right h6, ite_eq_right h5]
        _ = _ := by norm_num
      have hc : (offset a:ℝ) = 24/10 := calc
        _ = ((2.4:ℚ):ℝ) := by rw [offset, ite_eq_right h5]
        _ = _ := by norm_num
      rw [hr,hc]
      have h := Task284100d9Impl.ZfrModA.zeta_zero_free_region_high xi
        (show 1000 ≤ |z.im| by rw [abs_of_pos hi]; exact ht.le)
      simpa only [abs_of_pos hi] using h
  have rpos : (0:ℝ) < (rate a:ℝ) := by unfold rate; split_ifs <;> norm_num
  have cmax : (offset a:ℝ) ≤ 2.4 := by unfold offset; split_ifs <;> norm_num
  have base : (6:ℝ) ≤ (edge a:ℝ) := by
    unfold edge
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) a]
  have sm : (cellGap a b:ℝ) ≤ 1/((rate a:ℝ)*((edge b:ℝ)-(offset a:ℝ))) := by
    exact_mod_cast (min_le_right (0.024:ℚ) (1/(rate a*(edge b-offset a))))
  exact sm.trans ((one_div_le_one_div_of_le (mul_pos rpos (by linarith only [ha,base,cmax]))
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hb _) rpos.le)).trans hreg)

private theorem floor_exp : Real.exp (-(1310:ℝ)*0.026) ≤ 1.616e-15 := by
  have h := le_expHi (-(1310:ℚ)*0.026) (by decide +kernel)
  have n := asReal (show expHi (-(1310:ℚ)*0.026) ≤ 1.616e-15 by decide +kernel)
  push_cast at h n
  exact h.trans n

private theorem piece_allowance {t : ℝ} {b : ℕ} (tp : 0 < t) (cap : t ≤ (10:ℝ)^20)
    (hb : Real.log t ≤ (edge b:ℝ)) :
    (allowance b : ℝ) ≤ ∑ i : Fin 13, if t ≤ T i then d i else 0 := by
  have covers (i : Fin 13) (hit : i = 12 ∨ edge b ≤ lowerLogT i) : t ≤ T i := by
    rcases hit with rfl | hh
    · exact cap.trans_eq (by norm_num [T,Psi1500Cert.T,Band2500.heightAt,Band2500.shellHeights])
    · have hhr : (edge b:ℝ) ≤ (lowerLogT i:ℝ) := by exact_mod_cast hh
      calc
        t = Real.exp (Real.log t) := (Real.exp_log tp).symm
        _ ≤ _ := Real.exp_le_exp.mpr (hb.trans hhr)
        _ ≤ _ := threshold_exp i
  unfold allowance
  push_cast
  apply sum_le_sum
  intro i _
  by_cases hit : i = 12 ∨ edge b ≤ lowerLogT i
  · simp [hit,covers i hit,d]
  · simp only [ite_eq_right hit]
    split_ifs <;> first | exact d_nonneg i | exact le_rfl

theorem point_weight {z : ℂ} (hz₀ : 0 < z.re) (hz₁ : z.re < 1)
    (ht : 1000 < z.im) (hmax : z.im ≤ (10:ℝ)^20) (hz : riemannZeta z = 0) :
    Real.exp (-1310*(1-z.re))*Band2500.kernel z.im ≤ 1.616e-15*Band2500.kernel z.im +
      max (z.re-0.974) 0 * (∑ i : Fin 13, if z.im ≤ T i then d i else 0) := by
  obtain ⟨a,b,ha,hb,ok⟩ := locate ht hmax
  have tp : 0 < z.im := by linarith only [ht]
  have pass : (-1310*cellGap a b-edge a < radix) ∧
      2.000001*expHi (-1310*cellGap a b-edge a)/(0.026-cellGap a b) ≤ allowance b :=
    of_decide_eq_true ok
  let g : ℝ := cellGap a b
  have gc : g ≤ 0.024 := by
    have h := asReal (show cellGap a b ≤ 0.024 from min_le_left _ _)
    simpa only [Rat.cast_ofScientific] using h
  have den : 0 < (0.026:ℝ)-g := by linarith only [gc]
  have zg : z.re ≤ 1-g := by
    linarith only [show g ≤ 1-z.re from constrained_gap hz₀ hz₁ ht hz ha hb]
  have chord := StageTwoBand.exp_chord (L := 1310) (η := g) (d := 0.026-g)
    (β := z.re) (by norm_num) den zg
  rw [show g+(0.026-g)=0.026 by ring, show 1-g-(0.026-g)=(0.974:ℝ) by ring] at chord
  have wk : 0 ≤ Band2500.kernel z.im := by unfold Band2500.kernel; positivity
  have wle : Band2500.kernel z.im ≤ 2.000001/z.im := by
    apply (min_le_left _ _).trans
    exact div_le_div_of_nonneg_right (by norm_num) tp.le
  have hx := le_expHi (-1310*cellGap a b-edge a) pass.1
  have hy := asReal pass.2
  push_cast at hx hy
  have ck : Band2500.kernel z.im * (Real.exp (-1310*g)/(0.026-g)) ≤ (allowance b:ℝ) := calc
    _ ≤ (2.000001/z.im)*(Real.exp (-1310*g)/(0.026-g)) :=
      mul_le_mul_of_nonneg_right wle (div_nonneg (Real.exp_pos _).le den.le)
    _ = 2.000001*Real.exp (-1310*g-Real.log z.im)/(0.026-g) := by
      rw [Real.exp_sub, Real.exp_log tp]
      ring
    _ ≤ 2.000001*Real.exp (-1310*g-(edge a:ℝ))/(0.026-g) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (sub_le_sub_left ha _)) (by norm_num)) den.le
    _ ≤ _ := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx
      (by norm_num : (0:ℝ) ≤ 2.000001)) den.le).trans hy
  calc
    _ ≤ (Real.exp (-1310*0.026) +
      Real.exp (-1310*g)/(0.026-g)*max (z.re-0.974) 0)*Band2500.kernel z.im :=
      mul_le_mul_of_nonneg_right chord wk
    _ = Real.exp (-1310*0.026)*Band2500.kernel z.im +
      max (z.re-0.974) 0*(Band2500.kernel z.im*(Real.exp (-1310*g)/(0.026-g))) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right floor_exp wk)
      (mul_le_mul_of_nonneg_left (ck.trans (piece_allowance tp hmax hb)) (le_max_right _ _))

theorem middle_zero_sum : PsiFinishAssembly.MidBudget 1310 (6.563e-10) := by
  classical
  intro S hs
  let n (z : ℂ) : ℝ := analyticOrderNatAt riemannZeta z
  let residual (z : ℂ) := n z*max (z.re-0.974) 0
  let P (i : Fin 13) (z : ℂ) := z.im ≤ T i
  have h := PsiFinishTools.weighted_prefix_bound S (univ : Finset (Fin 13))
    (fun z => n z * Real.exp (-1310*(1-z.re)) * Band2500.kernel z.im)
    (fun z => n z * Band2500.kernel z.im) residual (1.616e-15:ℝ) d J P
    (by norm_num) (fun i _ => d_nonneg i)
    (fun z hz => by
      obtain ⟨h0,h1,hlo,hhi,hζ⟩ := hs z hz
      have q := mul_le_mul_of_nonneg_left (point_weight h0 h1 hlo hhi hζ)
        (by dsimp [n]; positivity : 0 ≤ n z)
      dsimp only [residual,P]
      linarith only [q])
    (PsiFinishTools.middle_kernel_sum S hs)
    (fun i _ => moment_row i (S.filter (P i)) (fun z hz => by
      obtain ⟨hS,hi⟩ := mem_filter.mp hz
      obtain ⟨h0,h1,hlo,_,hζ⟩ := hs z hS
      exact ⟨h0,h1,hlo,hi,hζ⟩))
  change (∑ z ∈ S, n z*Real.exp (-1310*(1-z.re))*Band2500.kernel z.im) ≤ _
  linarith only [h,budget]

end Goldbach9c7eDensity

namespace Goldbach9c7eDensity

open Real Finset GoldbachPsi1500
open Band2500 (A δ V kernel)
open PsiFinishAssembly (LowBudget HighBudget endpointTerm)

private theorem checked_exp {q r : ℚ} (h : q < Band2500.Cert.radix)
    (hr : Band2500.Cert.expHi q ≤ r) : Real.exp (q:ℝ) ≤ (r:ℝ) :=
  (Band2500.Cert.le_expHi q h).trans (by exact_mod_cast hr)

private theorem low_budget (base : LowBudget 0 2000) : LowBudget 1310 (2e-13) := by
  intro S hS
  have raw := base S hS
  have ee : Real.exp (-(1310:ℝ)*(1/35)) ≤ 1e-16 := by
    have h := checked_exp (q := -(1310:ℚ)*(1/35)) (r := 1e-16) (by decide +kernel) (by decide +kernel)
    push_cast at h
    exact h
  have each (z : ℂ) (hz : z ∈ S) :
      PsiFinishAssembly.term 1310 z ≤ 1e-16*PsiFinishAssembly.term 0 z := by
    obtain ⟨h0,h1,hi,ht,hζ⟩ := hS z hz
    have hxi := Task284100d9Impl.ZfrModA.riemannXi_eq_zero_of_riemannZeta_eq_zero h0 h1 hζ
    have gap := Task284100d9Impl.ZfrModA.zeta_zero_free_region_low hxi (by rwa [abs_of_pos hi])
    have bound := (Real.exp_le_exp.mpr (show -1310*(1-z.re) ≤ -(1310:ℝ)*(1/35) by linarith only [gap])).trans ee
    let c := (analyticOrderNatAt riemannZeta z : ℝ) * kernel z.im
    have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) (le_min (by positivity) (by positivity))
    have m := mul_le_mul_of_nonneg_right bound hc
    unfold PsiFinishAssembly.term
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
    dsimp only [c] at m
    linarith only [m]
  have hsum := sum_le_sum (s := S) each
  rw [← mul_sum] at hsum
  linarith only [hsum,raw]

private theorem high_factor (u : ℝ) :
    Real.exp (-1310*u) ≤ 9*Real.exp (-1500*u)+4e-7 := by
  by_cases small : u ≤ 0.0115
  · have h : Real.exp (2.185:ℝ) ≤ 9 := by
      have h := checked_exp (q := 2.185) (r := 9) (by decide +kernel) (by decide +kernel)
      push_cast at h
      exact h
    have e := (Real.exp_le_exp.mpr (show 190*u ≤ (2.185:ℝ) by linarith only [small])).trans h
    have f := mul_le_mul_of_nonneg_right e (Real.exp_pos (-1500*u)).le
    rw [← Real.exp_add, show 190*u + -1500*u = -1310*u by ring] at f
    linarith only [f]
  · have h : Real.exp (-(15.065:ℝ)) ≤ 4e-7 := by
      have h := checked_exp (q := -15.065) (r := 4e-7) (by decide +kernel) (by decide +kernel)
      push_cast at h
      exact h
    have e := (Real.exp_le_exp.mpr (show -1310*u ≤ -(15.065:ℝ) by linarith only [small])).trans h
    linarith only [e, Real.exp_pos (-1500*u)]

private theorem high_budget (base : HighBudget 0 (2e-6)) : HighBudget 1310 (4e-12) := by
  intro S hS
  have raw := base S hS
  have old := Goldbach8feEnds.high_zero_sum S hS
  change (∑ z ∈ S, PsiFinishAssembly.term 1500 z) ≤ 3e-13 at old
  have each (z : ℂ) (hz : z ∈ S) :
      PsiFinishAssembly.term 1310 z ≤ 9*PsiFinishAssembly.term 1500 z + 4e-7*PsiFinishAssembly.term 0 z := by
    have hi : 0 ≤ z.im := (by norm_num : (0:ℝ) ≤ 10^20).trans (hS z hz).2.2.1.le
    let c := (analyticOrderNatAt riemannZeta z : ℝ) * kernel z.im
    have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) (le_min (by positivity) (by positivity))
    have m := mul_le_mul_of_nonneg_right (high_factor (1-z.re)) hc
    unfold PsiFinishAssembly.term
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
    dsimp only [c] at m
    linarith only [m]
  have hsum := sum_le_sum (s := S) each
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  linarith only [hsum,raw,old]

private theorem decay {L u : ℝ} (hL : 1310 ≤ L) (hu : (1:ℝ)/600 ≤ u) :
    L*Real.exp (-L*u) ≤ 1310*Real.exp (-1310*u) := by
  have r : L/1310 ≤ 1+(L-1310)*u := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hL)
      (sub_nonneg.mpr (show 1/(1310:ℝ) ≤ u by linarith only [hu]))]
  have e := r.trans (by linarith only [Real.add_one_le_exp ((L-1310)*u)] :
    1+(L-1310)*u ≤ Real.exp ((L-1310)*u))
  have m := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by norm_num : (0:ℝ)<1310)).mp e)
    (Real.exp_pos (-L*u)).le
  calc
    _ ≤ (Real.exp ((L-1310)*u)*1310)*Real.exp (-L*u) := m
    _ = 1310*(Real.exp ((L-1310)*u)*Real.exp (-L*u)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

theorem spectrum {L : ℝ} (hL : 1310 ≤ L) (b0 : LowBudget 0 2000) (b1 : HighBudget 0 (2e-6))
    (Z : Finset ℂ) (hZ : ∀ z, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ V ∧ riemannZeta z = 0) :
    (∑ z ∈ Z, endpointTerm L z) ≤ 8.7e-7/L := by
  apply (le_div_iff₀ (by linarith only [hL] : 0 < L)).2
  have transfer : (∑ z ∈ Z, endpointTerm L z)*L ≤ (∑ z ∈ Z, endpointTerm 1310 z)*1310 := by
    rw [Finset.sum_mul, Finset.sum_mul]
    apply sum_le_sum
    intro z hz
    obtain ⟨h0,h1,ht,hζ⟩ := (hZ z).mp hz
    have h := decay hL (Goldbach8feEnds.zero_gap h0 h1 ht hζ)
    let coeff := (analyticOrderNatAt riemannZeta z : ℝ) *
      min (A/|z.im|) (4*A^3/(δ^2*|z.im|^3))
    have nonneg : 0 ≤ coeff := mul_nonneg (Nat.cast_nonneg _) (le_min (by positivity) (by positivity))
    convert mul_le_mul_of_nonneg_right h nonneg using 1 <;> unfold PsiFinishAssembly.endpointTerm <;>
      dsimp only [coeff] <;> ring
  have h := PsiFinishAssembly.endpoint_sum (low_budget b0) middle_zero_sum (high_budget b1) Z hZ
  exact transfer.trans ((mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 1310)).trans (by norm_num))

end Goldbach9c7eDensity

/- Bounds for the part of the low band immediately below logarithmic height 1500.
The zero-count, smoothing and endpoint estimates are from the imported Goldbach
community module. The interpolation into the low band is proved here. -/

namespace Goldbach9c7eSuffix

open Real Finset GoldbachPsi1500
open Band2500 (A δ V kernel)
open PsiFinishAssembly (endpointTerm LowBudget MidBudget HighBudget)

private theorem log_V_le : Real.log V ≤ 93 := by
  rw [show V = (10 : ℝ)^40 from rfl, Real.log_pow, Real.log_ten_eq]
  norm_num only [Nat.cast_ofNat]
  linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]

private theorem undamped_low : LowBudget 0 2000 := by
  intro S hs
  have count := Band2500.positive_count (by norm_num : (1000 : ℝ) ≤ 1000) S hs
  have hlog : Real.log 1000 ≤ 7 := by
    rw [show (1000 : ℝ) = 10^3 by norm_num, Real.log_pow, Real.log_ten_eq]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have each (z : ℂ) (hz : z ∈ S) : kernel z.im ≤ 1 := by
    obtain ⟨h0,h1,hi,_,he⟩ := hs z hz
    have hfour := Band2500Aux.zeta_height_gt_four h0 h1 he
    rw [abs_of_pos hi] at hfour
    apply (min_le_left _ _).trans
    apply (div_le_iff₀ hi).2
    change 2 * (1 + 2 * (5e-14 : ℝ)) ≤ 1 * z.im
    linarith only [hfour]
  simp only [PsiFinishAssembly.term, zero_mul, neg_zero, Real.exp_zero, mul_one]
  calc
    _ ≤ ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) := Finset.sum_le_sum
      (fun z hz => by simpa using
        mul_le_mul_of_nonneg_left (each z hz) (Nat.cast_nonneg (analyticOrderNatAt riemannZeta z) : (0 : ℝ) ≤ _))
    _ ≤ 2000 := by linarith only [count, hlog]

private theorem undamped_high : HighBudget 0 (2e-6) := by
  classical
  intro S hs
  let w (z : ℂ) := (analyticOrderNatAt riemannZeta z : ℝ) * kernel z.im
  let p (z : ℂ) := z.im ≤ (10 : ℝ)^25
  have block (B : Finset ℂ) (T a k : ℝ) (hT : 1000 ≤ T) (hV : T ≤ V)
      (ha : 0 < a) (hk : 0 ≤ k) (hak : kernel a ≤ k)
      (hb : ∀ z ∈ B, 0 < z.re ∧ z.re < 1 ∧ a ≤ z.im ∧ z.im ≤ T ∧ riemannZeta z = 0) :
      (∑ z ∈ B, w z) ≤ (0.22*T*93)*k := by
    have hn := Band2500.positive_count hT B (fun z hz =>
      ⟨(hb z hz).1, (hb z hz).2.1, ha.trans_le (hb z hz).2.2.1,
        (hb z hz).2.2.2⟩)
    have hl := (Real.log_le_log (by linarith : 0 < T) hV).trans log_V_le
    have hw := Finset.sum_le_sum (s := B) (fun z hz =>
      mul_le_mul_of_nonneg_left ((Band2500.kernel_anti ha (hb z hz).2.2.1).trans hak)
        (Nat.cast_nonneg (analyticOrderNatAt riemannZeta z) : (0 : ℝ) ≤ _))
    rw [← Finset.sum_mul] at hw
    exact hw.trans (mul_le_mul_of_nonneg_right
      (hn.trans (mul_le_mul_of_nonneg_left hl (by linarith))) hk)
  have k20 : kernel ((10 : ℝ)^20) ≤ 4e-33 := by
    unfold Band2500.kernel
    exact (min_le_right _ _).trans (by norm_num)
  have k25 : kernel ((10 : ℝ)^25) ≤ 4e-48 := by
    unfold Band2500.kernel
    exact (min_le_right _ _).trans (by norm_num)
  have lo := block (S.filter p) (10^25) (10^20) (4e-33) (by norm_num)
    (by norm_num [V]) (by norm_num) (by norm_num) k20 (fun z hz => by
      obtain ⟨hz,hp⟩ := Finset.mem_filter.mp hz
      obtain ⟨h0,h1,hm,_,he⟩ := hs z hz
      exact ⟨h0,h1,hm.le,hp,he⟩)
  have hi := block (S.filter (fun z => ¬ p z)) V (10^25) (4e-48)
    (by norm_num [V]) le_rfl (by norm_num) (by norm_num) k25 (fun z hz => by
      obtain ⟨hz,hp⟩ := Finset.mem_filter.mp hz
      obtain ⟨h0,h1,_,hm,he⟩ := hs z hz
      exact ⟨h0,h1,le_of_not_ge hp,hm,he⟩)
  have split := Finset.sum_filter_add_sum_filter_not S p w
  change (∑ z ∈ S, PsiFinishAssembly.term 0 z) ≤ 2e-6
  simp only [PsiFinishAssembly.term, neg_zero, zero_mul, Real.exp_zero, mul_one]
  change (∑ z ∈ S, w z) ≤ 2e-6
  rw [← split]
  dsimp only [Band2500.V] at hi
  linarith only [lo,hi]

/- Kernel estimate from the source of the imported community theorem. -/
private theorem kernel_bound {H x y : ℝ} {ρ : ℂ} (hx : 0 < x)
    (hL : H ≤ Real.log x) (hy : 0 ≤ y) (hyx : y ≤ x)
    (hb : 0 < ρ.re) (hb' : ρ.re < 1) :
    (analyticOrderNatAt riemannZeta ρ : ℝ) *
      min ((y + δ*x + δ*x)^ρ.re / |ρ.im|)
        (4*(y + δ*x + δ*x)^(ρ.re+2) / ((δ*x)^2 * |ρ.im|^3)) ≤
      PsiFinishAssembly.endpointTerm H ρ * x := by
  let e := Real.exp (-H * (1 - ρ.re))
  have hA : (1:ℝ) ≤ A := by norm_num [A,δ]
  have hAp : 0 < A := by linarith
  have hs : 0 ≤ y + δ*x + δ*x := by positivity
  have hbase : y + δ*x + δ*x ≤ A*x := by unfold A; linarith
  have hxpow : x ^ ρ.re ≤ e*x := by
    rw [Real.rpow_def_of_pos hx]
    conv_rhs => arg 2; rw [← Real.exp_log hx]
    rw [show e = Real.exp (-H*(1-ρ.re)) from rfl, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hb'.le)]
  have hpow : (y+δ*x+δ*x)^ρ.re ≤ A*(e*x) := calc
    _ ≤ (A*x)^ρ.re := Real.rpow_le_rpow hs hbase hb.le
    _ = A^ρ.re * x^ρ.re := Real.mul_rpow hAp.le hx.le
    _ ≤ A*(e*x) := mul_le_mul
      (by simpa using Real.rpow_le_rpow_of_exponent_le hA hb'.le)
      hxpow (Real.rpow_nonneg hx.le _) hAp.le
  have hp2 : (y+δ*x+δ*x)^(ρ.re+2) ≤ A*(e*x)*(A*x)^2 := by
    have hs' : 0 < y+δ*x+δ*x := by positivity
    rw [Real.rpow_add hs', Real.rpow_two]
    exact mul_le_mul hpow (pow_le_pow_left₀ hs hbase 2) (sq_nonneg _)
      (by dsimp [e]; positivity)
  have step1 : (y+δ*x+δ*x)^ρ.re / |ρ.im| ≤ e*x * (A / |ρ.im|) := by
    calc _ ≤ _ := div_le_div_of_nonneg_right hpow (abs_nonneg _)
         _ = _ := by ring
  have step2 : 4*(y+δ*x+δ*x)^(ρ.re+2) / ((δ*x)^2*|ρ.im|^3) ≤
      e*x*(4*A^3/(δ^2*|ρ.im|^3)) := by
    calc _ ≤ (4*(A*(e*x)*(A*x)^2))/((δ*x)^2*|ρ.im|^3) :=
           div_le_div_of_nonneg_right (by linarith only [hp2]) (by positivity)
         _ = _ := by
           by_cases ht : ρ.im = 0
           · simp [ht]
           · field_simp [hx.ne', abs_ne_zero.mpr ht, show δ ≠ 0 by norm_num [Band2500.δ]]

  have he : 0 ≤ e*x := by dsimp [e]; positivity
  have hm := min_le_min step1 step2
  rw [← mul_min_of_nonneg _ _ he] at hm
  have hh := mul_le_mul_of_nonneg_left hm
    (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt riemannZeta ρ))
  change _ ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) * (e * _) * x
  convert hh using 1
  ring

/-- An unconditional suffix of the originally assigned low interval.
The smoothing calculation follows GoldbachPsi1500.PsiFinishAssembly.lower_of_spectral_budget. -/
theorem psi_error_1310_to_1500 {x : ℝ} (hx0 : 0 < x)
    (hlo : 1310 ≤ Real.log x) (hU : Real.log x ≤ 1500) :
    |Chebyshev.psi x - x| ≤ 875e-9 * x / Real.log x := by
  have logV : Real.log V ≤ 93 := by
    rw [show V = (10:ℝ)^40 from rfl,Real.log_pow,Real.log_ten_eq]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]
  have xx : 10^42 ≤ x := by
    apply (Real.log_le_log_iff (by norm_num) hx0).mp
    rw [Real.log_pow,Real.log_ten_eq]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]
  let h := δ*x
  have hh : 0 < h := by dsimp [h,δ]; positivity
  have bound (y : ℝ) (hy : 2 ≤ y) (hyx : y ≤ x) :
      |ThetaTail.smoothedPsi y h-(y+h)| ≤ (8e-25+8.7e-7/Real.log x)*x := by
    obtain ⟨Z,hZ,hE⟩ := ThetaTail.smoothed_explicit_bound hy hh (by norm_num [V] : 3 ≤ V)
    have z := Goldbach9c7eDensity.spectrum hlo undamped_low undamped_high Z hZ
    have sum := sum_le_sum (s := Z) (fun ρ hρ => kernel_bound hx0 (le_refl (Real.log x)) (by linarith : 0 ≤ y) hyx
      ((hZ ρ).mp hρ).1 ((hZ ρ).mp hρ).2.1)
    rw [← sum_mul] at sum
    have size : y+h+h ≤ A*x := by dsimp [h,A]; linarith
    have sq := pow_le_pow_left₀ (by linarith : 0 ≤ y+h+h) size 2
    have prod := mul_le_mul sq (show Real.log V+5 ≤ 98 by linarith)
      (show 0 ≤ Real.log V+5 by have h := Real.log_nonneg (by norm_num [V] : 1 ≤ V); linarith) (sq_nonneg _)
    have trunc : 2*(2*(y+h+h)^2*(Real.log V+5)/V+4*(y+h+h))/h ≤ 8e-25*x := by
      rw [div_le_iff₀ hh]
      have div := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left prod (by norm_num : (0:ℝ) ≤ 2)) (by norm_num [V] : 0 ≤ V)
      have xx' := mul_le_mul_of_nonneg_right xx hx0.le
      dsimp [h,A,δ,V] at size div ⊢
      nlinarith only [div,size,xx',sq_nonneg x]
    exact (hE.trans (add_le_add trunc (sum.trans (mul_le_mul_of_nonneg_right z hx0.le)))).trans_eq (by ring)
  have hylo : 2 ≤ x-2*h := by dsimp [h,Band2500.δ]; linarith

  have l := (abs_le.mp (bound (x-2*h) hylo (by linarith))).1
  have lower := (ThetaTail.smoothed_sandwich (x-2*h) hh).2
  rw [show x-2*h+h+h=x by ring] at lower
  have hLp : 0 < Real.log x := by linarith only [hlo]
  have hcoeff : (8e-25 + δ) + 8.7e-7/Real.log x ≤ 875e-9/Real.log x := by
    rw [le_div_iff₀ hLp,add_mul,div_mul_cancel₀ _ hLp.ne']
    dsimp only [Band2500.δ]
    linarith only [hU]
  have hscale := mul_le_mul_of_nonneg_right hcoeff hx0.le
  have upper := (ThetaTail.smoothed_sandwich x hh).1
  have hu := (abs_le.mp (bound x (by linarith) le_rfl)).2
  apply abs_le.mpr
  constructor
  · have lp := l.trans (sub_le_sub_right lower (x-2*h+h))
    calc
      _ = -((875e-9/Real.log x)*x) := by ring
      _ ≤ -(((8e-25+δ)+8.7e-7/Real.log x)*x) := neg_le_neg hscale
      _ = -((8e-25+8.7e-7/Real.log x)*x)-h := by dsimp only [h]; ring
      _ ≤ (Chebyshev.psi x-(x-2*h+h))-h := sub_le_sub_right lp h
      _ = _ := by ring
  · calc
      Chebyshev.psi x - x ≤ (8e-25 + 8.7e-7 / Real.log x) * x + h := by linarith only [upper,hu]
      _ = ((8e-25 + δ) + 8.7e-7 / Real.log x) * x := by dsimp only [h]; ring
      _ ≤ (875e-9 / Real.log x) * x := hscale
      _ = _ := by ring

theorem psi_error_1496_to_1500 {x : ℝ} (hx : 0 < x)
    (hlo : 1496 ≤ Real.log x) (hhi : Real.log x ≤ 1500) :
    |Chebyshev.psi x-x| ≤ 875e-9*x/Real.log x :=
  psi_error_1310_to_1500 hx ((by norm_num : (1310:ℝ) ≤ 1496).trans hlo) hhi

end Goldbach9c7eSuffix

namespace Goldbach9c7eCritical

open Real Finset

/-- Geometric summation by levels. At level j only zeros below the
next height can gain weight when the lower cutoff on the weight drops. -/
private theorem sum_mass_by_levels {α : Type*} (S : Finset α) (mass f t : α → ℝ)
    (W U cap : ℕ → ℝ) (N : ℕ)
    (hm : ∀ z ∈ S, 0 ≤ mass z) (hw : 0 ≤ W N)
    (diff : ∀ n, W (n+1) ≤ W n)
    (start : ∀ z ∈ S, f z ≤ W 0)
    (cut : ∀ n z, z ∈ S → U n < t z → f z ≤ W n)
    (prefixCap : ∀ n, ∑ z ∈ S.filter (fun z => t z ≤ U n), mass z ≤ cap n)
    (endCap : ∑ z ∈ S, mass z ≤ cap N) :
    ∑ z ∈ S, mass z*f z ≤ W N*cap N+
      ∑ j ∈ range N, (W j-W (j+1))*cap (j+1) := by
  classical
  let excess (n : ℕ) (z : α) := max (f z - W n) 0
  have stage (n : ℕ) :
      (∑ z ∈ S, mass z*excess n z) ≤ ∑ j ∈ range n, (W j-W (j+1))*cap (j+1) := by
    induction n with
    | zero =>
      have eq0 : ∑ z ∈ S, mass z*excess 0 z = 0 := sum_eq_zero
        (fun z hz => by simp [excess,max_eq_right (sub_nonpos.mpr (start z hz))])
      simp [eq0]
    | succ n ih =>
      have wd := sub_nonneg.mpr (diff n)
      have each (z : α) (hz : z ∈ S) :
          mass z*excess (n+1) z ≤ mass z*excess n z +
            (if t z ≤ U (n+1) then mass z*(W n-W (n+1)) else 0) := by
        by_cases h : t z ≤ U (n+1)
        · rw [ite_eq_left h, ← mul_add]
          apply mul_le_mul_of_nonneg_left _ (hm z hz)
          dsimp only [excess]
          apply max_le
          · linarith only [le_max_left (f z-W n) 0]
          · exact add_nonneg (le_max_right _ _) wd
        · have old := cut (n+1) z hz (lt_of_not_ge h)
          have e : excess (n+1) z=0 := max_eq_right (sub_nonpos.mpr old)
          rw [ite_eq_right h, e, mul_zero, add_zero]
          exact mul_nonneg (hm z hz) (le_max_right _ _)
      have all := sum_le_sum (s := S) each
      rw [sum_add_distrib, ← sum_filter, ← sum_mul] at all
      rw [sum_range_succ]
      exact all.trans (add_le_add ih
        ((mul_le_mul_of_nonneg_right (prefixCap (n+1)) wd).trans_eq (mul_comm _ _)))
  have point (z : α) (hz : z ∈ S) :
      mass z*f z ≤ mass z*W N + mass z*excess N z := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (by dsimp only [excess]; linarith only [le_max_left (f z-W N) 0]) (hm z hz)
  have result := sum_le_sum (s := S) point
  rw [sum_add_distrib, ← sum_mul] at result
  exact result.trans (add_le_add
    ((mul_le_mul_of_nonneg_right endCap hw).trans_eq (mul_comm _ _)) (stage N))

private def altitude (n : ℕ) : ℚ := 4*(9/8:ℚ)^n
private def logCap (n : ℕ) : ℚ := 1.387+n*0.117784
private def weight (n : ℕ) : ℚ := 2.001*min (1/altitude n) ((500000000:ℚ)^2/(altitude n)^3)
private def countCap (n : ℕ) : ℚ :=
  altitude n * max (logCap n-2.8) 0 / 6.28 + 0.2*logCap n + 5.875
private def roundedCost (n : ℕ) : ℚ :=
  (⌈((weight n-weight (n+1))*countCap (n+1))*1000000⌉ : ℚ)/1000000

private theorem rounded_upper (n : ℕ) :
    (weight n-weight (n+1))*countCap (n+1) ≤ roundedCost n := by
  unfold roundedCost
  exact (le_div_iff₀ (by norm_num : (0:ℚ) < 1000000)).mpr (Int.le_ceil _)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem sum_checked :
    weight 240*countCap 240 + ∑ j ∈ range 240, roundedCost j ≤ 63 := by decide +kernel

private theorem height_ge (n : ℕ) : 4 ≤ (altitude n : ℝ) := by
  have hp := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 9/8) (n := n)
  unfold altitude
  push_cast
  linarith only [hp]

private theorem height_mono (n : ℕ) : (altitude n : ℝ) ≤ (altitude (n+1) : ℝ) := by
  unfold altitude
  push_cast
  rw [pow_succ]
  nlinarith only [pow_nonneg (by norm_num : (0:ℝ) ≤ 9/8) n]

private theorem height_end : (3e12:ℝ) ≤ (altitude 240 : ℝ) := by
  have h : (3e12:ℚ) ≤ altitude 240 := by decide +kernel
  simpa only [Rat.cast_ofScientific] using
    (Rat.cast_le.mpr h : ((3e12:ℚ):ℝ) ≤ (altitude 240:ℝ))

private theorem weight_eq (n : ℕ) :
    (weight n : ℝ) = 2.001*min (1/(altitude n:ℝ)) ((500000000:ℝ)^2/(altitude n:ℝ)^3) := by
  unfold weight
  push_cast
  rfl

private theorem weight_nonnegative (n : ℕ) : 0 ≤ (weight n : ℝ) := by
  have ap : 0 < (altitude n:ℝ) := (by norm_num : (0:ℝ)<4).trans_le (height_ge n)
  rw [weight_eq]
  exact mul_nonneg (by norm_num) (le_min (by positivity) (by positivity))

private theorem weight_decreasing (n : ℕ) : (weight (n+1):ℝ) ≤ (weight n:ℝ) := by
  have ap : 0 < (altitude n:ℝ) := (by norm_num : (0:ℝ)<4).trans_le (height_ge n)
  rw [weight_eq,weight_eq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply min_le_min
  · exact one_div_le_one_div_of_le ap (height_mono n)
  · exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ ap.le (height_mono n) 3)

private theorem log_height (n : ℕ) : Real.log (altitude n:ℝ) ≤ (logCap n:ℝ) := by
  have lr : Real.log (9/8:ℝ) ≤ 0.117784 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    have s := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.117784) 6
    exact (by norm_num [sum_range_succ,Nat.factorial] :
      (9/8:ℝ) ≤ ∑ i ∈ range 6, (0.117784:ℝ)^i/i.factorial).trans s
  have l4 : Real.log 4 ≤ (1.387:ℝ) := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  have ab := mul_le_mul_of_nonneg_left lr (Nat.cast_nonneg (α:=ℝ) n)
  unfold altitude logCap
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  linarith only [ab,l4]

private theorem log_two_pi_ge : (1.8:ℝ) ≤ Real.log (2*Real.pi) := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 25/4)
    (by linarith only [Real.pi_gt_d2] : (25/4:ℝ) ≤ 2*Real.pi)
  rw [Real.log_div (by norm_num) (by norm_num),show (25:ℝ)=5^2 by norm_num,
    show (4:ℝ)=2^2 by norm_num,Real.log_pow,Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,Real.log_five_gt_d9,Real.log_two_lt_d9]

private theorem pool_bound (n : ℕ) (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im ≤ (altitude n:ℝ) ∧ riemannZeta z=0) :
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z:ℝ)) ≤ (countCap n:ℝ) := by
  let U : ℝ := altitude n
  have up : 0 < U := (by norm_num : (0:ℝ) < 4).trans_le (height_ge n)
  obtain ⟨Z,hZ,he⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit U
    ((by norm_num : (3:ℝ) ≤ 4).trans (height_ge n))
  have sub : S ⊆ Z := fun z hz => (hZ z).mpr (hs z hz)
  have hmass := Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun z _ _ => Nat.cast_nonneg (α:=ℝ) (analyticOrderNatAt riemannZeta z))
  have cnt := (abs_le.mp he).2
  push_cast at cnt
  have hconst : (6.28:ℝ) ≤ 2*Real.pi := by linarith only [Real.pi_gt_d2]
  have hden : U/(2*Real.pi) ≤ U/6.28 := div_le_div_of_nonneg_left up.le (by norm_num) hconst
  have logR : Real.log (U/(2*Real.pi*Real.exp 1)) ≤ max ((logCap n:ℝ)-2.8) 0 := by
    rw [Real.log_div up.ne' (mul_pos (mul_pos (by norm_num) Real.pi_pos) (Real.exp_pos 1)).ne',Real.log_mul (mul_pos (by norm_num) Real.pi_pos).ne' (Real.exp_pos 1).ne',Real.log_exp]
    exact (by linarith only [log_height n,log_two_pi_ge] :
      Real.log U-(Real.log (2*Real.pi)+1) ≤ (logCap n:ℝ)-2.8).trans (le_max_left _ _)
  have factor := mul_le_mul_of_nonneg_left logR (div_pos up (mul_pos (by norm_num : (0:ℝ)<2) Real.pi_pos)).le
  have scaled := mul_le_mul_of_nonneg_right hden (le_max_right ((logCap n:ℝ)-2.8) 0)
  have lc : Real.log U ≤ (logCap n:ℝ) := log_height n
  unfold countCap
  push_cast
  change _ ≤ U*max ((logCap n:ℝ)-2.8) 0/6.28 + 0.2*(logCap n:ℝ)+5.875
  have initial :
      (∑ z ∈ S, (analyticOrderNatAt riemannZeta z:ℝ)) ≤
        (U/(2*Real.pi)*Real.log (U/(2*Real.pi*Real.exp 1))+7/8)+(0.2*Real.log U+5) := by
    exact hmass.trans ((sub_le_iff_le_add.mp cnt).trans_eq (add_comm _ _))
  calc
    _ ≤ (U/(2*Real.pi)*Real.log (U/(2*Real.pi*Real.exp 1))+7/8)+(0.2*Real.log U+5) := initial
    _ ≤ (U/6.28 * max ((logCap n:ℝ)-2.8) 0+7/8)+(0.2*(logCap n:ℝ)+5) := by
      have main := add_le_add (factor.trans scaled) (le_refl (7/8:ℝ))
      have err := add_le_add (mul_le_mul_of_nonneg_left lc (by norm_num : (0:ℝ) ≤ 0.2)) (le_refl (5:ℝ))
      exact add_le_add main err
    _ = _ := by ring

set_option maxRecDepth 20000 in
/-- Bound the positive-ordinate sum for the triangular kernel with relative
smoothing width 4e-9. No critical-line assumption is used in this sum. -/
theorem critical_kernel_sum (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ 4 < z.im ∧ z.im ≤ 3e12 ∧ riemannZeta z=0) :
    let δ : ℝ := 4e-9
    let A := 1+2*δ
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z:ℝ) *
        min (2*A/z.im) (8*A^3/(δ^2*z.im^3))) ≤ 63 := by
  classical
  intro δ A
  let f (z : ℂ) := min (2*A/z.im) (8*A^3/(δ^2*z.im^3))
  let m (z : ℂ) : ℝ := analyticOrderNatAt riemannZeta z
  have major (n : ℕ) (z : ℂ) (h : (altitude n:ℝ) ≤ z.im) : f z ≤ (weight n:ℝ) := by
    have ap : 0 < (altitude n:ℝ) := (by norm_num : (0:ℝ)<4).trans_le (height_ge n)
    have tp := ap.trans_le h
    rw [weight_eq,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2.001)]
    apply le_min
    · apply (min_le_left _ _).trans
      calc
        2*A/z.im ≤ 2.001/(altitude n:ℝ) :=
          (div_le_div_of_nonneg_right (by norm_num [A,δ] : 2*A ≤ (2.001:ℝ)) tp.le).trans
            (div_le_div_of_nonneg_left (by norm_num) ap h)
        _ = _ := by ring
    · apply (min_le_right _ _).trans
      have coeff : 8*A^3/δ^2 ≤ (2.001:ℝ)*500000000^2 := by norm_num [A,δ]
      calc
        _ = (8*A^3/δ^2)/z.im^3 := by ring
        _ ≤ (2.001*500000000^2)/(altitude n:ℝ)^3 :=
          (div_le_div_of_nonneg_right coeff (by positivity)).trans
            (div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (pow_le_pow_left₀ ap.le h 3))
        _ = _ := by ring
  have hz (n : ℕ) :
      (∑ z ∈ S.filter (fun z => z.im ≤ (altitude n:ℝ)), m z) ≤ (countCap n:ℝ) := by
    apply pool_bound
    intro z h
    obtain ⟨hS,hle⟩ := mem_filter.mp h
    obtain ⟨h0,h1,ht,_,hζ⟩ := hs z hS
    exact ⟨h0,h1,by linarith,hle,hζ⟩
  have hend : (∑ z ∈ S, m z) ≤ (countCap 240:ℝ) := by
    apply pool_bound
    intro z h
    obtain ⟨h0,h1,ht,hv,hζ⟩ := hs z h
    exact ⟨h0,h1,by linarith,hv.trans height_end,hζ⟩
  have bound := sum_mass_by_levels S m f Complex.im (fun i => (weight i:ℝ))
    (fun i => (altitude i:ℝ)) (fun i => (countCap i:ℝ)) 240 (fun _ _ => Nat.cast_nonneg _)
    (weight_nonnegative 240) weight_decreasing
    (fun z hz => major 0 z (by simpa [altitude] using (hs z hz).2.2.1.le))
    (fun n z _ ht => major n z ht.le) hz hend
  have hcost (j : ℕ) :
      ((weight j:ℝ)-(weight (j+1):ℝ))*(countCap (j+1):ℝ) ≤ (roundedCost j:ℝ) := by
    exact_mod_cast rounded_upper j
  have numeric := (Rat.cast_le.mpr sum_checked :
    ((weight 240*countCap 240 + ∑ j ∈ range 240, roundedCost j : ℚ):ℝ) ≤ (63:ℚ))
  push_cast at numeric
  have rounded : (∑ j ∈ range 240, ((weight j:ℝ)-(weight (j+1):ℝ))*(countCap (j+1):ℝ)) ≤
      ∑ j ∈ range 240, (roundedCost j:ℝ) := sum_le_sum (s := range 240) (fun i _ => hcost i)
  have comparison := add_le_add (le_refl ((weight 240:ℝ)*(countCap 240:ℝ))) rounded
  exact bound.trans (comparison.trans numeric)

end Goldbach9c7eCritical

namespace GoldbachFiniteSpectrum
open Finset Real

noncomputable abbrev count (z : ℂ) : ℝ := analyticOrderNatAt riemannZeta z

/-- The positive ordinates in a short geometric shell are counted by subtracting
the two certified Riemann--von Mangoldt estimates, retaining multiplicity. -/
theorem shell_count {a : ℝ} (ha : 3e12 ≤ a) (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ a < z.im ∧ z.im ≤ (9/8)*a ∧ riemannZeta z = 0) :
    (∑ z ∈ S, count z) ≤ 0.17*(a/8)*Real.log ((9/8)*a) := by
  classical
  let b := (9/8:ℝ)*a
  let d := 2*Real.pi*Real.exp 1
  have ap : 0<a := by linarith only [ha]
  have ab : a ≤ b := by dsimp [b]; linarith only [ap]
  have bp : 0<b := ap.trans_le ab
  have dp : 0<d := by dsimp [d]; positivity
  have hp : 0<2*Real.pi := by positivity
  have db : 1 ≤ Real.log d := by
    dsimp [d]
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    linarith only [Real.log_nonneg (show 1 ≤ 2*Real.pi by linarith only [Real.pi_gt_three])]
  have lb : 1 ≤ Real.log b := (Real.le_log_iff_exp_le bp).mpr
    (by linarith only [ha,ab,Real.exp_one_lt_three])
  have lr : Real.log (9/8:ℝ) ≤ 1/8 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9/8)]
  have ls : Real.log (b/d)-Real.log (a/d) = Real.log (9/8:ℝ) := by
    rw [Real.log_div bp.ne' dp.ne', Real.log_div ap.ne' dp.ne']
    dsimp only [b]
    rw [Real.log_mul (by norm_num) ap.ne']
    ring
  have upper : Real.log (b/d) ≤ Real.log b-1 := by
    rw [Real.log_div bp.ne' dp.ne']
    linarith only [db]
  have main :
      b/(2*Real.pi)*Real.log (b/d)-a/(2*Real.pi)*Real.log (a/d) ≤ (a/8)*Real.log b/6 := calc
    _ = ((b-a)*Real.log (b/d)+a*Real.log (9/8:ℝ))/(2*Real.pi) := by rw [← ls]; ring
    _ ≤ ((b-a)*(Real.log b-1)+a*(1/8))/(2*Real.pi) :=
      div_le_div_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left upper (sub_nonneg.mpr ab))
        (mul_le_mul_of_nonneg_left lr ap.le)) hp.le
    _ = (a/8)*Real.log b/(2*Real.pi) := by dsimp [b]; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by nlinarith only [ap,lb,mul_nonneg ap.le (by linarith : 0 ≤ Real.log b)])
      (by norm_num) (by linarith only [Real.pi_gt_three])
  obtain ⟨Za,za,na⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit a (by linarith only [ha])
  obtain ⟨Zb,zb,nb⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit b (by linarith only [ha,ab])
  have dis : Disjoint Za S := Finset.disjoint_left.mpr (fun z hza hsz =>
    (not_lt_of_ge ((za z).mp hza).2.2.2.1) (hs z hsz).2.2.1)
  have sub : Za ∪ S ⊆ Zb := by
    intro z hz
    rcases Finset.mem_union.mp hz with z0|z0
    · obtain ⟨hr,hr',hi,hu,he⟩ := (za z).mp z0
      exact (zb z).mpr ⟨hr,hr',hi,hu.trans ab,he⟩
    · obtain ⟨hr,hr',hi,hu,he⟩ := hs z z0
      exact (zb z).mpr ⟨hr,hr',ap.trans hi,hu,he⟩
  have sum := Finset.sum_le_sum_of_subset_of_nonneg (f:=count) sub (fun z _ _ => Nat.cast_nonneg _)
  rw [Finset.sum_union dis] at sum
  push_cast at na nb
  have lower := (abs_le.mp na).1
  have higher := (abs_le.mp nb).2
  have hla := Real.log_le_log ap ab
  have eps : 0.2*Real.log a+0.2*Real.log b+10 ≤ (0.17-1/6)*(a/8)*Real.log b := by
    have mult := mul_le_mul_of_nonneg_right
      (show (11:ℝ) ≤ (0.17-1/6)*(a/8) by linarith only [ha])
      ((by norm_num : (0:ℝ)≤1).trans lb)
    linarith only [lb,hla,mult]
  change (∑ z ∈ S, count z) ≤ 0.17*(a/8)*Real.log b
  change -(0.2*Real.log a+5) ≤ (∑ z ∈ Za, count z)-(a/(2*Real.pi)*Real.log (a/d)+7/8) at lower
  change (∑ z ∈ Zb, count z)-(b/(2*Real.pi)*Real.log (b/d)+7/8) ≤ 0.2*Real.log b+5 at higher
  linarith only [sum,lower,higher,main,eps]

noncomputable def height (H : ℝ) (j : ℕ) : ℝ := H*(9/8:ℝ)^j

private theorem hstep (H : ℝ) (j : ℕ) : height H (j+1) = (9/8)*height H j := by
  unfold height
  rw [pow_succ]
  ring

private theorem lheight {H K : ℝ} (hH : 3e12 ≤ H) (hK : 20 ≤ K)
    (hlog : Real.log ((9/8)*H) ≤ K) (n : ℕ) :
    Real.log (height H (n+1)) ≤ K*(1.01:ℝ)^n := by
  have hp : 0 < H := by linarith only [hH]
  induction n with
  | zero => simpa only [height,Nat.zero_add,pow_zero,pow_one,mul_one,mul_comm H] using hlog
  | succ n ih =>
    rw [hstep H (n+1), Real.log_mul (by norm_num) (by unfold height; positivity),pow_succ (1.01:ℝ)]
    have h1 := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 1.01) (n:=n)
    have hx := mul_le_mul hK h1 (by norm_num : (0:ℝ) ≤ 1) (by linarith : 0 ≤ K)
    have lr := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9/8)
    linarith only [ih,hx,lr]

private theorem shell_cube {H K : ℝ} (hH : 3e12 ≤ H) (hK : 20 ≤ K)
    (hlog : Real.log ((9/8)*H) ≤ K) (n : ℕ) (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ height H n < z.im ∧ z.im ≤ height H (n+1) ∧ riemannZeta z=0) :
    (∑ z ∈ S,count z*(8.00001/z.im^3)) ≤ (0.172*K/H^2)*(0.8:ℝ)^n := by
  let a := height H n
  have hp : 0<H := by linarith only [hH]
  have ap : 0<a := by dsimp [a,height]; positivity
  have big : 3e12 ≤ a := hH.trans (by
    simpa only [a,height,mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1:ℝ)≤9/8) (n:=n)) hp.le)
  have cnt := shell_count big S (fun z hz => by
    obtain ⟨h0,h1,hi,hu,he⟩ := hs z hz
    exact ⟨h0,h1,hi,by rwa [hstep] at hu,he⟩)
  rw [← hstep H n] at cnt
  have bound := Finset.sum_le_sum (s:=S) (fun z hz =>
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 8.00001)
      (pow_pos ap 3) (pow_le_pow_left₀ ap.le (hs z hz).2.2.1.le 3)) (Nat.cast_nonneg (α:=ℝ) (analyticOrderNatAt riemannZeta z)))
  rw [← Finset.sum_mul] at bound
  have hlogs := mul_le_mul_of_nonneg_left (lheight hH hK hlog n)
    (show 0 ≤ 0.17*(a/8) by positivity)
  have p : (1.01:ℝ)^n ≤ (0.8:ℝ)^n*((9/8:ℝ)^n)^2 := by
    calc
      _ ≤ ((0.8:ℝ)*(9/8)^2)^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
      _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 2 n]
  calc
    _ ≤ (0.17*(a/8)*(K*(1.01:ℝ)^n))*(8.00001/a^3) :=
      bound.trans (mul_le_mul_of_nonneg_right (cnt.trans hlogs) (by positivity))
    _ = ((0.17*8.00001/8)*K*(1.01:ℝ)^n)/a^2 := by field_simp [ap.ne']
    _ ≤ _ := by
      apply (div_le_iff₀ (sq_pos_of_pos ap)).mpr
      have hc : (0.17*8.00001/8:ℝ)*K ≤ 0.172*K :=
        mul_le_mul_of_nonneg_right (by norm_num) (by linarith)
      have h := mul_le_mul hc p (by positivity) (by nlinarith only [hK])
      calc
        _ ≤ (0.172*K)*((0.8:ℝ)^n*((9/8:ℝ)^n)^2) := h
        _ = _ := by dsimp only [a,height]; field_simp [hp.ne']

/-- A positive-height cubic tail with its complete logarithmic factor. -/
theorem raw_tail {H K : ℝ} (hH : 3e12 ≤ H) (hK : 20 ≤ K) (hlog : Real.log ((9/8)*H) ≤ K)
    (S : Finset ℂ) (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ H < z.im ∧ z.im ≤ height H 600 ∧ riemannZeta z=0) :
    (∑ z ∈ S,count z*(8.00001/z.im^3)) ≤ 0.86*K/H^2 := by
  classical
  let P (n : ℕ) := S.filter (fun z => z.im ≤ height H n)
  have hp : 0<H := by linarith only [hH]
  have ind (n : ℕ) : (∑ z ∈ P n, count z*(8.00001/z.im^3)) ≤ (0.86*K/H^2)*(1-(0.8:ℝ)^n) := by
    induction n with
    | zero =>
      have e : P 0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz =>
        (not_lt_of_ge (by simpa only [height,pow_zero,mul_one] using (mem_filter.mp hz).2)) (hs z (mem_filter.mp hz).1).2.2.1
      simp [e]
    | succ n ih =>
      let B := (P (n+1)).filter (fun z => height H n < z.im)
      have mono : height H n ≤ height H (n+1) := by
        rw [hstep]
        have h : 0 < height H n := by unfold height; positivity
        linarith
      have cover : P (n+1) = P n ∪ B := by
        ext z
        simp only [P,B,Finset.mem_filter,Finset.mem_union]
        constructor
        · rintro ⟨hz,hu⟩
          by_cases lo : z.im ≤ height H n
          · exact Or.inl ⟨hz,lo⟩
          · exact Or.inr ⟨⟨hz,hu⟩,lt_of_not_ge lo⟩
        · rintro (⟨hz,hu⟩|⟨⟨hz,hu⟩,_⟩)
          · exact ⟨hz,hu.trans mono⟩
          · exact ⟨hz,hu⟩
      have dis : Disjoint (P n) B := Finset.disjoint_left.mpr fun z h h' =>
        (not_lt_of_ge (Finset.mem_filter.mp h).2) (Finset.mem_filter.mp h').2
      have shell := shell_cube hH hK hlog n B (fun z hz => by
        obtain ⟨hz,hi⟩ := Finset.mem_filter.mp hz
        obtain ⟨hS,hu⟩ := Finset.mem_filter.mp hz
        exact ⟨(hs z hS).1,(hs z hS).2.1,hi,hu,(hs z hS).2.2.2.2⟩)
      rw [cover,Finset.sum_union dis,pow_succ]
      calc
        _ ≤ (0.86*K/H^2)*(1-(0.8:ℝ)^n)+(0.172*K/H^2)*(0.8:ℝ)^n := add_le_add ih shell
        _ = _ := by ring
  have eq : P 600 = S := Finset.filter_eq_self.mpr fun z hz => (hs z hz).2.2.2.1
  have h := ind 600
  rw [eq] at h
  have c : 0 ≤ 0.86*K/H^2 := div_nonneg (mul_nonneg (by norm_num) (by linarith only [hK])) (sq_nonneg _)
  exact h.trans (mul_le_of_le_one_right c (sub_le_self 1 (pow_nonneg (by norm_num : (0:ℝ)≤0.8) 600)))



private lemma large_last_height {H : ℝ} (hh : 3e12 ≤ H) : (10:ℝ)^40 ≤ height H 600 := by
  have hundred : (10:ℝ)^5 ≤ (9/8:ℝ)^100 := by norm_num
  have six : ((10:ℝ)^5)^6 ≤ (9/8:ℝ)^600 := calc
    _ ≤ ((9/8:ℝ)^100)^6 := pow_le_pow_left₀ (by norm_num) hundred 6
    _ = _ := (pow_mul (9/8:ℝ) 100 6).symm
  change (10:ℝ)^40 ≤ H*(9/8:ℝ)^600
  apply (by norm_num : (10:ℝ)^40 ≤ 3e12*((10:ℝ)^5)^6).trans
  exact mul_le_mul hh six (by norm_num) (by linarith only [hh])

theorem high_raw_at_three_trillion (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ (3e12:ℝ)<z.im ∧ z.im≤(10:ℝ)^40 ∧ riemannZeta z=0) :
    (∑ z ∈ S,count z*(8.00001/z.im^3)) ≤ 2.8e-24 := by
  have lg : Real.log ((9/8:ℝ)*3e12) ≤ 29.1 := by
    have comp := Real.log_le_log (by norm_num : (0:ℝ)<(9/8)*3e12)
      (by norm_num : (9/8:ℝ)*3e12 ≤ 4*(10:ℝ)^12)
    apply comp.trans
    rw [Real.log_mul (by norm_num) (by norm_num),show (4:ℝ)=2^2 by norm_num,Real.log_pow,
      Real.log_pow,Real.log_ten_eq]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9,Real.log_five_lt_d9]
  have giant : (10:ℝ)^40 ≤ height 3e12 600 := large_last_height le_rfl
  apply (raw_tail (H:=3e12) (K:=29.1) (by norm_num) (by norm_num) lg S (fun z hz =>
    ⟨(hs z hz).1,(hs z hz).2.1,(hs z hz).2.2.1,(hs z hz).2.2.2.1.trans giant,(hs z hz).2.2.2.2⟩)).trans
  norm_num

theorem high_raw_at_twenty (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ (10:ℝ)^20<z.im ∧ z.im≤(10:ℝ)^40 ∧ riemannZeta z=0) :
    (∑ z ∈ S,count z*(8.00001/z.im^3)) ≤ 5e-39 := by
  have lg : Real.log ((9/8:ℝ)*10^20) ≤ 47 := by
    rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow,Real.log_ten_eq]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9,Real.log_five_lt_d9,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9/8)]
  have giant : (10:ℝ)^40 ≤ height (10^20) 600 := large_last_height (by norm_num)
  apply (raw_tail (H:=(10:ℝ)^20) (K:=47) (by norm_num) (by norm_num) lg S (fun z hz =>
    ⟨(hs z hz).1,(hs z hz).2.1,(hs z hz).2.2.1,(hs z hz).2.2.2.1.trans giant,(hs z hz).2.2.2.2⟩)).trans
  norm_num

end GoldbachFiniteSpectrum

namespace GoldbachFiniteSpectrum

open Real Complex Finset
open scoped ComplexConjugate
open Band2500 (V)
noncomputable def kernel (δ t : ℝ) : ℝ :=
  min (2*(1+2*δ)/t) (8*(1+2*δ)^3/(δ^2*t^3))
noncomputable def term (δ L : ℝ) (z : ℂ) : ℝ :=
  (analyticOrderNatAt riemannZeta z:ℝ)*Real.exp (-L*(1-z.re))*kernel δ z.im
noncomputable def weighted (δ L : ℝ) (z : ℂ) : ℝ :=
  (analyticOrderNatAt riemannZeta z:ℝ)*(Real.exp (-L*(1-z.re))*
    min ((1+2*δ)/|z.im|) (4*(1+2*δ)^3/(δ^2*|z.im|^3)))

def RHBelow (H : ℝ) : Prop :=
  ∀ z : ℂ, 0<z.re → z.re<1 → 0<z.im → z.im≤H → riemannZeta z=0 → z.re=1/2

private theorem double_term (δ L : ℝ) {z : ℂ} (hz : 0 ≤ z.im) : 2*weighted δ L z = term δ L z := by
  unfold weighted term kernel
  rw [abs_of_nonneg hz]
  have h : (2:ℝ)*min ((1+2*δ)/z.im) (4*(1+2*δ)^3/(δ^2*z.im^3)) =
      min (2*(1+2*δ)/z.im) (8*(1+2*δ)^3/(δ^2*z.im^3)) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    congr 1 <;> ring
  rw [← h]
  ring

theorem fold_positive_spectrum {δ L B : ℝ}
    (pos : ∀ S : Finset ℂ, (∀ z∈S, 0<z.re ∧ z.re<1 ∧ 0<z.im ∧ z.im≤V ∧ riemannZeta z=0) →
      (∑ z∈S,term δ L z)≤B) (Z : Finset ℂ)
    (hZ : ∀ z, z∈Z ↔ 0<z.re ∧ z.re<1 ∧ |z.im|≤V ∧ riemannZeta z=0) :
    (∑ z∈Z,weighted δ L z)≤B := by
  classical
  let Zpos : Finset ℂ := Z.filter (fun ρ => 0 < ρ.im)
  let Zneg : Finset ℂ := Z.filter (fun ρ => ρ.im < 0)
  have hZ_split : ∑ ρ ∈ Z, weighted δ L ρ = 2 * ∑ ρ ∈ Zpos, weighted δ L ρ := by
    have hdisj : Disjoint Zpos Zneg := by
      rw [Finset.disjoint_filter]; intro ρ _ h1 h2; linarith
    have hunion : Z = Zpos ∪ Zneg := by
      ext ρ
      simp only [Zpos, Zneg, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hρ
        obtain ⟨h0, h1, -, hz⟩ := (hZ ρ).mp hρ
        have h4 := Band2500Aux.zeta_height_gt_four h0 h1 hz
        rcases lt_or_gt_of_ne (show ρ.im ≠ 0 by intro he; rw [he, abs_zero] at h4; linarith) with hn | hp
        · exact Or.inr ⟨hρ, hn⟩
        · exact Or.inl ⟨hρ, hp⟩
      · rintro (⟨hρ, _⟩ | ⟨hρ, _⟩) <;> exact hρ
    have hneg_eq : ∑ ρ ∈ Zneg, weighted δ L ρ = ∑ ρ ∈ Zpos, weighted δ L ρ := by
      refine Finset.sum_bij (fun ρ _ => conj ρ) ?_ ?_ ?_ ?_
      · intro ρ hρ
        simp only [Zneg, Zpos, Finset.mem_filter] at hρ ⊢
        obtain ⟨h0, h1, hTρ, hz⟩ := (hZ ρ).mp hρ.1
        refine ⟨(hZ (conj ρ)).mpr ⟨by simpa using h0, by simpa using h1, by simpa using hTρ, ?_⟩,
          by simpa using hρ.2⟩
        rw [riemannZeta_conj, hz, map_zero]
      · intro a _ b _ hab; simpa using congrArg conj hab
      · intro b hb
        simp only [Zneg, Zpos, Finset.mem_filter] at hb ⊢
        obtain ⟨h0, h1, hTρ, hz⟩ := (hZ b).mp hb.1
        refine ⟨conj b, ⟨(hZ (conj b)).mpr ⟨by simpa using h0, by simpa using h1, by simpa using hTρ, ?_⟩,
          by simpa using hb.2⟩, Complex.conj_conj b⟩
        rw [riemannZeta_conj, hz, map_zero]
      · intro ρ hρ
        simp only [Zneg, Finset.mem_filter] at hρ
        obtain ⟨h0, h1, -, -⟩ := (hZ ρ).mp hρ.1
        dsimp [weighted]
        rw [Band2500Aux.analyticOrderNatAt_zeta_conj h1]
        simp only [abs_neg]
    rw [hunion, Finset.sum_union hdisj, hneg_eq, two_mul]
  have b := pos Zpos (fun z hz => by
    obtain ⟨hz,hi⟩ := Finset.mem_filter.mp hz
    obtain ⟨h0,h1,hu,he⟩ := (hZ z).mp hz
    exact ⟨h0,h1,hi,by rwa [abs_of_pos hi] at hu,he⟩)
  rw [hZ_split,Finset.mul_sum]
  exact (Finset.sum_congr rfl (fun z hz => double_term δ L (Finset.mem_filter.mp hz).2.le)).le.trans b

private theorem point_upper {δ H x y : ℝ} {ρ : ℂ} (hd : 0<δ) (hx : 0 < x)
    (hL : H ≤ Real.log x) (hy : 0 ≤ y) (hyx : y ≤ x) (hb : 0 < ρ.re) (hb' : ρ.re < 1) :
    (analyticOrderNatAt riemannZeta ρ:ℝ)*
      min ((y+δ*x+δ*x)^ρ.re/|ρ.im|) (4*(y+δ*x+δ*x)^(ρ.re+2)/((δ*x)^2*|ρ.im|^3)) ≤
      weighted δ H ρ*x := by
  let e := Real.exp (-H * (1 - ρ.re))
  let A := 1+2*δ
  have hA : (1:ℝ) ≤ A := by dsimp [A]; linarith only [hd]
  have hAp : 0 < A := by linarith
  have hs : 0 ≤ y + δ*x + δ*x := by positivity
  have hbase : y + δ*x + δ*x ≤ A*x := by unfold A; linarith
  have hxpow : x ^ ρ.re ≤ e*x := by
    rw [Real.rpow_def_of_pos hx]
    conv_rhs => arg 2; rw [← Real.exp_log hx]
    rw [show e = Real.exp (-H*(1-ρ.re)) from rfl, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hb'.le)]
  have hpow : (y+δ*x+δ*x)^ρ.re ≤ A*(e*x) := calc
    _ ≤ (A*x)^ρ.re := Real.rpow_le_rpow hs hbase hb.le
    _ = A^ρ.re * x^ρ.re := Real.mul_rpow hAp.le hx.le
    _ ≤ A*(e*x) := mul_le_mul
      (by simpa using Real.rpow_le_rpow_of_exponent_le hA hb'.le)
      hxpow (Real.rpow_nonneg hx.le _) hAp.le
  have hp2 : (y+δ*x+δ*x)^(ρ.re+2) ≤ A*(e*x)*(A*x)^2 := by
    have hs' : 0 < y+δ*x+δ*x := by positivity
    rw [Real.rpow_add hs', Real.rpow_two]
    exact mul_le_mul hpow (pow_le_pow_left₀ hs hbase 2) (sq_nonneg _)
      (by dsimp [e]; positivity)
  have step1 : (y+δ*x+δ*x)^ρ.re / |ρ.im| ≤ e*x * (A / |ρ.im|) := by
    calc _ ≤ _ := div_le_div_of_nonneg_right hpow (abs_nonneg _)
         _ = _ := by ring
  have step2 : 4*(y+δ*x+δ*x)^(ρ.re+2) / ((δ*x)^2*|ρ.im|^3) ≤
      e*x*(4*A^3/(δ^2*|ρ.im|^3)) := by
    calc _ ≤ (4*(A*(e*x)*(A*x)^2))/((δ*x)^2*|ρ.im|^3) :=
           div_le_div_of_nonneg_right (by linarith only [hp2]) (by positivity)
         _ = _ := by
           by_cases ht : ρ.im = 0
           · simp [ht]
           · field_simp [hx.ne', abs_ne_zero.mpr ht, hd.ne']

  have he : 0 ≤ e*x := by dsimp [e]; positivity
  have hm := min_le_min step1 step2
  rw [← mul_min_of_nonneg _ _ he] at hm
  have hh := mul_le_mul_of_nonneg_left hm
    (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt riemannZeta ρ))
  change _ ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) * (e * _) * x
  convert hh using 1
  ring

/-- Two-sided desmoothing at an arbitrary relative width, with an explicit
cost for truncation. This interface uses only the ordinary zeta formula. -/
theorem psi_of_weighted_spectrum {x δ B E : ℝ} (hx : 100 ≤ x)
    (hd : 0<δ) (hs : δ ≤ 1e-8)
    (cost : 400/(δ*V)+9/(δ*x) ≤ E)
    (mass : ∀ Z : Finset ℂ, (∀ z, z∈Z ↔ 0<z.re ∧ z.re<1 ∧ |z.im|≤V ∧ riemannZeta z=0) →
      (∑ z∈Z,weighted δ (Real.log x) z) ≤ B) :
    |Chebyshev.psi x-x| ≤ (B+δ+E)*x := by
  let h := δ*x
  have xp : 0<x := by linarith only [hx]
  have hp : 0<h := mul_pos hd xp
  have Vp : 0<V := by norm_num [V]
  have lV : Real.log V+5 ≤ 98 := by
    rw [show V=(10:ℝ)^40 from rfl,Real.log_pow,Real.log_ten_eq]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9,Real.log_five_lt_d9]
  have hmax : h ≤ 1e-8*x := mul_le_mul_of_nonneg_right hs xp.le
  have bound (y : ℝ) (hy : 2≤y) (hyx : y≤x) :
      |ThetaTail.smoothedPsi y h-(y+h)| ≤ (B+E)*x := by
    obtain ⟨Z,hZ,hE⟩ := ThetaTail.smoothed_explicit_bound hy hp (by norm_num [V] : 3≤V)
    have zm := mass Z hZ
    have zsum := Finset.sum_le_sum (s:=Z) (fun z hz => point_upper hd xp (le_refl (Real.log x))
      (by linarith only [hy] : 0≤y) hyx ((hZ z).mp hz).1 ((hZ z).mp hz).2.1)
    rw [← Finset.sum_mul] at zsum
    have size : y+h+h ≤ 1.01*x := by linarith only [hyx,hmax,xp]
    have sq := pow_le_pow_left₀ (by linarith only [hy,hp] : 0≤y+h+h) size 2
    have p := mul_le_mul sq lV
      (by linarith only [Real.log_nonneg (by norm_num [V] : 1≤V)] : 0≤Real.log V+5) (sq_nonneg _)
    have t1 : 4*(y+h+h)^2*(Real.log V+5) ≤ 400*x^2 := calc
      _ = 4*((y+h+h)^2*(Real.log V+5)) := by ring
      _ ≤ 4*((1.01*x)^2*98) := mul_le_mul_of_nonneg_left p (by norm_num)
      _ = (4*1.01^2*98)*x^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg x)
    have t2 : 8*(y+h+h) ≤ 9*x := by linarith only [size,xp]
    have trunc : 2*(2*(y+h+h)^2*(Real.log V+5)/V+4*(y+h+h))/h ≤ E*x := calc
      _ = (4*(y+h+h)^2*(Real.log V+5)/V+8*(y+h+h))/h := by ring
      _ ≤ (400*x^2/V+9*x)/h := div_le_div_of_nonneg_right (add_le_add
        (div_le_div_of_nonneg_right t1 Vp.le) t2) hp.le
      _ = (400/(δ*V)+9/(δ*x))*x := by dsimp only [h]; field_simp [hd.ne',xp.ne',Vp.ne']
      _ ≤ E*x := mul_le_mul_of_nonneg_right cost xp.le
    calc
      _ ≤ _ := hE
      _ ≤ E*x+B*x := add_le_add trunc (zsum.trans (mul_le_mul_of_nonneg_right zm xp.le))
      _ = _ := by ring
  have yl : 2≤x-2*h := by linarith only [hx,hmax]
  have low := (abs_le.mp (bound (x-2*h) yl (by linarith only [hp]))).1
  have up := (abs_le.mp (bound x (by linarith only [hx]) le_rfl)).2
  have lower := (ThetaTail.smoothed_sandwich (x-2*h) hp).2
  have upper := (ThetaTail.smoothed_sandwich x hp).1
  rw [show x-2*h+h+h=x by ring] at lower
  have eqh : h=δ*x := rfl
  apply abs_le.mpr
  constructor <;> linarith only [low,up,lower,upper,eqh]

end GoldbachFiniteSpectrum

namespace GoldbachFiniteSpectrum
open Real Complex Finset
open Band2500 (V)
open GoldbachPsi1500

namespace Density
open Band2500 Band2500.Cert
abbrev T := GoldbachPsi1500.Psi1500Cert.T
def jq (_i : Fin 13) : ℚ := 45000
def J (i : Fin 13) : ℝ := jq i
private theorem lift_q {a b : ℚ} (h : a≤b) : (a:ℝ)≤(b:ℝ) := by exact_mod_cast h
private theorem t_cast (i : Fin 13) : ((schedule i).t:ℝ)=T i :=
    GoldbachPsi1500.Psi1500Cert.t_cast i
def mix (r : Row) : ℚ := (r.b/2+0.036)/((1+r.b)/2)
def interp (r : Row) : ℚ := mix r*r.a+(1-mix r)*r.c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows_ok (i : Fin 13) :
    interp (schedule i) < radix ∧
    (1.651*expHi (interp (schedule i))+8*(schedule i).l+60)/6.28 ≤ jq i := by
  fin_cases i <;> decide +kernel

theorem moment_row (i : Fin 13) (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ 1000 < z.im ∧ z.im ≤ T i ∧ riemannZeta z = 0) :
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z:ℝ) * max (z.re-0.964) 0) ≤ J i := by
  let r := schedule i
  obtain ⟨geo,edge,_⟩ := schedule_valid i
  have original : r.Geometry := geo
  obtain ⟨hTX,hfloor,hlog,hsize,hl,_⟩ := Row.geometry_bounds geo
  obtain ⟨ht,_,_,hb,hb',_,_,_,_,_,_,_,_,_,_⟩ := geo
  have htpos : (0:ℝ) < r.t := by exact_mod_cast (show 0 < r.t by dsimp [r]; omega)
  have bp : (0:ℝ) < r.b := by exact_mod_cast hb
  have hx1 : 1 ≤ (r.x:ℝ) := by exact_mod_cast (show 1 ≤ r.x by dsimp [r]; omega)
  have lp : (0:ℝ) < leftBound r.t r.x := by
    have logx := Real.log_nonneg hx1
    unfold leftBound
    positivity
  have rp : (0:ℝ) < rightBound r.t r.x r.b := by
    have h : 0 ≤ longBound r.t r.x (r.t/100) r.b := sq_nonneg _
    have htr : 0 < (r.t:ℝ) := htpos
    have gx : (0:ℝ) < StageTwoBand.Row28.H r.x - StageTwoBand.Row28.H r.t := by
      obtain ⟨_,_,_,_,_,hg⟩ := Row.geometry_bounds original
      have h3 : (3:ℚ) ≤ r.g := original.2.2.2.2.2.2.2.2.1
      have hh := lift_q h3
      push_cast at hh
      linarith
    unfold rightBound
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) h) (by positivity)
  have line : (mix r:ℝ) = ((r.b:ℝ)/2+0.036)/((1+(r.b:ℝ))/2) := by
    unfold mix
    push_cast
    ring
  have hθ : 0 ≤ (mix r:ℝ) ∧ (mix r:ℝ) ≤ 1 := by
    rw [line]
    constructor
    · positivity
    · apply (div_le_one (by linarith)).mpr
      linarith
  have logL := (Real.log_le_iff_le_exp lp).mpr (Row.left_bound original edge)
  have logR := (Real.log_le_iff_le_exp rp).mpr (Row.right_bound original edge)
  have cap : energyCap r.t r.x 0.964 r.b ≤ 1.651*(expHi (interp r):ℝ) := by
    have eq : (1+(r.b:ℝ)/2-0.964)/(1+(r.b:ℝ)/2-1/2) = (mix r:ℝ) := by rw [line]; ring
    dsimp only [energyCap]
    rw [eq]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply le_trans _ (le_expHi _ (rows_ok i).1)
    apply Real.exp_le_exp.mpr
    unfold interp
    push_cast
    exact add_le_add (mul_le_mul_of_nonneg_left logL hθ.1)
      (mul_le_mul_of_nonneg_left logR (sub_nonneg.mpr hθ.2))
  have h := littlewood_moment ht hTX hfloor hlog hsize
    (m := (0.964:ℝ)) (by norm_num) bp (by exact_mod_cast hb') S
    (fun z hz => ⟨(hs z hz).2.1,by linarith [(hs z hz).2.2.1],
      by rw [t_cast]; exact (hs z hz).2.2.2.1⟩)
  apply h.trans
  apply le_trans (div_le_div_of_nonneg_right
    (add_le_add_left (add_le_add cap (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 8))) 60)
    (by norm_num : (0:ℝ) ≤ 6.28))
  have hj := lift_q (rows_ok i).2
  push_cast at hj
  exact hj


end Density

private theorem whole_moment (S : Finset ℂ)
    (hs : ∀ z∈S, 0<z.re ∧ z.re<1 ∧ (3e12:ℝ)<z.im ∧ z.im≤(10:ℝ)^20 ∧ riemannZeta z=0) :
    (∑ z∈S,count z*max (z.re-0.964) 0) ≤ 45000 := by
  rw [← show Density.J 12 = (45000:ℝ) by norm_num [Density.J,Density.jq]]
  apply Density.moment_row 12 S
  intro z hz
  obtain ⟨h0,h1,hi,hu,he⟩ := hs z hz
  refine ⟨h0,h1,by linarith only [hi],?_,he⟩
  exact hu.trans_eq (by norm_num [Density.T,Psi1500Cert.T,Band2500.heightAt,Band2500.shellHeights])

private theorem cubic_kernel {δ t : ℝ} (dp : 0<δ) (ds : δ≤1e-8) (tp : 0<t) :
    kernel δ t ≤ (8.00001/t^3)/δ^2 := by
  have ah : 1+2*δ ≤ (1.00000002:ℝ) := by linarith only [ds]
  have numerator : 8*(1+2*δ)^3 ≤ (8.00001:ℝ) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ah 3) (by norm_num : (0:ℝ)≤8)).trans (by norm_num)
  calc
    _ ≤ 8*(1+2*δ)^3/(δ^2*t^3) := min_le_right _ _
    _ ≤ 8.00001/(δ^2*t^3) := div_le_div_of_nonneg_right numerator (by positivity)
    _ = _ := by ring

private theorem mid_high {L δ : ℝ} (lp : 0≤L) (dp : 0<δ) (ds : δ≤1e-8)
    (S : Finset ℂ) (hs : ∀ z∈S,0<z.re ∧ z.re<1 ∧ (3e12:ℝ)<z.im ∧ z.im≤(10:ℝ)^20 ∧ riemannZeta z=0) :
    (∑ z∈S,term δ L z) ≤ (2.8e-24*Real.exp (-L*0.036)+3.8e-31)/δ^2 := by
  have M := whole_moment S hs
  have R := high_raw_at_three_trillion S (fun z hz =>
    ⟨(hs z hz).1,(hs z hz).2.1,(hs z hz).2.2.1,(hs z hz).2.2.2.1.trans (by norm_num),(hs z hz).2.2.2.2⟩)
  have step (z : ℂ) (hz : z∈S) :
      term δ L z ≤ (Real.exp (-L*0.036)/δ^2)*(count z*(8.00001/z.im^3))+
        (8.00001/((3e12:ℝ)^3*0.036*δ^2))*(count z*max (z.re-0.964) 0) := by
    obtain ⟨h0,h1,hi,_,_⟩ := hs z hz
    have zp : 0<z.im := (by norm_num : (0:ℝ)<3e12).trans hi
    have nn : 0≤kernel δ z.im := le_min (by positivity) (by positivity)
    have ch := StageTwoBand.exp_chord (η:=0) (d:=0.036) (β:=z.re) lp (by norm_num) (by linarith only [h1])
    simp only [zero_add, mul_zero, sub_zero, Real.exp_zero] at ch
    rw [show (1:ℝ)-0.036=0.964 by norm_num] at ch
    have coarse : 8.00001/z.im^3 ≤ 8.00001/(3e12:ℝ)^3 := div_le_div_of_nonneg_left
      (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hi.le 3)
    have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right coarse (sq_nonneg δ))
      (show 0≤(1/0.036:ℝ)*max (z.re-0.964) 0 by positivity)
    have core : Real.exp (-L*(1-z.re))*kernel δ z.im ≤
        (Real.exp (-L*0.036)/δ^2)*(8.00001/z.im^3)+
        (8.00001/((3e12:ℝ)^3*0.036*δ^2))*max (z.re-0.964) 0 := by
      calc
        _ ≤ (Real.exp (-L*0.036)+(1/0.036:ℝ)*max (z.re-0.964) 0)*
              ((8.00001/z.im^3)/δ^2) := by
                exact mul_le_mul ch (cubic_kernel dp ds zp) nn (by positivity)
        _ = (Real.exp (-L*0.036)/δ^2)*(8.00001/z.im^3) +
              ((1/0.036:ℝ)*max (z.re-0.964) 0)*((8.00001/z.im^3)/δ^2) := by ring
        _ ≤ (Real.exp (-L*0.036)/δ^2)*(8.00001/z.im^3) +
            ((1/0.036:ℝ)*max (z.re-0.964) 0)*((8.00001/(3e12:ℝ)^3)/δ^2) := add_le_add le_rfl h2
        _ = _ := by ring
    change (count z)*Real.exp (-L*(1-z.re))*kernel δ z.im ≤ _
    calc
      _ = count z*(Real.exp (-L*(1-z.re))*kernel δ z.im) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left core (Nat.cast_nonneg (analyticOrderNatAt riemannZeta z))
      _ = _ := by ring
  have total := Finset.sum_le_sum (s:=S) step
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at total
  have raw := mul_le_mul_of_nonneg_left R (show 0≤Real.exp (-L*0.036)/δ^2 by positivity)
  have m := mul_le_mul_of_nonneg_left M (show 0≤8.00001/((3e12:ℝ)^3*0.036*δ^2) by positivity)
  calc
    _ ≤ _ := total.trans (add_le_add raw m)
    _ = (2.8e-24*Real.exp (-L*0.036)+8.00001*45000/((3e12:ℝ)^3*0.036))/δ^2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (add_le_add le_rfl
      (by norm_num : 8.00001*45000/((3e12:ℝ)^3*0.036) ≤ 3.8e-31)) (sq_nonneg δ)

private theorem very_high {L δ : ℝ} (lp : 0≤L) (dp : 0<δ) (ds : δ≤1e-8)
    (S : Finset ℂ) (hs : ∀ z∈S,0<z.re ∧ z.re<1 ∧ (10:ℝ)^20<z.im ∧ z.im≤V ∧ riemannZeta z=0) :
    (∑ z∈S,term δ L z) ≤ 5e-39/δ^2 := by
  have raw := high_raw_at_twenty S hs
  have each (z : ℂ) (hz : z∈S) : term δ L z ≤ (count z*(8.00001/z.im^3))/δ^2 := by
    have tp : 0<z.im := (by norm_num : (0:ℝ)<10^20).trans (hs z hz).2.2.1
    have e : Real.exp (-L*(1-z.re)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr lp) (sub_nonneg.mpr (hs z hz).2.1.le))
    have r := mul_le_mul e (cubic_kernel dp ds tp) (show 0≤kernel δ z.im from le_min (by positivity) (by positivity)) zero_le_one
    have b := mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) (analyticOrderNatAt riemannZeta z))
    calc
      term δ L z = count z*(Real.exp (-L*(1-z.re))*kernel δ z.im) := by unfold term; ring
      _ ≤ _ := b
      _ = _ := by ring
  have s := Finset.sum_le_sum (s:=S) each
  rw [← Finset.sum_div] at s
  exact s.trans (div_le_div_of_nonneg_right raw (sq_nonneg δ))

theorem high_positive_spectrum {L δ : ℝ} (lp : 0≤L) (dp : 0<δ) (ds : δ≤1e-8)
    (S : Finset ℂ)
    (hs : ∀ z∈S,0<z.re ∧ z.re<1 ∧ (3e12:ℝ)<z.im ∧ z.im≤V ∧ riemannZeta z=0) :
    (∑ z∈S,term δ L z) ≤ (2.8e-24*Real.exp (-L*0.036)+4e-31)/δ^2 := by
  classical
  let p (z : ℂ) := z.im ≤ (10:ℝ)^20
  have a := mid_high lp dp ds (S.filter p) (fun z hz => by
    obtain ⟨hS,hu⟩ := Finset.mem_filter.mp hz
    exact ⟨(hs z hS).1,(hs z hS).2.1,(hs z hS).2.2.1,hu,(hs z hS).2.2.2.2⟩)
  have b := very_high lp dp ds (S.filter (fun z=>¬p z)) (fun z hz => by
    obtain ⟨hS,hu⟩ := Finset.mem_filter.mp hz
    exact ⟨(hs z hS).1,(hs z hS).2.1,lt_of_not_ge hu,(hs z hS).2.2.2.1,(hs z hS).2.2.2.2⟩)
  rw [← Finset.sum_filter_add_sum_filter_not S p]
  calc
    _ ≤ _ := add_le_add a b
    _ = (2.8e-24*Real.exp (-L*0.036)+(3.8e-31+5e-39))/δ^2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (add_le_add le_rfl
      (by norm_num : (3.8e-31:ℝ)+5e-39 ≤ 4e-31)) (sq_nonneg δ)

end GoldbachFiniteSpectrum

namespace GoldbachFiniteSpectrum
open Real Finset
open Band2500 (V)
open GoldbachPsi1500

theorem critical_part {L δ H K : ℝ} (rh : RHBelow H) (S : Finset ℂ)
    (hs : ∀ z∈S, 0<z.re ∧ z.re<1 ∧ 0<z.im ∧ z.im≤H ∧ riemannZeta z=0)
    (raw : (∑ z∈S,count z*kernel δ z.im)≤K) :
    (∑ z∈S,term δ L z) ≤ K*Real.exp (-L/2) := by
  have eq : (∑ z∈S,term δ L z) = ∑ z∈S,(count z*kernel δ z.im)*Real.exp (-L/2) := by
    apply Finset.sum_congr rfl
    intro z hz
    obtain ⟨h0,h1,hi,hU,he⟩ := hs z hz
    have e := rh z h0 h1 hi hU he
    unfold term
    rw [e, show -L*(1-(1/2:ℝ))= -L/2 by ring]
    ring
  rw [eq,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right raw (Real.exp_pos _).le

private theorem raw_critical {δ : ℝ} (ds : δ≤1e-8) (S : Finset ℂ)
    (hs : ∀ z∈S, 0<z.re ∧ z.re<1 ∧ 0<z.im ∧ z.im≤3e12 ∧ riemannZeta z=0) :
    (∑ z∈S,count z*kernel δ z.im)≤7002 := by
  classical
  let p (z:ℂ) := z.im ≤ 1000
  let Sl := S.filter p
  let Sm := S.filter (fun z=>¬p z)
  have low := Band2500.positive_count (T:=1000) (by norm_num) Sl (fun z hz => by
    obtain ⟨hS,hu⟩ := Finset.mem_filter.mp hz
    exact ⟨(hs z hS).1,(hs z hS).2.1,(hs z hS).2.2.1,hu,(hs z hS).2.2.2.2⟩)
  have l1000 : Real.log 1000 ≤ 7 := by
    rw [show (1000:ℝ)=10^3 by norm_num,Real.log_pow,Real.log_ten_eq]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9,Real.log_five_lt_d9]
  have low_sum : (∑ z∈Sl,count z*kernel δ z.im)≤2000 := by
    have s := Finset.sum_le_sum (s:=Sl) (fun z hz => show count z*kernel δ z.im ≤ count z by
      obtain ⟨hS,_⟩ := Finset.mem_filter.mp hz
      obtain ⟨h0,h1,hi,_,he⟩ := hs z hS
      have four := Band2500Aux.zeta_height_gt_four h0 h1 he
      rw [abs_of_pos hi] at four
      have h : kernel δ z.im ≤ 1 := (min_le_left _ _).trans ((div_le_iff₀ hi).mpr
        (by linarith only [ds,four]))
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (analyticOrderNatAt riemannZeta z)))
    linarith only [s,low,l1000]
  have high := PsiFinishTools.middle_kernel_sum Sm (fun z hz => by
    obtain ⟨hS,hu⟩ := Finset.mem_filter.mp hz
    obtain ⟨h0,h1,_,upper,hζ⟩ := hs z hS
    exact ⟨h0,h1,lt_of_not_ge hu,upper.trans (by norm_num),hζ⟩)
  have each (z : ℂ) (hz : z∈Sm) : count z*kernel δ z.im ≤ 1.000001*(count z*Band2500.kernel z.im) := by
    obtain ⟨hS,_⟩ := Finset.mem_filter.mp hz
    obtain ⟨_,_,hi,hu,_⟩ := hs z hS
    have base : 2/z.im ≤ Band2500.kernel z.im := by
      unfold Band2500.kernel
      apply le_min
      · exact div_le_div_of_nonneg_right (by norm_num) hi.le
      · apply (div_le_div_iff₀ hi (by positivity)).mpr
        have t2 := pow_le_pow_left₀ hi.le hu 2
        have tiny : (5e-14:ℝ)^2*z.im^2 ≤ 1 :=
          (mul_le_mul_of_nonneg_left t2 (sq_nonneg (5e-14:ℝ))).trans (by norm_num)
        have sm := mul_le_mul_of_nonneg_right tiny hi.le
        calc
          _ = 2*((5e-14:ℝ)^2*z.im^2*z.im) := by ring
          _ ≤ 2*z.im := by linarith only [sm]
          _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) hi.le
    have k : kernel δ z.im ≤ 1.000001*(2/z.im) := calc
      _ ≤ 2*(1+2*δ)/z.im := min_le_left _ _
      _ ≤ (1.000001*2)/z.im := div_le_div_of_nonneg_right (by linarith only [ds]) hi.le
      _ = _ := by ring
    have w := k.trans (mul_le_mul_of_nonneg_left base (by norm_num : (0:ℝ)≤1.000001))
    exact (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℝ) (analyticOrderNatAt riemannZeta z))).trans_eq (by ring)
  have m := Finset.sum_le_sum (s:=Sm) each
  rw [← Finset.mul_sum] at m
  have split := Finset.sum_filter_add_sum_filter_not S p (fun z=>count z*kernel δ z.im)
  change (∑ z∈Sl,count z*kernel δ z.im)+(∑ z∈Sm,count z*kernel δ z.im)=_ at split
  linarith only [split,low_sum,m,high]

theorem spectrum_finite {L δ : ℝ} (lp : 0≤L) (dp : 0<δ) (ds : δ≤1e-8)
    (rh : RHBelow 3e12) (Z : Finset ℂ)
    (hZ : ∀ z, z∈Z ↔ 0<z.re ∧ z.re<1 ∧ |z.im|≤V ∧ riemannZeta z=0) :
    (∑ z∈Z,weighted δ L z) ≤
      7002*Real.exp (-L/2)+(2.8e-24*Real.exp (-L*0.036)+4e-31)/δ^2 := by
  refine fold_positive_spectrum ?_ Z hZ
  intro S hs
  classical
  let p (z:ℂ) := z.im ≤ 3e12
  have small : ∀ z∈S.filter p,0<z.re ∧ z.re<1 ∧ 0<z.im ∧ z.im≤3e12 ∧ riemannZeta z=0 := by
    intro z hz
    obtain ⟨hS,hu⟩ := Finset.mem_filter.mp hz
    exact ⟨(hs z hS).1,(hs z hS).2.1,(hs z hS).2.2.1,hu,(hs z hS).2.2.2.2⟩
  have lo := critical_part (L:=L) rh (S.filter p) small (raw_critical ds _ small)
  have hi := high_positive_spectrum lp dp ds (S.filter (fun z=>¬p z)) (fun z hz => by
    obtain ⟨hS,hu⟩ := Finset.mem_filter.mp hz
    exact ⟨(hs z hS).1,(hs z hS).2.1,lt_of_not_ge hu,(hs z hS).2.2.2.1,(hs z hS).2.2.2.2⟩)
  rw [← Finset.sum_filter_add_sum_filter_not S p]
  exact add_le_add lo hi

end GoldbachFiniteSpectrum

namespace GoldbachFiniteSpectrum

open Real Finset
open Band2500 (V)

/-- The logarithmic factor times the critical-line decay decreases on the interval. -/
private theorem critical_decay {L : ℝ} (hL : 60≤L) :
    L*Real.exp (-L/2) ≤ 60*(1e-13:ℝ) := by
  have e : Real.exp (-30:ℝ) ≤ 1e-13 := calc
    _ ≤ Real.exp (-Real.log ((10:ℝ)^13)) := by
      apply Real.exp_le_exp.mpr
      rw [Real.log_pow,Real.log_ten_eq]
      norm_num only [Nat.cast_ofNat]
      linarith only [Real.log_two_lt_d9,Real.log_five_lt_d9]
    _ = _ := by rw [Real.exp_neg,Real.exp_log (by norm_num)]; norm_num
  have comp : L ≤ 60*Real.exp ((L-60)/2) := by
    linarith only [hL,Real.add_one_le_exp ((L-60)/2)]
  calc
    _ ≤ (60*Real.exp ((L-60)/2))*Real.exp (-L/2) :=
      mul_le_mul_of_nonneg_right comp (Real.exp_pos _).le
    _ = 60*Real.exp (-30) := by rw [mul_assoc,← Real.exp_add,show (L-60)/2+ -L/2= -30 by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left e (by norm_num)

/-- Uniform envelope for the high zeros at least 0.036 to the left of 1. -/
private theorem cubic_decay {L : ℝ} (hL : 0≤L) : L^3*Real.exp (-L*0.036) ≤ 29000 := by
  have lin : L ≤ (250/3:ℝ)*Real.exp (0.012*L-1) := by
    linarith only [Real.add_one_le_exp (0.012*L-1)]
  have h3 : (20:ℝ) ≤ Real.exp 3 := calc
    _ ≤ (2.718:ℝ)^3 := by norm_num
    _ ≤ (Real.exp 1)^3 := pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 3
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have e : Real.exp (-3:ℝ) ≤ 1/20 := by
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) h3
  calc
    _ ≤ ((250/3:ℝ)*Real.exp (0.012*L-1))^3*Real.exp (-L*0.036) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL lin 3) (Real.exp_pos _).le
    _ = (250/3:ℝ)^3*Real.exp (3*(0.012*L-1) + -L*0.036) := by
      rw [Real.exp_add,show (3:ℝ)*(0.012*L-1) = (3:ℕ)*(0.012*L-1) by norm_num,
        Real.exp_nat_mul]
      ring
    _ = (250/3:ℝ)^3*Real.exp (-3) := by rw [show (3:ℝ)*(0.012*L-1) + -L*0.036= -3 by ring]
    _ ≤ (250/3:ℝ)^3*(1/20) := mul_le_mul_of_nonneg_left e (by norm_num)
    _ ≤ _ := by norm_num

/-- Finite RH at three trillion is the sole analytic hypothesis for this band. -/
theorem psi_from_finite_rh {x : ℝ} (rh : RHBelow 3e12)
    (xp : 0<x) (h60 : 60≤Real.log x) (htop : Real.log x≤1500) :
    |Chebyshev.psi x-x| ≤ 875e-9*x/Real.log x := by
  let L := Real.log x
  let δ := (5e-7:ℝ)/L
  let B := 7002*Real.exp (-L/2)+(2.8e-24*Real.exp (-L*0.036)+4e-31)/δ^2
  have lp : 0<L := (by norm_num : (0:ℝ)<60).trans_le h60
  have dp : 0<δ := div_pos (by norm_num) lp
  have ds : δ≤1e-8 := (div_le_iff₀ lp).mpr (by
    change (5e-7:ℝ)≤1e-8*Real.log x
    linarith only [h60])
  have dn : (1e-10:ℝ)≤δ := (le_div_iff₀ lp).mpr (by
    change (1e-10:ℝ)*Real.log x ≤ 5e-7
    linarith only [htop])
  have xb : (10:ℝ)^25≤x := by
    apply (Real.log_le_log_iff (by norm_num) xp).mp
    rw [Real.log_pow,Real.log_ten_eq]
    norm_num only [Nat.cast_ofNat]
    linarith only [h60,Real.log_two_lt_d9,Real.log_five_lt_d9]
  have trunc : 400/(δ*V)+9/(δ*x) ≤ 1e-14 := by
    have one := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤400)
      (by norm_num [V] : 0<(1e-10:ℝ)*V) (mul_le_mul_of_nonneg_right dn (by norm_num [V]))
    have two := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤9)
      (by norm_num : 0<(1e-10:ℝ)*10^25) (mul_le_mul dn xb (by norm_num) dp.le)
    exact (add_le_add one two).trans (by norm_num [V])
  have bound := psi_of_weighted_spectrum (δ:=δ) (B:=B) ((by norm_num : (100:ℝ)≤10^25).trans xb)
    dp ds trunc (spectrum_finite lp.le dp ds rh)
  have high : ((2.8e-24*Real.exp (-L*0.036)+4e-31)/δ^2)*L ≤ 3.302e-7 := calc
    _ = (2.8e-24*(L^3*Real.exp (-L*0.036))+4e-31*L^3)/(5e-7:ℝ)^2 := by
      dsimp only [δ]
      field_simp [lp.ne']
    _ ≤ (2.8e-24*29000+4e-31*(1500:ℝ)^3)/(5e-7:ℝ)^2 := div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left (cubic_decay lp.le) (by norm_num))
         (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lp.le htop 3) (by norm_num))) (by norm_num)
    _ ≤ _ := by norm_num
  have normalized : (B+δ+1e-14)*L ≤ 875e-9 := calc
    _ = 7002*(L*Real.exp (-L/2))+((2.8e-24*Real.exp (-L*0.036)+4e-31)/δ^2)*L+
           δ*L+1e-14*L := by dsimp only [B]; ring
    _ ≤ 7002*(60*(1e-13:ℝ))+3.302e-7+5e-7+1e-14*1500 := by
      rw [show δ*L=5e-7 from div_mul_cancel₀ _ lp.ne']
      have left := mul_le_mul_of_nonneg_left (critical_decay (L:=L) h60) (by norm_num : (0:ℝ)≤7002)
      have right := mul_le_mul_of_nonneg_left (show L≤1500 from htop) (by norm_num : (0:ℝ)≤1e-14)
      exact add_le_add (add_le_add (add_le_add left high) (le_rfl : (5e-7:ℝ)≤5e-7)) right
    _ ≤ _ := by norm_num
  exact bound.trans ((mul_le_mul_of_nonneg_right ((le_div_iff₀ lp).mpr normalized) xp.le).trans_eq (by ring))

end GoldbachFiniteSpectrum

namespace GoldbachHighDensity

open Real Finset
open Task284100d9Impl.DFloatCert
open Band2500.Cert

abbrev heightN (j : ℕ) : ℕ := 3000000000000 * 2^j
abbrev height (j : ℕ) : ℝ := heightN j
noncomputable abbrev multiplicity (z : ℂ) : ℝ := analyticOrderNatAt riemannZeta z

def gapN : Fin 6 → ℕ := ![92,85,77,65,50,33]
def lineN : Fin 6 → ℕ := ![903,910,918,930,945,962]
noncomputable def threshold (i : Fin 6) : ℝ := 1 - (gapN i:ℝ)/1000

def baseQ : ℚ := 0.0159229
def weightQ : Fin 6 → ℚ := fun i => ![58956,94546,223916,517346,1211031,7734976] i / 10000000
def capQ : Fin 6 → ℚ := ![1.97e-24,4.05e-25,6.65e-26,4.55e-27,1.80e-28,1.87e-29]
noncomputable def weight (i : Fin 6) : ℝ := weightQ i
noncomputable def cap (i : Fin 6) : ℝ := capQ i

def logDn (j : ℕ) : DF := ⟨29419+709*j,-10⟩
def logUp (j : ℕ) : DF := ⟨29420+710*j,-10⟩
def rawN (j : ℕ) : DF := ⟨100*heightN j,0⟩
def cell (i : Fin 6) (j : ℕ) : DF :=
  if j<12 then bvDensityUp (gapN i) (lineN i) 1000 (logDn (j+1)) (logUp (j+1)) (rawN (j+1))
  else rawN (j+1)

def dyadicQ (v : DF) : ℚ := (v.m:ℚ)*(2:ℚ)^v.e
def cellCost (i : Fin 6) (j : ℕ) : ℚ := dyadicQ (cell i j)*8.00001/(heightN j:ℚ)^3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps_pass (i : Fin 6) : (∑ j ∈ range 92, cellCost i j) ≤ capQ i := by
  fin_cases i <;> decide +kernel

private theorem parameters (i : Fin 6) :
    800 ≤ lineN i ∧ lineN i + gapN i < 1000 ∧ 0 ≤ weightQ i := by
  fin_cases i <;> decide +kernel

theorem real_budget :
    (baseQ:ℝ)*(2.8e-24:ℝ) + ∑ i : Fin 6, weight i*cap i ≤ 6.4e-26 := by
  have hq : baseQ*(2.8e-24:ℚ) + ∑ i : Fin 6, weightQ i*capQ i ≤ 6.4e-26 := by decide +kernel
  have h : ((baseQ*(2.8e-24:ℚ) + ∑ i : Fin 6, weightQ i*capQ i : ℚ):ℝ) ≤ ((6.4e-26:ℚ):ℝ) :=
    by exact_mod_cast hq
  push_cast at h
  exact h

private theorem hpos (n : ℕ) : 0 < height n := by
  change 0 < ((3000000000000 * 2^n : ℕ) : ℝ)
  positivity

private theorem hge (n : ℕ) : (3000000000000:ℝ) ≤ height n := by
  change (3000000000000:ℝ) ≤ ((3000000000000 * 2^n : ℕ):ℝ)
  push_cast
  linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)]

private theorem logs (n : ℕ) : (logDn n).toReal ≤ Real.log (height n) ∧
    Real.log (height n) ≤ (logUp n).toReal := by
  have hp : height n = (3*(10:ℝ)^12)*(2:ℝ)^n := by norm_num [height,heightN]
  have ld : (logDn n).toReal = 29419/1024+(n:ℝ)*(709/1024) := by
    unfold logDn DF.toReal
    push_cast
    norm_num
    ring
  have lu : (logUp n).toReal = 29420/1024+(n:ℝ)*(710/1024) := by
    unfold logUp DF.toReal
    push_cast
    norm_num
    ring
  rw [ld,lu,hp,Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_ten_eq]
  norm_num only [Nat.cast_ofNat]
  have k0 := mul_le_mul_of_nonneg_left
    (show (709/1024:ℝ) ≤ Real.log 2 by linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) n)
  have k1 := mul_le_mul_of_nonneg_left
    (show Real.log 2 ≤ (710/1024:ℝ) by linarith only [Real.log_two_lt_d9]) (Nat.cast_nonneg (α:=ℝ) n)
  constructor
  · linarith only [k0,Real.log_three_gt_d9,Real.log_two_gt_d9,Real.log_five_gt_d9]
  · linarith only [k1,Real.log_three_lt_d9,Real.log_two_lt_d9,Real.log_five_lt_d9]

private theorem cell_mass (i : Fin 6) (j : ℕ) (hj : j<92) (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0<z.re ∧ z.re<1 ∧ height j<z.im ∧ z.im≤height (j+1) ∧
      riemannZeta z=0 ∧ threshold i≤z.re) :
    (∑ z ∈ S, multiplicity z) ≤ (cell i j).toReal := by
  have count := Band2500.positive_count (T:=height (j+1)) ((by norm_num : (1000:ℝ)≤3000000000000).trans (hge _))
    S (fun z hz => by
      obtain ⟨h0,h1,hl,hu,he,_⟩ := hs z hz
      exact ⟨h0,h1,(hpos j).trans hl,hu,he⟩)
  have lim := (logs (j+1)).2
  have nd : ((j+1 : ℕ):ℝ) ≤ 92 := by exact_mod_cast (Nat.succ_le_of_lt hj)
  have lt100 : Real.log (height (j+1)) ≤ 100 := by
    apply lim.trans
    unfold logUp DF.toReal
    push_cast at nd ⊢
    norm_num
    linarith only [nd]
  have tot : (∑ z ∈ S, multiplicity z) ≤ (rawN (j+1)).toReal := by
    calc
      _ ≤ 0.22*height (j+1)*Real.log (height (j+1)) := count
      _ ≤ 0.22*height (j+1)*100 := mul_le_mul_of_nonneg_left lt100 (by positivity)
      _ ≤ 100*height (j+1) := by linarith only [hpos (j+1)]
      _ = _ := by simp [rawN,DF.toReal]
  by_cases active : j<12
  · rw [cell, ite_eq_left active]
    apply bvDensityUp_sound ((by norm_num : (10^5:ℝ)<3000000000000).trans_le (hge _))
      (logs _).1 (logs _).2 (by decide) _ (parameters i).2.1 _ tot
    · have l : (800:ℝ) ≤ (lineN i:ℝ) := by exact_mod_cast (parameters i).1
      push_cast
      linarith only [l]
    · intro z hz
      obtain ⟨_,h1,hl,hu,he,hsig⟩ := hs z hz
      have hi := (hpos j).trans hl
      rw [abs_of_pos hi]
      exact ⟨hsig,h1,((by norm_num : (10^5:ℝ)≤3000000000000).trans (hge j)).trans hl.le,hu,he⟩
  · simpa only [cell, ite_eq_right active] using tot

private theorem find_dyad {t : ℝ} (ht : height 0<t) (n : ℕ) (hu : t≤height n) :
    ∃ j<n, height j<t ∧ t≤height (j+1) := by
  induction n with
  | zero => exact ((not_lt_of_ge hu) ht).elim
  | succ n ih =>
    by_cases h : t ≤ height n
    · obtain ⟨j,hj,hl,hb⟩ := ih h
      exact ⟨j,by omega,hl,hb⟩
    · exact ⟨n,by omega,lt_of_not_ge h,hu⟩

private theorem dyadic_cast (v : DF) : (dyadicQ v : ℝ) = v.toReal := by
  unfold dyadicQ DF.toReal
  push_cast
  rfl

theorem weighted_cap (i : Fin 6) (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0<z.re ∧ z.re<1 ∧ (3e12:ℝ)<z.im ∧ z.im≤(10:ℝ)^40 ∧
      riemannZeta z=0 ∧ threshold i≤z.re) :
    (∑ z ∈ S, multiplicity z*(8.00001/z.im^3)) ≤ cap i := by
  classical
  let B (j : ℕ) (z : ℂ) := height j<z.im ∧ z.im≤height (j+1)
  let w (z : ℂ) := multiplicity z*(8.00001/z.im^3)
  have shell (j : ℕ) (hj : j∈range 92) :
      (∑ z ∈ S.filter (B j), w z) ≤ (cellCost i j:ℝ) := by
    have cnt := cell_mass i j (mem_range.mp hj) (S.filter (B j)) (fun z hz => by
      obtain ⟨hm,hl,hu⟩ := mem_filter.mp hz
      obtain ⟨h0,h1,_,_,he,hsig⟩ := hs z hm
      exact ⟨h0,h1,hl,hu,he,hsig⟩)
    have hw := sum_le_sum (s:=S.filter (B j)) (fun z hz => by
      have h := (mem_filter.mp hz).2.1
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤8.00001) (pow_pos (hpos j) 3)
          (pow_le_pow_left₀ (hpos j).le h.le 3)) (Nat.cast_nonneg (analyticOrderNatAt riemannZeta z) : (0:ℝ)≤_))
    rw [← sum_mul] at hw
    calc
      _ ≤ (∑ z ∈ S.filter (B j), multiplicity z)*(8.00001/(height j)^3) := hw
      _ ≤ (cell i j).toReal*(8.00001/(height j)^3) :=
        mul_le_mul_of_nonneg_right cnt (div_nonneg (by norm_num) (pow_pos (hpos j) 3).le)
      _ = _ := by
        unfold cellCost
        push_cast
        rw [dyadic_cast]
        ring
  have cover : (∑ z ∈ S,w z) ≤ ∑ j ∈ range 92, ∑ z ∈ S.filter (B j),w z := by
    calc
      _ ≤ ∑ z ∈ S, ∑ j ∈ range 92, if B j z then w z else 0 := by
        apply sum_le_sum
        intro z hz
        obtain ⟨j,hj,hl,hu⟩ := find_dyad (t:=z.im) ((by norm_num [height,heightN] : height 0 = (3e12:ℝ)).trans_lt (hs z hz).2.2.1) 92
          ((hs z hz).2.2.2.1.trans (by norm_num [height,heightN]))
        have hB : B j z := ⟨hl,hu⟩
        calc
          w z = (if B j z then w z else 0) := by rw [ite_eq_left hB]
          _ ≤ _ := single_le_sum (f:=fun j => if B j z then w z else 0)
            (fun j _ => by
              split_ifs
              · dsimp [w,multiplicity]
                have hp : 0≤z.im := (by norm_num : (0:ℝ)≤3e12).trans (hs z hz).2.2.1.le
                positivity
              · exact le_rfl) (mem_range.mpr hj)
      _ = _ := by rw [sum_comm]; simp only [sum_filter]
  have cap' : (∑ j ∈ range 92, (cellCost i j:ℝ)) ≤ cap i := by
    have q : ((∑ j ∈ range 92, cellCost i j : ℚ):ℝ) ≤ (capQ i:ℝ) :=
      by exact_mod_cast caps_pass i
    push_cast at q
    exact q
  exact cover.trans ((sum_le_sum shell).trans cap')

def beforeQ : Fin 7 → ℚ := ![0,0.908,0.915,0.923,0.935,0.950,0.967]
def afterQ : Fin 7 → ℚ := ![0.908,0.915,0.923,0.935,0.950,0.967,1]

private theorem enclosure (b : ℝ) (hb : 0≤b) (hb' : b≤1) :
    ∃ j : Fin 7, (beforeQ j:ℝ) ≤ b ∧ b ≤ (afterQ j:ℝ) := by
  by_cases h0 : b ≤ (afterQ 0:ℝ)
  · exact ⟨0,by simpa [beforeQ] using hb,h0⟩
  by_cases h1 : b ≤ (afterQ 1:ℝ)
  · exact ⟨1,le_of_not_ge h0,h1⟩
  by_cases h2 : b ≤ (afterQ 2:ℝ)
  · exact ⟨2,le_of_not_ge h1,h2⟩
  by_cases h3 : b ≤ (afterQ 3:ℝ)
  · exact ⟨3,le_of_not_ge h2,h3⟩
  by_cases h4 : b ≤ (afterQ 4:ℝ)
  · exact ⟨4,le_of_not_ge h3,h4⟩
  by_cases h5 : b ≤ (afterQ 5:ℝ)
  · exact ⟨5,le_of_not_ge h4,h5⟩
  exact ⟨6,le_of_not_ge h5,by simpa [afterQ] using hb'⟩

private theorem cut_before (i : Fin 6) (j : Fin 7) (h : i.val<j.val) :
    threshold i ≤ (beforeQ j:ℝ) := by
  have checked : ∀ k : Fin 6, ∀ l : Fin 7, k.val < l.val →
      1 - (gapN k:ℚ)/1000 ≤ beforeQ l := by decide +kernel
  have result : ((1-(gapN i:ℚ)/1000 : ℚ):ℝ) ≤ (beforeQ j:ℝ) :=
    by exact_mod_cast checked i j h
  push_cast at result
  exact result

private theorem bands_valid (j : Fin 7) :
    -45*(1-afterQ j) < radix ∧ expHi (-45*(1-afterQ j)) ≤
      baseQ + ∑ i : Fin 6, if i.val<j.val then weightQ i else 0 := by
  fin_cases j <;> decide +kernel

theorem point {L b : ℝ} (hL : 45≤L) (h0 : 0≤b) (h1 : b≤1) :
    Real.exp (-L*(1-b)) ≤ (baseQ:ℝ) + ∑ i : Fin 6, if threshold i≤b then weight i else 0 := by
  obtain ⟨j,hl,hu⟩ := enclosure b h0 h1
  have hh := le_expHi (-45*(1-afterQ j)) (bands_valid j).1
  have hn : (expHi (-45*(1-afterQ j)):ℝ) ≤
      ((baseQ + ∑ i : Fin 6, if i.val<j.val then weightQ i else 0 : ℚ):ℝ) :=
    by exact_mod_cast (bands_valid j).2
  push_cast at hh hn
  have comp : -L*(1-b) ≤ -45*(1-(afterQ j:ℝ)) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr h1),hu]
  apply ((Real.exp_le_exp.mpr comp).trans (hh.trans hn)).trans
  apply add_le_add le_rfl
  apply sum_le_sum
  intro i _
  by_cases hi : i.val<j.val
  · simp [hi,(cut_before i j hi).trans hl,weight]
  · simp only [ite_eq_right hi]
    split_ifs
    · change (0:ℝ) ≤ (weightQ i:ℝ)
      exact_mod_cast (parameters i).2.2
    · exact le_rfl

/-- Positive ordinates above the checked height. The premise about the total
undamped weight can be supplied separately by the zero-count theorem. -/
theorem high_tail {L : ℝ} (hL : 45≤L) (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0<z.re ∧ z.re<1 ∧ (3e12:ℝ)<z.im ∧ z.im≤(10:ℝ)^40 ∧ riemannZeta z=0)
    (raw : (∑ z ∈ S, multiplicity z*(8.00001/z.im^3)) ≤ 2.8e-24) :
    (∑ z ∈ S, multiplicity z*Real.exp (-L*(1-z.re))*(8.00001/z.im^3)) ≤ 6.4e-26 := by
  classical
  let mass (z : ℂ) := multiplicity z*Real.exp (-L*(1-z.re))*(8.00001/z.im^3)
  let w (z : ℂ) := multiplicity z*(8.00001/z.im^3)
  let P (i : Fin 6) (z : ℂ) := threshold i ≤ z.re
  have wz (z : ℂ) (hz : z∈S) : 0 ≤ w z := by
    have hi : 0≤z.im := (by norm_num : (0:ℝ)≤3e12).trans (hs z hz).2.2.1.le
    dsimp [w,multiplicity]
    positivity
  have h := GoldbachPsi1500.PsiFinishTools.weighted_prefix_bound S (univ : Finset (Fin 6))
    mass w w (baseQ:ℝ) weight cap P (by norm_num [baseQ])
    (fun i _ => by
      change (0:ℝ) ≤ (weightQ i:ℝ)
      exact_mod_cast (parameters i).2.2)
    (fun z hz => by
      obtain ⟨l,u,_,_,_⟩ := hs z hz
      have eq := mul_le_mul_of_nonneg_right (point hL l.le u.le) (wz z hz)
      dsimp only [mass,w,P] at *
      linarith only [eq])
    raw (fun i _ => weighted_cap i (S.filter (P i)) (fun z hz => by
      obtain ⟨hS,hP⟩ := mem_filter.mp hz
      obtain ⟨l,u,lo,hi,he⟩ := hs z hS
      exact ⟨l,u,lo,hi,he,hP⟩))
  exact h.trans real_budget

theorem high_tail_A {L : ℝ} (hL : 45≤L) (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0<z.re ∧ z.re<1 ∧ (3e12:ℝ)<z.im ∧ z.im≤(10:ℝ)^40 ∧ riemannZeta z=0)
    (raw : (∑ z ∈ S, multiplicity z*(8.00001/z.im^3)) ≤ 2.8e-24) :
    (∑ z ∈ S, multiplicity z*Real.exp (-L*(1-z.re))*
      (8*(1+2*(4e-9:ℝ))^3/z.im^3)) ≤ 6.4e-26 := by
  apply (sum_le_sum (s:=S) (fun z hz => ?_)).trans (high_tail hL S hs raw)
  have hi : 0≤z.im := (by norm_num : (0:ℝ)≤3e12).trans (hs z hz).2.2.1.le
  apply mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hi 3))
  exact mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le

end GoldbachHighDensity

namespace Goldbach9c7eSmallBand

open Real Finset
open Band2500 (V)
open GoldbachFiniteSpectrum (RHBelow term weighted kernel)

private theorem low_sum {L : ℝ} (rh : RHBelow (3e12:ℝ)) (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im ≤ 3e12 ∧ riemannZeta z = 0) :
    (∑ z ∈ S, term (4e-9) L z) ≤ 63*Real.exp (-L/2) := by
  have h := Goldbach9c7eCritical.critical_kernel_sum S (fun z hz => by
    obtain ⟨a,b,t,cut,zero⟩ := hs z hz
    have ht := Band2500Aux.zeta_height_gt_four a b zero
    rw [abs_of_pos t] at ht
    exact ⟨a,b,ht,cut,zero⟩)
  change (∑ z ∈ S, (analyticOrderNatAt riemannZeta z:ℝ)*kernel (4e-9) z.im) ≤ 63 at h
  have hterm (z : ℂ) (hz : z ∈ S) :
      term (4e-9) L z = ((analyticOrderNatAt riemannZeta z:ℝ)*kernel (4e-9) z.im)*Real.exp (-L/2) := by
    obtain ⟨a,b,t,cut,zero⟩ := hs z hz
    unfold GoldbachFiniteSpectrum.term
    rw [rh z a b t cut zero,show -L*(1-1/2) = -L/2 by ring]
    ring
  calc
    _ = (∑ z ∈ S,(analyticOrderNatAt riemannZeta z:ℝ)*kernel (4e-9) z.im)*Real.exp (-L/2) := by
      rw [sum_mul]
      exact sum_congr rfl hterm
    _ ≤ _ := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

def HighFrequencyBound : Prop :=
  ∀ (L : ℝ), 45 ≤ L → ∀ S : Finset ℂ,
    (∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ 3e12 < z.im ∧ z.im ≤ V ∧ riemannZeta z=0) →
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z:ℝ)*Real.exp (-L*(1-z.re))*
      (8*(1+2*(4e-9:ℝ))^3/z.im^3)) ≤ 6.4e-26

private theorem high_sum {L : ℝ} (hL : 45 ≤ L) (hi : HighFrequencyBound) (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ 3e12 < z.im ∧ z.im ≤ V ∧ riemannZeta z = 0) :
    (∑ z ∈ S, term (4e-9) L z) ≤ 4e-9 := by
  have out := hi L hL S hs
  let f (z : ℂ) := (analyticOrderNatAt riemannZeta z:ℝ)*Real.exp (-L*(1-z.re))*
      (8*(1+2*(4e-9:ℝ))^3/z.im^3)
  have pt (z : ℂ) : term (4e-9) L z ≤ f z / (4e-9:ℝ)^2 := by
    unfold GoldbachFiniteSpectrum.term
    apply (mul_le_mul_of_nonneg_left (min_le_right _ _)
      (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)).trans_eq
    dsimp only [f]
    ring
  calc
    _ ≤ ∑ z ∈ S, f z/(4e-9:ℝ)^2 := sum_le_sum (fun z _ => pt z)
    _ = (∑ z ∈ S, f z)/(4e-9:ℝ)^2 := (sum_div ..).symm
    _ ≤ (6.4e-26:ℝ)/(4e-9:ℝ)^2 := div_le_div_of_nonneg_right out (by norm_num)
    _ = 4e-9 := by norm_num

private theorem positive_sum {L : ℝ} (hL : 45 ≤ L) (rh : RHBelow (3e12:ℝ))
    (hi : HighFrequencyBound) (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im ≤ V ∧ riemannZeta z=0) :
    (∑ z ∈ S, term (4e-9) L z) ≤ 63*Real.exp (-L/2)+4e-9 := by
  classical
  let P (z : ℂ) := z.im ≤ (3e12:ℝ)
  have low := low_sum (L:=L) rh (S.filter P) (fun z hz => by
    obtain ⟨hS,cap⟩ := mem_filter.mp hz
    obtain ⟨a,b,t,_,zero⟩ := hs z hS
    exact ⟨a,b,t,cap,zero⟩)
  have upper := high_sum hL hi (S.filter (fun z => ¬ P z)) (fun z hz => by
    obtain ⟨hS,cap⟩ := mem_filter.mp hz
    obtain ⟨a,b,_,t,zero⟩ := hs z hS
    exact ⟨a,b,lt_of_not_ge cap,t,zero⟩)
  rw [← Finset.sum_filter_add_sum_filter_not S P (term (4e-9) L)]
  exact add_le_add low upper

private theorem exp_upper {q b : ℚ} (hq : q < Band2500.Cert.radix)
    (hb : Band2500.Cert.expHi q ≤ b) : Real.exp (q:ℝ) ≤ (b:ℝ) :=
  (Band2500.Cert.le_expHi q hq).trans (by exact_mod_cast hb)

private theorem normalized_budget {L : ℝ} (hL : 45 ≤ L) (hU : L ≤ 60) :
    ((63*Real.exp (-L/2)+4e-9)+4e-9+8e-11)*L ≤ 875e-9 := by
  have step (c b : ℝ) (h : Real.exp (-L/2) ≤ c) (hb : L ≤ b) (hc : 0 ≤ c)
      (hd : ((63*c+4e-9)+4e-9+8e-11)*b ≤ 875e-9) :
      ((63*Real.exp (-L/2)+4e-9)+4e-9+8e-11)*L ≤ 875e-9 :=
    (mul_le_mul (by linarith only [h]) hb (by linarith only [hL]) (by linarith only [hc])).trans hd
  by_cases a : L ≤ 46
  · have e := exp_upper (q:= -22.5) (b:=1.693e-10) (by decide +kernel) (by decide +kernel)
    push_cast at e
    exact step _ _ ((Real.exp_le_exp.mpr (show -L/2 ≤ -(22.5:ℝ) by linarith only [hL])).trans e)
      a (by norm_num) (by norm_num)
  by_cases b : L ≤ 50
  · have e := exp_upper (q:= -23) (b:=1.027e-10) (by decide +kernel) (by decide +kernel)
    push_cast at e
    exact step _ _ ((Real.exp_le_exp.mpr (show -L/2 ≤ -(23:ℝ) by linarith only [a])).trans e)
      b (by norm_num) (by norm_num)
  have e := exp_upper (q:= -25) (b:=1.39e-11) (by decide +kernel) (by decide +kernel)
  push_cast at e
  exact step _ _ ((Real.exp_le_exp.mpr (show -L/2 ≤ -(25:ℝ) by linarith only [b])).trans e)
    hU (by norm_num) (by norm_num)

theorem psi_of_finite_and_tail {x : ℝ} (xp : 0 < x) (hL : 45 ≤ Real.log x) (hU : Real.log x ≤ 60)
    (rh : RHBelow (3e12:ℝ)) (hi : HighFrequencyBound) :
    |Chebyshev.psi x-x| ≤ 875e-9*x/Real.log x := by
  have xb : (3e19:ℝ) ≤ x := by
    have q : (3e19:ℚ) ≤ Band2500.Cert.expLo 45 := by decide +kernel
    have c := (Rat.cast_le.mpr q : ((3e19:ℚ):ℝ) ≤ (Band2500.Cert.expLo 45:ℝ))
    push_cast at c
    have e := Band2500.Cert.expLo_le 45
    push_cast at e
    exact c.trans ((e.trans (Real.exp_le_exp.mpr hL)).trans_eq (Real.exp_log xp))
  have cost : 400/((4e-9:ℝ)*V)+9/((4e-9:ℝ)*x) ≤ 8e-11 := by
    have q := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 9)
      (by norm_num : (0:ℝ) < 4e-9*3e19) (mul_le_mul_of_nonneg_left xb (by norm_num : (0:ℝ) ≤ 4e-9))
    dsimp only [Band2500.V]
    exact (add_le_add (le_refl _) q).trans (by norm_num)
  have h := GoldbachFiniteSpectrum.psi_of_weighted_spectrum
    ((by norm_num : (100:ℝ) ≤ 3e19).trans xb) (by norm_num : (0:ℝ) < 4e-9) (by norm_num)
    cost (GoldbachFiniteSpectrum.fold_positive_spectrum (positive_sum hL rh hi))
  let E := ((63*Real.exp (-Real.log x/2)+4e-9)+4e-9+8e-11)
  have lp : 0 < Real.log x := (by norm_num : (0:ℝ)<45).trans_le hL
  have ec : E ≤ 875e-9/Real.log x := (le_div_iff₀ lp).2 (normalized_budget hL hU)
  exact h.trans ((mul_le_mul_of_nonneg_right ec xp.le).trans_eq (by ring))

end Goldbach9c7eSmallBand

namespace Goldbach9c7eSmallBand

open Real Finset

theorem proven_high_frequency : HighFrequencyBound := by
  intro L hL S hs
  exact GoldbachHighDensity.high_tail_A hL S hs
    (GoldbachFiniteSpectrum.high_raw_at_three_trillion S hs)

/-- Assuming the finite-height critical-line property alone, the
entire middle band and the upper endpoint follow. -/
theorem psi_from_rh_45_to_1500 {x : ℝ} (rh : GoldbachFiniteSpectrum.RHBelow (3e12:ℝ))
    (xp : 0 < x) (h45 : 45 ≤ Real.log x) (h1500 : Real.log x ≤ 1500) :
    |Chebyshev.psi x-x| ≤ 875e-9*x/Real.log x := by
  by_cases h60 : 60 ≤ Real.log x
  · exact GoldbachFiniteSpectrum.psi_from_finite_rh rh xp h60 h1500
  · exact psi_of_finite_and_tail xp h45 (le_of_not_ge h60) rh proven_high_frequency

end Goldbach9c7eSmallBand

namespace GoldbachLeftTrace

open Complex Real Finset Taskecd192f9Impl Taskecd192f9Impl.ZfrModA

private noncomputable def w (z : ℂ) : ℝ :=
  (analyticOrderNatAt SlimBase.XiDef.riemannXi z : ℝ)/(1+z.im^2)

private noncomputable def f (z : XiZero) : ℝ :=
  ((analyticOrderNatAt SlimBase.XiDef.riemannXi z : ℂ) *
    (1/(1-(z:ℂ)) + 1/(z:ℂ))).re

private theorem trace_total : HasSum f (2*SlimBase.SchoenfeldRH.xiConst) := by
  have h1 := SlimBase.SchoenfeldRH.hasSum_hadamard_riemannXi (s := 1) (by
    have h := SlimBase.XiDef.riemannXi_one_sub 0
    rw [sub_zero,SlimBase.XiDef.riemannXi_zero] at h
    rw [h]
    norm_num)
  rw [SlimBase.SchoenfeldRH.deriv_div_riemannXi_one] at h1
  have h2 := Complex.hasSum_re h1
  have hv : ((SlimBase.SchoenfeldRH.xiConst:ℂ)+(SlimBase.SchoenfeldRH.xiConst:ℂ)).re =
      2*SlimBase.SchoenfeldRH.xiConst := by simp; ring
  rwa [hv] at h2

private theorem lower_trace (z : XiZero) : w z.val ≤ f z := by
  obtain ⟨h0,h1⟩ := SlimBase.SchoenfeldRH.riemannXi_zero_re_mem z.2
  have hd1 : (1-z.1.re)^2+z.1.im^2 ≤ 1+z.1.im^2 := by nlinarith only [h0,h1]
  have hd2 : z.1.re^2+z.1.im^2 ≤ 1+z.1.im^2 := by nlinarith only [h0,h1]
  have p1 : 0 < (1-z.1.re)^2 + z.1.im^2 := by nlinarith only [h0,h1,sq_nonneg z.1.im]
  have p2 : 0 < z.1.re^2+z.1.im^2 := by nlinarith only [h0,sq_nonneg z.1.im]
  have h := add_le_add (div_le_div_of_nonneg_left (sub_nonneg.mpr h1.le) p1 hd1)
    (div_le_div_of_nonneg_left h0.le p2 hd2)
  rw [← add_div,sub_add_cancel] at h
  unfold f w
  rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.add_re, re_one_div_eq, re_one_div_eq]
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,zero_sub,neg_sq]
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left h
    (Nat.cast_nonneg (analyticOrderNatAt SlimBase.XiDef.riemannXi z) : (0:ℝ) ≤ _)

private theorem w_nn (z : ℂ) : 0 ≤ w z := by unfold w; positivity

private theorem positive_trace (S : Finset ℂ)
    (pos : ∀ z ∈ S, 0 < z.im)
    (root : ∀ z ∈ S, SlimBase.XiDef.riemannXi z = 0) :
    (∑ z ∈ S, w z) ≤ 1/40 := by
  classical
  let C := S ∪ S.image (starRingEnd ℂ)
  have hzC (z : ℂ) (hz : z ∈ C) : SlimBase.XiDef.riemannXi z = 0 := by
    obtain h | h := Finset.mem_union.mp hz
    · exact root z h
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
      rw [riemannXi_conj,root u hu,map_zero]
  let emb : {z // z ∈ C} ↪ XiZero :=
    ⟨fun z => ⟨z.val,hzC z.val z.2⟩, fun a b h => Subtype.ext (congrArg (fun z : XiZero => z.val) h)⟩
  have zsum := trace_total.summable.sum_le_tsum (C.attach.map emb)
    (fun z _ => (w_nn z.val).trans (lower_trace z))
  rw [trace_total.tsum_eq, Finset.sum_map] at zsum
  have lower := Finset.sum_le_sum (s := C.attach) (fun z _ => lower_trace (emb z))
  have csum : (∑ z ∈ C, w z) ≤ 2*SlimBase.SchoenfeldRH.xiConst := by
    have h := lower.trans zsum
    change (∑ z ∈ C.attach, w z.val) ≤ _ at h
    rwa [Finset.sum_attach] at h
  have dis : Disjoint S (S.image (starRingEnd ℂ)) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz'
    have a := pos _ hz
    have b := pos u hu
    rw [Complex.conj_im] at a
    linarith only [a,b]
  have pair : (∑ z ∈ S.image (starRingEnd ℂ), w z) = ∑ z ∈ S,w z := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro z _
      unfold w
      rw [analyticOrderNatAt_riemannXi_conj,Complex.conj_im,neg_sq]
    · intro a _ b _ h
      simpa using congrArg (starRingEnd ℂ) h
  dsimp only [C] at csum
  rw [Finset.sum_union dis,pair] at csum
  linarith only [csum,SlimBase.SchoenfeldRH.two_mul_xiConst_lt]

theorem inverse_square_sum (S : Finset ℂ)
    (hS : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ riemannZeta z = 0) :
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ)/z.im^2) ≤ 0.0257 := by
  let root (z : ℂ) (h : z ∈ S) :=
    riemannXi_eq_zero_of_riemannZeta_eq_zero (hS z h).1 (hS z h).2.1 (hS z h).2.2.2
  have h := positive_trace S (fun z hz => (hS z hz).2.2.1) root
  have each (z : ℂ) (hz : z ∈ S) :
      (analyticOrderNatAt riemannZeta z : ℝ)/z.im^2 ≤ 1.027*w z := by
    obtain ⟨h0,h1,hip,_⟩ := hS z hz
    have hh := zeta_zero_im_ge (root z hz)
    rw [abs_of_pos hip] at hh
    have hh' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 31/5) hh 2
    have r : 1/z.im^2 ≤ 1.027/(1+z.im^2) := by
      apply (div_le_div_iff₀ (sq_pos_of_pos hip) (by positivity : 0 < 1+z.im^2)).mpr
      nlinarith only [hh']
    rw [SlimBase.ZetaCaseQ1.analyticOrderNatAt_riemannZeta_eq_riemannXi h0 h1]
    unfold w
    have n := Nat.cast_nonneg (analyticOrderNatAt SlimBase.XiDef.riemannXi z) (α := ℝ)
    calc
      _ = (analyticOrderNatAt SlimBase.XiDef.riemannXi z : ℝ)*(1/z.im^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left r n
      _ = _ := by ring
  have total := Finset.sum_le_sum (s := S) each
  rw [← Finset.mul_sum] at total
  linarith only [total,h]

end GoldbachLeftTrace


namespace GoldbachLeftReciprocal

open Real Finset Set MeasureTheory
open scoped Interval

private theorem integralReady {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (m : ℝ) :
    IntervalIntegrable (fun t : ℝ => m/t^2) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply continuousOn_const.div (continuous_id.pow 2).continuousOn
  intro t ht
  rw [Set.uIcc_of_le hab] at ht
  exact pow_ne_zero _ (ha.trans_le ht.1).ne'

private theorem integralInvSquare {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (m : ℝ) :
    (∫ t in a..b, m/t^2) = -m/b-(-m/a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => -m/t)
    (fun t ht => ?_) (integralReady ha hab m)
  rw [uIcc_of_le hab] at ht
  have ne := (ha.trans_le ht.1).ne'
  have hd := (hasDerivAt_const t (-m)).div (hasDerivAt_id' t) ne
  convert hd using 1
  ring

/-- An Abel bound for a finite multiset, allowing equality at each endpoint. -/
theorem reciprocal_le_of_counts {ι : Type*} (S : Finset ι) (y m : ι → ℝ)
    {A T : ℝ} (ha : 0 < A) (hab : A ≤ T) (Y : ∀ i ∈ S, y i ∈ Icc A T)
    (hn : ∀ i ∈ S, 0 ≤ m i)
    (R : ℝ → ℝ) (hR : IntervalIntegrable (fun t : ℝ => R t/t^2) volume A T)
    (cap : ∀ u ∈ Icc A T, (∑ i ∈ S.filter (fun i => y i ≤ u), m i) ≤ R u) :
    (∑ i ∈ S, m i/y i) ≤ R T/T + ∫ t in A..T, R t/t^2 := by
  classical
  let v (i : ι) (t : ℝ) := (m i)/t^2 -
    (Set.Iic (y i)).indicator (fun t : ℝ => m i/t^2) t
  have indI (i : ι) : IntervalIntegrable
      ((Set.Iic (y i)).indicator (fun t : ℝ => m i/t^2)) volume A T := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 (integralReady ha hab (m i))).indicator
      measurableSet_Iic
  have vi (i : ι) : IntervalIntegrable (v i) volume A T :=
    (integralReady ha hab (m i)).sub (indI i)
  have single (i : ι) (hi : i ∈ S) :
      m i/y i = m i/T + ∫ t in A..T, v i t := by
    have eqIndicator : (∫ t in A..T, (Set.Iic (y i)).indicator (fun s : ℝ => m i/s^2) t) =
        ∫ t in A..(y i), m i/t^2 :=
      intervalIntegral.integral_indicator (μ := volume) (f := fun s : ℝ => m i/s^2) (Y i hi)
    dsimp only [v]
    rw [intervalIntegral.integral_sub (integralReady ha hab _) (indI i),
      eqIndicator, integralInvSquare ha hab,
      integralInvSquare ha (Y i hi).1]
    ring
  have allI : IntervalIntegrable (fun t => ∑ i ∈ S, v i t) volume A T := by
    have eqv : (fun t => ∑ i ∈ S, v i t) = ∑ i ∈ S, v i := by
      funext t
      rw [Finset.sum_apply]
    rw [eqv]
    exact IntervalIntegrable.sum S (fun i _ => vi i)
  have pc (t : ℝ) (ht : t ∈ Icc A T) : (∑ i ∈ S, v i t) ≤ R t / t^2 := by
    have htp := ha.trans_le ht.1
    calc
      _ ≤ ∑ i ∈ S, (if y i ≤ t then m i else 0)/t^2 := by
        apply Finset.sum_le_sum
        intro i hi
        unfold v
        by_cases h : t ≤ y i
        · rw [Set.indicator_of_mem (show t ∈ Iic (y i) from h), sub_self]
          split_ifs <;> positivity [hn i hi]
        · rw [Set.indicator_of_notMem (show t ∉ Iic (y i) from h), sub_zero,
            ite_eq_left (le_of_not_ge h)]
      _ = (∑ i ∈ S.filter (fun i => y i ≤ t), m i) / t^2 := by
        rw [Finset.sum_filter, Finset.sum_div]
      _ ≤ _ := div_le_div_of_nonneg_right (cap t ht) (sq_nonneg t)
  have finalCap := cap T ⟨hab,le_rfl⟩
  rw [Finset.filter_eq_self.mpr (fun i hi => (Y i hi).2)] at finalCap
  calc
    _ = ∑ i ∈ S, (m i/T + ∫ t in A..T, v i t) := Finset.sum_congr rfl single
    _ = (∑ i ∈ S, m i)/T + ∫ t in A..T, ∑ i ∈ S, v i t := by
      rw [Finset.sum_add_distrib, Finset.sum_div, intervalIntegral.integral_finsetSum (fun i _ => vi i)]
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right finalCap (ha.trans_le hab).le)
      (intervalIntegral.integral_mono_on hab allI hR pc)


noncomputable def logScaled (t : ℝ) := Real.log t - Real.log (2*Real.pi)
noncomputable def mainReciprocal (t : ℝ) := (logScaled t)^2/(4*Real.pi)
noncomputable def countUpper (t : ℝ) :=
  t/(2*Real.pi)*(logScaled t-1) + 7/8 + (1/5)*Real.log t + 5
private noncomputable def primitive (t : ℝ) :=
  mainReciprocal t - logScaled t/(2*Real.pi) - ((1/5)*(Real.log t+1)+(7/8+5))/t

private theorem primitive_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt primitive (countUpper t/t^2) t := by
  have l := (Real.hasDerivAt_log ht.ne').sub_const (Real.log (2*Real.pi))
  have p := ((l.pow 2).div_const (4*Real.pi)).sub (l.div_const (2*Real.pi))
  have b := ((((Real.hasDerivAt_log ht.ne').add_const 1).const_mul (1/5:ℝ)).add_const (7/8+5:ℝ)).div
    (hasDerivAt_id' t) ht.ne'
  have both := p.sub b
  convert both using 1
  · funext x
    rfl
  · dsimp [countUpper,logScaled]
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [ht.ne',Real.pi_ne_zero]
    ring

private theorem countInt {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => countUpper t/t^2) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  rw [uIcc_of_le hab] at hx
  have xp := ha.trans_le hx.1
  apply ContinuousAt.continuousWithinAt
  unfold countUpper logScaled
  fun_prop (disch := positivity)

private theorem upper_primitive_identity {T : ℝ} (hp : 0 < T) :
    countUpper T/T + primitive T =
      mainReciprocal T - 1/(2*Real.pi) - (1/5)/T := by
  unfold countUpper primitive
  field_simp [hp.ne',Real.pi_ne_zero]
  ring

private theorem base_error :
    -(1 / (2*Real.pi)) - primitive (31/5) ≤ 0.89 := by
  have lg : Real.log (31/5 : ℝ) ≤ 2.082 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 31/5) (by norm_num : (31/5:ℝ) ≤ 2^3)
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,Real.log_two_lt_d9]
  have ls : logScaled (31/5) ≤ 0 := sub_nonpos.mpr
    (Real.log_le_log (by norm_num) (by linarith only [Real.pi_gt_d2]))
  have plus : 0 ≤ mainReciprocal (31/5) := by unfold mainReciprocal; positivity
  have ratPi : (1/6.3:ℝ) ≤ 1/(2*Real.pi) := one_div_le_one_div_of_le
    (by positivity) (by linarith only [Real.pi_lt_d2])
  have frac := div_nonpos_of_nonpos_of_nonneg ls (by positivity : (0:ℝ) ≤ 2*Real.pi)
  have p : ((1/5:ℝ)*(Real.log (31/5)+1)+(7/8+5))/(31/5) ≤
      ((1/5:ℝ)*(2.082+1)+(7/8+5))/(31/5) := by linarith only [lg]
  unfold primitive
  linarith only [plus,ratPi,frac,p]

/-- Consequence of the explicit count and exclusion of all positive ordinates below 31/5. -/
theorem reciprocal_main {ι : Type*} (S : Finset ι) (y m : ι → ℝ)
    {T : ℝ} (hT : 31/5 ≤ T) (Y : ∀ i ∈ S, y i ∈ Icc (31/5) T)
    (hn : ∀ i ∈ S, 0 ≤ m i)
    (cap : ∀ u ∈ Icc (31/5) T, (∑ i ∈ S.filter (fun i => y i ≤ u), m i) ≤ countUpper u) :
    (∑ i ∈ S, m i/y i) ≤ mainReciprocal T + 0.89 := by
  have h := reciprocal_le_of_counts S y m (by norm_num) hT Y hn countUpper (countInt (by norm_num) hT) cap
  have FTC : (∫ u in (31/5:ℝ)..T, countUpper u/u^2) = primitive T - primitive (31/5) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (countInt (by norm_num) hT)
    intro x hx
    rw [uIcc_of_le hT] at hx
    exact primitive_deriv ((by norm_num : (0:ℝ) < 31/5).trans_le hx.1)
  rw [FTC] at h
  have tp := (by norm_num : (0:ℝ) < 31/5).trans_le hT
  have q := upper_primitive_identity tp
  have f : 0 ≤ (1/5:ℝ)/T := by positivity
  linarith only [h,q,f,base_error]


private theorem high_base : (16*Real.pi)*0.0257/4 -
    1/(2*Real.pi) - primitive (16*Real.pi) ≤ 0.30 := by
  let a := 16*Real.pi
  have pa : 0 < a := by dsimp only [a]; positivity
  have slog : logScaled a = Real.log 8 := by
    unfold logScaled
    rw [← Real.log_div pa.ne' (by positivity)]
    congr 1
    dsimp only [a]
    field_simp [Real.pi_ne_zero]
    ring
  have la8 : 2.079 ≤ Real.log (8:ℝ) ∧ Real.log (8:ℝ) ≤ 2.08 := by
    rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    constructor <;> linarith only [Real.log_two_lt_d9,Real.log_two_gt_d9]
  have la : Real.log a ≤ 4.16 := by
    have ha : a ≤ (2:ℝ)^6 := by dsimp [a]; linarith only [Real.pi_lt_four]
    have h := Real.log_le_log pa ha
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,Real.log_two_lt_d9]
  have G : 0.343 ≤ mainReciprocal a := by
    unfold mainReciprocal
    rw [slog]
    apply (le_div_iff₀ (by positivity : 0 < 4*Real.pi)).mpr
    have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.079) la8.1 2
    nlinarith only [hsq,Real.pi_lt_d2]
  have lr : (logScaled a-1)/(2*Real.pi) ≤ 0.172 := by
    rw [slog]
    apply (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).mpr
    linarith only [la8.2,Real.pi_gt_d2]
  have misc : ((1/5:ℝ)*(Real.log a+1)+(7/8+5))/a ≤ 0.139 := by
    apply (div_le_iff₀ pa).mpr
    change (1/5:ℝ)*(Real.log a+1)+(7/8+5) ≤ 0.139*(16*Real.pi)
    linarith only [la,Real.pi_gt_d2]
  have sqC : a*0.0257/4 ≤ 0.324 := by dsimp only [a]; linarith only [Real.pi_lt_d2]
  change a*0.0257/4 - 1/(2*Real.pi) - primitive a ≤ 0.30
  unfold primitive
  rw [sub_div] at lr
  linarith only [G,lr,misc,sqC]

/-- The second-moment input controls low ordinates without any local zero list. -/
theorem reciprocal_main_refined {ι : Type*} (S : Finset ι) (y m : ι → ℝ)
    {T : ℝ} (hT : 16*Real.pi ≤ T) (Y : ∀ i ∈ S, 0 < y i ∧ y i ≤ T)
    (hn : ∀ i ∈ S, 0 ≤ m i)
    (cap : ∀ u ∈ Icc (16*Real.pi) T, (∑ i ∈ S.filter (fun i => y i ≤ u), m i) ≤ countUpper u)
    (sqCap : (∑ i ∈ S,m i/(y i)^2) ≤ 0.0257) :
    (∑ i ∈ S, m i/y i) ≤ mainReciprocal T + 0.30 := by
  classical
  let A := 16*Real.pi
  have ap : 0 < A := by dsimp [A]; positivity
  have heights (i : ι) (hi : i ∈ S) : max A (y i) ∈ Icc A T :=
    ⟨le_max_left _ _,max_le hT (Y i hi).2⟩
  have caps (u : ℝ) (hu : u ∈ Icc A T) :
      (∑ i ∈ S.filter (fun i => max A (y i) ≤ u),m i) ≤ countUpper u := by
    simpa only [max_le_iff,hu.1,true_and] using cap u hu
  have hi := reciprocal_le_of_counts S (fun i => max A (y i)) m ap hT heights hn
    countUpper (countInt ap hT) caps
  have FTC : (∫ u in A..T, countUpper u/u^2) = primitive T - primitive A := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (countInt ap hT)
    intro x hx
    rw [uIcc_of_le hT] at hx
    exact primitive_deriv (ap.trans_le hx.1)
  rw [FTC] at hi
  have one (i : ι) (h : i ∈ S) :
      1/y i ≤ 1/(max A (y i)) + A/(4*(y i)^2) := by
    have yp := (Y i h).1
    by_cases high : A ≤ y i
    · rw [max_eq_right high]
      exact le_add_of_nonneg_right (by positivity)
    · rw [max_eq_left (le_of_not_ge high)]
      have q : 1/(y i)-1/A ≤ A/(4*(y i)^2) := by
        apply (le_div_iff₀ (by positivity : 0 < 4*(y i)^2)).2
        calc
          _ = (4*y i*A-4*(y i)^2)/A := by field_simp [yp.ne',ap.ne']
          _ ≤ A := (div_le_iff₀ ap).mpr (by nlinarith only [sq_nonneg (2*y i-A)])
      linarith only [q]
  have each (i : ι) (h : i ∈ S) :
      m i/y i ≤ m i/(max A (y i)) + (A/4)*(m i/(y i)^2) := by
    calc
      _ = m i*(1/y i) := by ring
      _ ≤ m i*(1/(max A (y i)) + A/(4*(y i)^2)) :=
        mul_le_mul_of_nonneg_left (one i h) (hn i h)
      _ = _ := by ring
  have sum := Finset.sum_le_sum (s:=S) each
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at sum
  have ss := mul_le_mul_of_nonneg_left sqCap (by positivity : 0 ≤ A/4)
  have tp := ap.trans_le hT
  have q := upper_primitive_identity tp
  have f : 0 ≤ (1/5:ℝ)/T := by positivity
  have wa : A*0.0257/4-1/(2*Real.pi)-primitive A ≤ 0.30 := high_base
  linarith only [sum,ss,hi,q,f,wa]


/-- Unconditional reciprocal-ordinate estimate for actual positive zeta zeros, counting multiplicities. -/
theorem actual_reciprocal_sharp (S : Finset ℂ) {T : ℝ} (hT : 16*Real.pi ≤ T)
    (hS : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im ≤ T ∧ riemannZeta z = 0) :
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ)/z.im^2) ≤ 0.0257 ∧
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ)/z.im) ≤ mainReciprocal T + 0.30 := by
  classical
  have m := GoldbachLeftTrace.inverse_square_sum S (fun z hz => by
    obtain ⟨h0,h1,hi,_,he⟩ := hS z hz
    exact ⟨h0,h1,hi,he⟩)
  refine ⟨m,reciprocal_main_refined S (fun z : ℂ => z.im) (fun z => (analyticOrderNatAt riemannZeta z : ℝ))
    hT (fun z hz => ⟨(hS z hz).2.2.1,(hS z hz).2.2.2.1⟩) (fun z _ => Nat.cast_nonneg _) ?_ m⟩
  intro u hu
  have up := (show (0:ℝ) < 16*Real.pi by positivity).trans_le hu.1
  obtain ⟨Z,hZ,hcount⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit u
    ((show (3:ℝ) ≤ 16*Real.pi by linarith only [Real.pi_gt_three]).trans hu.1)
  have sub : S.filter (fun z : ℂ => z.im ≤ u) ⊆ Z := by
    intro z hm
    obtain ⟨hs,ht⟩ := Finset.mem_filter.mp hm
    obtain ⟨h0,h1,hi,_,hz⟩ := hS z hs
    exact (hZ z).mpr ⟨h0,h1,hi,ht,hz⟩
  have leSum := Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun z _ _ => (Nat.cast_nonneg (analyticOrderNatAt riemannZeta z) : (0:ℝ) ≤ _))
  have h := (abs_le.mp hcount).2
  push_cast at h
  have hl : Real.log (u/(2*Real.pi*Real.exp 1)) = logScaled u - 1 := by
    unfold logScaled
    rw [← div_div, Real.log_div (div_pos up (by positivity)).ne' (Real.exp_ne_zero _),
      Real.log_exp,Real.log_div up.ne' (by positivity)]
  rw [hl] at h
  apply leSum.trans
  unfold countUpper
  linarith only [h]


end GoldbachLeftReciprocal

namespace GoldbachLeftSpectrum

open Real Complex Set

abbrev delta : ℝ := 3.67e-9
noncomputable def poly (v:ℝ) := 1-v^2/6+v^4/120

private theorem lift_nonneg (f g : ℝ → ℝ) (zero : f 0 = 0)
    (der : ∀ u, HasDerivAt f (g u) u) (lower : ∀ u, 0 ≤ u → 0 ≤ g u) :
    ∀ v, 0 ≤ v → 0 ≤ f v := by
  intro v hv
  obtain rfl | vp := eq_or_lt_of_le hv
  · rw [zero]
  have cont : Continuous f := continuous_iff_continuousAt.mpr fun u => (der u).continuousAt
  obtain ⟨c,hc,h⟩ := exists_hasDerivAt_eq_slope f g vp cont.continuousOn (fun u _ => der u)
  rw [zero,sub_zero,sub_zero] at h
  rw [← (eq_div_iff vp.ne').mp h]
  exact mul_nonneg (lower c hc.1.le) vp.le

theorem sin_le_quintic (v : ℝ) (hv : 0 ≤ v) : Real.sin v ≤ v * poly v := by
  have a3 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u^2/2+Real.cos u-1 := by
    apply lift_nonneg _ (fun u => u-Real.sin u) (by norm_num)
      (fun u => ?_) (fun u h => sub_nonneg.mpr (Real.sin_le h))
    convert ((((hasDerivAt_id' u).pow 2).div_const 2).add (Real.hasDerivAt_cos u)).sub_const 1 using 1
    ring
  have a2 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u^3/6+Real.sin u-u := by
    apply lift_nonneg _ (fun u => u^2/2+Real.cos u-1) (by norm_num)
      (fun u => ?_) a3
    convert ((((hasDerivAt_id' u).pow 3).div_const 6).add (Real.hasDerivAt_sin u)).sub (hasDerivAt_id' u) using 1
    ring
  have a1 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u^4/24-Real.cos u-u^2/2+1 := by
    apply lift_nonneg _ (fun u => u^3/6+Real.sin u-u) (by norm_num)
      (fun u => ?_) a2
    convert (((((hasDerivAt_id' u).pow 4).div_const 24).sub (Real.hasDerivAt_cos u)).sub
      (((hasDerivAt_id' u).pow 2).div_const 2)).add_const 1 using 1
    ring
  have a0 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u^5/120-Real.sin u-u^3/6+u := by
    apply lift_nonneg _ (fun u => u^4/24-Real.cos u-u^2/2+1) (by norm_num)
      (fun u => ?_) a1
    convert (((((hasDerivAt_id' u).pow 5).div_const 120).sub (Real.hasDerivAt_sin u)).sub
      (((hasDerivAt_id' u).pow 3).div_const 6)).add (hasDerivAt_id' u) using 1
    ring
  unfold poly
  linarith only [a0 v hv]

theorem poly_anti {a v : ℝ} (ha : 0 ≤ a) (av : a ≤ v) (hv : v ≤ 3) : poly v ≤ poly a := by
  have h1 := pow_le_pow_left₀ ha av 2
  have h2 := pow_le_pow_left₀ (ha.trans av) hv 2
  have h3 := pow_le_pow_left₀ ha (av.trans hv) 2
  have h := mul_nonneg (sub_nonneg.mpr h1) (by linarith only [h2,h3] : 0 ≤ 20-v^2-a^2)
  unfold poly
  nlinarith only [h]

private theorem sinh_small : (Real.sinh (delta/4))^2 ≤ (1+1e-8)*(delta/4)^2 := by
  let a := delta/4
  have ap : 0 < a := by norm_num [a,delta]
  obtain ⟨c,hc,hd⟩ := exists_deriv_eq_slope Real.sinh ap Real.continuous_sinh.continuousOn
    Real.differentiable_sinh.differentiableOn
  rw [Real.deriv_sinh,Real.sinh_zero,sub_zero,sub_zero] at hd
  have hc' : Real.cosh c ≤ Real.cosh a := Real.cosh_le_cosh.mpr (by rw [abs_of_pos hc.1,abs_of_pos ap]; exact hc.2.le)
  have hder : Real.sinh a ≤ a * Real.cosh a := by
    have eq := (eq_div_iff ap.ne').mp hd
    have h := mul_le_mul_of_nonneg_right hc' ap.le
    linarith only [eq,h]
  have e : Real.exp (1e-15:ℝ) ≤ 1+1e-10 := by
    have h := Real.add_one_le_exp (-(1e-15:ℝ))
    rw [Real.exp_neg] at h
    have m := mul_le_mul_of_nonneg_right h (Real.exp_pos (1e-15:ℝ)).le
    rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at m
    linarith only [m]
  have cmax := (Real.cosh_le_exp_half_sq a).trans
    ((Real.exp_le_exp.mpr (by norm_num [a,delta] : a^2/2 ≤ 1e-15)).trans e)
  have y := hder.trans (mul_le_mul_of_nonneg_left cmax ap.le)
  have s := pow_le_pow_left₀ (Real.sinh_pos_iff.mpr ap).le y 2
  exact s.trans (by norm_num [a,delta])

private theorem tiny : (Real.sinh (delta/4))^2 ≤ 1e-15 :=
  sinh_small.trans (by norm_num [delta])

theorem small_num (v : ℝ) :
    (Real.sinh (delta/4))^2 + (Real.sin v)^2 ≤
      (1+1e-8)*1*(v^2+(delta/4)^2) := by
  have h := Real.sin_sq_le_sq (x:=v)
  nlinarith only [h,sinh_small,sq_nonneg v]

private theorem numerator_of_sine {v w : ℝ} (htrig : (Real.sin v)^2 ≤ v^2*w)
    (hw : 0 ≤ w) (surplus : 1e-5 ≤ v^2*w) :
    (Real.sinh (delta/4))^2 + (Real.sin v)^2 ≤ (1+1e-8)*w*(v^2+(delta/4)^2) := by
  have cost : (1e-15:ℝ) ≤ 1e-8*(v^2*w) := by
    calc
      (1e-15:ℝ) ≤ 1e-8*1e-5 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left surplus (by norm_num)
  have extra : 0 ≤ (1+1e-8)*w*(delta/4)^2 := by positivity
  nlinarith only [tiny,htrig,cost,extra]

theorem poly_num {v a : ℝ} (al : 0.01 ≤ a) (av : a ≤ v) (vmax : v ≤ 3)
    (wa : 1/3 ≤ poly a) :
    (Real.sinh (delta/4))^2+(Real.sin v)^2 ≤ (1+1e-8)*(poly a)^2*(v^2+(delta/4)^2) := by
  have ap : 0 ≤ a := (by norm_num : (0:ℝ) ≤ 0.01).trans al
  have vp := ap.trans av
  have s := (sin_le_quintic v vp).trans (mul_le_mul_of_nonneg_left (poly_anti ap av vmax) vp)
  have sn := Real.sin_nonneg_of_nonneg_of_le_pi vp (vmax.trans Real.pi_gt_three.le)
  have sa := pow_le_pow_left₀ sn s 2
  rw [mul_pow] at sa
  apply numerator_of_sine sa (sq_nonneg _)
  have vl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.01) (al.trans av) 2
  have wl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/3) wa 2
  exact (by norm_num : (1e-5:ℝ) ≤ (0.01:ℝ)^2 * ((1/3:ℝ)^2)).trans
    (mul_le_mul vl wl (by positivity) (sq_nonneg _))

theorem tail_num {v a : ℝ} (ap : 0 < a) (av : a ≤ v) :
    (Real.sinh (delta/4))^2+(Real.sin v)^2 ≤ (1+1e-8)*(1/a^2)*(v^2+(delta/4)^2) := by
  have v2 := pow_le_pow_left₀ ap.le av 2
  have one : (1:ℝ) ≤ v^2*(1/a^2) := by
    rw [← div_eq_mul_one_div,le_div_iff₀ (sq_pos_of_pos ap),one_mul]
    exact v2
  have sin1 : (Real.sin v)^2 ≤ (1:ℝ) := by
    have hh := pow_le_pow_left₀ (abs_nonneg (Real.sin v)) (Real.abs_sin_le_one (x:=v)) 2
    simpa only [sq_abs,one_pow] using hh
  exact numerator_of_sine (sin1.trans one) (by positivity) ((by norm_num : (1e-5:ℝ) ≤ 1).trans one)

theorem scalar_on_line {z : ℂ} (hit : z.re=1/2) (ht : 0 < z.im)
    {w : ℝ} (hw : 0 ≤ w)
    (hn : (Real.sinh (delta/4))^2+(Real.sin (delta*z.im/2))^2 ≤
      (1+1e-8)*w*((delta*z.im/2)^2+(delta/4)^2)) :
    4*((Real.sinh (delta/4))^2+(Real.sin (delta*z.im/2))^2)/(delta^2*‖z‖^3) ≤
      (1+1e-8)*w/z.im := by
  have dn : 0 < delta := by norm_num [delta]
  have zn : 0 < ‖z‖ := (ht.trans_le (Complex.im_le_norm z))
  have square : 4*((delta*z.im/2)^2+(delta/4)^2) = delta^2*‖z‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,hit]
    ring
  calc
    _ ≤ 4*((1+1e-8)*w*((delta*z.im/2)^2+(delta/4)^2))/(delta^2*‖z‖^3) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num)) (by positivity)
    _ = ((1+1e-8)*w)* (4*((delta*z.im/2)^2+(delta/4)^2))/(delta^2*‖z‖^3) := by ring
    _ = ((1+1e-8)*w)/‖z‖ := by rw [square]; field_simp [dn.ne',zn.ne']
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) ht (Complex.im_le_norm z)

end GoldbachLeftSpectrum

namespace GoldbachLeftGrid

open Finset Real

abbrev N : ℕ := 162
def deltaQ : ℚ := 367/100000000000
def pQ (v : ℚ) : ℚ := 1-v^2/6+v^4/120
def endQ (i : ℕ) : ℚ :=
  if i ≤ 64 then 0.01+i*(2.3-0.01)/64
  else if i=65 then 1/pQ 2.3
  else (1/pQ 2.3)*(2:ℚ)^((i-66)/8)*(1+(↑((i-66)%8+1):ℚ)/8)
def levelQ (i : ℕ) : ℚ :=
  if i=0 then 1 else if i≤65 then pQ (endQ (i-1))^2 else 1/(endQ (i-1))^2
def capQ (i : ℕ) : ℚ := if i<N then levelQ i else 0
def weightQ (i : ℕ) : ℚ := capQ i-capQ (i+1)
def heightQ (i : ℕ) : ℚ := 2*endQ i/deltaQ

def logCaps : List ℕ := [1367319,1519448,1577197,1613571,1640186,1661186,1678532,1693309,1706181,1717583,1727818,1737101,1745596,1753425,1760685,1767454,1773793,1779755,1785381,1790707,1795764,1800577,1805169,1809560,1813766,1817802,1821682,1825416,1829017,1832492,1835850,1839099,1842246,1845297,1848258,1851133,1853928,1856647,1859294,1861873,1864387,1866839,1869233,1871571,1873855,1876088,1878273,1880411,1882504,1884554,1886563,1888532,1890463,1892358,1894218,1896043,1897836,1899597,1901328,1903029,1904702,1906347,1907966,1909559,1911127,1932381,1944159,1954695,1964226,1972927,1980932,1988342,1995242,2001696,2013474,2024010,2033541,2042242,2050246,2057657,2064556,2071010,2082789,2093325,2102856,2111557,2119561,2126972,2133871,2140325,2152103,2162639,2172170,2180872,2188876,2196287,2203186,2209640,2221418,2231954,2241485,2250186,2258191,2265601,2272501,2278954,2290733,2301269,2310800,2319501,2327505,2334916,2341815,2348269,2360047,2370584,2380115,2388816,2396820,2404231,2411130,2417584,2429362,2439898,2449429,2458130,2466135,2473545,2480445,2486899,2498677,2509213,2518744,2527445,2535449,2542860,2549759,2556213,2567992,2578528,2588059,2596760,2604764,2612175,2619074,2625528,2637306,2647842,2657373,2666075,2674079,2681490,2688389,2694843,2706621,2717157,2726688,2735389,2743394,2750804,2757704,2764157]
def logCapQ (i : ℕ) : ℚ := (logCaps[i]?.getD 0 : ℕ)/100000
def costQ (i : ℕ) : ℚ := (logCapQ i)^2/(4*3.14159)+0.30
def expLowerQ (q : ℚ) : ℚ := (∑ k ∈ range 9, (q/64)^k/k.factorial)^64

private theorem expLower_sound {q : ℚ} (hq : 0 ≤ q) : (expLowerQ q : ℝ) ≤ Real.exp (q:ℝ) := by
  have hq' : (0:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
  have h := Real.sum_le_exp_of_nonneg (x := (q:ℝ)/64) (by positivity) 9
  have hn : 0 ≤ ∑ k ∈ range 9, ((q:ℝ)/64)^k/k.factorial := by positivity
  unfold expLowerQ
  push_cast
  have b := pow_le_pow_left₀ hn h 64
  rw [← Real.exp_nat_mul] at b
  convert b using 1
  congr 1
  ring

def cellOK (i : ℕ) : Bool := decide (
  (0 < endQ i) ∧ (0 ≤ weightQ i) ∧ (0 ≤ logCapQ i) ∧
  (51 ≤ heightQ i) ∧ (heightQ i ≤ (2*3.14159)*expLowerQ (logCapQ i)) ∧
  (0 < i → (0.01 ≤ endQ (i-1) ∧ endQ (i-1) ≤ endQ i)) ∧
  (0 < i → i ≤ 65 → endQ i ≤ 3 ∧ 1/3 ≤ pQ (endQ (i-1))))

def checkTo : ℕ → Bool
  | 0 => true
  | n+1 => checkTo n && cellOK n

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem grid_checked : checkTo N = true := by decide +kernel

private theorem cell_get {n i : ℕ} (h : checkTo n=true) (hi : i<n) : cellOK i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkTo,Bool.and_eq_true] at h
    by_cases e : i=n
    · simpa only [e] using h.2
    · exact ih h.1 (by omega)

theorem cell_facts {i : ℕ} (hi : i<N) :
    (0 < endQ i) ∧ (0 ≤ weightQ i) ∧ (0 ≤ logCapQ i) ∧
    (51 ≤ heightQ i) ∧ (heightQ i ≤ (2*3.14159)*expLowerQ (logCapQ i)) ∧
    (0 < i → (0.01 ≤ endQ (i-1) ∧ endQ (i-1) ≤ endQ i)) ∧
    (0 < i → i ≤ 65 → endQ i ≤ 3 ∧ 1/3 ≤ pQ (endQ (i-1))) :=
  of_decide_eq_true (cell_get grid_checked hi)

theorem numeric_budget : (∑ i ∈ range N, weightQ i*costQ i) ≤ 27.849 := by decide +kernel

theorem height_min {i : ℕ} (hi : i<N) : 16*Real.pi ≤ (heightQ i : ℝ) := by
  have h : (51:ℝ) ≤ (heightQ i : ℝ) := by exact_mod_cast (cell_facts hi).2.2.2.1
  linarith only [h, Real.pi_lt_d2]

theorem delta_pos : (0:ℝ) < (deltaQ : ℝ) := by norm_num [deltaQ]

theorem end_mono {i j : ℕ} (h : i ≤ j) (hj : j<N) : endQ i ≤ endQ j := by
  induction j with
  | zero =>
    have e : i=0 := by omega
    rw [e]
  | succ j ih =>
    by_cases eq : i=j+1
    · simp [eq]
    · have b := ((cell_facts hj).2.2.2.2.2.1 (by omega)).2
      simpa using (ih (by omega) (by omega)).trans (by simpa only [Nat.add_sub_cancel] using b)

theorem log_upper {i : ℕ} (hi : i<N) :
    Real.log (heightQ i : ℝ) - Real.log (2*Real.pi) ≤ (logCapQ i:ℝ) := by
  have f := cell_facts hi
  have hp : (0:ℝ) < (heightQ i:ℝ) := by linarith only [height_min hi,Real.pi_pos]
  have pp : (0:ℝ) < 2*Real.pi := by positivity
  rw [← Real.log_div hp.ne' pp.ne']
  apply (Real.log_le_iff_le_exp (div_pos hp pp)).mpr
  apply (div_le_iff₀ pp).mpr
  have h := (show ((heightQ i : ℚ):ℝ) ≤ (((2*3.14159)*expLowerQ (logCapQ i):ℚ):ℝ) by
    exact_mod_cast f.2.2.2.2.1)
  push_cast at h
  have h0 : (0:ℝ) ≤ (expLowerQ (logCapQ i):ℝ) := by
    unfold expLowerQ
    push_cast
    positivity
  have e := expLower_sound f.2.2.1
  calc
    (heightQ i : ℝ) ≤ (2*3.14159)*(expLowerQ (logCapQ i):ℝ) := h
    _ ≤ (2*Real.pi)*Real.exp (logCapQ i:ℝ) := mul_le_mul
      (by linarith only [Real.pi_gt_d6]) e h0 pp.le
    _ = _ := mul_comm _ _

theorem upper_main {i : ℕ} (hi : i<N) :
    (Real.log (heightQ i:ℝ)-Real.log (2*Real.pi))^2/(4*Real.pi)+0.30 ≤ (costQ i:ℝ) := by
  have hp := height_min hi
  have hlo : 0 ≤ Real.log (heightQ i:ℝ)-Real.log (2*Real.pi) := sub_nonneg.mpr
    (Real.log_le_log (by positivity) (by linarith only [hp,Real.pi_pos]))
  have hb := pow_le_pow_left₀ hlo (log_upper hi) 2
  have dpos : (0:ℝ) < 4*3.14159 := by norm_num
  unfold costQ
  push_cast
  apply add_le_add _ (le_refl (0.30:ℝ))
  exact (div_le_div_of_nonneg_right hb (by positivity : (0:ℝ) ≤ 4*Real.pi)).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) dpos (by linarith only [Real.pi_gt_d6]))

end GoldbachLeftGrid

namespace GoldbachLeftSpectrum

open Finset Real Complex GoldbachLeftGrid

private theorem cast_le {a b : ℚ} (h : a ≤ b) : (a:ℝ) ≤ (b:ℝ) := by exact_mod_cast h

private theorem cast_poly (v : ℚ) : (pQ v:ℝ) = poly (v:ℝ) := by
  unfold pQ poly
  push_cast
  rfl

private theorem cast_delta : (deltaQ:ℝ) = delta := by norm_num [delta,deltaQ]

private theorem sinc_nonnegative (i : ℕ) : (0:ℝ) ≤ (levelQ i:ℝ) := by
  unfold levelQ
  split_ifs <;> push_cast <;> positivity

private theorem telescopes (f : ℕ → ℝ) (k n : ℕ) :
    (∑ i ∈ range n, if k ≤ i then f i-f (i+1) else 0) =
    (if k ≤ n then f k-f n else 0) := by
  induction n with
  | zero =>
    by_cases h : k=0
    · simp [h]
    · have kn : ¬ k ≤ 0 := by omega
      simp only [range_zero,sum_empty,ite_eq_right kn]
  | succ n ih =>
    rw [sum_range_succ,ih]
    by_cases h : k ≤ n
    · simp only [ite_eq_left h,ite_eq_left (h.trans (Nat.le_succ n))]
      ring
    · by_cases e : k=n+1
      · simp [e]
      · have h' : ¬k ≤ n+1 := by omega
        simp [h,h']

private theorem prefix_value {k : ℕ} (hk : k<N) :
    (∑ i ∈ range N, if k ≤ i then (weightQ i:ℝ) else 0) = (levelQ k:ℝ) := by
  have h := telescopes (fun i => (capQ i:ℝ)) k N
  simp only [weightQ,Rat.cast_sub,ite_eq_left hk.le] at h ⊢
  rw [h]
  simp [capQ,hk]

private theorem critical_point {z : ℂ} (line : z.re=1/2) (it : 0<z.im) (bound : z.im ≤ 3e12) :
    4*((Real.sinh (delta/4))^2+(Real.sin (delta*z.im/2))^2)/(delta^2*‖z‖^3) ≤
      ((1+1e-8)/z.im)*(∑ i ∈ range N, if z.im ≤ (heightQ i:ℝ) then (weightQ i:ℝ) else 0) := by
  let v := delta*z.im/2
  have exists_index : ∃ j : ℕ, v ≤ (endQ j:ℝ) := by
    refine ⟨161,?_⟩
    have up := mul_le_mul_of_nonneg_left bound (by norm_num [delta] : 0 ≤ delta)
    exact (div_le_div_of_nonneg_right up (by norm_num : (0:ℝ) ≤ 2)).trans
      (by norm_num [delta,endQ,pQ])
  let n := Nat.find exists_index
  have vh : v ≤ (endQ n:ℝ) := Nat.find_spec exists_index
  have ncap : n < N := by
    have hh : v ≤ (endQ 161:ℝ) := by
      have up := mul_le_mul_of_nonneg_left bound (by norm_num [delta] : 0 ≤ delta)
      exact (div_le_div_of_nonneg_right up (by norm_num : (0:ℝ) ≤ 2)).trans
        (by norm_num [delta,endQ,pQ])
    have h := Nat.find_min' exists_index hh
    change n ≤ 161 at h
    unfold N
    omega
  have num : (Real.sinh (delta/4))^2+(Real.sin v)^2 ≤
      (1+1e-8)*(levelQ n:ℝ)*(v^2+(delta/4)^2) := by
    by_cases hz : n=0
    · simpa [levelQ,hz] using small_num v
    have nz : 0<n := Nat.pos_of_ne_zero hz
    have low : (endQ (n-1):ℝ) ≤ v :=
      le_of_not_ge (Nat.find_min exists_index (by change n-1<n; omega))
    have frame := (cell_facts ncap).2.2.2.2.2.1 nz
    have av : (0.01:ℝ) ≤ (endQ (n-1):ℝ) := by
      simpa only [Rat.cast_ofScientific] using cast_le frame.1
    by_cases early : n ≤ 65
    · have cert := (cell_facts ncap).2.2.2.2.2.2 nz early
      have up : (endQ n:ℝ) ≤ 3 := by exact_mod_cast cert.1
      have w : (1/3:ℝ) ≤ poly (endQ (n-1):ℝ) := by
        rw [← cast_poly]
        have hc := cast_le cert.2
        push_cast at hc
        exact hc
      have r := poly_num av low (vh.trans up) w
      simpa only [levelQ,ite_eq_right hz,ite_eq_left early,Rat.cast_pow,cast_poly] using r
    · have ap : 0 < (endQ (n-1):ℝ) := (by norm_num : (0:ℝ) < 0.01).trans_le av
      have r := tail_num ap low
      simpa only [levelQ,ite_eq_right hz,ite_eq_right early,Rat.cast_div,Rat.cast_one,Rat.cast_pow] using r
  have amount : (levelQ n:ℝ) ≤ ∑ i ∈ range N,
      if z.im ≤ (heightQ i:ℝ) then (weightQ i:ℝ) else 0 := by
    rw [←prefix_value ncap]
    apply sum_le_sum
    intro i hi
    by_cases ni : n ≤ i
    · have e := vh.trans (cast_le (end_mono ni (mem_range.mp hi)))
      have ht : z.im ≤ (heightQ i:ℝ) := by
        unfold heightQ
        push_cast
        rw [cast_delta,le_div_iff₀ (by norm_num [delta] : 0<delta)]
        dsimp only [v] at e
        calc
          z.im*delta = delta*z.im := mul_comm _ _
          _ ≤ (endQ i:ℝ)*2 := (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp e
          _ = _ := mul_comm _ _
      simp [ni,ht]
    · simp only [ite_eq_right ni]
      split_ifs
      · exact cast_le (cell_facts (mem_range.mp hi)).2.1
      · exact le_rfl
  calc
    _ ≤ (1+1e-8)*(levelQ n:ℝ)/z.im := scalar_on_line line it (sinc_nonnegative n) num
    _ = ((1+1e-8)/z.im)*(levelQ n:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left amount (by positivity)

/-- The positive-ordinate contribution with the exact multiplicative triangle
kernel under the stated critical-line inputs. -/
theorem critical_sum (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0 < z.im ∧ z.im ≤ 3e12 ∧ z.re=1/2 ∧ riemannZeta z=0) :
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z:ℝ) *
      (4*((Real.sinh (delta/4))^2+(Real.sin (delta*z.im/2))^2)/(delta^2*‖z‖^3))) ≤ 27.85 := by
  classical
  let m (z:ℂ) : ℝ := analyticOrderNatAt riemannZeta z
  let P (i:ℕ) (z:ℂ) := z.im ≤ (heightQ i:ℝ)
  have hcap (i : ℕ) (hi : i ∈ range N) :
      (∑ z ∈ S.filter (P i),m z/z.im) ≤ (costQ i:ℝ) := by
    have h := GoldbachLeftReciprocal.actual_reciprocal_sharp (S.filter (P i)) (height_min (mem_range.mp hi)) (fun z hz => by
      obtain ⟨hS,ht⟩ := mem_filter.mp hz
      obtain ⟨p,_,line,zero⟩ := hs z hS
      refine ⟨?_,?_,p,ht,zero⟩ <;> rw [line] <;> norm_num)
    exact h.2.trans (upper_main (mem_range.mp hi))
  have each (z : ℂ) (hz : z ∈ S) :
      m z * (4*((Real.sinh (delta/4))^2+(Real.sin (delta*z.im/2))^2)/(delta^2*‖z‖^3)) ≤
      (1+1e-8)*((m z / z.im)*(∑ i ∈ range N, if P i z then (weightQ i:ℝ) else 0)) := by
    obtain ⟨p,h,line,_⟩ := hs z hz
    have r := mul_le_mul_of_nonneg_left (critical_point line p h) (show 0 ≤ m z by dsimp [m]; positivity)
    dsimp only [P]
    convert r using 1
    ring
  have dist : (∑ z ∈ S, (m z / z.im)*(∑ i ∈ range N, if P i z then (weightQ i:ℝ) else 0)) =
      ∑ i ∈ range N, (weightQ i:ℝ) * ∑ z ∈ S.filter (P i),m z/z.im := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_filter]
    apply sum_congr rfl
    intro z _
    split_ifs <;> ring
  have all := sum_le_sum (s:=S) each
  rw [← Finset.mul_sum,dist] at all
  have top := sum_le_sum (s:=range N) (fun i hi => mul_le_mul_of_nonneg_left (hcap i hi)
    (cast_le (cell_facts (mem_range.mp hi)).2.1))
  have addr := cast_le numeric_budget
  push_cast at addr
  change (∑ z ∈ S, m z * _) ≤ _
  apply all.trans
  exact (mul_le_mul_of_nonneg_left (top.trans addr) (by norm_num : (0:ℝ) ≤ 1+1e-8)).trans (by norm_num)

end GoldbachLeftSpectrum

namespace Goldbach9c7eDesmoothing

open MeasureTheory Set Finset
open scoped Interval

private noncomputable def ramp (K s u : ℝ) : ℝ := if s < u then K-u else 0

private theorem ramp_integrable (K s a b : ℝ) :
    IntervalIntegrable (ramp K s) volume a b := by
  have h := (show Continuous (fun u : ℝ => K-u) by fun_prop).intervalIntegrable (μ := volume) a b
  rw [intervalIntegrable_iff] at h ⊢
  have eq : ramp K s = (Ioi s).indicator (fun u:ℝ => K-u) := by
    funext u
    by_cases hu : s < u <;> simp [ramp,Set.indicator,hu]
  rw [eq]
  exact h.indicator measurableSet_Ioi

private theorem ramp_integral {K s : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s) :
    (∫ u in (0:ℝ)..K, ramp K s u) = (max (K-s) 0)^2/2 := by
  by_cases hk : s < K
  · have first : (∫ u in (0:ℝ)..s, ramp K s u) = 0 := by
      calc
        _ = ∫ u in (0:ℝ)..s, (0:ℝ) := intervalIntegral.integral_congr_Ioo_of_le hs
          (fun u hu => by simp only [ramp,ite_eq_right (not_lt_of_ge hu.2.le)])
        _ = _ := by simp
    have same : (∫ u in s..K, ramp K s u) = ∫ u in s..K, K-u :=
      intervalIntegral.integral_congr_Ioo_of_le hk.le
        (fun u hu => by simp only [ramp,ite_eq_left hu.1])
    have primitive : (∫ u in s..K, K-u) = (K*K-K^2/2)-(K*s-s^2/2) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f:=fun u:ℝ => K*u-u^2/2)
      · intro u _
        convert! (((hasDerivAt_id u).const_mul K).sub ((hasDerivAt_pow 2 u).div_const 2)) using 1; ring
      · exact (show Continuous (fun u:ℝ => K-u) by fun_prop).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals (ramp_integrable K s 0 s)
      (ramp_integrable K s s K),first,same,primitive,max_eq_left (sub_nonneg.mpr hk.le)]
    ring
  · have hz : (∫ u in (0:ℝ)..K, ramp K s u) = 0 := by
      calc
        _ = ∫ u in (0:ℝ)..K, (0:ℝ) := intervalIntegral.integral_congr_Ioo_of_le hK
          (fun u hu => by simp only [ramp,ite_eq_right (not_lt_of_ge (hu.2.le.trans (le_of_not_gt hk)))])
        _ = _ := by simp
    rw [hz,max_eq_right (sub_nonpos.mpr (le_of_not_gt hk))]
    norm_num

private theorem polynomial_integral (K B C : ℝ) :
    (∫ u in (0:ℝ)..K, (K-u)*(B*u+C)) = B*K^3/6+C*K^2/2 := by
  let f (u:ℝ) := (K*B-C)*u^2/2 + K*C*u - B*u^3/3
  have h : (∫ u in (0:ℝ)..K, (K-u)*(B*u+C)) = f K-f 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro u _
      dsimp only [f]
      convert! (((((hasDerivAt_pow 2 u).const_mul (K*B-C)).div_const 2).add
        ((hasDerivAt_id u).const_mul (K*C))).sub (((hasDerivAt_pow 3 u).const_mul B).div_const 3)) using 1; ring
    · exact (show Continuous (fun u:ℝ => (K-u)*(B*u+C)) by fun_prop).intervalIntegrable _ _
  rw [h]
  dsimp only [f]
  ring

/-- An upper bound for the cumulative mass on open radii yields an exact
upper bound for its quadratic triangular-window deficit. -/
theorem quadratic_deficit {ι : Type*} (S : Finset ι) (w dist : ι → ℝ) {K B C : ℝ}
    (hK : 0 ≤ K) (hd : ∀ i ∈ S, 0 ≤ dist i)
    (cap : ∀ u ∈ Icc 0 K, (∑ i ∈ S.filter (fun i => dist i < u), w i) ≤ B*u+C) :
    (∑ i ∈ S, w i * (max (K-dist i) 0)^2 / 2) ≤ B*K^3/6+C*K^2/2 := by
  classical
  have hi (i : ι) : IntervalIntegrable (fun u => w i*ramp K (dist i) u) volume 0 K :=
    (ramp_integrable K (dist i) 0 K).const_mul (w i)
  have eqsum : (∫ u in (0:ℝ)..K, ∑ i ∈ S, w i*ramp K (dist i) u) =
      ∑ i ∈ S, w i*(max (K-dist i) 0)^2/2 := by
    rw [intervalIntegral.integral_finsetSum (fun i _ => hi i)]
    apply sum_congr rfl
    intro i h
    rw [intervalIntegral.integral_const_mul, ramp_integral hK (hd i h)]
    ring
  rw [←eqsum,←polynomial_integral]
  have intSum : IntervalIntegrable (fun u => ∑ i ∈ S, w i*ramp K (dist i) u) volume 0 K := by
    have eq : (fun u : ℝ => ∑ i ∈ S, w i*ramp K (dist i) u) =
        ∑ i ∈ S, (fun u : ℝ => w i*ramp K (dist i) u) := by
      funext u
      simp only [Finset.sum_apply]
    rw [eq]
    exact IntervalIntegrable.sum S (fun i _ => hi i)
  apply intervalIntegral.integral_mono_on hK intSum
    ((show Continuous (fun u:ℝ => (K-u)*(B*u+C)) by fun_prop).intervalIntegrable _ _)
  intro u hu
  have eq : (∑ i ∈ S, w i*ramp K (dist i) u) =
      (∑ i ∈ S.filter (fun i => dist i < u), w i)*(K-u) := by
    rw [sum_mul,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : dist i < u <;> simp [ramp,h]
  rw [eq,mul_comm (K-u)]
  exact mul_le_mul_of_nonneg_right (cap u hu) (sub_nonneg.mpr hu.2)

end Goldbach9c7eDesmoothing

namespace GoldbachLocalSieve

open Finset Real

noncomputable def interval (a b : ℝ) : Finset ℕ := Ioc ⌊a⌋₊ ⌊b⌋₊

private theorem mem_interval {n : ℕ} {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    n ∈ interval a b ↔ a < (n:ℝ) ∧ (n:ℝ) ≤ b := by
  rw [interval, mem_Ioc, Nat.floor_lt ha, Nat.le_floor_iff hb]

noncomputable def sift (P : Finset ℕ) (a b : ℝ) : Finset ℕ := by
  classical
  exact (interval a b).filter (fun n => ∀ q ∈ P, ¬ q ∣ n)

noncomputable def density (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1-1/(p:ℝ))

private theorem mem_sift {P : Finset ℕ} {n : ℕ} {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    n ∈ sift P a b ↔ (a < (n:ℝ) ∧ (n:ℝ) ≤ b) ∧ ∀ q ∈ P, ¬ q ∣ n := by
  classical
  rw [sift, mem_filter, mem_interval ha hb]

private theorem removing (P : Finset ℕ) {p : ℕ} (hp : p.Prime) (fresh : p∉P)
    (primes : ∀ q ∈ P, Nat.Prime q) {a b : ℝ} (ha : 0≤a) (hab : a≤b) :
    (sift (insert p P) a b).card + (sift P (a/p) (b/p)).card = (sift P a b).card := by
  classical
  have hb := ha.trans hab
  have pp : (0:ℝ)<p := by exact_mod_cast hp.pos
  have ha' := div_nonneg ha pp.le
  have hb' := div_nonneg hb pp.le
  have kept : (sift P a b).filter (fun n => ¬p∣n) = sift (insert p P) a b := by
    ext n
    simp only [mem_filter,mem_sift ha hb,forall_mem_insert]
    tauto
  have removed : (sift P a b).filter (fun n => p∣n) =
      (sift P (a/p) (b/p)).image (fun k => k*p) := by
    ext n
    constructor
    · intro hn
      obtain ⟨hs,hdiv⟩ := mem_filter.mp hn
      obtain ⟨⟨l,u⟩,good⟩ := (mem_sift ha hb).mp hs
      obtain ⟨k,hk⟩ := hdiv
      have eq : k*p=n := by rw [hk, Nat.mul_comm]
      refine mem_image.mpr ⟨k,(mem_sift ha' hb').mpr ⟨⟨?_,?_⟩,?_⟩,eq⟩
      · apply (div_lt_iff₀ pp).2
        simpa only [← Nat.cast_mul,eq] using l
      · apply (le_div_iff₀ pp).2
        simpa only [← Nat.cast_mul,eq] using u
      · intro q hq h
        exact good q hq (eq ▸ dvd_mul_of_dvd_left h p)
    · intro hn
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
      obtain ⟨⟨l,u⟩,good⟩ := (mem_sift ha' hb').mp hk
      refine mem_filter.mpr ⟨(mem_sift ha hb).mpr ⟨⟨?_,?_⟩,?_⟩,dvd_mul_left p k⟩
      · simpa only [Nat.cast_mul] using (div_lt_iff₀ pp).mp l
      · simpa only [Nat.cast_mul] using (le_div_iff₀ pp).mp u
      · intro q hq hd
        have qp := primes q hq
        rcases qp.dvd_mul.mp hd with h | h
        · exact good q hq h
        · rcases hp.eq_one_or_self_of_dvd q h with ho | he
          · exact qp.ne_one ho
          · exact fresh (he ▸ hq)
  have count := card_filter_add_card_filter_not (s := sift P a b) (fun n => p∣n)
  rw [kept,removed,card_image_of_injective _ (mul_left_injective₀ hp.ne_zero)] at count
  omega

/-- Elementary wheel discrepancy for any pair of nonnegative real endpoints. -/
theorem wheel_error (P : Finset ℕ) (primes : ∀ p∈P, Nat.Prime p) {a b : ℝ}
    (ha : 0≤a) (hab : a≤b) :
    |((sift P a b).card:ℝ) - (b-a)*density P| ≤ (2:ℝ)^P.card := by
  classical
  induction P using Finset.induction_on generalizing a b with
  | empty =>
    have h : sift ∅ a b = interval a b := by simp [sift]
    have hab' : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
    rw [h, interval, Nat.card_Ioc, Nat.cast_sub hab']
    simp only [density,prod_empty,mul_one,card_empty,pow_zero]
    apply abs_le.mpr
    constructor <;> linarith only [Nat.floor_le ha, Nat.floor_le (ha.trans hab),
      Nat.lt_floor_add_one a,Nat.lt_floor_add_one b]
  | @insert p P fresh ih =>
    have hp := primes p (mem_insert_self p P)
    have pr : ∀ q ∈ P, Nat.Prime q := fun q hq => primes q (mem_insert_of_mem hq)
    have pp : (0:ℝ)<p := by exact_mod_cast hp.pos
    have h1 := ih pr ha hab
    have h2 := ih pr (div_nonneg ha pp.le) (div_le_div_of_nonneg_right hab pp.le)
    have cnt := removing P hp fresh pr ha hab
    have c : ((sift (insert p P) a b).card:ℝ) + (sift P (a/p) (b/p)).card =
        (sift P a b).card := by exact_mod_cast cnt
    have den : density (insert p P) = (1-1/(p:ℝ))*density P := by simp [density,fresh]
    rw [den,card_insert_of_notMem fresh,pow_succ]
    have eq : ((sift (insert p P) a b).card:ℝ) - (b-a)*((1-1/(p:ℝ))*density P) =
        (((sift P a b).card:ℝ)-(b-a)*density P) -
          (((sift P (a/p) (b/p)).card:ℝ) - (b/p-a/p)*density P) := by
      rw [show ((sift (insert p P) a b).card:ℝ) = (sift P a b).card -
        (sift P (a/p) (b/p)).card by linarith only [c]]
      ring
    rw [eq]
    calc
      _ ≤ |((sift P a b).card:ℝ) - (b-a)*density P| +
        |((sift P (a/p) (b/p)).card:ℝ)-(b/p-a/p)*density P| := abs_sub _ _
      _ ≤ _ := by linarith only [h1,h2]

def wheel : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89}
def wheelDensity : ℚ := 3518598524161165885440000 / 28942841871071908760235191

private theorem wheel_numbers :
    wheel.card=24 ∧ (∀ p ∈ wheel, Nat.Prime p ∧ p≤89) ∧
      (∏ p ∈ wheel, (1-1/(p:ℚ))) = wheelDensity := by decide +kernel

theorem prime_count {a b : ℝ} (ha : 89≤a) (hab : a≤b) :
    (((interval a b).filter Nat.Prime).card:ℝ) ≤ (b-a)*(wheelDensity:ℝ)+2^24 := by
  classical
  have ha0 : 0≤a := (by norm_num : (0:ℝ) ≤89).trans ha
  have subset : (interval a b).filter Nat.Prime ⊆ sift wheel a b := by
    intro n hn
    obtain ⟨hi,np⟩ := mem_filter.mp hn
    obtain ⟨lower,upper⟩ := (mem_interval ha0 (ha0.trans hab)).mp hi
    apply (mem_sift ha0 (ha0.trans hab)).mpr
    refine ⟨⟨lower,upper⟩,?_⟩
    intro p hp hd
    obtain ⟨pr,lim⟩ := wheel_numbers.2.1 p hp
    rcases np.eq_one_or_self_of_dvd p hd with one | eq
    · exact pr.ne_one one
    · have hpr : (p:ℝ) ≤ 89 := by exact_mod_cast lim
      rw [eq] at hpr
      linarith only [hpr,ha,lower]
  have d : density wheel = (wheelDensity:ℝ) := by
    have q := congrArg (fun v : ℚ => (v:ℝ)) wheel_numbers.2.2
    push_cast at q
    exact q
  have w := (abs_le.mp (wheel_error wheel (fun p hp => (wheel_numbers.2.1 p hp).1) ha0 hab)).2
  rw [d,wheel_numbers.1] at w
  have c : (((interval a b).filter Nat.Prime).card:ℝ) ≤ (sift wheel a b).card :=
    by exact_mod_cast card_le_card subset
  linarith only [w,c]

private noncomputable def roots (a b : ℝ) (k : ℕ) : Finset ℕ := by
  classical
  exact (Icc 2 ⌊b⌋₊).filter (fun r => a<(r:ℝ)^k ∧ (r:ℝ)^k≤b)

/-- Spacing of integer powers, using the real lower endpoint to set the scale. -/
private theorem power_spacing {u v M : ℝ} (hu : 1≤u) (hv : u≤v) (hM : 0≤M)
    (j : ℕ) (hs : M^2 ≤ u^(j+2)) : (2*M)*(v-u) ≤ v^(j+2)-u^(j+2) := by
  have up : 0≤u := zero_le_one.trans hu
  have vp : 0≤v := up.trans hv
  have hpow : u^j ≤ v^j := pow_le_pow_left₀ up hv j
  have compare : M ≤ u^(j+1) := by
    apply (sq_le_sq₀ hM (pow_nonneg up _)).mp
    calc
      M^2 ≤ u^(j+2) := hs
      _ ≤ u^((j+1)*2) := pow_le_pow_right₀ hu (by omega)
      _ = _ := pow_mul _ _ _
  calc
    _ ≤ (2*u^(j+1))*(v-u) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left compare (by norm_num)) (sub_nonneg.mpr hv)
    _ ≤ _ := by
      rw [pow_succ u j, pow_add v j 2, pow_add u j 2]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hpow) (sq_nonneg v),
        mul_nonneg (pow_nonneg up j) (sq_nonneg (v-u))]

private theorem roots_count {a b M : ℝ} (hM : 0<M) (ha : M^2 ≤ a)
    (hab : a≤b) {k : ℕ} (hk : 2≤k) :
    ((roots a b k).card:ℝ) ≤ (b-a)/(2*M)+1 := by
  classical
  let S := roots a b k
  by_cases ne : S.Nonempty
  · let r := S.min' ne
    let t := S.max' ne
    have rm : r ∈ S := S.min'_mem ne
    have tm : t ∈ S := S.max'_mem ne
    have rt : r ≤ t := S.min'_le_max' ne
    have sub : S ⊆ Icc r t := fun n hn => mem_Icc.mpr ⟨S.min'_le n hn, S.le_max' n hn⟩
    have cn : S.card ≤ t-r+1 := (card_le_card sub).trans (by rw [Nat.card_Icc]; omega)
    have c : (S.card : ℝ) ≤ (t:ℝ)-r+1 := by
      exact_mod_cast (show S.card ≤ t-r+1 from cn)
    have rk : a < (r:ℝ)^k ∧ 2≤r :=
      ⟨(mem_filter.mp rm).2.1,(mem_Icc.mp (mem_filter.mp rm).1).1⟩
    have tk : (t:ℝ)^k ≤ b := (mem_filter.mp tm).2.2
    obtain ⟨j,rfl⟩ : ∃ j, k=j+2 := ⟨k-2,by omega⟩
    have ru : (1:ℝ) ≤ r := by exact_mod_cast (show 1≤r by omega)
    have trg : (r:ℝ) ≤ t := by exact_mod_cast rt
    have dist := power_spacing ru trg hM.le j (ha.trans rk.1.le)
    have md : (t:ℝ)-r ≤ (b-a)/(2*M) := by
      apply (le_div_iff₀ (by positivity)).2
      linarith only [dist,rk.1,tk]
    exact c.trans (by linarith only [md])
  · have h := Finset.not_nonempty_iff_eq_empty.mp ne
    change (S.card : ℝ) ≤ _
    rw [h]
    simp only [card_empty,Nat.cast_zero]
    exact add_nonneg (div_nonneg (sub_nonneg.mpr hab) (by positivity)) zero_le_one

private noncomputable def higher (a b : ℝ) : Finset ℕ := by
  classical
  exact (interval a b).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)

set_option maxRecDepth 16384 in
/-- Proper prime powers, counted without multiplicity. -/
theorem higher_count {a b M : ℝ} (hM : 0<M) (ha : M^2 ≤ a) (hab : a≤b)
    (hb : b<(2:ℝ)^70) :
    ((higher a b).card : ℝ) ≤ 70*((b-a)/(2*M)+1) := by
  classical
  let family (k : ℕ) := (roots a b k).image (fun n => n^k)
  let I := Icc (2:ℕ) 70
  have ap : 0≤a := (sq_nonneg M).trans ha
  have supp : higher a b ⊆ I.biUnion family := by
    intro n hn
    change n ∈ (interval a b).filter (fun v : ℕ => IsPrimePow v ∧ ¬v.Prime) at hn
    obtain ⟨hi,hp,hnp⟩ := mem_filter.mp hn
    obtain ⟨l,u⟩ := (mem_interval ap (ap.trans hab)).mp hi
    obtain ⟨r,k,pr,kp,eq⟩ := (isPrimePow_nat_iff n).mp hp
    have k2 : 2≤k := by
      by_contra! h
      have o : k=1 := by omega
      rw [o,pow_one] at eq
      exact hnp (eq ▸ pr)
    have k70 : k≤70 := by
      by_contra! gt
      have ge : (2:ℕ)^70 ≤ n := calc
        _ ≤ 2^k := pow_le_pow_right₀ (by norm_num) gt.le
        _ ≤ r^k := Nat.pow_le_pow_left pr.two_le _
        _ = n := eq
      have ge' : (2:ℝ)^70 ≤ n := by exact_mod_cast ge
      exact (not_lt_of_ge ge') (u.trans_lt hb)
    have rr : r ≤ n := calc
      r = r^1 := (pow_one r).symm
      _ ≤ r^k := pow_le_pow_right₀ pr.one_le kp
      _ = n := eq
    have powr : (r:ℝ)^k = n := by exact_mod_cast eq
    have rb : r ≤ ⌊b⌋₊ := (Nat.le_floor_iff (ap.trans hab)).mpr
      ((by exact_mod_cast rr : (r:ℝ)≤n).trans u)
    refine mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨k2,k70⟩,mem_image.mpr ⟨r,?_,eq⟩⟩
    apply mem_filter.mpr
    exact ⟨mem_Icc.mpr ⟨pr.two_le,rb⟩,by simpa only [powr] using And.intro l u⟩
  have total : (higher a b).card ≤ ∑ k ∈ I,(family k).card :=
    (card_le_card supp).trans card_biUnion_le
  have sumReal : ((higher a b).card:ℝ) ≤ ∑ k∈I,((family k).card:ℝ) := by exact_mod_cast total
  have rows : ∀ k∈I, ((family k).card:ℝ) ≤ (b-a)/(2*M)+1 := by
    intro k hk
    have c : ((family k).card:ℝ) ≤ (roots a b k).card :=
      by exact_mod_cast (Finset.card_image_le : (family k).card ≤ (roots a b k).card)
    exact c.trans (roots_count hM ha hab (mem_Icc.mp hk).1)
  have cnt : I.card=69 := by norm_num [I,Nat.card_Icc]
  have z : 0 ≤ (b-a)/(2*M)+1 := add_nonneg (div_nonneg (sub_nonneg.mpr hab) (by positivity)) zero_le_one
  calc
    _ ≤ _ := sumReal
    _ ≤ ∑ _k∈I, ((b-a)/(2*M)+1) := sum_le_sum rows
    _ = 69*((b-a)/(2*M)+1) := by simp [cnt]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) z

private theorem psi_difference {a b : ℝ} (hab : a≤b) :
    Chebyshev.psi b - Chebyshev.psi a = ∑ n∈interval a b, ArithmeticFunction.vonMangoldt n := by
  classical
  have ord : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  have both : Ioc (0:ℕ) ⌊a⌋₊ ∪ interval a b = Ioc 0 ⌊b⌋₊ := by
    ext n
    simp only [mem_union,interval,mem_Ioc]
    omega
  have dj : Disjoint (Ioc 0 ⌊a⌋₊) (interval a b) := by
    apply disjoint_left.mpr
    intro n hn hm
    exact (not_lt_of_ge (mem_Ioc.mp hn).2) (mem_Ioc.mp hm).1
  rw [Chebyshev.psi,Chebyshev.psi,← both,sum_union dj]
  ring

set_option maxRecDepth 16384 in
/-- Real half-open interval estimate used by the shifted triangular average. -/
theorem short_psi {a b M : ℝ} (ha : (3100000000:ℝ)^2 ≤ a)
    (hab : a≤b) (hb : b<(2:ℝ)^70) (hlog : Real.log b≤M) :
    Chebyshev.psi b-Chebyshev.psi a ≤
      M*(((wheelDensity:ℝ)+70/(2*3100000000))*(b-a)+((2:ℝ)^24+1+70)) := by
  classical
  let I := interval a b
  let T := I.filter IsPrimePow
  have ap : (89:ℝ)≤a := (by norm_num : (89:ℝ)≤3100000000^2).trans ha
  have ap0 : 0≤a := (by norm_num : (0:ℝ)≤89).trans ap
  have Mp : 0≤M := (Real.log_nonneg ((by norm_num : (1:ℝ)≤89).trans (ap.trans hab))).trans hlog
  have hsub : T ⊆ (I.filter Nat.Prime) ∪ higher a b := by
    intro n hn
    obtain ⟨hm,hp⟩ := mem_filter.mp hn
    by_cases prime : n.Prime
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,prime⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,hp,prime⟩)
  have hcount : (T.card:ℝ) ≤ ((I.filter Nat.Prime).card:ℝ) + (higher a b).card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have htot : (T.card:ℝ) ≤ ((wheelDensity:ℝ)+70/(2*3100000000))*(b-a)+((2:ℝ)^24+1+70) := by
    have first := prime_count ap hab
    have second := higher_count (a:=a) (b:=b) (M:=3100000000) (by norm_num) ha hab hb
    dsimp only [I] at hcount
    linarith only [hcount,first,second]
  have s : (∑ n∈I,ArithmeticFunction.vonMangoldt n) =
      ∑ n∈T,ArithmeticFunction.vonMangoldt n := by
    dsimp [T]
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases hp : IsPrimePow n
    · rw [ite_eq_left hp]
    · rw [ite_eq_right hp,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp]
  have terms : ∀ n∈T, ArithmeticFunction.vonMangoldt n ≤ M := by
    intro n hn
    have iv := (mem_interval ap0 (ap0.trans hab)).mp (mem_filter.mp hn).1
    exact ArithmeticFunction.vonMangoldt_le_log.trans ((Real.log_le_log (ap0.trans_lt iv.1) iv.2).trans hlog)
  rw [psi_difference hab]
  change (∑ n∈I,ArithmeticFunction.vonMangoldt n) ≤ _
  rw [s]
  calc
    _ ≤ ∑ _n∈T,M := sum_le_sum terms
    _ = M*(T.card:ℝ) := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left htot Mp

end GoldbachLocalSieve

namespace GoldbachShiftMass

open Real Finset

noncomputable def upSet (x : ℝ) : Finset ℕ := Finset.Icc 1 ⌊x⌋₊
noncomputable def downSet (x K : ℝ) : Finset ℕ := GoldbachLocalSieve.interval x (x*Real.exp K)
noncomputable abbrev jumpWeight (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n
noncomputable def leftDist (x : ℝ) (n : ℕ) : ℝ := Real.log x-Real.log (n:ℝ)
noncomputable def rightDist (x : ℝ) (n : ℕ) : ℝ := Real.log (n:ℝ)-Real.log x

def EdgeBound (x K B C : ℝ) : Prop :=
  ∀ a b : ℝ, x*Real.exp (-K) ≤ a → a≤b → b≤x*Real.exp K →
    Chebyshev.psi b-Chebyshev.psi a ≤ B*(b-a)+C

theorem mem_up {n : ℕ} {x : ℝ} (hx : 0≤x) :
    n ∈ upSet x ↔ 0<n ∧ (n:ℝ) ≤ x := by
  rw [upSet,Finset.mem_Icc,Nat.le_floor_iff hx]
  rfl

theorem mem_local {n : ℕ} {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    n ∈ GoldbachLocalSieve.interval a b ↔ a<(n:ℝ) ∧ (n:ℝ)≤b := by
  rw [GoldbachLocalSieve.interval,Finset.mem_Ioc,Nat.floor_lt ha,Nat.le_floor_iff hb]

theorem psi_interval {a b : ℝ} (hab : a≤b) :
    Chebyshev.psi b-Chebyshev.psi a = ∑ n ∈ GoldbachLocalSieve.interval a b,jumpWeight n := by
  classical
  have ord : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  have both : Ioc (0:ℕ) ⌊a⌋₊ ∪ GoldbachLocalSieve.interval a b = Ioc 0 ⌊b⌋₊ := by
    ext n
    simp only [mem_union,GoldbachLocalSieve.interval,mem_Ioc]
    omega
  have dj : Disjoint (Ioc 0 ⌊a⌋₊) (GoldbachLocalSieve.interval a b) := by
    apply disjoint_left.mpr
    intro n hn hm
    exact (not_lt_of_ge (mem_Ioc.mp hn).2) (mem_Ioc.mp hm).1
  rw [Chebyshev.psi,Chebyshev.psi,← both,sum_union dj]
  change _ = ∑ n∈GoldbachLocalSieve.interval a b,ArithmeticFunction.vonMangoldt n
  ring

private theorem upper_width {x K u : ℝ} (xp : 0≤x) (u0 : 0≤u) (uK : u≤K) :
    x*Real.exp u-x ≤ x*Real.exp K*u := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
  rw [Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne'] at h
  have h2 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr uK) u0
  have h3 : Real.exp u-1 ≤ Real.exp K*u := by linarith only [h,h2]
  calc
    _ = x*(Real.exp u-1) := by ring
    _ ≤ x*(Real.exp K*u) := mul_le_mul_of_nonneg_left h3 xp
    _ = _ := (mul_assoc _ _ _).symm

private theorem lower_width {x K u : ℝ} (xp : 0≤x) (u0 : 0≤u) (uK : u≤K) :
    x-x*Real.exp (-u) ≤ x*Real.exp K*u := by
  have hu : 1-Real.exp (-u) ≤ u := by linarith only [Real.add_one_le_exp (-u)]
  have e := Real.one_le_exp_iff.mpr (u0.trans uK)
  have w : u ≤ Real.exp K*u := by simpa using mul_le_mul_of_nonneg_right e u0
  calc
    _ = x*(1-Real.exp (-u)) := by ring
    _ ≤ x*(Real.exp K*u) := mul_le_mul_of_nonneg_left (hu.trans w) xp
    _ = _ := (mul_assoc _ _ _).symm

private theorem log_left_radius {x : ℝ} {n : ℕ} (xp : 0<x) (np : 0<(n:ℝ)) (u : ℝ) :
    leftDist x n < u ↔ x*Real.exp (-u)<n := by
  rw [← Real.log_lt_log_iff (mul_pos xp (Real.exp_pos (-u))) np,
      Real.log_mul xp.ne' (Real.exp_pos _).ne',Real.log_exp]
  unfold leftDist
  constructor <;> intro h <;> linarith only [h]

private theorem log_right_radius {x : ℝ} {n : ℕ} (xp : 0<x) (np : 0<(n:ℝ)) (u : ℝ) :
    rightDist x n < u ↔ (n:ℝ)<x*Real.exp u := by
  rw [← Real.log_lt_log_iff np (mul_pos xp (Real.exp_pos u)),
      Real.log_mul xp.ne' (Real.exp_pos _).ne',Real.log_exp]
  unfold rightDist
  constructor <;> intro h <;> linarith only [h]

theorem left_deficit {x K B C : ℝ} (xp : 0<x) (k0 : 0≤K) (b0 : 0≤B)
    (bound : EdgeBound x K B C) :
    (∑ n ∈ upSet x, jumpWeight n*(max (K-leftDist x n) 0)^2/2) ≤
      (B*x*Real.exp K)*K^3/6+C*K^2/2 := by
  classical
  apply Goldbach9c7eDesmoothing.quadratic_deficit _ _ _ k0
  · intro n hn
    obtain ⟨pos,h⟩ := (mem_up xp.le).mp hn
    exact sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast pos) h)
  · intro u hu
    have ep := mul_pos xp (Real.exp_pos (-u))
    have kk : 1≤Real.exp K := Real.one_le_exp_iff.mpr k0
    have ex : Real.exp (-u)≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.1)
    have hab : x*Real.exp (-u) ≤ x := by simpa using mul_le_mul_of_nonneg_left ex xp.le
    have hc : x*Real.exp (-K)≤x*Real.exp (-u) := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg hu.2)) xp.le
    have hupper : x≤x*Real.exp K := by simpa using mul_le_mul_of_nonneg_left kk xp.le
    have eq : (upSet x).filter (fun n => leftDist x n<u) = GoldbachLocalSieve.interval (x*Real.exp (-u)) x := by
      ext n
      rw [mem_filter,mem_up xp.le,mem_local ep.le xp.le]
      constructor
      · rintro ⟨⟨np,le⟩,dist⟩
        exact ⟨(log_left_radius xp (by exact_mod_cast np) u).mp dist,le⟩
      · rintro ⟨lt,le⟩
        have np := ep.trans lt
        exact ⟨⟨by exact_mod_cast np,le⟩,(log_left_radius xp np u).mpr lt⟩
    rw [eq,← psi_interval hab]
    calc
      _ ≤ B*(x-x*Real.exp (-u))+C := bound _ _ hc hab hupper
      _ ≤ B*(x*Real.exp K*u)+C := add_le_add_left (mul_le_mul_of_nonneg_left
        (lower_width xp.le hu.1 hu.2) b0) C
      _ = _ := by ring

theorem right_deficit {x K B C : ℝ} (xp : 0<x) (k0 : 0≤K) (b0 : 0≤B)
    (bound : EdgeBound x K B C) :
    (∑ n ∈ downSet x K, jumpWeight n*(max (K-rightDist x n) 0)^2/2) ≤
      (B*x*Real.exp K)*K^3/6+C*K^2/2 := by
  classical
  have top := mul_pos xp (Real.exp_pos K)
  apply Goldbach9c7eDesmoothing.quadratic_deficit _ _ _ k0
  · intro n hn
    have h := (mem_local xp.le top.le).mp hn
    exact sub_nonneg.mpr (Real.log_le_log xp h.1.le)
  · intro u hu
    have ep := mul_pos xp (Real.exp_pos u)
    have kk : Real.exp (-K) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr k0)
    have eu : 1≤Real.exp u := Real.one_le_exp_iff.mpr hu.1
    have hab : x ≤ x*Real.exp u := by simpa using mul_le_mul_of_nonneg_left eu xp.le
    have hv : x*Real.exp (-K)≤x := by simpa using mul_le_mul_of_nonneg_left kk xp.le
    have hupper := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu.2) xp.le
    have sub : (downSet x K).filter (fun n => rightDist x n<u) ⊆
        GoldbachLocalSieve.interval x (x*Real.exp u) := by
      intro n hn
      obtain ⟨hm,hD⟩ := mem_filter.mp hn
      obtain ⟨hl,_⟩ := (mem_local xp.le top.le).mp hm
      exact (mem_local xp.le ep.le).mpr ⟨hl,((log_right_radius xp (xp.trans hl) u).mp hD).le⟩
    calc
      _ ≤ ∑ n ∈ GoldbachLocalSieve.interval x (x*Real.exp u),jumpWeight n :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ = _ := (psi_interval hab).symm
      _ ≤ B*(x*Real.exp u-x)+C := bound _ _ hv hab hupper
      _ ≤ B*(x*Real.exp K*u)+C := add_le_add_left (mul_le_mul_of_nonneg_left
        (upper_width xp.le hu.1 hu.2) b0) C
      _ = _ := by ring

noncomputable def slope (M : ℝ) : ℝ :=
  M*((GoldbachLocalSieve.wheelDensity:ℝ)+70/(2*3100000000))
noncomputable def additive (M : ℝ) : ℝ := M*((2:ℝ)^24+1+70)

set_option maxRecDepth 16384 in
theorem edge_of_sieve {x K M : ℝ}
    (lo : (3100000000:ℝ)^2 ≤ x*Real.exp (-K)) (hi : x*Real.exp K < (2:ℝ)^70)
    (hlog : Real.log (x*Real.exp K)≤M) : EdgeBound x K (slope M) (additive M) := by
  intro a b hL hab hU
  have ha := lo.trans hL
  have bp := (by norm_num : (0:ℝ)<3100000000^2).trans_le (ha.trans hab)
  have h := GoldbachLocalSieve.short_psi (a:=a) (b:=b) (M:=M) ha hab (hU.trans_lt hi) ((Real.log_le_log bp hU).trans hlog)
  unfold slope additive
  linarith only [h]

end GoldbachShiftMass

namespace GoldbachLogWindow
open Real Complex Finset MeasureTheory Set
open scoped Interval
open Task284100d9Impl.SlimBase.GoldbachR581 (laplaceTransform)
open Task284100d9Impl.SlimBase.GoldbachR581.Triangular (upperReference lowerReference mellin window)

/-- Center y and relative log half-width d of the triangular summatory window. -/
noncomputable def primeWindow (y d : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊Real.exp d*y⌋₊,
    ArithmeticFunction.vonMangoldt n * window d (Real.log ((n:ℝ)/y))

noncomputable def averagedPrime (y d k : ℝ) : ℝ :=
  (∫ v in -(k/2)..k/2, primeWindow (y*Real.exp v) d)/k

noncomputable def boxAtOne (k : ℝ) : ℝ :=
  (Real.exp (k/2)-Real.exp (-(k/2)))/k

noncomputable def mainFactor (d : ℝ) : ℝ := (boxAtOne d)^2

/-- Signed Mellin multiplier of the centered log interval. -/
noncomputable def box (k : ℝ) (z : ℂ) : ℂ :=
  (Complex.exp (((k/2:ℝ):ℂ)*z)-Complex.exp (((-(k/2):ℝ):ℂ)*z))/((k:ℂ)*z)

theorem integral_box {k : ℝ} (hk : 0<k) {z : ℂ} (hz : z≠0) :
    (∫ v in -(k/2)..k/2, Complex.exp ((v:ℂ)*z)) = (k:ℂ)*box k z := by
  have funEq : (fun v : ℝ => Complex.exp ((v:ℂ)*z)) = fun v : ℝ => Complex.exp (z*(v:ℂ)) := by
    funext v
    rw [mul_comm]
  rw [funEq,integral_exp_mul_complex hz,box]
  rw [mul_comm z (((k/2:ℝ):ℂ)), mul_comm z (((-(k/2):ℝ):ℂ))]
  field_simp [hz,Complex.ofReal_ne_zero.mpr hk.ne']

theorem power_shift {y : ℝ} (hy : 0<y) (v : ℝ) (z : ℂ) :
    ((y*Real.exp v:ℝ):ℂ)^z = (y:ℂ)^z * Complex.exp ((v:ℂ)*z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hy (Real.exp_pos v)).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    ← Complex.ofReal_log (mul_pos hy (Real.exp_pos v)).le, ← Complex.ofReal_log hy.le,
    Real.log_mul hy.ne' (Real.exp_pos v).ne', Real.log_exp, Complex.ofReal_add, ← Complex.exp_add]
  congr 1
  ring

theorem upper_shift {y : ℝ} (hy : 0<y) (d v : ℝ) (z : ℂ) :
    upperReference (y*Real.exp v) d z = upperReference y d z * Complex.exp ((v:ℂ)*z) := by
  unfold upperReference
  rw [power_shift hy]
  ring

theorem avg_upper {y k : ℝ} (hy : 0<y) (hk : 0<k) (d : ℝ) {z : ℂ} (hz : z≠0) :
    (∫ v in -(k/2)..k/2, upperReference (y*Real.exp v) d z) =
      (k:ℂ)*(upperReference y d z*box k z) := by
  simp_rw [upper_shift hy d]
  rw [intervalIntegral.integral_const_mul, integral_box hk hz]
  ring

private theorem exp_diff_norm_sq (w : ℂ) :
    ‖Complex.exp w-Complex.exp (-w)‖^2 =
      4*((Real.sinh w.re)^2 + (Real.sin w.im)^2) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.exp_re,Complex.exp_im,Complex.neg_re,
    Complex.neg_im, Real.cos_neg,Real.sin_neg,Real.sinh_eq]
  let a := Real.exp w.re
  let b := Real.exp (-w.re)
  let c := Real.cos w.im
  let s := Real.sin w.im
  have ab : a*b=1 := by dsimp [a,b]; rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have cs : c^2+s^2=1 := Real.cos_sq_add_sin_sq _
  change (a*c-b*c)*(a*c-b*c)+(a*s-b*(-s))*(a*s-b*(-s)) =
    4*(((a-b)/2)^2+s^2)
  calc
    _ = (a-b)^2*(c^2+s^2)+4*(a*b)*s^2 := by ring
    _ = _ := by rw [ab,cs]; ring

theorem mellin_exact_norm {d : ℝ} (hd : 0<d) (z : ℂ) :
    ‖mellin d z‖ =
      4*((Real.sinh (d*z.re/2))^2+(Real.sin (d*z.im/2))^2)/(d^2*‖z‖^2) := by
  let w := (((d/2:ℝ):ℂ)*z)
  have wn : (((-(d/2):ℝ):ℂ)*z) = -w := by dsimp [w]; push_cast; ring
  have wr : w.re=d*z.re/2 := by dsimp only [w]; simp [Complex.mul_re]; ring
  have wi : w.im=d*z.im/2 := by dsimp only [w]; simp [Complex.mul_im]; ring
  unfold Task284100d9Impl.SlimBase.GoldbachR581.Triangular.mellin
  rw [wn]
  change ‖((Complex.exp w-Complex.exp (-w))/((d:ℂ)*z))^2‖=_
  rw [norm_pow,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,
    div_pow,mul_pow,exp_diff_norm_sq,wr,wi]

theorem upper_norm_on_line {y d : ℝ} (hy : 0<y) (hd : 0<d) {z : ℂ} (zr : z.re=1/2) :
    ‖upperReference y d z‖ =
      Real.sqrt y *
        (4*((Real.sinh (d/4))^2+(Real.sin (d*z.im/2))^2)/(d^2*‖z‖^3)) := by
  rw [upperReference,norm_div,norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy,
    mellin_exact_norm hd,zr,← Real.sqrt_eq_rpow]
  rw [show d*(1/2)/2=d/4 by ring]
  ring

private theorem box_re_bound {k : ℝ} (hk : 0<k) {z : ℂ} (h0 : 0≤z.re) (h1 : z.re≤1)
    {v : ℝ} (hv : v≤k/2) : ‖Complex.exp ((v:ℂ)*z)‖ ≤ Real.exp (k/2) := by
  rw [Complex.norm_exp]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hv h0).trans
    (by simpa using mul_le_mul_of_nonneg_left h1 (by linarith : 0≤k/2)))

theorem box_unit_bound {k : ℝ} (hk : 0<k) {z : ℂ} (h0 : 0<z.re) (h1 : z.re<1) :
    ‖box k z‖ ≤ Real.exp (k/2) := by
  have hz : z≠0 := by intro hz; rw [hz] at h0; simp at h0
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a:= -(k/2)) (b:=k/2)
    (f:=fun v : ℝ => Complex.exp ((v:ℂ)*z)) (C:=Real.exp (k/2)) (fun v hv =>
      box_re_bound hk h0.le h1.le (by rw [Set.uIoc_of_le (by linarith)] at hv; exact hv.2))
  rw [integral_box hk hz,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk,
    show k/2 - -(k/2)=k by ring,abs_of_pos hk] at b
  exact le_of_mul_le_mul_left (by simpa only [mul_comm k] using b) hk

theorem box_tail_bound {k : ℝ} (hk : 0<k) {z : ℂ} (h0 : 0<z.re) (h1 : z.re<1) (hi : 0 < |z.im|) :
    ‖box k z‖ ≤ 2*Real.exp (k/2)/(k * |z.im|) := by
  have plus := box_re_bound hk h0.le h1.le (le_refl (k/2))
  have minus := box_re_bound hk h0.le h1.le (show -(k/2)≤k/2 by linarith)
  rw [box,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
  exact div_le_div₀ (by positivity) ((norm_sub_le _ _).trans (by linarith only [plus,minus]))
    (mul_pos hk hi) (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) hk.le)

end GoldbachLogWindow

namespace GoldbachLogWindow
open Real Complex Finset MeasureTheory Set Filter
open scoped Interval
open Task284100d9Impl
open Task284100d9Impl.SlimBase.GoldbachR581.Triangular (upperReference lowerReference mellin window)

/- The elementary comparison bounds and absolutely convergent formula below
are derived from Goldbach's accepted triangular-window calculation. The
nontrivial zero series is retained as a complex sum until after averaging. -/
noncomputable def signal (y δ : ℝ) (z : ℂ) : ℂ := by
  classical
  exact if 0<z.re ∧ z.re<1 ∧ riemannZeta z=0 then
    (analyticOrderNatAt riemannZeta z:ℂ)*upperReference y δ z else 0

private lemma zeta_zero_count_simple {T : ℝ} (hT : 6 ≤ T) :
    ∃ Z : Finset ℂ,
      (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ riemannZeta s = 0) ∧
      (∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ 2 * T * Real.log T :=
  SlimBase.ZetaCaseQ1.zeta_zero_count_of_hIm (fun _ρ hρ => ZfrModA.zeta_zero_im_ge hρ) hT

private lemma mellin_one_real_eq {δ : ℝ} (_hδ : 0 < δ) :
    SlimBase.GoldbachR581.Triangular.mellin δ 1 =
      ((((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 : ℝ) : ℂ) := by
  unfold SlimBase.GoldbachR581.Triangular.mellin
  simp only [mul_one]
  push_cast
  rfl

private lemma exp_five_eighths_le_two : Real.exp (5 / 8 : ℝ) ≤ 2 := by
  have h1 : (Real.exp (5 / 8 : ℝ)) ^ 8 ≤ (2 : ℝ) ^ 8 := by
    rw [← Real.exp_nat_mul]
    have h5 : ((8 : ℕ) : ℝ) * (5 / 8 : ℝ) = (5 : ℕ) := by norm_num
    have hexp5 : Real.exp ((5 : ℕ) : ℝ) = (Real.exp 1) ^ 5 := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [h5, hexp5]
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h35 : (Real.exp 1) ^ 5 ≤ (3 : ℝ) ^ 5 := pow_le_pow_left₀ (Real.exp_nonneg 1) he3 5
    norm_num at h35 ⊢
    linarith
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h1

private lemma norm_lowerReference_le_cube_strip {z : ℂ} (hlo : 0 < z.re) (hhi : z.re < 1)
    (him : 0 < |z.im|) :
    ‖SlimBase.GoldbachR581.Triangular.lowerReference z‖ ≤ 130 / |z.im| ^ 3 := by
  have hz : z ≠ 0 := by intro h; rw [h] at hlo; simp at hlo
  have hM := Conjectures.Goldbach.GmSmoothingKernelMellin_aux.bound_closed (1 / 4 : ℝ) z (by norm_num) hz
  have hre38 : (((3 / 8 : ℝ) : ℂ) * z).re = (3 / 8 : ℝ) * z.re := by simp [Complex.mul_re]
  rw [SlimBase.GoldbachR581.Triangular.lowerReference, norm_div, norm_mul, Complex.norm_exp, hre38]
  have habs : |z.re| = z.re := abs_of_pos hlo
  rw [habs] at hM
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have him_le : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  calc
    Real.exp ((3 / 8 : ℝ) * z.re) * ‖SlimBase.GoldbachR581.Triangular.mellin (1 / 4) z‖ / ‖z‖
        ≤ Real.exp ((3 / 8 : ℝ) * z.re) *
            (4 * Real.exp ((1 / 4 : ℝ) * z.re) / ((1 / 4 : ℝ) ^ 2 * ‖z‖ ^ 2)) / ‖z‖ := by
          gcongr
          rw [SlimBase.GoldbachR581.Triangular.mellin]
          exact hM
    _ = 64 * Real.exp ((5 / 8 : ℝ) * z.re) / ‖z‖ ^ 3 := by
          rw [show (5 / 8 : ℝ) * z.re = (3 / 8 : ℝ) * z.re + (1 / 4 : ℝ) * z.re by ring, Real.exp_add]
          field_simp [hnorm_pos.ne']
          ring
    _ ≤ 64 * Real.exp (5 / 8 : ℝ) / |z.im| ^ 3 := by
          have hexp : Real.exp ((5 / 8 : ℝ) * z.re) ≤ Real.exp (5 / 8 : ℝ) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have hpow : |z.im| ^ 3 ≤ ‖z‖ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) him_le 3
          exact div_le_div₀ (by positivity) (by gcongr) (by positivity) hpow
    _ ≤ 130 / |z.im| ^ 3 := by
          have h2 := exp_five_eighths_le_two
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma norm_lowerReference_one_le :
    ‖SlimBase.GoldbachR581.Triangular.lowerReference 1‖ ≤ 20 := by
  have hm := Conjectures.Goldbach.GmSmoothingKernelMellin_aux.bound_int (1 / 4 : ℝ) 1 (by norm_num)
  have hid := Conjectures.Goldbach.GmSmoothingKernelMellin_aux.main_id (1 / 4 : ℝ) 1 (by norm_num) one_ne_zero
  rw [SlimBase.GoldbachR581.Triangular.lowerReference, div_one, norm_mul, Complex.norm_exp,
    show (((3 / 8 : ℝ) : ℂ) * 1).re = 3 / 8 by simp, SlimBase.GoldbachR581.Triangular.mellin, ← hid]
  have h1 : ‖∫ v in (-(1 / 4 : ℝ))..(1 / 4),
      (((1 / (1 / 4 : ℝ)) * (1 - |v| / (1 / 4 : ℝ)) : ℝ) : ℂ) * Complex.exp ((1 : ℂ) * (v : ℂ))‖ ≤
      Real.exp (1 / 4 : ℝ) := by
    simpa using hm
  calc
    Real.exp (3 / 8 : ℝ) * _ ≤ Real.exp (3 / 8 : ℝ) * Real.exp (1 / 4 : ℝ) := by gcongr
    _ = Real.exp (5 / 8 : ℝ) := by rw [← Real.exp_add]; norm_num
    _ ≤ 20 := exp_five_eighths_le_two.trans (by norm_num)

private lemma norm_upperReference_le {x y δ : ℝ} {z : ℂ} (hx : 0 < x) (hy : 0 < y)
    (hyx : y ≤ x * Real.exp δ) (hδ : 0 < δ) (hlo : 0 < z.re) (hhi : z.re < 1)
    (him : 0 < |z.im|) :
    ‖SlimBase.GoldbachR581.Triangular.upperReference y δ z‖ ≤
      x * Real.exp (2 * δ) * Real.exp (-Real.log x * (1 - z.re)) *
        min (1 / |z.im|) (4 / (δ ^ 2 * |z.im| ^ 3)) := by
  have hz : z ≠ 0 := by intro h; rw [h] at hlo; simp at hlo
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have him_le : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  have hy_pow : ‖(y : ℂ) ^ z‖ ≤ x * Real.exp δ * Real.exp (-Real.log x * (1 - z.re)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
    calc
      y ^ z.re ≤ (x * Real.exp δ) ^ z.re := Real.rpow_le_rpow hy.le hyx hlo.le
      _ = x ^ z.re * (Real.exp δ) ^ z.re := Real.mul_rpow hx.le (Real.exp_nonneg δ)
      _ = Real.exp (Real.log x * z.re) * Real.exp (δ * z.re) := by
        rw [Real.rpow_def_of_pos hx, ← Real.exp_mul]
      _ = x * Real.exp (-Real.log x * (1 - z.re)) * Real.exp (δ * z.re) := by
        have hxlog : Real.exp (Real.log x * z.re) = x * Real.exp (-Real.log x * (1 - z.re)) := by
          calc
            Real.exp (Real.log x * z.re) = Real.exp (Real.log x + (-Real.log x * (1 - z.re))) := by
              congr 1; ring
            _ = Real.exp (Real.log x) * Real.exp (-Real.log x * (1 - z.re)) := Real.exp_add _ _
            _ = x * Real.exp (-Real.log x * (1 - z.re)) := by rw [Real.exp_log hx]
        rw [hxlog]
      _ ≤ x * Real.exp (-Real.log x * (1 - z.re)) * Real.exp δ := by
        have hde : Real.exp (δ * z.re) ≤ Real.exp δ := Real.exp_le_exp.mpr (by nlinarith)
        exact mul_le_mul_of_nonneg_left hde (by positivity)
      _ = x * Real.exp δ * Real.exp (-Real.log x * (1 - z.re)) := by ring
  have hm1 : ‖SlimBase.GoldbachR581.Triangular.mellin δ z‖ ≤ Real.exp δ := by
    rw [SlimBase.GoldbachR581.Triangular.mellin,
      ← Conjectures.Goldbach.GmSmoothingKernelMellin_aux.main_id δ z hδ hz]
    exact (Conjectures.Goldbach.GmSmoothingKernelMellin_aux.bound_int δ z hδ).trans
      (Real.exp_le_exp.mpr (by rw [abs_of_pos hlo]; nlinarith))
  have hm2 : ‖SlimBase.GoldbachR581.Triangular.mellin δ z‖ ≤ 4 * Real.exp δ / (δ ^ 2 * |z.im| ^ 2) := by
    have hM := Conjectures.Goldbach.GmSmoothingKernelMellin_aux.bound_closed δ z hδ hz
    rw [abs_of_pos hlo] at hM
    refine hM.trans ?_
    have hexp : Real.exp (δ * z.re) ≤ Real.exp δ := Real.exp_le_exp.mpr (by nlinarith)
    have hpow : |z.im| ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) him_le 2
    exact div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)
  rw [SlimBase.GoldbachR581.Triangular.upperReference, norm_div, norm_mul]
  have h2δ : Real.exp δ * Real.exp δ = Real.exp (2 * δ) := by rw [← Real.exp_add]; ring_nf
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · calc
      ‖(y : ℂ) ^ z‖ * ‖SlimBase.GoldbachR581.Triangular.mellin δ z‖ / ‖z‖
          ≤ (x * Real.exp δ * Real.exp (-Real.log x * (1 - z.re))) * Real.exp δ / |z.im| := by
        exact div_le_div₀ (by positivity)
          (mul_le_mul hy_pow hm1 (norm_nonneg _) (by positivity)) him him_le
      _ = x * Real.exp (2 * δ) * Real.exp (-Real.log x * (1 - z.re)) * (1 / |z.im|) := by
        rw [← h2δ]; ring
  · calc
      ‖(y : ℂ) ^ z‖ * ‖SlimBase.GoldbachR581.Triangular.mellin δ z‖ / ‖z‖
          ≤ (x * Real.exp δ * Real.exp (-Real.log x * (1 - z.re))) *
              (4 * Real.exp δ / (δ ^ 2 * |z.im| ^ 2)) / |z.im| := by
        exact div_le_div₀ (by positivity)
          (mul_le_mul hy_pow hm2 (norm_nonneg _) (by positivity)) him him_le
      _ = x * Real.exp (2 * δ) * Real.exp (-Real.log x * (1 - z.re)) * (4 / (δ ^ 2 * |z.im| ^ 3)) := by
        rw [← h2δ]; field_simp [hδ.ne', him.ne']

private lemma sum_mul_quarter_pow_le (M : ℕ) :
    (∑ m ∈ Finset.range M, ((m : ℝ) * (1 / 4 : ℝ) ^ m)) ≤ 4 / 9 := by
  have htele : ∀ n : ℕ,
      (∑ m ∈ Finset.range n, ((m : ℝ) * (1 / 4 : ℝ) ^ m)) =
        4 / 9 - (4 / 9 + (4 / 3 : ℝ) * (n : ℝ)) * (1 / 4 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ, pow_succ]
      ring
  rw [htele M]
  have hnn : 0 ≤ (4 / 9 + (4 / 3 : ℝ) * (M : ℝ)) * (1 / 4 : ℝ) ^ M := by positivity
  linarith

private lemma sum_quarter_pow_le (M : ℕ) :
    (∑ m ∈ Finset.range M, (1 / 4 : ℝ) ^ m) ≤ 4 / 3 := by
  have htele : ∀ n : ℕ,
      (∑ m ∈ Finset.range n, (1 / 4 : ℝ) ^ m) = 4 / 3 - (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [htele M]
  have hnn : 0 ≤ (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ M := by positivity
  linarith

private lemma tsum_tail_inv_cube_bound {T₀ A : ℝ} (hT₀ : 6 ≤ T₀) (hA : 0 ≤ A)
    {f : ℂ → ℝ} (hf_nn : ∀ z, 0 ≤ f z)
    (hf_bd : ∀ z, f z ≠ 0 →
      0 < z.re ∧ z.re < 1 ∧ T₀ ≤ |z.im| ∧ riemannZeta z = 0 ∧
        f z ≤ A * (analyticOrderNatAt riemannZeta z : ℝ) / |z.im| ^ 3) :
    Summable f ∧ (∑' z : ℂ, f z) ≤ 8 * A * Real.log (2 * T₀) / T₀ ^ 2 := by
  classical
  have hT₀pos : 0 < T₀ := by linarith
  have hfin : ∀ s : Finset ℂ, (∑ z ∈ s, f z) ≤ 8 * A * Real.log (2 * T₀) / T₀ ^ 2 := by
    intro s
    have hexM : ∃ M : ℕ, ∀ z ∈ s, |z.im| < T₀ * (2 : ℝ) ^ M := by
      have hmax : ∃ B : ℝ, ∀ z ∈ s, |z.im| ≤ B := by
        by_cases hs : s.Nonempty
        · refine ⟨(s.image (fun z : ℂ => |z.im|)).max' (hs.image (fun z : ℂ => |z.im|)), fun z hz => ?_⟩
          exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun w : ℂ => |w.im|) hz)
        · rw [Finset.not_nonempty_iff_eq_empty] at hs
          exact ⟨0, fun z hz => by simp [hs] at hz⟩
      obtain ⟨B, hB⟩ := hmax
      obtain ⟨M, hM⟩ := exists_nat_gt (max B 0 / T₀)
      refine ⟨M, fun z hz => ?_⟩
      have hpow : (M : ℝ) ≤ (2 : ℝ) ^ M := by
        exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
      have h1 : B / T₀ < (M : ℝ) := (div_le_div_of_nonneg_right (le_max_left B 0) hT₀pos.le).trans_lt hM
      have h2 : B < T₀ * (M : ℝ) := by linarith [(div_lt_iff₀ hT₀pos).mp h1]
      have h3 : T₀ * (M : ℝ) ≤ T₀ * (2 : ℝ) ^ M := mul_le_mul_of_nonneg_left hpow hT₀pos.le
      linarith [hB z hz]
    obtain ⟨M, hM⟩ := hexM
    let shell (m : ℕ) : Finset ℂ :=
      s.filter (fun z => f z ≠ 0 ∧ T₀ * (2 : ℝ) ^ m ≤ |z.im| ∧ |z.im| < T₀ * (2 : ℝ) ^ (m + 1))
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range M) : Set ℕ) shell := by
      intro i _ j _ hij
      change Disjoint (shell i) (shell j)
      rw [Finset.disjoint_left]
      intro z hzi hzj
      have hi := (Finset.mem_filter.mp hzi).2.2
      have hj := (Finset.mem_filter.mp hzj).2.2
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · have hle : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hlt
        nlinarith [hi.2, hj.1]
      · have hle : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num) hlt
        nlinarith [hj.2, hi.1]
    have hcov : s.filter (fun z => f z ≠ 0) ⊆ (Finset.range M).biUnion shell := by
      intro z hz
      obtain ⟨hzs, hfnz⟩ := Finset.mem_filter.mp hz
      have hlo := (hf_bd z hfnz).2.2.1
      have hhi := hM z hzs
      have hex_m : ∃ m < M, T₀ * (2 : ℝ) ^ m ≤ |z.im| ∧ |z.im| < T₀ * (2 : ℝ) ^ (m + 1) := by
        have hS : {m : ℕ | T₀ * (2 : ℝ) ^ m ≤ |z.im|}.Finite := by
          refine (Set.finite_lt_nat M).subset fun m hm => ?_
          change m < M
          by_contra hge
          have hle : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
          have : T₀ * (2 : ℝ) ^ M ≤ T₀ * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_left hle hT₀pos.le
          have hm' : T₀ * (2 : ℝ) ^ m ≤ |z.im| := hm
          linarith
        have hne : hS.toFinset.Nonempty := ⟨0, hS.mem_toFinset.mpr (by simpa using hlo)⟩
        let m := hS.toFinset.max' hne
        have hm_le : T₀ * (2 : ℝ) ^ m ≤ |z.im| := hS.mem_toFinset.mp (Finset.max'_mem _ hne)
        have hm_lt : m < M := by
          by_contra hge
          have hle : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
          nlinarith
        have hsucc : |z.im| < T₀ * (2 : ℝ) ^ (m + 1) := by
          by_contra hge; push Not at hge
          have hmem : m + 1 ∈ hS.toFinset := hS.mem_toFinset.mpr hge
          have := Finset.le_max' _ _ hmem
          omega
        exact ⟨m, hm_lt, hm_le, hsucc⟩
      obtain ⟨m, hmM, hm1, hm2⟩ := hex_m
      exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hmM,
        Finset.mem_filter.mpr ⟨hzs, hfnz, hm1, hm2⟩⟩
    have hshell_bd (m : ℕ) :
        (∑ z ∈ shell m, f z) ≤
          (4 * A / T₀ ^ 2) * (Real.log (2 * T₀) + (m : ℝ)) * (1 / 4 : ℝ) ^ m := by
      have hTm6 : 6 ≤ T₀ * (2 : ℝ) ^ (m + 1) := by
        have h21 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
        nlinarith
      obtain ⟨Z, hZmem, hZcnt⟩ := zeta_zero_count_simple hTm6
      have hsub : shell m ⊆ Z := by
        intro z hz
        obtain ⟨_, hfnz, _, hlt⟩ := Finset.mem_filter.mp hz
        obtain ⟨h1, h2, _, h4, _⟩ := hf_bd z hfnz
        exact (hZmem z).mpr ⟨h1, h2, hlt.le, h4⟩
      have hpow_pos : 0 < T₀ * (2 : ℝ) ^ m := by positivity
      calc
        (∑ z ∈ shell m, f z)
            ≤ ∑ z ∈ shell m, A * (analyticOrderNatAt riemannZeta z : ℝ) / (T₀ * (2 : ℝ) ^ m) ^ 3 := by
          refine Finset.sum_le_sum fun z hz => ?_
          obtain ⟨_, hfnz, hge, _⟩ := Finset.mem_filter.mp hz
          refine (hf_bd z hfnz).2.2.2.2.trans ?_
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ hpow_pos.le hge 3)
        _ = (A / (T₀ * (2 : ℝ) ^ m) ^ 3) * ∑ z ∈ shell m, (analyticOrderNatAt riemannZeta z : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => by ring
        _ ≤ (A / (T₀ * (2 : ℝ) ^ m) ^ 3) * ∑ z ∈ Z, (analyticOrderNatAt riemannZeta z : ℝ) := by
          gcongr
        _ ≤ (A / (T₀ * (2 : ℝ) ^ m) ^ 3) * (2 * (T₀ * (2 : ℝ) ^ (m + 1)) * Real.log (T₀ * (2 : ℝ) ^ (m + 1))) := by
          gcongr
        _ = (4 * A / T₀ ^ 2) * Real.log (T₀ * (2 : ℝ) ^ (m + 1)) * (1 / 4 : ℝ) ^ m := by
          have hpow1 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ]; ring
          have hpow4 : (1 / 4 : ℝ) ^ m = 1 / ((2 : ℝ) ^ m) ^ 2 := by
            rw [one_div_pow, show ((2 : ℝ) ^ m) ^ 2 = (4 : ℝ) ^ m by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num]
          rw [hpow1, hpow4]
          field_simp [hT₀pos.ne', (show (2 : ℝ) ^ m ≠ 0 by positivity)]
          ring
        _ ≤ (4 * A / T₀ ^ 2) * (Real.log (2 * T₀) + (m : ℝ)) * (1 / 4 : ℝ) ^ m := by
          have hlog : Real.log (T₀ * (2 : ℝ) ^ (m + 1)) ≤ Real.log (2 * T₀) + (m : ℝ) := by
            rw [show T₀ * (2 : ℝ) ^ (m + 1) = (2 * T₀) * (2 : ℝ) ^ m by rw [pow_succ]; ring,
              Real.log_mul (by positivity) (by positivity), Real.log_pow]
            have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
            nlinarith
          gcongr
    have hlog12 : (2 : ℝ) ≤ Real.log (2 * T₀) := by
      have h1 : (2 : ℝ) ^ 3 ≤ 2 * T₀ := by linarith
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2; norm_num at h2; linarith [Real.log_two_gt_d9]
    calc
      (∑ z ∈ s, f z) = ∑ z ∈ s.filter (fun z => f z ≠ 0), f z := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun z hzs hnot => ?_
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hzs, hne⟩)
      _ ≤ ∑ z ∈ (Finset.range M).biUnion shell, f z :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun z _ _ => hf_nn z)
      _ = ∑ m ∈ Finset.range M, ∑ z ∈ shell m, f z := Finset.sum_biUnion hdisj
      _ ≤ ∑ m ∈ Finset.range M, (4 * A / T₀ ^ 2) * (Real.log (2 * T₀) + (m : ℝ)) * (1 / 4 : ℝ) ^ m :=
        Finset.sum_le_sum fun m _ => hshell_bd m
      _ = (4 * A / T₀ ^ 2) * (Real.log (2 * T₀) * (∑ m ∈ Finset.range M, (1 / 4 : ℝ) ^ m) +
            ∑ m ∈ Finset.range M, (m : ℝ) * (1 / 4 : ℝ) ^ m) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ (4 * A / T₀ ^ 2) * (Real.log (2 * T₀) * (4 / 3 : ℝ) + 4 / 9) := by
        gcongr
        · exact sum_quarter_pow_le M
        · exact sum_mul_quarter_pow_le M
      _ ≤ (4 * A / T₀ ^ 2) * (2 * Real.log (2 * T₀)) := by
        gcongr
        linarith
      _ = 8 * A * Real.log (2 * T₀) / T₀ ^ 2 := by ring
  exact ⟨summable_of_sum_le hf_nn hfin, Real.tsum_le_of_sum_le hf_nn hfin⟩


theorem signed_full {y δ : ℝ} (hy : 2≤y) (hδ : 0<δ) (hd : δ≤1/2) :
    Summable (fun z : ℂ => ‖signal y δ z‖) ∧
    ‖((primeWindow y δ-y*mainFactor δ : ℝ):ℂ)+(∑' z : ℂ,signal y δ z)‖
      ≤ 5*(Real.log y+δ-1/8)+250 := by
  classical
  let U : ℂ → ℝ := fun z =>
    if 0<z.re ∧ z.re<1 ∧ riemannZeta z=0 then
      (analyticOrderNatAt riemannZeta z:ℝ)*‖SlimBase.GoldbachR581.Triangular.upperReference y δ z‖ else 0
  have hypos : 0 < y := by linarith
  let H := SlimBase.GoldbachR581.Triangular.goldbachWindow y δ
  have he := SlimBase.GoldbachR581.Triangular.goldbachWindow_endpoints hy hδ hd
  have hcont : Continuous H := continuous_iff_continuousAt.mpr fun t =>
    (SlimBase.GoldbachR581.Triangular.difference_hasDerivAt (c := Real.log y) (c₀ := 3 / 8) (d₀ := 1 / 4)
      hδ (by norm_num) t).continuousAt
  have hsupp : tsupport H ⊆ Icc (1 / 8 : ℝ) (Real.log y + δ) :=
    SlimBase.GoldbachR581.Triangular.difference_tsupport hδ (by norm_num) he.1 he.2
  have hDecay : SlimBase.GoldbachR581.HasLaplaceCubicDecay H (1 / 8) (Real.log y + δ) :=
    SlimBase.GoldbachR581.Triangular.laplace_difference_cubic_decay hδ (by norm_num) he.1 he.2
  have hab : (1 / 8 : ℝ) ≤ Real.log y + δ := by
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hy
    linarith [Real.log_two_gt_d9]
  have hmain := SlimExplicitFormula.zeta_mangoldtSum_eq_full_zero_sums_of_cubic_inst
    hcont hsupp hab hDecay (by norm_num)
  have hprime_real := SlimBase.GoldbachR581.Triangular.goldbachWindow_mangoldt_sum_zeta hy hδ
  have hlap (z : ℂ) (hz : z ≠ 0) :
      SlimBase.GoldbachR581.laplaceTransform H z =
        SlimBase.GoldbachR581.Triangular.upperReference y δ z - SlimBase.GoldbachR581.Triangular.lowerReference z := by
    change SlimBase.GoldbachR581.Triangular.laplace
      (SlimBase.GoldbachR581.Triangular.difference (Real.log y) δ (3 / 8) (1 / 4)) z = _
    rw [SlimBase.GoldbachR581.Triangular.laplace_difference hδ (by norm_num) hz, sub_div,
      SlimBase.GoldbachR581.Triangular.upperReference, SlimBase.GoldbachR581.Triangular.lowerReference,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hypos.ne'),
      ← Complex.ofReal_log hypos.le]
  have hlap1 : SlimBase.GoldbachR581.laplaceTransform H 1 =
      (((y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 : ℝ) : ℂ)) -
      SlimBase.GoldbachR581.Triangular.lowerReference 1 := by
    rw [hlap 1 one_ne_zero, SlimBase.GoldbachR581.Triangular.upperReference, Complex.cpow_one, div_one,
      mellin_one_real_eq hδ, Complex.ofReal_mul]
  have htriv : ‖∑' n : ℕ, SlimBase.GoldbachR581.laplaceTransform H (-(2 * ((n : ℂ) + 1)))‖ ≤
      5 * (Real.log y + δ - 1 / 8) := by
    change ‖∑' n : ℕ, SlimBase.GoldbachR581.Triangular.laplace H (-(2 * ((n : ℂ) + 1)))‖ ≤ _
    refine SlimBase.GoldbachR581.Triangular.norm_laplace_tsum_of_negative_real_parts hab hcont hsupp
      (SlimBase.GoldbachR581.Triangular.norm_difference_le_one hδ (by norm_num)) _ ?_
    intro n
    simp only [Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.add_re,
      Complex.natCast_re, Complex.one_re, zero_mul, sub_zero]
    linarith
  let Lc : ℂ → ℂ := fun z =>
    if 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0 then
      (analyticOrderNatAt riemannZeta z : ℂ) * SlimBase.GoldbachR581.Triangular.lowerReference z else 0
  let Uc : ℂ → ℂ := fun z =>
    if 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0 then
      (analyticOrderNatAt riemannZeta z : ℂ) * SlimBase.GoldbachR581.Triangular.upperReference y δ z else 0
  have hL_tail := tsum_tail_inv_cube_bound (T₀ := 6) (A := 130) (by norm_num) (by norm_num)
    (f := fun z => ‖Lc z‖) (fun _ => norm_nonneg _) (by
      intro z hz
      have hRoot : 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0 := by
        by_contra h; exact hz (by simp [Lc, h])
      have him6 : (6 : ℝ) ≤ |z.im| := by
        have := ZfrModA.zeta_zero_im_ge (ZfrModA.riemannXi_eq_zero_of_riemannZeta_eq_zero hRoot.1 hRoot.2.1 hRoot.2.2)
        linarith
      refine ⟨hRoot.1, hRoot.2.1, him6, hRoot.2.2, ?_⟩
      dsimp [Lc]
      rw [ite_eq_left hRoot, norm_mul, Complex.norm_natCast]
      have hlr := norm_lowerReference_le_cube_strip hRoot.1 hRoot.2.1 (by linarith)
      exact (mul_le_mul_of_nonneg_left hlr (Nat.cast_nonneg _)).trans_eq (by ring))
  have hL_bd : (∑' z : ℂ, ‖Lc z‖) ≤ 230 := by
    refine hL_tail.2.trans ?_
    have hlog12 : Real.log (2 * (6 : ℝ)) ≤ 3 := by
      have h1 : (2 * 6 : ℝ) ≤ (2 : ℝ) ^ 4 := by norm_num
      have hl := Real.log_le_log (by positivity) h1
      conv_rhs at hl => rw [Real.log_pow]
      have h4 : ((4 : ℕ) : ℝ) * Real.log 2 ≤ 3 := by norm_num; linarith [Real.log_two_lt_d9]
      exact hl.trans h4
    have h8 : 8 * (130 : ℝ) * Real.log (2 * 6) / 6 ^ 2 ≤ 8 * 130 * 3 / 36 := by
      rw [show (6 : ℝ) ^ 2 = 36 by norm_num]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog12 (by norm_num)) (by norm_num)
    linarith
  have hU_eq : ∀ z, ‖Uc z‖ = U z := by
    intro z; dsimp [Uc, U]
    split_ifs <;> simp
  have hU_tail := tsum_tail_inv_cube_bound (T₀ := 6)
    (A := 4 * y * Real.exp (2 * δ) / δ ^ 2) (by norm_num) (by positivity)
    (f := U) (fun z => by rw [← hU_eq z]; exact norm_nonneg _) (by
      intro z hz
      have hRoot : 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0 := by
        by_contra h; exact hz (by simp [U, h])
      have him6 : (6 : ℝ) ≤ |z.im| := by
        have := ZfrModA.zeta_zero_im_ge (ZfrModA.riemannXi_eq_zero_of_riemannZeta_eq_zero hRoot.1 hRoot.2.1 hRoot.2.2)
        linarith
      refine ⟨hRoot.1, hRoot.2.1, him6, hRoot.2.2, ?_⟩
      dsimp [U]
      rw [ite_eq_left hRoot]
      have hur := norm_upperReference_le hypos hypos
        (by nlinarith only [Real.add_one_le_exp δ, hδ, hypos]) hδ hRoot.1 hRoot.2.1 (by linarith)
      have hmin : min (1 / |z.im|) (4 / (δ ^ 2 * |z.im| ^ 3)) ≤ 4 / (δ ^ 2 * |z.im| ^ 3) :=
        min_le_right _ _
      have hexp1 : Real.exp (-Real.log y * (1 - z.re)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hlogy : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
        nlinarith only [hRoot.2.1, hlogy]
      have hur' : ‖SlimBase.GoldbachR581.Triangular.upperReference y δ z‖ ≤
          4 * y * Real.exp (2 * δ) / δ ^ 2 / |z.im| ^ 3 := by
        calc
          ‖SlimBase.GoldbachR581.Triangular.upperReference y δ z‖
              ≤ y * Real.exp (2 * δ) * Real.exp (-Real.log y * (1 - z.re)) *
                  (4 / (δ ^ 2 * |z.im| ^ 3)) :=
            hur.trans (mul_le_mul_of_nonneg_left hmin (by positivity))
          _ ≤ y * Real.exp (2 * δ) * 1 * (4 / (δ ^ 2 * |z.im| ^ 3)) := by gcongr
          _ = 4 * y * Real.exp (2 * δ) / δ ^ 2 / |z.im| ^ 3 := by ring
      exact (mul_le_mul_of_nonneg_left hur' (Nat.cast_nonneg _)).trans_eq (by ring))
  have hUc_sum : Summable Uc := (hU_tail.1.congr fun z => (hU_eq z).symm).of_norm
  have hLc_sum : Summable Lc := hL_tail.1.of_norm
  have hcrit : (∑' z : ℂ, if 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0 then
        (analyticOrderNatAt riemannZeta z : ℂ) * SlimBase.GoldbachR581.laplaceTransform H z else 0) =
      (∑' z, Uc z) - ∑' z, Lc z := by
    have hpt (z : ℂ) : (if 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0 then
        (analyticOrderNatAt riemannZeta z : ℂ) * SlimBase.GoldbachR581.laplaceTransform H z else 0) =
        Uc z - Lc z := by
      dsimp [Uc, Lc]
      by_cases hRoot : 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0
      · have hz0 : z ≠ 0 := by intro h; rw [h] at hRoot; simp at hRoot
        rw [ite_eq_left hRoot, ite_eq_left hRoot, ite_eq_left hRoot, hlap z hz0, mul_sub]
      · rw [ite_eq_right hRoot, ite_eq_right hRoot, ite_eq_right hRoot, sub_zero]
    simp_rw [hpt]
    exact hUc_sum.tsum_sub hLc_sum
  refine ⟨?_, ?_⟩
  · change Summable (fun z => ‖Uc z‖)
    exact hU_tail.1.congr (fun z => (hU_eq z).symm)
  have hdiff_eq :
      (((∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ArithmeticFunction.vonMangoldt n * SlimBase.GoldbachR581.Triangular.window δ (Real.log ((n : ℝ) / y))) -
          y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 : ℝ) : ℂ) =
        -(∑' z, Uc z) + ((∑' z, Lc z) - SlimBase.GoldbachR581.Triangular.lowerReference 1 -
          ∑' n : ℕ, SlimBase.GoldbachR581.laplaceTransform H (-(2 * ((n : ℂ) + 1)))) := by
    rw [Complex.ofReal_sub, ← hprime_real, hmain, hlap1, hcrit]
    ring
  have h2 : ‖(∑' z, Lc z) - SlimBase.GoldbachR581.Triangular.lowerReference 1 -
      ∑' n : ℕ, SlimBase.GoldbachR581.laplaceTransform H (-(2 * ((n : ℂ) + 1)))‖ ≤
      (∑' z, ‖Lc z‖) + ‖SlimBase.GoldbachR581.Triangular.lowerReference 1‖ +
      ‖∑' n : ℕ, SlimBase.GoldbachR581.laplaceTransform H (-(2 * ((n : ℂ) + 1)))‖ := by
    have h2a := norm_sub_le ((∑' z, Lc z) - SlimBase.GoldbachR581.Triangular.lowerReference 1)
      (∑' n : ℕ, SlimBase.GoldbachR581.laplaceTransform H (-(2 * ((n : ℂ) + 1))))
    have h2b := norm_sub_le (∑' z, Lc z) (SlimBase.GoldbachR581.Triangular.lowerReference 1)
    have h2c := norm_tsum_le_tsum_norm hL_tail.1
    linarith
  calc
    _ = ‖(∑' z, Lc z)-SlimBase.GoldbachR581.Triangular.lowerReference 1-
           ∑' n:ℕ,SlimBase.GoldbachR581.laplaceTransform H (-(2*((n:ℂ)+1)))‖ := by
      change ‖(((∑ n ∈ Finset.Icc 1 ⌊Real.exp δ*y⌋₊,
          ArithmeticFunction.vonMangoldt n * SlimBase.GoldbachR581.Triangular.window δ (Real.log ((n:ℝ)/y)))-
          y*((Real.exp (δ/2)-Real.exp (-(δ/2)))/δ)^2:ℝ):ℂ)+(∑' z,Uc z)‖=_
      rw [hdiff_eq]
      congr 1
      abel
    _ ≤ _ := by linarith only [h2,hL_bd,norm_lowerReference_one_le,htriv]

/-- Common finite truncation, before bounding the arguments of its summands. -/
theorem signed_finite {y d V : ℝ} (hy : 2≤y) (hd : 0<d) (hdh : d≤1/2) (hV : 6≤V)
    (Z : Finset ℂ)
    (hZ : ∀ z, z∈Z ↔ 0<z.re ∧ z.re<1 ∧ |z.im|≤V ∧ riemannZeta z=0) :
    ‖((primeWindow y d-y*mainFactor d:ℝ):ℂ)+
      ∑ z∈Z,(analyticOrderNatAt riemannZeta z:ℂ)*upperReference y d z‖ ≤
      5*(Real.log y+d-1/8)+250 + 8*(4*y*Real.exp (2*d)/d^2)*Real.log (2*V)/V^2 := by
  classical
  have yp : 0<y := by linarith only [hy]
  let inside (z:ℂ) := if z∈Z then signal y d z else 0
  let outside (z:ℂ) := if z∈Z then 0 else signal y d z
  have tail := tsum_tail_inv_cube_bound (T₀:=V) (A:=4*y*Real.exp (2*d)/d^2)
    hV (by positivity) (f:=fun z=>‖outside z‖) (fun _=>norm_nonneg _) (fun z nz=>by
      have hm : z∉Z := by intro h; exact nz (by simp [outside,h])
      have root : 0<z.re ∧ z.re<1 ∧ riemannZeta z=0 := by
        by_contra nr
        exact nz (by simp [outside,hm,signal,nr])
      have hheight : V < |z.im| := lt_of_not_ge (fun h=>hm ((hZ z).mpr ⟨root.1,root.2.1,h,root.2.2⟩))
      refine ⟨root.1,root.2.1,hheight.le,root.2.2,?_⟩
      have hyx : y ≤ y*Real.exp d :=
        le_mul_of_one_le_right yp.le (Real.one_le_exp hd.le)
      have hu := norm_upperReference_le yp yp hyx hd root.1 root.2.1 (by linarith only [hV,hheight])
      have hc : Real.exp (-Real.log y*(1-z.re)) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.log_nonneg (by linarith only [hy])))
          (sub_nonneg.mpr root.2.1.le))
      have hb := hu.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
      have hprod := mul_le_mul_of_nonneg_left hc (show 0≤y*Real.exp (2*d) by positivity)
      have hb' : ‖upperReference y d z‖ ≤ 4*y*Real.exp (2*d)/d^2/|z.im|^3 := calc
        _ ≤ _ := hb
        _ ≤ (y*Real.exp (2*d)*1)*(4/(d^2*|z.im|^3)) :=
          mul_le_mul_of_nonneg_right hprod (by positivity)
        _ = _ := by ring
      simp only [outside,signal,ite_eq_right hm,ite_eq_left root,norm_mul,Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg _)).trans_eq (by ring))
  have hin : ∀ z∉Z, inside z=0 := by intro z hz; simp [inside,hz]
  have hsumi : Summable inside := summable_of_ne_finset_zero hin
  have hout : Summable outside := tail.1.of_norm
  have splitTerm : ∀ z,signal y d z=inside z+outside z := by
    intro z
    by_cases hz : z∈Z <;> simp [inside,outside,hz]
  have split : (∑' z,signal y d z) =
      (∑ z∈Z,(analyticOrderNatAt riemannZeta z:ℂ)*upperReference y d z)+(∑' z,outside z) := by
    simp_rw [splitTerm]
    rw [hsumi.tsum_add hout,tsum_eq_sum hin]
    congr 1
    apply Finset.sum_congr rfl
    intro z hz
    obtain ⟨h0,h1,_,he⟩ := (hZ z).mp hz
    simp [inside,hz,signal,h0,h1,he]
  have full := (signed_full hy hd hdh).2
  let W : ℂ := ((primeWindow y d-y*mainFactor d : ℝ):ℂ)
  let Zs : ℂ := ∑ z∈Z,(analyticOrderNatAt riemannZeta z:ℂ)*upperReference y d z
  change ‖W+Zs‖≤_
  calc
    _ = ‖(W+(∑' z,signal y d z))-(∑' z,outside z)‖ := by rw [split]; dsimp only [Zs]; congr 1; abel
    _ ≤ ‖W+(∑' z,signal y d z)‖ + ‖∑' z,outside z‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add full ((norm_tsum_le_tsum_norm tail.1).trans tail.2)

end GoldbachLogWindow

namespace GoldbachLogWindow
open Real Complex Finset MeasureTheory Set
open scoped Interval
open Task284100d9Impl.SlimBase.GoldbachR581.Triangular (upperReference window)

private theorem prime_on_compact {y d k : ℝ} (yp : 0<y) (dp : 0<d) :
    ContinuousOn (fun v : ℝ => primeWindow (y*Real.exp v) d) (Set.Icc (-(k/2)) (k/2)) := by
  let N := ⌊Real.exp d*(y*Real.exp (k/2))⌋₊
  let g (v:ℝ) := ∑ n∈Finset.Icc 1 N,
    ArithmeticFunction.vonMangoldt n * window d (Real.log ((n:ℝ)/(y*Real.exp v)))
  have cw : Continuous (window d) := continuous_iff_continuousAt.mpr
    (fun t => (Task284100d9Impl.SlimBase.GoldbachR581.Triangular.hasDerivAt_window d t dp).continuousAt)
  have cg : Continuous g := by
    unfold g
    apply continuous_finsetSum
    intro n hn
    have np : 0<(n:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have l : Continuous (fun v:ℝ=>Real.log ((n:ℝ)/(y*Real.exp v))) :=
      (continuous_const.div (continuous_const.mul Real.continuous_exp)
         (fun v => (mul_pos yp (Real.exp_pos v)).ne')).log
         (fun v=>div_ne_zero np.ne' (mul_pos yp (Real.exp_pos v)).ne')
    exact continuous_const.mul (cw.comp l)
  apply cg.continuousOn.congr
  intro v hv
  let y' := y*Real.exp v
  have y'p : 0<y' := mul_pos yp (Real.exp_pos v)
  have hcut : ⌊Real.exp d*y'⌋₊ ≤ N :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.2) yp.le) (Real.exp_pos _).le)
  change (∑ n∈Finset.Icc 1 ⌊Real.exp d*y'⌋₊, ArithmeticFunction.vonMangoldt n*
      window d (Real.log ((n:ℝ)/y'))) = _
  apply Finset.sum_subset (fun n hn => Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hn).1,(Finset.mem_Icc.mp hn).2.trans hcut⟩)
  intro n hn hn'
  have lt : ⌊Real.exp d*y'⌋₊ < n :=
    lt_of_not_ge (fun h=>hn' (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,h⟩))
  have h' := (Nat.floor_lt (mul_pos (Real.exp_pos d) y'p).le).mp lt
  have wzero : window d (Real.log ((n:ℝ)/y'))=0 :=
    Task284100d9Impl.SlimBase.GoldbachR581.Triangular.window_eq_zero dp
      (by rw [← Real.log_exp d]; exact Real.log_le_log (Real.exp_pos d) ((le_div_iff₀ y'p).mpr h'.le))
  rw [wzero,mul_zero]

noncomputable def explicitCost (y d k V : ℝ) : ℝ :=
  5*(Real.log y+k/2+d-1/8)+250 +
    8*(4*(y*Real.exp (k/2))*Real.exp (2*d)/d^2)*Real.log (2*V)/V^2

theorem signed_average {y d k V : ℝ} (yp : 0<y) (yl : 2≤y*Real.exp (-(k/2)))
    (dk : 0<d) (dh : d≤1/2) (kp : 0<k) (hV : 6≤V) (Z : Finset ℂ)
    (hZ : ∀ z, z∈Z ↔ 0<z.re ∧ z.re<1 ∧ |z.im|≤V ∧ riemannZeta z=0) :
    ‖((averagedPrime y d k-y*mainFactor d*boxAtOne k:ℝ):ℂ)+
      ∑ z∈Z,(analyticOrderNatAt riemannZeta z:ℂ)*(upperReference y d z*box k z)‖
      ≤ explicitCost y d k V := by
  let p (v:ℝ) := primeWindow (y*Real.exp v) d
  let m (v:ℝ) := (y*Real.exp v)*mainFactor d
  let zf (z:ℂ) (v:ℝ) := (analyticOrderNatAt riemannZeta z:ℂ)*upperReference (y*Real.exp v) d z
  let zsum (v:ℝ) := ∑ z∈Z,zf z v
  let g (v:ℝ) : ℂ := ((p v-m v:ℝ):ℂ)+zsum v
  let a := -(k/2)
  let b := k/2
  have ab : a≤b := by dsimp [a,b]; linarith only [kp]
  have cp : ContinuousOn p (Set.Icc a b) := prime_on_compact yp dk
  have cm : Continuous m := by unfold m; fun_prop
  have cz (z : ℂ) : Continuous (zf z) := by
    unfold zf
    simp_rw [upper_shift yp d]
    fun_prop
  have czs : Continuous zsum := by
    unfold zsum
    apply continuous_finsetSum
    intro z _
    exact cz z
  have ip := cp.intervalIntegrable_of_Icc ab (μ:=MeasureTheory.volume)
  have im := cm.intervalIntegrable a b (μ:=MeasureTheory.volume)
  have idiff : IntervalIntegrable (fun v:ℝ=>((p v-m v:ℝ):ℂ)) MeasureTheory.volume a b :=
    (Complex.continuous_ofReal.comp_continuousOn (cp.sub cm.continuousOn)).intervalIntegrable_of_Icc ab
  have zavg : (∫ v in a..b,zsum v) =
      (k:ℂ)*∑ z∈Z,(analyticOrderNatAt riemannZeta z:ℂ)*(upperReference y d z*box k z) := by
    unfold zsum
    rw [intervalIntegral.integral_finsetSum (fun z _=> (cz z).intervalIntegrable a b),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    have nz : z≠0 := by intro n; have e := ((hZ z).mp hz).1; rw [n] at e; simp at e
    unfold zf
    rw [intervalIntegral.integral_const_mul,avg_upper yp kp d nz]
    ring
  have mavg : (∫ v in a..b,m v) = k*(y*mainFactor d*boxAtOne k) := by
    have eq : m = fun v : ℝ => (y*mainFactor d)*Real.exp v := by funext v; dsimp [m]; ring
    rw [eq,intervalIntegral.integral_const_mul,integral_exp]
    dsimp [a,b,boxAtOne]
    field_simp [kp.ne']
  have integral_eq : (∫ v in a..b,g v) =
      (k:ℂ)*(((averagedPrime y d k-y*mainFactor d*boxAtOne k:ℝ):ℂ)+
      ∑ z∈Z,(analyticOrderNatAt riemannZeta z:ℂ)*(upperReference y d z*box k z)) := by
    unfold g
    rw [intervalIntegral.integral_add idiff (czs.intervalIntegrable a b),
      intervalIntegral.integral_ofReal,intervalIntegral.integral_sub ip im,mavg,zavg]
    have pavg : (∫ v in a..b,p v) = k*averagedPrime y d k := by
      dsimp [p,a,b,averagedPrime]
      field_simp [kp.ne']
    rw [pavg]
    push_cast
    ring
  have vv : 0<V := by linarith only [hV]
  have lV : 0≤Real.log (2*V) := Real.log_nonneg (by linarith only [hV])
  have ub := intervalIntegral.norm_integral_le_of_norm_le_const (f:=g) (a:=a) (b:=b)
    (C:=explicitCost y d k V) (fun v hv=>by
      rw [Set.uIoc_of_le ab] at hv
      have yp' : 2 ≤ y*Real.exp v :=
        yl.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.1.le) yp.le)
      have ef := signed_finite yp' dk dh hV Z hZ
      apply ef.trans
      dsimp only [explicitCost]
      rw [Real.log_mul yp.ne' (Real.exp_pos v).ne',Real.log_exp]
      have upper : y*Real.exp v ≤ y*Real.exp (k/2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.2) yp.le
      have p1 : 5*(Real.log y+v+d-1/8)+250 ≤ 5*(Real.log y+k/2+d-1/8)+250 := by
        linarith only [show v≤k/2 from hv.2]
      apply add_le_add p1
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left upper
         (by norm_num : (0:ℝ)≤4)) (Real.exp_pos _).le) (sq_nonneg d)) (by norm_num : (0:ℝ)≤8)) lV) (sq_nonneg V))
  rw [integral_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos kp,
    show b-a=k by dsimp [a,b]; ring,abs_of_pos kp] at ub
  exact le_of_mul_le_mul_left (by simpa only [mul_comm k] using ub) kp

theorem average_error_of_spectrum {y d k V B : ℝ} (yp : 0<y) (yl : 2≤y*Real.exp (-(k/2)))
    (dk : 0<d) (dh : d≤1/2) (kp : 0<k) (hV : 6≤V) (Z : Finset ℂ)
    (hZ : ∀ z, z∈Z ↔ 0<z.re ∧ z.re<1 ∧ |z.im|≤V ∧ riemannZeta z=0)
    (spectrum : (∑ z∈Z,(analyticOrderNatAt riemannZeta z:ℝ)*‖upperReference y d z*box k z‖)≤B) :
    |averagedPrime y d k-y*mainFactor d*boxAtOne k| ≤ B+explicitCost y d k V := by
  let w : ℂ := ((averagedPrime y d k-y*mainFactor d*boxAtOne k:ℝ):ℂ)
  let q (z:ℂ) := (analyticOrderNatAt riemannZeta z:ℂ)*(upperReference y d z*box k z)
  have s := signed_average yp yl dk dh kp hV Z hZ
  change ‖w + ∑ z∈Z,q z‖ ≤ _ at s
  have zbound : ‖∑ z∈Z,q z‖ ≤ B := (norm_sum_le _ _).trans (by simpa [q,norm_mul] using spectrum)
  change |averagedPrime y d k-y*mainFactor d*boxAtOne k| ≤ _
  calc
    _ = ‖w‖ := by rw [show w = ((averagedPrime y d k-y*mainFactor d*boxAtOne k:ℝ):ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs]
    _ = ‖(w+∑ z∈Z,q z)-(∑ z∈Z,q z)‖ := by rw [add_sub_cancel_right]
    _ ≤ _ := (norm_sub_le _ _).trans ((add_le_add s zbound).trans_eq (add_comm _ _))

end GoldbachLogWindow

namespace GoldbachLogWindow
open Real Complex Finset
open Task284100d9Impl.SlimBase.GoldbachR581.Triangular (upperReference mellin)

private theorem sinh_le_self_mul_cosh {t : ℝ} (ht : 0<t) : Real.sinh t ≤ t*Real.cosh t := by
  obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope Real.sinh ht Real.continuous_sinh.continuousOn
    Real.differentiable_sinh.differentiableOn
  rw [Real.deriv_sinh, Real.sinh_zero, sub_zero, sub_zero] at he
  have hh := (eq_div_iff ht.ne').mp he
  have hle : Real.cosh c ≤ Real.cosh t := Real.cosh_le_cosh.mpr
    (by rw [abs_of_pos hc.1, abs_of_pos ht]; exact hc.2.le)
  calc
    Real.sinh t = Real.cosh c*t := hh.symm
    _ ≤ Real.cosh t*t := mul_le_mul_of_nonneg_right hle ht.le
    _ = _ := mul_comm _ _

theorem one_le_boxAtOne {d : ℝ} (dp : 0<d) : 1≤boxAtOne d := by
  have h := Real.self_le_sinh_iff.mpr (show 0≤d/2 by linarith only [dp])
  rw [Real.sinh_eq] at h
  apply (le_div_iff₀ dp).mpr
  linarith only [h]

theorem boxAtOne_le {d : ℝ} (dp : 0<d) : boxAtOne d≤Real.exp (d^2/8) := by
  have h := sinh_le_self_mul_cosh (show 0<d/2 by linarith only [dp])
  rw [Real.sinh_eq] at h
  have b : boxAtOne d≤Real.cosh (d/2) := by
    apply (div_le_iff₀ dp).mpr
    linarith only [h]
  exact b.trans ((Real.cosh_le_exp_half_sq _).trans_eq (by congr 1; ring))

theorem mainFactor_bounds {d : ℝ} (dp : 0<d) :
    1 ≤ mainFactor d ∧ mainFactor d ≤ Real.exp (d^2/4) := by
  have lo := one_le_boxAtOne dp
  constructor
  · simpa only [mainFactor,one_pow] using pow_le_pow_left₀ zero_le_one lo 2
  · calc
      _ ≤ (Real.exp (d^2/8))^2 := pow_le_pow_left₀ (le_trans zero_le_one lo) (boxAtOne_le dp) 2
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; norm_num only [Nat.cast_ofNat]; ring

theorem true_line_envelope {y d k : ℝ} (yp : 0<y) (dp : 0<d) (kp : 0<k)
    {z : ℂ} (zr : z.re=1/2) (hi : 0<z.im) :
    ‖upperReference y d z*box k z‖ ≤ Real.sqrt y*Real.exp (k/2)/z.im *
      ((Real.sin (d*z.im/2)/(d*z.im/2))^2 +
        (2*Real.sinh (d/4)/(d*z.im))^2) := by
  have h0 : 0<z.re := by rw [zr]; norm_num
  have h1 : z.re<1 := by rw [zr]; norm_num
  have n : z.im≤‖z‖ := (abs_of_pos hi ▸ Complex.abs_im_le_norm z)
  have h := box_unit_bound kp h0 h1
  rw [norm_mul,upper_norm_on_line yp dp zr]
  have m := div_le_div_of_nonneg_left
    (show 0≤4*((Real.sinh (d/4))^2 + (Real.sin (d*z.im/2))^2) by positivity)
    (mul_pos (sq_pos_of_pos dp) (pow_pos hi 3))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi.le n 3) (sq_nonneg d))
  calc
    _ ≤ (Real.sqrt y*(4*((Real.sinh (d/4))^2+(Real.sin (d*z.im/2))^2)/(d^2*z.im^3)))*
          Real.exp (k/2) := mul_le_mul (mul_le_mul_of_nonneg_left m (Real.sqrt_nonneg y)) h
        (norm_nonneg _) (by positivity)
    _ = _ := by field_simp [dp.ne',hi.ne']; ring

theorem extra_high_envelope {x y d k T : ℝ} (xp : 0<x) (yp : 0<y) (yx : y≤x*Real.exp d)
    (dp : 0<d) (kp : 0<k) (tp : 0<T) {z : ℂ} (h0 : 0<z.re) (h1 : z.re<1)
    (ht : T≤|z.im|) :
    ‖upperReference y d z*box k z‖ ≤
       x*Real.exp (2*d+k/2)*Real.exp (-Real.log x*(1-z.re)) *
        (8/(d^2*k*T*|z.im|^3)) := by
  have hi := tp.trans_le ht
  have hz : z≠0 := by intro h; rw [h] at h0; simp at h0
  have xn : x^z.re = x*Real.exp (-Real.log x*(1-z.re)) := by
    rw [Real.rpow_def_of_pos xp]
    calc
      _ = Real.exp (Real.log x + -Real.log x*(1-z.re)) := by congr 1; ring
      _ = _ := by rw [Real.exp_add,Real.exp_log xp]
  have ep : (Real.exp d)^z.re ≤ Real.exp d := by
    rw [← Real.exp_mul]
    exact Real.exp_le_exp.mpr (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h1.le dp.le)
  have cp : ‖(y:ℂ)^z‖ ≤ (x*Real.exp (-Real.log x*(1-z.re)))*Real.exp d := calc
    _ = y^z.re := Complex.norm_cpow_eq_rpow_re_of_pos yp _
    _ ≤ (x*Real.exp d)^z.re := Real.rpow_le_rpow yp.le yx h0.le
    _ = x^z.re*(Real.exp d)^z.re := Real.mul_rpow xp.le (Real.exp_pos _).le
    _ ≤ _ := by rw [xn]; exact mul_le_mul_of_nonneg_left ep (by positivity)
  have raw := Conjectures.Goldbach.GmSmoothingKernelMellin_aux.bound_closed d z dp hz
  have hnorm : 0<‖z‖ := norm_pos_iff.mpr hz
  have zm := Complex.abs_im_le_norm z
  have m : ‖mellin d z‖ ≤ 4*Real.exp d/(d^2*|z.im|^2) := by
    apply raw.trans
    rw [abs_of_pos h0]
    apply div_le_div₀ (by positivity)
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h1.le dp.le)) (by norm_num)
    · positivity
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi.le zm 2) (sq_nonneg d)
  have outer : ‖box k z‖ ≤ 2*Real.exp (k/2)/(k*T) := (box_tail_bound kp h0 h1 hi).trans
    (div_le_div_of_nonneg_left (by positivity) (mul_pos kp tp) (mul_le_mul_of_nonneg_left ht kp.le))
  rw [norm_mul,upperReference,norm_div,norm_mul]
  have A := div_le_div₀ (show 0≤((x*Real.exp (-Real.log x*(1-z.re)))*Real.exp d)*(4*Real.exp d/(d^2*|z.im|^2)) by positivity)
    (mul_le_mul cp m (norm_nonneg _) (by positivity)) hi zm
  calc
    _ ≤ (((x*Real.exp (-Real.log x*(1-z.re)))*Real.exp d)*
      (4*Real.exp d/(d^2*|z.im|^2))/|z.im|)*(2*Real.exp (k/2)/(k*T)) :=
        mul_le_mul A outer (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [show 2*d+k/2=d+d+k/2 by ring, Real.exp_add, Real.exp_add d d]
      field_simp [dp.ne',kp.ne',tp.ne',hi.ne']
      ring

end GoldbachLogWindow

namespace GoldbachLogWindow
open Real Complex Finset
open scoped ComplexConjugate
open Task284100d9Impl.SlimBase.GoldbachR581.Triangular (upperReference mellin)
open GoldbachFiniteSpectrum (count RHBelow)

/-- Positive-height critical-line mass using the exact triangular norm. -/
def LowLineMass (d C : ℝ) : Prop :=
  ∀ S : Finset ℂ, (∀ z∈S, 0<z.im ∧ z.im≤3e12 ∧ z.re=1/2 ∧ riemannZeta z=0) →
    (∑ z∈S,count z*(4*((Real.sinh (d/4))^2+(Real.sin (d*z.im/2))^2)/(d^2*‖z‖^3))) ≤ C

private theorem conj_mellin_norm {d : ℝ} (dp : 0<d) (z : ℂ) :
    ‖mellin d (conj z)‖=‖mellin d z‖ := by
  rw [mellin_exact_norm dp,mellin_exact_norm dp]
  simp only [Complex.conj_re,Complex.conj_im,Complex.norm_conj]
  rw [show d*(-z.im)/2= -(d*z.im/2) by ring,Real.sin_neg]
  ring

private theorem conj_box_norm {k : ℝ} (kp : 0<k) (z : ℂ) : ‖box k (conj z)‖=‖box k z‖ := by
  have eq : ‖box k (conj z)‖^2=‖box k z‖^2 := calc
    _ = ‖mellin k (conj z)‖ := (norm_pow _ _).symm
    _ = ‖mellin k z‖ := conj_mellin_norm kp _
    _ = _ := norm_pow _ _
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eq

private theorem conj_upper_norm {y d : ℝ} (yp : 0<y) (dp : 0<d) (z : ℂ) :
    ‖upperReference y d (conj z)‖=‖upperReference y d z‖ := by
  unfold upperReference
  simp only [norm_div,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos yp,Complex.conj_re,Complex.norm_conj,conj_mellin_norm dp]

private theorem conjugate_sum (F : ℂ→ℝ) (Z : Finset ℂ)
    (hZ : ∀ z, z∈Z ↔ 0<z.re ∧ z.re<1 ∧ |z.im|≤(10:ℝ)^40 ∧ riemannZeta z=0)
    (symm : ∀ z∈Z,F (conj z)=F z) :
    (∑ z∈Z,F z)=2*(∑ z∈Z.filter (fun z=>0<z.im),F z) := by
  classical
  let Zpos : Finset ℂ := Z.filter (fun ρ => 0 < ρ.im)
  let Zneg : Finset ℂ := Z.filter (fun ρ => ρ.im < 0)
  have hZ_split : ∑ ρ ∈ Z, F ρ = 2 * ∑ ρ ∈ Zpos, F ρ := by
    have hdisj : Disjoint Zpos Zneg := by
      rw [Finset.disjoint_filter]; intro ρ _ h1 h2; linarith
    have hunion : Z = Zpos ∪ Zneg := by
      ext ρ
      simp only [Zpos, Zneg, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hρ
        obtain ⟨h0, h1, -, hz⟩ := (hZ ρ).mp hρ
        have h4 := Band2500Aux.zeta_height_gt_four h0 h1 hz
        rcases lt_or_gt_of_ne (show ρ.im ≠ 0 by intro he; rw [he, abs_zero] at h4; linarith) with hn | hp
        · exact Or.inr ⟨hρ, hn⟩
        · exact Or.inl ⟨hρ, hp⟩
      · rintro (⟨hρ, _⟩ | ⟨hρ, _⟩) <;> exact hρ
    have hneg_eq : ∑ ρ ∈ Zneg, F ρ = ∑ ρ ∈ Zpos, F ρ := by
      refine Finset.sum_bij (fun ρ _ => conj ρ) ?_ ?_ ?_ ?_
      · intro ρ hρ
        simp only [Zneg, Zpos, Finset.mem_filter] at hρ ⊢
        obtain ⟨h0, h1, hTρ, hz⟩ := (hZ ρ).mp hρ.1
        refine ⟨(hZ (conj ρ)).mpr ⟨by simpa using h0, by simpa using h1, by simpa using hTρ, ?_⟩,
          by simpa using hρ.2⟩
        rw [riemannZeta_conj, hz, map_zero]
      · intro a _ b _ hab; simpa using congrArg conj hab
      · intro b hb
        simp only [Zneg, Zpos, Finset.mem_filter] at hb ⊢
        obtain ⟨h0, h1, hTρ, hz⟩ := (hZ b).mp hb.1
        refine ⟨conj b, ⟨(hZ (conj b)).mpr ⟨by simpa using h0, by simpa using h1, by simpa using hTρ, ?_⟩,
          by simpa using hb.2⟩, Complex.conj_conj b⟩
        rw [riemannZeta_conj, hz, map_zero]
      · intro ρ hρ
        exact (symm ρ (Finset.mem_filter.mp hρ).1).symm
    rw [hunion, Finset.sum_union hdisj, hneg_eq, two_mul]
  exact hZ_split

private theorem interpolated_decay {L u : ℝ} (hL : 43.7≤L) (hu : 0≤u) :
    Real.exp (-L*u) ≤ 1.232*Real.exp (-45*u)+0.00093 := by
  by_cases small : u≤0.16
  · have h := Band2500.Cert.le_expHi (0.208:ℚ) (by decide +kernel)
    have hb : Real.exp (0.208:ℝ) ≤ 1.232 := by
      have h' : ((Band2500.Cert.expHi 0.208:ℚ):ℝ) ≤ ((1.232:ℚ):ℝ) := by
        exact_mod_cast (show Band2500.Cert.expHi (0.208:ℚ)≤1.232 by decide +kernel)
      push_cast at h h'
      exact h.trans h'
    have arg : (45-L)*u ≤ 0.208 := calc
      _ ≤ 1.3*u := mul_le_mul_of_nonneg_right (by linarith only [hL]) hu
      _ ≤ _ := by linarith only [small]
    have ub := mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr arg).trans hb) (Real.exp_pos (-45*u)).le
    rw [←Real.exp_add,show (45-L)*u + -45*u= -L*u by ring] at ub
    linarith only [ub]
  · have h := Band2500.Cert.le_expHi (-6.992:ℚ) (by decide +kernel)
    have hb : Real.exp (-6.992:ℝ) ≤ 0.00093 := by
      have h' : ((Band2500.Cert.expHi (-6.992):ℚ):ℝ)≤((0.00093:ℚ):ℝ) := by
        exact_mod_cast (show Band2500.Cert.expHi (-6.992:ℚ)≤0.00093 by decide +kernel)
      push_cast at h h'
      exact h.trans h'
    have a := mul_le_mul hL (le_of_not_ge small) (by norm_num : (0:ℝ)≤0.16) (by linarith only [hL])
    have e := (Real.exp_le_exp.mpr (show -L*u≤ -(6.992:ℝ) by rw [neg_mul]; linarith only [a])).trans hb
    linarith only [e,Real.exp_pos (-45*u)]

/-- Interpolation from the certified high-zero moment at 45. -/
theorem high_at_left {L : ℝ} (hL : 43.7≤L) (S : Finset ℂ)
    (hs : ∀ z∈S,0<z.re ∧ z.re<1 ∧ (3e12:ℝ)<z.im ∧ z.im≤(10:ℝ)^40 ∧ riemannZeta z=0) :
    (∑ z∈S,count z*Real.exp (-L*(1-z.re))*(8/z.im^3))≤8.2e-26 := by
  have raw := GoldbachFiniteSpectrum.high_raw_at_three_trillion S hs
  have old := GoldbachHighDensity.high_tail_A (L:=45) le_rfl S hs raw
  have small : (∑ z∈S,count z*(8/z.im^3)) ≤ 2.8e-24 := by
    refine (Finset.sum_le_sum (s:=S) (fun z hz=>?_)).trans raw
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num)
      (pow_nonneg ((by norm_num : (0:ℝ)≤3e12).trans (hs z hz).2.2.1.le) 3))
      (Nat.cast_nonneg (analyticOrderNatAt riemannZeta z))
  have inc : (∑ z∈S,count z*Real.exp (-(45:ℝ)*(1-z.re))*(8/z.im^3)) ≤ 6.4e-26 := by
    refine (Finset.sum_le_sum (s:=S) (fun z hz=>?_)).trans old
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num)
      (pow_nonneg ((by norm_num : (0:ℝ)≤3e12).trans (hs z hz).2.2.1.le) 3))
      (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
  have each (z : ℂ) (hz : z∈S) : count z*Real.exp (-L*(1-z.re))*(8/z.im^3) ≤
      1.232*(count z*Real.exp (-(45:ℝ)*(1-z.re))*(8/z.im^3))+
      0.00093*(count z*(8/z.im^3)) := by
    have tpos : 0<z.im := (by norm_num : (0:ℝ)<3e12).trans (hs z hz).2.2.1
    let c := count z*(8/z.im^3)
    have cp : 0≤c := mul_nonneg (Nat.cast_nonneg _) (by positivity)
    have e := mul_le_mul_of_nonneg_right (interpolated_decay hL
      (sub_nonneg.mpr (hs z hz).2.1.le)) cp
    dsimp only [c] at e
    linarith only [e]
  have sum := Finset.sum_le_sum (s:=S) each
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at sum
  linarith only [sum,inc,small]

private theorem upper_positive {x y d k C : ℝ} (xp : 0<x) (yp : 0<y) (yx : y≤x*Real.exp d)
    (dp : 0<d) (kp : 0<k) (hL : 43.7≤Real.log x)
    (rh : RHBelow 3e12) (low : LowLineMass d C) (S : Finset ℂ)
    (hs : ∀ z∈S,0<z.re ∧ z.re<1 ∧ 0<z.im ∧ z.im≤(10:ℝ)^40 ∧ riemannZeta z=0) :
    (∑ z∈S,count z*‖upperReference y d z*box k z‖) ≤
      Real.sqrt y*Real.exp (k/2)*C + x*Real.exp (2*d+k/2)*8.2e-26/(d^2*k*3e12) := by
  classical
  let p (z:ℂ) := z.im≤3e12
  let Sl := S.filter p
  let Sh := S.filter (fun z=>¬p z)
  let W (z:ℂ) := 4*((Real.sinh (d/4))^2+(Real.sin (d*z.im/2))^2)/(d^2*‖z‖^3)
  have small (z : ℂ) (hz : z∈Sl) :
      0<z.im ∧ z.im≤3e12 ∧ z.re=1/2 ∧ riemannZeta z=0 := by
    obtain ⟨hS,hu⟩ := Finset.mem_filter.mp hz
    obtain ⟨h0,h1,hi,_,he⟩ := hs z hS
    exact ⟨hi,hu,rh z h0 h1 hi hu he,he⟩
  have near := low Sl small
  have eachL (z : ℂ) (hz : z∈Sl) :
      count z*‖upperReference y d z*box k z‖≤ (Real.sqrt y*Real.exp (k/2))*(count z*W z) := by
    obtain ⟨_,_,hr,_⟩ := small z hz
    obtain ⟨h0,h1,_,_,_⟩ := hs z (Finset.mem_filter.mp hz).1
    have h := mul_le_mul_of_nonneg_left (box_unit_bound kp h0 h1) (norm_nonneg (upperReference y d z))
    rw [upper_norm_on_line yp dp hr] at h
    rw [norm_mul,upper_norm_on_line yp dp hr]
    exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (analyticOrderNatAt riemannZeta z))).trans_eq (by dsimp only [W]; ring)
  have lsum := Finset.sum_le_sum (s:=Sl) eachL
  rw [←Finset.mul_sum] at lsum
  have boundL : (∑ z∈Sl,count z*‖upperReference y d z*box k z‖) ≤ Real.sqrt y*Real.exp (k/2)*C :=
    lsum.trans (mul_le_mul_of_nonneg_left near (by positivity))
  have highSet (z:ℂ) (hz:z∈Sh) :
      0<z.re ∧ z.re<1 ∧ (3e12:ℝ)<z.im ∧ z.im≤(10:ℝ)^40 ∧ riemannZeta z=0 := by
    obtain ⟨hS,hu⟩ := Finset.mem_filter.mp hz
    obtain ⟨h0,h1,_,ht,he⟩ := hs z hS
    exact ⟨h0,h1,lt_of_not_ge hu,ht,he⟩
  have far := high_at_left hL Sh highSet
  have eachH (z:ℂ) (hz:z∈Sh) :
      count z*‖upperReference y d z*box k z‖ ≤
       (x*Real.exp (2*d+k/2)/(d^2*k*3e12))*(count z*Real.exp (-Real.log x*(1-z.re))*(8/z.im^3)) := by
    obtain ⟨h0,h1,hi,_,_⟩ := highSet z hz
    have tpos := (by norm_num : (0:ℝ)<3e12).trans hi
    have he := extra_high_envelope xp yp yx dp kp (by norm_num : (0:ℝ)<3e12) h0 h1
      (by rw [abs_of_pos tpos]; exact hi.le)
    rw [abs_of_pos tpos] at he
    exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (analyticOrderNatAt riemannZeta z))).trans_eq (by ring)
  have hsum := Finset.sum_le_sum (s:=Sh) eachH
  rw [←Finset.mul_sum] at hsum
  have boundH := hsum.trans (mul_le_mul_of_nonneg_left far
    (show 0≤x*Real.exp (2*d+k/2)/(d^2*k*3e12) by positivity))
  rw [←Finset.sum_filter_add_sum_filter_not S p]
  exact (add_le_add boundL boundH).trans_eq (by ring)

/-- Signed logarithmic smoothing on the first task interval. -/
theorem averaged_left {x y d k C : ℝ} (xp : 0<x) (yp : 0<y) (yx : y≤x*Real.exp d)
    (yl : 2≤y*Real.exp (-(k/2))) (dp : 0<d) (dh : d≤1/2) (kp : 0<k)
    (hL : 43.7≤Real.log x) (rh : RHBelow 3e12) (low : LowLineMass d C) :
    |averagedPrime y d k-y*mainFactor d*boxAtOne k| ≤
      2*(Real.sqrt y*Real.exp (k/2)*C +
        x*Real.exp (2*d+k/2)*8.2e-26/(d^2*k*3e12)) + explicitCost y d k (10^40) := by
  classical
  obtain ⟨Z,hZ,_⟩ := Task284100d9Impl.SlimBase.ZetaCaseQ1.zeta_zero_count_of_hIm
    (fun _ h=>Task284100d9Impl.ZfrModA.zeta_zero_im_ge h) (by norm_num : (6:ℝ)≤10^40)
  apply average_error_of_spectrum yp yl dp dh kp (by norm_num) Z hZ
  let F (z:ℂ) := count z*‖upperReference y d z*box k z‖
  have symm (z:ℂ) (hz:z∈Z) : F (conj z)=F z := by
    obtain ⟨_,h1,_,_⟩ := (hZ z).mp hz
    unfold F
    dsimp only [count]
    rw [Band2500Aux.analyticOrderNatAt_zeta_conj h1,norm_mul,norm_mul,
      conj_upper_norm yp dp,conj_box_norm kp]
  have ps := upper_positive xp yp yx dp kp hL rh low (Z.filter (fun z=>0<z.im))
    (fun z hz=>by
      obtain ⟨hm,hi⟩ := Finset.mem_filter.mp hz
      obtain ⟨h0,h1,ht,he⟩ := (hZ z).mp hm
      exact ⟨h0,h1,hi,by rwa [abs_of_pos hi] at ht,he⟩)
  change (∑ z∈Z,F z) ≤ _
  rw [conjugate_sum F Z hZ symm]
  exact mul_le_mul_of_nonneg_left ps (by norm_num)

end GoldbachLogWindow

namespace GoldbachLogWindow
open Real Finset
open GoldbachFiniteSpectrum (RHBelow)

private theorem tiny_exp {a : ℝ} (ha : a≤1e-7) : Real.exp a ≤ 1.000001 := by
  have h := Task284100d9Impl.ZfrModA.exp_le_one_add_sq (by norm_num : (0:ℝ)≤1e-7)
    (by norm_num : (1e-7:ℝ)≤1/3)
  exact (Real.exp_le_exp.mpr ha).trans (h.trans (by norm_num))

/-- Common scalar form for both offsets of the left-end prime estimate. -/
theorem averaged_left_shift {x a : ℝ} (hx : (10:ℝ)^19≤x) (hu : Real.log x≤45)
    (ha : |a|≤3.67e-9) (rh : RHBelow 3e12) (low : LowLineMass 3.67e-9 27.85) :
    let y := x*Real.exp a
    |averagedPrime y 3.67e-9 9e-11 -
      y*mainFactor 3.67e-9*boxAtOne 9e-11| ≤ 55.701*Real.sqrt x+4.53e-11*x := by
  intro y
  let d : ℝ := 3.67e-9
  let k : ℝ := 9e-11
  have xp : 0<x := (by norm_num : (0:ℝ)<10^19).trans_le hx
  have yp : 0<y := mul_pos xp (Real.exp_pos _)
  have dp : 0<d := by norm_num [d]
  have kp : 0<k := by norm_num [k]
  obtain ⟨alo,ahi⟩ := abs_le.mp ha
  have hlow : 43.7≤Real.log x := by
    apply le_trans _ (Real.log_le_log (by norm_num) hx)
    rw [Real.log_pow,Real.log_ten_eq]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_two_gt_d9,Real.log_five_gt_d9]
  have yx : y≤x*Real.exp d :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ahi) xp.le
  have yl : 2≤y*Real.exp (-(k/2)) := by
    dsimp only [y]
    rw [mul_assoc,←Real.exp_add]
    have h := Real.add_one_le_exp (a+ -(k/2))
    have e : (1/2:ℝ)≤Real.exp (a+ -(k/2)) := by
      dsimp only [k] at h ⊢
      linarith only [alo,h]
    exact (by norm_num : (2:ℝ)≤10^19*(1/2)).trans (mul_le_mul hx e (by norm_num) xp.le)
  have main := averaged_left xp yp yx yl dp (by norm_num [d]) kp hlow rh low
  have ea : Real.exp a ≤ 1.000001 := tiny_exp (ahi.trans (by norm_num))
  have ek : Real.exp (k/2)≤1.000001 := tiny_exp (by norm_num [k])
  have ed : Real.exp (2*d+k/2)≤1.000001 := tiny_exp (by norm_num [d,k])
  have ed2 : Real.exp (2*d)≤1.000001 := tiny_exp (by norm_num [d])
  have yc : y≤1.000001*x := (mul_le_mul_of_nonneg_left ea xp.le).trans_eq (mul_comm _ _)
  have sq : Real.sqrt y≤1.000001*Real.sqrt x := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt xp.le]
    exact yc.trans (mul_le_mul_of_nonneg_right (by norm_num) xp.le)
  have lowb : 2*(Real.sqrt y*Real.exp (k/2)*27.85) ≤ 55.701*Real.sqrt x := by
    have m := mul_le_mul sq ek (Real.exp_pos _).le (by positivity)
    calc
      _ ≤ 2*(((1.000001*Real.sqrt x)*1.000001)*27.85) := by linarith only [m]
      _ = (2*1.000001^2*27.85)*Real.sqrt x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg x)
  have highb : 2*(x*Real.exp (2*d+k/2)*8.2e-26/(d^2*k*3e12)) ≤ 4.52e-11*x := by
    have co : (2*8.2e-26/(d^2*k*3e12):ℝ) ≤ 4.52e-11/1.000001 := by norm_num [d,k]
    calc
      _ = (2*8.2e-26/(d^2*k*3e12))*(Real.exp (2*d+k/2)*x) := by ring
      _ ≤ (4.52e-11/1.000001)*(1.000001*x) := mul_le_mul co
        (mul_le_mul_of_nonneg_right ed xp.le) (by positivity) (by norm_num)
      _ = _ := by ring
  have ly : Real.log y ≤ 45+1e-6 := by
    dsimp only [y]
    rw [Real.log_mul xp.ne' (Real.exp_pos _).ne',Real.log_exp]
    linarith only [hu,ahi]
  have Vpos : 0<(10:ℝ)^40 := by norm_num
  have lV : Real.log (2*(10:ℝ)^40)≤94 := by
    rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow,Real.log_ten_eq]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9,Real.log_five_lt_d9]
  have rem : explicitCost y d k (10^40) ≤ (5.1e-17:ℝ)*x := by
    have r1 : 5*(Real.log y+k/2+d-1/8)+250≤500 := by
      dsimp only [d,k]
      linarith only [ly]
    have coeff : 8*(4*(1.000001*x*1.000001)*1.000001/d^2)*94/((10:ℝ)^40)^2 ≤ (1e-40:ℝ)*x := by
      calc
        _ = (8*4*1.000001^3*94/(d^2*((10:ℝ)^40)^2))*x := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [d]) xp.le
    have h0 : 0≤Real.log (2*(10:ℝ)^40) := Real.log_nonneg (by norm_num)
    have r2 : 8*(4*(y*Real.exp (k/2))*Real.exp (2*d)/d^2)*Real.log (2*(10:ℝ)^40)/((10:ℝ)^40)^2 ≤ 1e-40*x := by
      refine le_trans ?_ coeff
      exact div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul yc ek (Real.exp_pos _).le (by positivity))
          (by norm_num : (0:ℝ)≤4)) ed2 (Real.exp_pos _).le (by positivity))
        (sq_nonneg d)) (by norm_num : (0:ℝ)≤8)) lV h0 (by positivity)) (sq_nonneg _)
    have const : (500:ℝ)≤5e-17*x :=
      (by norm_num : (500:ℝ)≤5e-17*10^19).trans (mul_le_mul_of_nonneg_left hx (by norm_num))
    unfold explicitCost
    exact ((add_le_add (r1.trans const) r2).trans (by
      rw [←add_mul]
      exact mul_le_mul_of_nonneg_right (by norm_num) xp.le))
  apply main.trans
  calc
    _ = 2*(Real.sqrt y*Real.exp (k/2)*27.85)+
         2*(x*Real.exp (2*d+k/2)*8.2e-26/(d^2*k*3e12))+explicitCost y d k (10^40) := by ring
    _ ≤ (55.701*Real.sqrt x+4.52e-11*x)+5.1e-17*x := add_le_add (add_le_add lowb highb) rem
    _ ≤ _ := by
      rw [add_assoc,←add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (by norm_num : (4.52e-11:ℝ)+5.1e-17≤4.53e-11) xp.le)

end GoldbachLogWindow

namespace GoldbachShiftWindow

open Real Finset MeasureTheory
open scoped Interval
open GoldbachShiftMass GoldbachLogWindow
open Task284100d9Impl.SlimBase.GoldbachR581.Triangular

noncomputable def correction (x K d B C : ℝ) : ℝ :=
  ((B*x*Real.exp K)*K^3/6+C*K^2/2)/d^2

private theorem left_weight {d h t : ℝ} (hp : 0≤h) (tp : 0≤t) :
    1-window d (-t-h) = (max (d-h-t) 0)^2/(2*d^2) := by
  by_cases far : -t-h ≤ -d
  · rw [window_eq_one far,max_eq_right (by linarith only [far] : d-h-t≤0)]
    norm_num
  · have neg : -t-h ≤0 := by linarith only [tp,hp]
    rw [window,ite_eq_right far,ite_eq_left neg,max_eq_left (by linarith only [far] : 0≤d-h-t)]
    ring

private theorem right_weight {d h t : ℝ} (dp : 0<d) (hp : 0≤h) (tp : 0≤t) :
    window d (t+h) = (max (d-h-t) 0)^2/(2*d^2) := by
  have nn := add_nonneg tp hp
  by_cases zero : t+h=0
  · have he : d-h-t=d := by linarith only [zero]
    rw [zero,he,max_eq_left dp.le,window,ite_eq_right (by linarith : ¬(0:ℝ)≤ -d),
      ite_eq_left (le_refl (0:ℝ))]
    field_simp [dp.ne']
    ring
  · have pos := lt_of_le_of_ne nn (Ne.symm zero)
    by_cases far : d≤t+h
    · rw [window_eq_zero dp far,max_eq_right (by linarith only [far] : d-h-t≤0)]
      norm_num
    · rw [window,ite_eq_right (by linarith : ¬t+h≤ -d),ite_eq_right (not_le_of_gt pos),
        ite_eq_left (lt_of_not_ge far),max_eq_left (by linarith only [far] : 0≤d-h-t)]
      ring

private theorem psi_up (x : ℝ) : Chebyshev.psi x = ∑ n∈upSet x,jumpWeight n := by
  have he : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := Finset.Icc_succ_left_eq_Ioc 0 ⌊x⌋₊
  unfold Chebyshev.psi upSet jumpWeight
  rw [he]

private theorem log_loc {n : ℕ} {x : ℝ} (np : 0<(n:ℝ)) (xp : 0<x) (h : ℝ) :
    Real.log ((n:ℝ)/(x*Real.exp h)) = Real.log (n:ℝ)-Real.log x-h := by
  rw [Real.log_div np.ne' (mul_pos xp (Real.exp_pos h)).ne',
      Real.log_mul xp.ne' (Real.exp_pos _).ne',Real.log_exp]
  ring

theorem upper_at_shift {x d h B C : ℝ} (xp : 0<x) (dp : 0<d)
    (hp : 0≤h) (hd : h≤d) (b0 : 0≤B) (bound : EdgeBound x (d-h) B C) :
    Chebyshev.psi x ≤ primeWindow (x*Real.exp h) d + correction x (d-h) d B C := by
  classical
  let y := x*Real.exp h
  let f (n : ℕ) := jumpWeight n*window d (Real.log ((n:ℝ)/y))
  have yp : 0<y := mul_pos xp (Real.exp_pos _)
  have yx : x≤y := by
    dsimp only [y]
    simpa using mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr hp) xp.le
  have ext : x≤Real.exp d*y := yx.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.one_le_exp_iff.mpr dp.le) yp.le)
  have subset : upSet x ⊆ upSet (Real.exp d*y) := by
    intro n hn
    obtain ⟨h0,hu⟩ := (mem_up xp.le).mp hn
    exact (mem_up (mul_pos (Real.exp_pos _) yp).le).mpr ⟨h0,hu.trans ext⟩
  have hwindow : (∑ n∈upSet x,f n) ≤ primeWindow y d :=
    sum_le_sum_of_subset_of_nonneg subset (fun n _ _ =>
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (window_mem_Icc dp _).1)
  have gap := left_deficit xp (sub_nonneg.mpr hd) b0 bound
  have equal : (∑ n∈upSet x, (jumpWeight n-f n)) =
      (∑ n∈upSet x, jumpWeight n*(max ((d-h)-leftDist x n) 0)^2/2)/d^2 := by
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro n hn
    obtain ⟨positive,le⟩ := (mem_up xp.le).mp hn
    have np : 0<(n:ℝ) := by exact_mod_cast positive
    have td : 0≤leftDist x n := sub_nonneg.mpr (Real.log_le_log np le)
    have e : Real.log ((n:ℝ)/y) = -leftDist x n-h := by
      rw [show y=x*Real.exp h from rfl,log_loc np xp]
      unfold leftDist
      ring
    calc
      jumpWeight n-f n = jumpWeight n*(1-window d (-leftDist x n-h)) := by dsimp [f]; rw [e]; ring
      _ = _ := by rw [left_weight hp td]; ring
  rw [sum_sub_distrib] at equal
  have hψ : Chebyshev.psi x = ∑ n∈upSet x,jumpWeight n := psi_up x
  change Chebyshev.psi x ≤ primeWindow y d + _
  unfold correction
  rw [hψ]
  linarith only [hwindow,equal,div_le_div_of_nonneg_right gap (sq_nonneg d)]

theorem lower_at_shift {x d h B C : ℝ} (xp : 0<x) (dp : 0<d)
    (hp : 0≤h) (hd : h≤d) (b0 : 0≤B) (bound : EdgeBound x (d-h) B C) :
    primeWindow (x*Real.exp (-h)) d ≤ Chebyshev.psi x + correction x (d-h) d B C := by
  classical
  let K := d-h
  let y := x*Real.exp (-h)
  let f (n : ℕ) := jumpWeight n*window d (Real.log ((n:ℝ)/y))
  have Kp : 0≤K := sub_nonneg.mpr hd
  have yp : 0<y := mul_pos xp (Real.exp_pos _)
  have top := mul_pos xp (Real.exp_pos K)
  have xt : x≤x*Real.exp K := by simpa using mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr Kp) xp.le
  have edge : Real.exp d*y=x*Real.exp K := by
    dsimp [y,K]
    rw [Real.exp_sub,Real.exp_neg]
    ring
  have cover : upSet x ∪ downSet x K = upSet (x*Real.exp K) := by
    ext n
    rw [mem_union,mem_up xp.le,mem_up top.le,downSet,mem_local xp.le top.le]
    constructor
    · rintro (⟨np,hx⟩ | ⟨hn,hx⟩)
      · exact ⟨np,hx.trans xt⟩
      · exact ⟨by exact_mod_cast xp.trans hn,hx⟩
    · rintro ⟨np,ht⟩
      by_cases h : (n:ℝ)≤x
      · exact Or.inl ⟨np,h⟩
      · exact Or.inr ⟨lt_of_not_ge h,ht⟩
  have dis : Disjoint (upSet x) (downSet x K) := by
    apply disjoint_left.mpr
    intro n hn hm
    exact (not_lt_of_ge ((mem_up xp.le).mp hn).2) ((mem_local xp.le top.le).mp hm).1
  have split : primeWindow y d = (∑ n∈upSet x,f n) + ∑ n∈downSet x K,f n := by
    change (∑ n∈upSet (Real.exp d*y),f n) = _
    rw [edge,←cover,sum_union dis]
  have low : (∑ n∈upSet x,f n) ≤ Chebyshev.psi x := by
    rw [psi_up]
    apply sum_le_sum
    intro n _
    simpa only [f, jumpWeight,mul_one] using
      mul_le_mul_of_nonneg_left (window_mem_Icc dp (Real.log ((n:ℝ)/y))).2
        (ArithmeticFunction.vonMangoldt_nonneg (n:=n))
  have gap := right_deficit xp Kp b0 bound
  have equal : (∑ n∈downSet x K, f n) =
      (∑ n∈downSet x K, jumpWeight n*(max (K-rightDist x n) 0)^2/2)/d^2 := by
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro n hn
    obtain ⟨lt,_⟩ := (mem_local xp.le top.le).mp hn
    have np := xp.trans lt
    have pd : 0≤rightDist x n := sub_nonneg.mpr (Real.log_le_log xp lt.le)
    have e : Real.log ((n:ℝ)/y) = rightDist x n+h := by
      rw [show y=x*Real.exp (-h) from rfl,log_loc np xp]
      unfold rightDist
      ring
    calc
      f n = jumpWeight n * window d (rightDist x n+h) := by dsimp [f]; rw [e]
      _ = _ := by rw [right_weight dp hp pd]; dsimp only [K]; ring
  change primeWindow y d ≤ Chebyshev.psi x + _
  unfold correction
  linarith only [split,low,equal,div_le_div_of_nonneg_right gap (sq_nonneg d)]

end GoldbachShiftWindow

namespace GoldbachShiftMass

set_option maxRecDepth 16384 in
theorem edge_uniform {x K : ℝ}
    (lo : (3100000000:ℝ)^2 ≤ x*Real.exp (-K)) (hi : x*Real.exp K < (2:ℝ)^70)
    (hlog : Real.log (x*Real.exp K)≤45.000001) : EdgeBound x K 5.471 755000000 := by
  have base := edge_of_sieve (x:=x) (K:=K) (M:=45.000001) lo hi hlog
  have B : slope 45.000001 ≤ 5.471 := by norm_num [slope,GoldbachLocalSieve.wheelDensity]
  have C : additive 45.000001 ≤ 755000000 := by norm_num [additive]
  intro a b ha hab hb
  exact (base a b ha hab hb).trans <| add_le_add
    (mul_le_mul_of_nonneg_right B (sub_nonneg.mpr hab)) C

end GoldbachShiftMass

namespace GoldbachShiftWindow

open Real Finset MeasureTheory
open scoped Interval
open GoldbachLogWindow GoldbachShiftMass
open Task284100d9Impl.SlimBase.GoldbachR581.Triangular

private theorem window_decreasing {d : ℝ} (hd : 0<d) : Antitone (window d) := by
  intro a b hab
  have I (u v : ℝ) : IntervalIntegrable (supportedKernel d) volume u v :=
    (continuous_supportedKernel d).intervalIntegrable _ _
  have hp : 0 ≤ ∫ v in a..b, supportedKernel d v :=
    intervalIntegral.integral_nonneg hab (fun v _ => le_max_left _ _)
  rw [window_eq_integral_unclamped d b hd,window_eq_integral_unclamped d a hd,
    ← intervalIntegral.integral_add_adjacent_intervals (I a b) (I b d)]
  linarith only [hp]

theorem prime_window_mono {d y z : ℝ} (hd : 0<d) (yp : 0<y) (hz : y≤z) :
    primeWindow y d ≤ primeWindow z d := by
  classical
  have zp := yp.trans_le hz
  have hp := mul_pos (Real.exp_pos d) yp
  have hq := mul_pos (Real.exp_pos d) zp
  let w (a : ℝ) (n : ℕ) := jumpWeight n*window d (Real.log ((n:ℝ)/a))
  have sub : upSet (Real.exp d*y) ⊆ upSet (Real.exp d*z) := by
    intro n hn
    obtain ⟨h0,hu⟩ := (mem_up hp.le).mp hn
    exact (mem_up hq.le).mpr ⟨h0,hu.trans (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le)⟩
  change (∑ n ∈ upSet (Real.exp d*y),w y n) ≤ ∑ n ∈ upSet (Real.exp d*z),w z n
  calc
    _ ≤ ∑ n ∈ upSet (Real.exp d*y),w z n := by
      apply sum_le_sum
      intro n hn
      have np : 0 < (n:ℝ) := by exact_mod_cast ((mem_up hp.le).mp hn).1
      have comp := Real.log_le_log (div_pos np zp) (div_le_div_of_nonneg_left np.le yp hz)
      exact mul_le_mul_of_nonneg_left (window_decreasing hd comp) ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun n _ _ =>
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (window_mem_Icc hd _).1)

theorem average_limits {y d k : ℝ} (yp : 0<y) (hd : 0<d) (hk : 0<k) :
    primeWindow (y*Real.exp (-(k/2))) d ≤ averagedPrime y d k ∧
      averagedPrime y d k ≤ primeWindow (y*Real.exp (k/2)) d := by
  let f (v : ℝ) := primeWindow (y*Real.exp v) d
  have mono : Monotone f := fun _ _ h =>
    prime_window_mono hd (mul_pos yp (Real.exp_pos _)) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) yp.le)
  have range : -(k/2) ≤ k/2 := by linarith only [hk]
  have inte : IntervalIntegrable f volume (-(k/2)) (k/2) := mono.intervalIntegrable
  have lo := intervalIntegral.integral_mono_on range
    (intervalIntegrable_const (c:=f (-(k/2)))) inte (fun v hv => mono hv.1)
  have hi := intervalIntegral.integral_mono_on range inte
    (intervalIntegrable_const (c:=f (k/2))) (fun v hv => mono hv.2)
  have constant (v : ℝ) : (∫ _t in -(k/2)..k/2, f v) = f v*k := by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [constant] at lo hi
  change f (-(k/2)) ≤ (∫ v in -(k/2)..k/2,f v)/k ∧
    (∫ v in -(k/2)..k/2,f v)/k ≤ f (k/2)
  exact ⟨(le_div_iff₀ hk).2 lo,(div_le_iff₀ hk).2 hi⟩

theorem upper_averaged {x d h k B C : ℝ} (xp : 0<x) (dp : 0<d)
    (hp : 0≤h) (hd : h≤d) (kp : 0<k) (b0 : 0≤B) (bound : EdgeBound x (d-h) B C) :
    Chebyshev.psi x ≤ averagedPrime (x*Real.exp (h+k/2)) d k + correction x (d-h) d B C := by
  have avg := (average_limits (mul_pos xp (Real.exp_pos (h+k/2))) dp kp).1
  rw [mul_assoc,← Real.exp_add, show (h+k/2)+ -(k/2)=h by ring] at avg
  exact (upper_at_shift xp dp hp hd b0 bound).trans (add_le_add avg le_rfl)

theorem lower_averaged {x d h k B C : ℝ} (xp : 0<x) (dp : 0<d)
    (hp : 0≤h) (hd : h≤d) (kp : 0<k) (b0 : 0≤B) (bound : EdgeBound x (d-h) B C) :
    averagedPrime (x*Real.exp (-(h+k/2))) d k ≤ Chebyshev.psi x + correction x (d-h) d B C := by
  have avg := (average_limits (mul_pos xp (Real.exp_pos (-(h+k/2)))) dp kp).2
  rw [mul_assoc,← Real.exp_add,show -(h+k/2)+k/2 = -h by ring] at avg
  exact avg.trans (lower_at_shift xp dp hp hd b0 bound)

set_option maxRecDepth 16384 in
theorem averaged_sieve {x d s k : ℝ} (xp : 0<x) (dp : 0<d)
    (s0 : 0 ≤ s) (s1 : s ≤ 1) (kp : 0<k)
    (lo : (3100000000:ℝ)^2 ≤ x*Real.exp (-((1-s)*d))) (hi : x*Real.exp ((1-s)*d) < (2:ℝ)^70)
    (lg : Real.log (x*Real.exp ((1-s)*d))≤45.000001) :
    Chebyshev.psi x ≤ averagedPrime (x*Real.exp (s*d+k/2)) d k +
      correction x ((1-s)*d) d 5.471 755000000 ∧
    averagedPrime (x*Real.exp (-(s*d+k/2))) d k ≤ Chebyshev.psi x +
      correction x ((1-s)*d) d 5.471 755000000 := by
  have e : d-s*d=(1-s)*d := by ring
  have bd : EdgeBound x (d-s*d) 5.471 755000000 := by rw [e]; exact edge_uniform (x:=x) (K:=(1-s)*d) lo hi lg
  have sh : s*d ≤ d := by simpa using mul_le_mul_of_nonneg_right s1 dp.le
  have u := upper_averaged xp dp (mul_nonneg s0 dp.le) sh kp (by norm_num : (0:ℝ)≤5.471) bd
  have l := lower_averaged xp dp (mul_nonneg s0 dp.le) sh kp (by norm_num : (0:ℝ)≤5.471) bd
  rw [e] at u l
  exact ⟨u,l⟩

end GoldbachShiftWindow

namespace Goldbach9c7eLeftPrice

open Real
open GoldbachLogWindow (mainFactor boxAtOne)

abbrev d : ℝ := 3.67e-9
abbrev k : ℝ := 9e-11
abbrev s : ℝ := 0.391
abbrev radius : ℝ := (1-s)*d
noncomputable abbrev shift : ℝ := s*d+k/2

private theorem real_exp_bound {q b : ℚ} (h : q < Band2500.Cert.radix)
    (hn : Band2500.Cert.expHi q ≤ b) : Real.exp (q:ℝ) ≤ (b:ℝ) :=
  (Band2500.Cert.le_expHi q h).trans (by exact_mod_cast hn)

private theorem real_exp_lower {q b : ℚ} (hn : b ≤ Band2500.Cert.expLo q) :
    (b:ℝ) ≤ Real.exp (q:ℝ) :=
  (show (b:ℝ) ≤ (Band2500.Cert.expLo q:ℝ) by exact_mod_cast hn).trans (Band2500.Cert.expLo_le q)

private theorem sinh_upper {t : ℝ} (ht : 0<t) : Real.sinh t ≤ t*Real.cosh t := by
  obtain ⟨c,hc,eq⟩ := exists_deriv_eq_slope Real.sinh ht Real.continuous_sinh.continuousOn
    Real.differentiable_sinh.differentiableOn
  rw [Real.deriv_sinh,Real.sinh_zero,sub_zero,sub_zero] at eq
  have co : Real.cosh c ≤ Real.cosh t := Real.cosh_le_cosh.mpr
    (by rw [abs_of_pos hc.1,abs_of_pos ht]; exact hc.2.le)
  exact (eq_div_iff ht.ne' |>.mp eq).symm.le.trans
    ((mul_le_mul_of_nonneg_right co ht.le).trans_eq (mul_comm _ _))

private theorem box_bounds {r : ℝ} (hr : 0<r) :
    1 ≤ boxAtOne r ∧ boxAtOne r ≤ Real.exp (r^2/8) := by
  let t := r/2
  have tp : 0<t := half_pos hr
  have eq : boxAtOne r = Real.sinh t/t := by
    rw [GoldbachLogWindow.boxAtOne, Real.sinh_eq]
    dsimp only [t]
    ring
  rw [eq]
  refine ⟨(le_div_iff₀ tp).mpr (by simpa using Real.self_le_sinh_iff.mpr tp.le),?_⟩
  have co : Real.sinh t/t ≤ Real.cosh t :=
    (div_le_iff₀ tp).mpr ((sinh_upper tp).trans_eq (mul_comm _ _))
  exact co.trans ((Real.cosh_le_exp_half_sq t).trans_eq (by dsimp [t]; congr 1; ring))

theorem shift_cost_upper {x : ℝ} (xp : 0≤x) :
    x*Real.exp shift*mainFactor d*boxAtOne k-x ≤ 1.526e-9*x := by
  obtain ⟨hd0,hd⟩ := box_bounds (by norm_num [d] : 0<d)
  obtain ⟨hk0,hk⟩ := box_bounds (by norm_num [k] : 0<k)
  have main := mul_le_mul (pow_le_pow_left₀ (by linarith only [hd0]) hd 2) hk
    (by linarith only [hk0]) (sq_nonneg _)
  change mainFactor d * boxAtOne k ≤ (Real.exp (d^2/8))^2 * Real.exp (k^2/8) at main
  have ee : (Real.exp (d^2/8))^2 * Real.exp (k^2/8) = Real.exp (d^2/4+k^2/8) := by
    rw [Real.exp_add,← Real.exp_nat_mul]
    congr 2
    ring
  rw [ee] at main
  have withShift := mul_le_mul_of_nonneg_left main (Real.exp_pos shift).le
  rw [← Real.exp_add] at withShift
  have bound : Real.exp (shift+(d^2/4+k^2/8)) ≤ 1+1.526e-9 := by
    have h := real_exp_bound (q:=0.391*(3.67e-9:ℚ)+(9e-11)/2+((3.67e-9)^2/4+(9e-11)^2/8))
      (b:=1+1.526e-9) (by decide +kernel) (by decide +kernel)
    push_cast at h
    exact h
  have c := mul_le_mul_of_nonneg_left (withShift.trans bound) xp
  linarith only [c]

theorem shift_cost_lower {x : ℝ} (xp : 0≤x) :
    x-x*Real.exp (-shift)*mainFactor d*boxAtOne k ≤ 1.526e-9*x := by
  have d1 := (box_bounds (by norm_num [d] : 0<d)).1
  have k1 := (box_bounds (by norm_num [k] : 0<k)).1
  have m1 : 1 ≤ mainFactor d := one_le_pow₀ d1
  have pr : 1 ≤ mainFactor d*boxAtOne k := one_le_mul_of_one_le_of_one_le m1 k1
  have gain := mul_le_mul_of_nonneg_left pr (mul_nonneg xp (Real.exp_pos (-shift)).le)
  rw [mul_one] at gain
  have a : 1-1.526e-9 ≤ Real.exp (-shift) := calc
    (1-1.526e-9:ℝ) ≤ -shift+1 := by norm_num [shift,s,d,k]
    _ ≤ _ := Real.add_one_le_exp _
  have h := mul_le_mul_of_nonneg_left a xp
  have g : x*Real.exp (-shift) ≤ x*Real.exp (-shift)*mainFactor d*boxAtOne k := by
    simpa only [mul_assoc] using gain
  calc
    _ ≤ x-x*Real.exp (-shift) := sub_le_sub_left g x
    _ ≤ x-x*(1-1.526e-9) := sub_le_sub_left h x
    _ = _ := by ring

theorem sieve_price {x : ℝ} (hx : (10:ℝ)^19 ≤ x) :
    ((5.471*x*Real.exp radius)*radius^3/6+755000000*radius^2/2)/d^2 ≤ 7.71e-10*x := by
  have xp : 0≤x := (by norm_num : (0:ℝ) ≤ 10^19).trans hx
  have ee : Real.exp radius ≤ 1.00000002 := by
    have h := real_exp_bound (q:=(1-(0.391:ℚ))*3.67e-9) (b:=1.00000002)
      (by decide +kernel) (by decide +kernel)
    push_cast at h
    exact h
  have expStep := mul_le_mul_of_nonneg_left ee (mul_nonneg (by norm_num : (0:ℝ) ≤ 5.471) xp)
  have term := mul_le_mul_of_nonneg_right expStep (by norm_num [radius,s,d] : 0 ≤ radius^3)
  apply (div_le_iff₀ (by norm_num [d] : 0<d^2)).2
  dsimp only [radius,s,d] at term ⊢
  nlinarith only [term,hx]

private theorem scale {x K U c : ℝ} (xp : 0<x) (kp : 0<K) (hk : K ≤ Real.sqrt x)
    (lpos : 0 < Real.log x) (hu : Real.log x ≤ U)
    (num : (55.701/K+2.345e-9)*U ≤ 875e-9) (hc : c=2.345e-9) :
    55.701*Real.sqrt x+c*x ≤ 875e-9*x/Real.log x := by
  subst c
  have hle := mul_le_mul_of_nonneg_left hk (div_nonneg (by norm_num : (0:ℝ) ≤ 55.701) kp.le)
  rw [div_mul_cancel₀ _ kp.ne'] at hle
  have h2 := mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg x)
  rw [mul_assoc, Real.mul_self_sqrt xp.le] at h2
  have co : (0:ℝ) ≤ 55.701/K+2.345e-9 := by positivity
  have b := (mul_le_mul_of_nonneg_left hu co).trans num
  calc
    _ ≤ (55.701/K+2.345e-9)*x := by linarith only [h2]
    _ ≤ (875e-9/Real.log x)*x := mul_le_mul_of_nonneg_right ((le_div_iff₀ lpos).2 b) xp.le
    _ = _ := by ring

theorem numeric_finish {x : ℝ} (hx : (10:ℝ)^19 ≤ x) (top : Real.log x ≤ 45) :
    55.701*Real.sqrt x+2.345e-9*x ≤ 875e-9*x/Real.log x := by
  have xp : 0<x := (by norm_num : (0:ℝ)<10^19).trans_le hx
  have lp := Real.log_pos ((by norm_num : (1:ℝ)<10^19).trans_le hx)
  by_cases first : Real.log x ≤ 43.78
  · have k1 := Real.le_sqrt_of_sq_le ((by norm_num : (3162000000:ℝ)^2 ≤ 10^19).trans hx)
    exact scale (K:=3162000000) xp (by norm_num) k1 lp first (by norm_num) rfl
  by_cases second : Real.log x ≤ 44
  · have a := real_exp_lower (q:=43.78) (b:=(3200000000:ℚ)^2) (by decide +kernel)
    push_cast at a
    have sq := a.trans ((Real.exp_le_exp.mpr (le_of_not_ge first)).trans_eq (Real.exp_log xp))
    exact scale (K:=3200000000) xp (by norm_num) (Real.le_sqrt_of_sq_le sq) lp second (by norm_num) rfl
  · have a := real_exp_lower (q:=44) (b:=(3500000000:ℚ)^2) (by decide +kernel)
    push_cast at a
    have sq := a.trans ((Real.exp_le_exp.mpr (le_of_not_ge second)).trans_eq (Real.exp_log xp))
    exact scale (K:=3500000000) xp (by norm_num) (Real.le_sqrt_of_sq_le sq) lp top (by norm_num) rfl

end Goldbach9c7eLeftPrice

namespace Goldbach9c7eLeftClosure

open Real
open Goldbach9c7eLeftPrice (d s k radius shift)
open GoldbachLogWindow (averagedPrime mainFactor boxAtOne LowLineMass)

theorem actual_line_mass : LowLineMass d 27.85 := by
  intro S hs
  exact GoldbachLeftSpectrum.critical_sum S hs

private theorem sandwich_cost {p x ap am mp mm e r sh : ℝ}
    (pu : p ≤ ap+r) (pl : am ≤ p+r) (bu : |ap-mp| ≤ e) (bl : |am-mm| ≤ e)
    (su : mp-x ≤ sh) (sl : x-mm ≤ sh) : |p-x| ≤ e+sh+r := by
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp bl).1,pl,sl]
  · linarith only [(abs_le.mp bu).2,pu,su]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem left_from_finite_rh {x : ℝ} (hx : (10:ℝ)^19 ≤ x) (h45 : Real.log x≤45)
    (rh : GoldbachFiniteSpectrum.RHBelow (3e12:ℝ)) :
    |Chebyshev.psi x-x| ≤ 875e-9*x/Real.log x := by
  have xp : 0 < x := (by norm_num : (0:ℝ)<10^19).trans_le hx
  have lo : (3100000000:ℝ)^2 ≤ x*Real.exp (-radius) := by
    have bound : (0.97:ℝ) ≤ Real.exp (-radius) :=
      (by norm_num [radius,s,d] : (0.97:ℝ) ≤ -radius+1).trans (Real.add_one_le_exp _)
    exact (by norm_num : (3100000000:ℝ)^2 ≤ 10^19*0.97).trans
      (mul_le_mul hx bound (by norm_num) xp.le)
  have lg : Real.log (x*Real.exp radius) ≤ 45.000001 := by
    rw [Real.log_mul xp.ne' (Real.exp_pos _).ne',Real.log_exp]
    exact (add_le_add h45 (le_refl radius)).trans (by norm_num [radius,s,d])
  have hi : x*Real.exp radius < (2:ℝ)^70 := by
    apply (Real.log_lt_log_iff (mul_pos xp (Real.exp_pos _)) (by norm_num)).mp
    apply lg.trans_lt
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_two_gt_d9]
  obtain ⟨u,l⟩ := GoldbachShiftWindow.averaged_sieve (x:=x) (d:=d) (s:=s) (k:=k)
    xp (by norm_num [d]) (by norm_num [s]) (by norm_num [s]) (by norm_num [k]) lo hi lg
  have p := Goldbach9c7eLeftPrice.sieve_price hx
  change GoldbachShiftWindow.correction x radius d 5.471 755000000 ≤ 7.71e-10*x at p
  let E := 55.701*Real.sqrt x+4.53e-11*x
  have au : |averagedPrime (x*Real.exp shift) d k -
      x*Real.exp shift*mainFactor d*boxAtOne k| ≤ E :=
    GoldbachLogWindow.averaged_left_shift (a:=shift) hx h45 (by norm_num [shift,s,d,k]) rh actual_line_mass
  have al : |averagedPrime (x*Real.exp (-shift)) d k -
      x*Real.exp (-shift)*mainFactor d*boxAtOne k| ≤ E :=
    GoldbachLogWindow.averaged_left_shift (a:=-shift) hx h45 (by norm_num [shift,s,d,k]) rh actual_line_mass
  have uu : Chebyshev.psi x ≤ averagedPrime (x*Real.exp shift) d k + 7.71e-10*x :=
    u.trans (add_le_add le_rfl p)
  have ll : averagedPrime (x*Real.exp (-shift)) d k ≤ Chebyshev.psi x + 7.71e-10*x :=
    l.trans (add_le_add le_rfl p)
  have both := sandwich_cost uu ll au al
    (Goldbach9c7eLeftPrice.shift_cost_upper xp.le) (Goldbach9c7eLeftPrice.shift_cost_lower xp.le)
  apply both.trans
  apply le_trans _ (Goldbach9c7eLeftPrice.numeric_finish hx h45)
  dsimp only [E]
  linarith only [xp]

end Goldbach9c7eLeftClosure

namespace Goldbach9c7eCompletion

/-- The only analytic premise in this reduction is the finite zeta-zero
statement covered in Theorem 1 of Platt and Trudgian. -/
theorem from_finite_rh (zeros : GoldbachFiniteSpectrum.RHBelow (3e12:ℝ)) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (1500 : ℝ) → |Chebyshev.psi x1 - x1| ≤ 875e-9 * x1 / Real.log x1) := by
  intro x hx htop
  have xp := (by norm_num : (0:ℝ) < 10^19).trans_le hx
  by_cases left : Real.log x ≤ 45
  · exact Goldbach9c7eLeftClosure.left_from_finite_rh hx left zeros
  by_cases upper : 1310 ≤ Real.log x
  · exact Goldbach9c7eSuffix.psi_error_1310_to_1500 xp upper htop
  exact Goldbach9c7eSmallBand.psi_from_rh_45_to_1500 zeros xp (le_of_not_ge left) htop

end Goldbach9c7eCompletion

namespace Goldbach9c7eCompletion

/-- Restrict Mathlib's ordinary Riemann hypothesis to the positive part
of the critical strip. A point of positive imaginary part is neither
a negative even integer nor the real point one. -/
theorem finite_height_of_ordinary_rh (rh : RiemannHypothesis) (H : ℝ) :
    GoldbachFiniteSpectrum.RHBelow H := by
  intro z _hz₀ _hz₁ hi _hH hz
  apply rh z hz
  · rintro ⟨n,hn⟩
    rw [hn] at hi
    simp [Complex.mul_im] at hi
  · intro he
    simp [he] at hi

theorem frozen_from_ordinary_rh (rh : RiemannHypothesis) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (1500 : ℝ) →
      |Chebyshev.psi x1 - x1| ≤ 875e-9*x1/Real.log x1) :=
  from_finite_rh (finite_height_of_ordinary_rh rh 3e12)

end Goldbach9c7eCompletion

theorem Conjectures.Cuts.Task9c7eadfe76b67148b8f7899f : (∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (1500 : ℝ) → |Chebyshev.psi x1 - x1| ≤ 875e-9 * x1 / Real.log x1) := by
  exact Goldbach9c7eCompletion.frozen_from_ordinary_rh riemannHypothesis
