import Mathlib
import Main

section
local instance : SecondCountableTopology ℂ := @secondCountable_of_proper ℂ _ Complex.instProperSpace
local instance : IsTopologicalRing ℂ :=
  @IsTopologicalDivisionRing.toIsTopologicalRing ℂ _ _
    (@NormedDivisionRing.to_isTopologicalDivisionRing ℂ Complex.instNormedField.toNormedDivisionRing)
local instance : ContinuousAdd ℂ := (IsTopologicalRing.toIsSemitopologicalRing ℂ).toContinuousAdd
local instance : IsDomain ℂ := IsDomain.of_isSimpleRing

/- The finite singular-product estimate is adapted from the Goldbach project's
   FiniteSingularProductLower, licensed under Apache-2.0. -/
namespace LiLiuRemoval
open Finset
private theorem finiteSingularFloor :
    ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p ∧ 2 < p) → ({3,5,7} : Finset ℕ) ⊆ S → (75/128:ℝ) ≤ ∏ p ∈ S, (1-(1:ℝ)/((p:ℝ)-1)^2) := by
  intro S hS h357
  let f : ℕ → ℝ := fun p => 1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2
  have hf_bounds : ∀ k : ℕ, 3 ≤ k → 0 ≤ f k ∧ f k ≤ 1 := by
    intro k hk
    have hk1 : (2 : ℝ) ≤ (k : ℝ) - 1 := by
      have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hsq : (1 : ℝ) ≤ ((k : ℝ) - 1) ^ 2 := by nlinarith
    have hdiv1 : (1 : ℝ) / ((k : ℝ) - 1) ^ 2 ≤ 1 := div_le_self zero_le_one hsq
    have hdiv0 : 0 ≤ (1 : ℝ) / ((k : ℝ) - 1) ^ 2 := by positivity
    dsimp [f]
    exact ⟨by linarith, by linarith⟩
  have hprod01 : ∀ U : Finset ℕ, (∀ k ∈ U, 0 ≤ f k ∧ f k ≤ 1) →
      0 ≤ (∏ k ∈ U, f k) ∧ (∏ k ∈ U, f k) ≤ 1 := by
    intro U hU
    induction U using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      obtain ⟨ha0, ha1⟩ := hU a (Finset.mem_insert_self a s)
      obtain ⟨hs0, hs1⟩ := ih (fun k hk => hU k (Finset.mem_insert_of_mem hk))
      exact ⟨mul_nonneg ha0 hs0, le_trans (mul_le_mul_of_nonneg_right ha1 hs0) (by linarith)⟩
  have h357_val : ∏ p ∈ ({3, 5, 7} : Finset ℕ), f p = (175 / 256 : ℝ) := by
    have h3 : (3 : ℕ) ∉ ({5, 7} : Finset ℕ) := by decide
    have h5 : (5 : ℕ) ∉ ({7} : Finset ℕ) := by decide
    rw [Finset.prod_insert h3, Finset.prod_insert h5, Finset.prod_singleton]
    dsimp [f]
    norm_num
  let T : Finset ℕ := S \ {3, 5, 7}
  have hsplit : (∏ p ∈ T, f p) * ∏ p ∈ ({3, 5, 7} : Finset ℕ), f p = ∏ p ∈ S, f p :=
    Finset.prod_sdiff h357
  have hT_ge8 : ∀ p ∈ T, 8 ≤ p := by
    intro p hp
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with ⟨hpS, hp_not⟩
    obtain ⟨hp_prime, hp_gt2⟩ := hS p hpS
    by_contra! hp8
    rcases (by omega : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7) with
      rfl | rfl | rfl | rfl | rfl
    · exact hp_not (Or.inl rfl)
    · exact (by decide : ¬ Nat.Prime 4) hp_prime
    · exact hp_not (Or.inr (Or.inl rfl))
    · exact (by decide : ¬ Nat.Prime 6) hp_prime
    · exact hp_not (Or.inr (Or.inr rfl))
  let n : ℕ := T.sup id + 1
  let I : Finset ℕ := Finset.Ico 8 (8 + n)
  have hTI : T ⊆ I := by
    intro p hp
    rw [Finset.mem_Ico]
    have hp8 : 8 ≤ p := hT_ge8 p hp
    have hpsup : p ≤ T.sup id := Finset.le_sup (f := id) hp
    omega
  have hI_split : (∏ k ∈ I \ T, f k) * (∏ p ∈ T, f p) = ∏ k ∈ I, f k :=
    Finset.prod_sdiff hTI
  have hrest_le1 : (∏ k ∈ I \ T, f k) ≤ 1 := by
    refine (hprod01 (I \ T) fun k hk => ?_).2
    have hkI : k ∈ I := (Finset.mem_sdiff.mp hk).1
    exact hf_bounds k (by have := (Finset.mem_Ico.mp hkI).1; omega)
  have hT_nonneg : 0 ≤ ∏ p ∈ T, f p := by
    refine (hprod01 T fun p hp => ?_).1
    exact hf_bounds p (by have := hT_ge8 p hp; omega)
  have hI_le_T : ∏ k ∈ I, f k ≤ ∏ p ∈ T, f p := by
    calc
      ∏ k ∈ I, f k = (∏ k ∈ I \ T, f k) * (∏ p ∈ T, f p) := hI_split.symm
      _ ≤ 1 * (∏ p ∈ T, f p) := mul_le_mul_of_nonneg_right hrest_le1 hT_nonneg
      _ = ∏ p ∈ T, f p := one_mul _
  have htel : ∀ m : ℕ, ∏ k ∈ Finset.Ico 8 (8 + m), f k =
      (6 : ℝ) / 7 * ((7 + (m : ℝ)) / (6 + (m : ℝ))) := by
    intro m
    induction m with
    | zero =>
      simp
    | succ m ih =>
      rw [Nat.add_succ, Finset.prod_Ico_succ_top (by omega : 8 ≤ 8 + m), ih]
      dsimp [f]
      push_cast
      rw [show (8 : ℝ) + (m : ℝ) - 1 = 7 + (m : ℝ) by ring]
      rw [show (6 : ℝ) + ((m : ℝ) + 1) = 7 + (m : ℝ) by ring]
      have h6 : (6 : ℝ) + (m : ℝ) ≠ 0 := by positivity
      have h7 : (7 : ℝ) + (m : ℝ) ≠ 0 := by positivity
      field_simp [h6, h7]
      ring
  have hI_ge : (6 : ℝ) / 7 ≤ ∏ k ∈ I, f k := by
    change (6 : ℝ) / 7 ≤ ∏ k ∈ Finset.Ico 8 (8 + n), f k
    rw [htel n]
    have h6pos : (0 : ℝ) < 6 + (n : ℝ) := by positivity
    have hfrac : (1 : ℝ) ≤ (7 + (n : ℝ)) / (6 + (n : ℝ)) :=
      (one_le_div h6pos).mpr (by linarith)
    linarith
  have hT_ge : (6 : ℝ) / 7 ≤ ∏ p ∈ T, f p := le_trans hI_ge hI_le_T
  change (75 / 128 : ℝ) ≤ ∏ p ∈ S, f p
  rw [← hsplit, h357_val]
  linarith

end LiLiuRemoval

namespace LiLiuRemoval
open Finset Real
open scoped Classical
noncomputable section

def C₂ : ℝ := ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / ((p.val : ℝ) - 1)^2)

theorem C₂_pos : 0 < C₂ := by
  let P := {p : ℕ // p.Prime ∧ 2 < p}
  let f : P → ℝ := fun p => 1 - 1 / ((p.val:ℝ)-1)^2
  change 0 < ∏' p, f p
  by_cases h : Multipliable f
  · suffices (75/128:ℝ) ≤ ∏' p, f p by linarith
    apply ge_of_tendsto h.hasProd
    let a : P := ⟨3,by decide⟩
    let b : P := ⟨5,by decide⟩
    let c : P := ⟨7,by decide⟩
    filter_upwards [Filter.eventually_ge_atTop ({a,b,c}:Finset P)] with S hS
    let e : P ↪ ℕ := Function.Embedding.subtype _
    have pos (k : ℕ) (hk : k ∈ S.map e) : k.Prime ∧ 2<k := by
      obtain ⟨p,_,rfl⟩ := mem_map.mp hk
      exact p.property
    have inc : ({3,5,7}:Finset ℕ) ⊆ S.map e := by
      intro k hk
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      · exact mem_map.mpr ⟨a,hS (by simp),rfl⟩
      · exact mem_map.mpr ⟨b,hS (by simp),rfl⟩
      · exact mem_map.mpr ⟨c,hS (by simp),rfl⟩
    have hh := finiteSingularFloor (S.map e) pos inc
    rw [Finset.prod_map] at hh
    have eqProd : (∏ x ∈ S, (1-(1:ℝ)/(((e x:ℕ):ℝ)-1)^2)) = ∏ x ∈ S, f x := by
      apply Finset.prod_congr rfl
      intro x _
      rfl
    rw [eqProd] at hh
    exact hh
  · rw [tprod_eq_one_of_not_multipliable h]
    norm_num


end
end LiLiuRemoval

section
open Finset

namespace LiLiuSpectralSeries

noncomputable section

def SS (N : ℕ) : ℝ :=
  2 * LiLiuRemoval.C₂ *
    ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)

def Sser (N : ℕ) (w : ℂ) : ℂ :=
  ∑' k : ℕ, if 0 < k then ((SS (k*N) : ℝ) : ℂ) / (k : ℂ)^w else 0

theorem SS_lower (N : ℕ) : 2*LiLiuRemoval.C₂ ≤ SS N := by
  have h : 1 ≤ ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2) := by
    apply Finset.one_le_prod₀
    intro p hp
    have hp' : (2:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    exact (one_le_div (by linarith)).mpr (by linarith)
  exact le_mul_of_one_le_right (by positivity [LiLiuRemoval.C₂_pos]) h

theorem Sser_not_summable (N : ℕ) {w : ℂ} (hw : w.re ≤ 1) :
    ¬Summable (fun k : ℕ => if 0<k then ((SS (k*N) : ℝ) : ℂ)/(k:ℂ)^w else 0) := by
  intro h
  have c : 0 < 2*LiLiuRemoval.C₂ := by positivity [LiLiuRemoval.C₂_pos]
  have hn := h.norm
  apply Real.not_summable_one_div_natCast
  apply Summable.of_nonneg_of_le (fun k => by positivity) _ (hn.mul_left (2*LiLiuRemoval.C₂)⁻¹)
  intro k
  rcases k.eq_zero_or_pos with rfl|hk
  · simp
  rw [ite_eq_left hk, norm_div, Complex.norm_natCast_cpow_of_pos hk,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (c.le.trans (SS_lower _))]
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have pow_le : (k:ℝ)^w.re ≤ k := (Real.rpow_le_rpow_of_exponent_le hk1 hw).trans_eq
    (Real.rpow_one _)
  rw [← div_eq_inv_mul]
  apply (le_div_iff₀ c).mpr
  have H := div_le_div₀ (c.le.trans (SS_lower _)) (SS_lower (k*N))
    (Real.rpow_pos_of_pos hk0 _) pow_le
  simpa [div_eq_mul_inv,mul_comm] using H

theorem Sser_eq_zero (N : ℕ) {w : ℂ} (hw : w.re ≤ 1) : Sser N w = 0 :=
  tsum_eq_zero_of_not_summable (Sser_not_summable N hw)

def coeff (N n : ℕ) : ℝ :=
  if Nat.Coprime n N then (ArithmeticFunction.vonMangoldt n)^2 else 0

def Dterm (N n : ℕ) (w : ℂ) : ℂ :=
  if Nat.Coprime n N then
    ((ArithmeticFunction.vonMangoldt n : ℝ)^2 : ℂ)/(n:ℂ)^(1+w) else 0

def Dser (N : ℕ) (w : ℂ) : ℂ := ∑' n : ℕ, Dterm N n w

theorem coeff_nonneg (N n : ℕ) : 0 ≤ coeff N n := by
  unfold coeff
  split <;> positivity

theorem coeff_prime_pow {N p j : ℕ} (hp : p.Prime) (hN : ¬p∣N) (hj : 0<j) :
    coeff N (p^j) = (Real.log (p:ℝ))^2 := by
  rw [coeff, ite_eq_left ((hp.coprime_iff_not_dvd.mpr hN).pow_left j),
    ArithmeticFunction.vonMangoldt_apply_pow hj.ne', ArithmeticFunction.vonMangoldt_apply_prime hp]

theorem coeff_prime_pow_pos {N p j : ℕ} (hp : p.Prime) (hN : ¬p∣N) (hj : 0<j) :
    0 < coeff N (p^j) := by
  rw [coeff_prime_pow hp hN hj]
  exact sq_pos_of_pos (Real.log_pos (by exact_mod_cast hp.one_lt))

def major (ε : ℝ) (n : ℕ) : ℝ := (4/ε)^2 * ((n:ℝ)^(1+ε/2))⁻¹

theorem major_summable {ε : ℝ} (hε : 0 < ε) : Summable (major ε) := by
  exact (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1+ε/2)).mul_left _

theorem Dterm_norm_le {N n : ℕ} {w : ℂ} {ε : ℝ} (hε : 0 < ε) (hw : ε ≤ w.re) :
    ‖Dterm N n w‖ ≤ major ε n := by
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [Dterm,major,ArithmeticFunction.map_zero,Real.zero_rpow
      (by linarith : (1+ε/2:ℝ) ≠ 0)]
  unfold Dterm
  split_ifs with hcop
  · have hnR : (0:ℝ) < n := by exact_mod_cast hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have a : 0 < ε/4 := by positivity
    have hlog := (ArithmeticFunction.vonMangoldt_le_log (n:=n)).trans
      (Real.log_le_rpow_div hnR.le a)
    have hsq := pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg hlog 2
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.norm_natCast_cpow_of_pos hn]
    simp only [Complex.add_re, Complex.one_re]
    have hpow := Real.rpow_le_rpow_of_exponent_le hn1 (show 1+ε ≤ 1+w.re by linarith)
    apply (div_le_div₀ (by positivity : 0 ≤ ((n:ℝ)^(ε/4)/(ε/4))^2) hsq
      (Real.rpow_pos_of_pos hnR _) hpow).trans_eq
    rw [div_pow, ← Real.rpow_mul_natCast hnR.le, major]
    have split : (n:ℝ)^(1+ε) = (n:ℝ)^(ε/4*(2:ℝ)) * (n:ℝ)^(1+ε/2) := by
      rw [← Real.rpow_add hnR]
      congr 1
      ring
    rw [split]
    field_simp [hε.ne', (Real.rpow_pos_of_pos hnR (ε/4*(2:ℝ))).ne',
      (Real.rpow_pos_of_pos hnR (1+ε/2)).ne']
    ring
  · simp only [norm_zero]
    unfold major
    positivity

theorem Dterm_summable_norm (N : ℕ) {w : ℂ} (hw : 0 < w.re) :
    Summable (fun n => ‖Dterm N n w‖) :=
  Summable.of_nonneg_of_le (fun n => norm_nonneg (Dterm N n w))
    (fun n => Dterm_norm_le (N:=N) (n:=n) hw le_rfl)
    (major_summable hw)

theorem Dterm_summable (N : ℕ) {w : ℂ} (hw : 0 < w.re) :
    Summable (fun n => Dterm N n w) := (Dterm_summable_norm N hw).of_norm

theorem Dser_uniform (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    TendstoUniformlyOn (fun K w => ∑ n ∈ Finset.range K, Dterm N n w)
      (Dser N) Filter.atTop {w : ℂ | ε ≤ w.re} :=
  tendstoUniformlyOn_tsum_nat (major_summable hε) (fun _ _ hw => Dterm_norm_le hε hw)

end
end LiLiuSpectralSeries
end

section
open Finset MeasureTheory Complex

namespace LiLiuSpectralOperator

noncomputable def line (t : ℝ) : ℂ := ((1/8:ℝ):ℂ)+(t:ℂ)*Complex.I

theorem line_continuous : Continuous line := by unfold line; fun_prop

theorem den_ne (t : ℝ) : 1 + line t ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  norm_num [line] at this

theorem den_star_ne (t : ℝ) : 1 + star (line t) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  norm_num [line] at this

theorem den_sq (t : ℝ) : 1+t^2 ≤ ‖1+line t‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  norm_num [line]
  nlinarith [sq_nonneg t]

theorem output_integrable {O : ℝ → ℂ} (hO : Continuous O)
    {B : ℝ} (hb : ∀ t, ‖O t‖ ≤ B) :
    Integrable (fun t => ‖O t / (1+line t)‖^2) := by
  have hcont := hO.div (continuous_const.add line_continuous) den_ne
  apply (integrable_inv_one_add_sq.const_mul (B^2)).mono' (hcont.norm.pow 2).aestronglyMeasurable
  filter_upwards with t
  change ‖‖O t / (1+line t)‖^2‖ ≤ B^2 * (1+t^2)⁻¹
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_div, div_pow, ← div_eq_mul_inv]
  apply div_le_div₀ (sq_nonneg B) (pow_le_pow_left₀ (norm_nonneg _) (hb t) 2) (by positivity) (den_sq t)

theorem output_positive {O : ℝ → ℂ} (hO : Continuous O) {B : ℝ} (hb : ∀ t, ‖O t‖ ≤ B)
    {u : ℝ} (hu : O u ≠ 0) :
    0 < ∫ t : ℝ, ‖O t / (1+line t)‖^2 := by
  apply integral_pos_of_integrable_nonneg_ne_zero (f:=fun t : ℝ => ‖O t / (1+line t)‖^2) (x:=u)
    ((hO.div (continuous_const.add line_continuous) den_ne).norm.pow 2)
    (output_integrable hO hb) (fun t => sq_nonneg _)
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (div_ne_zero hu (den_ne u)))

theorem scaling_contradiction {J R : ℝ} (hJ : 0 < J)
    (h : ∀ a : ℝ, 0 < a → a^2 * J ≤ R) : False := by
  obtain ⟨a,ha,haR⟩ : ∃ a : ℝ, 1 ≤ a ∧ R/J < a := ⟨max 1 (R/J+1), le_max_left _ _,
    lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩
  have hmul := (div_lt_iff₀ hJ).mp haR
  have haa : a ≤ a^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (by linarith : 0 ≤ a)]
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right haa hJ.le).trans (h a (by linarith)))) hmul

end LiLiuSpectralOperator
end

section
open Finset Complex

namespace LiLiuSpectralRank

theorem finite_cancellation {ι : Type*} [Fintype ι] (A : Fin (Fintype.card ι + 1) → ι → ℂ) :
    ∃ c : Fin (Fintype.card ι + 1) → ℂ, c ≠ 0 ∧ ∀ i, ∑ j, c j * A j i = 0 := by
  classical
  letI : Module.Finite ℂ (ι → ℂ) := FiniteDimensional.finiteDimensional_pi ℂ
  have hn : ¬ LinearIndependent ℂ A := by
    intro h
    have H := h.fintype_card_le_finrank
    simp at H
  obtain ⟨c, hc, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hn
  refine ⟨c, fun h => hj (by rw [h]; rfl), ?_⟩
  intro i
  simpa [Finset.sum_apply] using congrFun hc i

noncomputable def sample (m : ℕ) (k : Fin m) : ℝ := ((k:ℕ)+1:ℝ)/(m+1:ℝ)

theorem sample_pos {m : ℕ} (k : Fin m) : 0 < sample m k := by unfold sample; positivity

theorem sample_le_one {m : ℕ} (k : Fin m) : sample m k ≤ 1 := by
  unfold sample
  apply (div_le_one (by positivity)).mpr
  have hk : (k:ℕ) ≤ m := k.isLt.le
  exact_mod_cast Nat.add_le_add_right hk 1

theorem distinct_nodes (m : ℕ) : Function.Injective (fun k : Fin m =>
    Complex.exp ((sample m k : ℂ) * Complex.I)) := by
  intro j k h
  have hi (l : Fin m) : (((sample m l : ℂ)*Complex.I).im) = sample m l := by simp
  have small (l : Fin m) : -Real.pi < ((sample m l : ℂ)*Complex.I).im ∧
      ((sample m l : ℂ)*Complex.I).im ≤ Real.pi := by
    rw [hi]
    constructor <;> linarith [sample_pos l, sample_le_one l, Real.pi_gt_three]
  have he := Complex.exp_inj_of_neg_pi_lt_of_le_pi (small j).1 (small j).2 (small k).1 (small k).2
  have heq := he h
  have hre := congrArg Complex.im heq
  simp only [hi] at hre
  unfold sample at hre
  have hden : (m:ℝ)+1 ≠ 0 := by positivity
  have hjk := (div_left_inj' hden).mp hre
  apply Fin.ext
  exact_mod_cast (add_right_cancel hjk)

theorem detected_coefficient {m : ℕ} {c : Fin m → ℂ} (hc : c ≠ 0) :
    ∃ k : Fin m, (∑ j : Fin m, c j * Complex.exp ((sample m k : ℂ) * Complex.I) ^ (j:ℕ)) ≠ 0 := by
  by_contra! hz
  exact hc (Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (distinct_nodes m) hz)

end LiLiuSpectralRank
end

section
open MeasureTheory Set
open scoped ENNReal

namespace LiLiuSpectralTest

noncomputable def h (δ : ℝ) : ℝ → ℝ :=
  (Ioo 0 δ).indicator (fun t : ℝ => t ^ (-(1/2) : ℝ))

theorem h_nonneg (δ t : ℝ) : 0 ≤ h δ t := by
  by_cases ht : t ∈ Ioo 0 δ
  · simpa [h, ht] using Real.rpow_nonneg ht.1.le (-(1/2):ℝ)
  · simp [h, ht]

theorem h_support (δ : ℝ) : Function.support (h δ) = Ioo 0 δ := by
  ext t
  by_cases ht : t ∈ Ioo 0 δ
  · have hp := Real.rpow_pos_of_pos ht.1 (-(1/2):ℝ)
    simpa only [Function.mem_support,h,indicator_of_mem ht,iff_true_intro ht,iff_true] using hp.ne'
  · simp [Function.mem_support,h,ht]

theorem h_compact (δ : ℝ) : HasCompactSupport (h δ) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc : IsCompact (Icc 0 δ))
  rw [h_support]
  exact Ioo_subset_Icc_self

theorem h_integrable {δ : ℝ} (hδ : 0 < δ) : Integrable (h δ) := by
  apply (integrable_indicator_iff measurableSet_Ioo).2
  exact (intervalIntegral.integrableOn_Ioo_rpow_iff hδ).2 (by norm_num)

theorem h_integral_pos {δ : ℝ} (hδ : 0 < δ) : 0 < ∫ t : ℝ, h δ t := by
  rw [integral_pos_iff_support_of_nonneg (h_nonneg δ) (h_integrable hδ), h_support, Real.volume_Ioo]
  simpa using hδ

theorem h_square_not_integrable {δ : ℝ} (hδ : 0 < δ) :
    ¬ Integrable (fun t : ℝ => ‖h δ t‖^2) := by
  have he : (fun t : ℝ => ‖h δ t‖^2) =
      (Ioo 0 δ).indicator (fun t : ℝ => t^(-1:ℝ)) := by
    funext t
    by_cases ht : t ∈ Ioo 0 δ
    · simp only [h,indicator_of_mem ht,Real.norm_eq_abs,sq_abs]
      rw [←Real.rpow_mul_natCast ht.1.le]
      norm_num
    · simp [h,ht]
  rw [he,integrable_indicator_iff measurableSet_Ioo,intervalIntegral.integrableOn_Ioo_rpow_iff hδ]
  norm_num

theorem h_square_integral {δ : ℝ} (hδ : 0 < δ) : (∫ t : ℝ, ‖h δ t‖^2) = 0 :=
  integral_undef (h_square_not_integrable hδ)

theorem scaled_h_square_integral (c : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    (∫ t : ℝ, ‖c*(h δ t:ℂ)‖^2) = 0 := by
  simp only [norm_mul,mul_pow,Complex.norm_real]
  rw [integral_const_mul,h_square_integral hδ,mul_zero]

theorem fourier_re_lower {δ ω : ℝ} (hδ : 0 < δ) (hω : 0 ≤ ω) (hs : ω*δ ≤ Real.pi/3) :
    (1/2:ℝ)*(∫ t : ℝ, h δ t) ≤
      (∫ t : ℝ, (h δ t:ℂ)*Complex.exp (((ω*t:ℝ):ℂ)*Complex.I)).re := by
  let phase (t:ℝ) : ℂ := Complex.exp (((ω*t:ℝ):ℂ)*Complex.I)
  have hi : Integrable (fun t : ℝ => (h δ t:ℂ)*phase t) := by
    apply (h_integrable hδ).ofReal.mul_bdd (c:=1)
    · exact (show Continuous phase by dsimp [phase]; fun_prop).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun t => (Complex.norm_exp_ofReal_mul_I _).le)
  have hr := integral_re hi
  change (∫ t : ℝ, ((h δ t:ℂ)*phase t).re) = (∫ t : ℝ, (h δ t:ℂ)*phase t).re at hr
  change _ ≤ (∫ t : ℝ, (h δ t:ℂ)*phase t).re
  rw [←hr,←integral_const_mul]
  apply integral_mono ((h_integrable hδ).const_mul _) hi.re
  intro t
  change _ ≤ ((h δ t:ℂ)*phase t).re
  rw [Complex.re_ofReal_mul]
  change _ ≤ h δ t * (Complex.exp (((ω*t:ℝ):ℂ)*Complex.I)).re
  dsimp only
  rw [Complex.exp_ofReal_mul_I_re, mul_comm (1/2:ℝ)]
  by_cases ht : t ∈ Ioo 0 δ
  · apply mul_le_mul_of_nonneg_left _ (h_nonneg δ t)
    rw [←Real.cos_pi_div_three]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hω ht.1.le) (by linarith [Real.pi_pos])
    exact (mul_le_mul_of_nonneg_left ht.2.le hω).trans hs
  · simp [h,ht]

theorem fourier_re_pos {δ ω : ℝ} (hδ : 0 < δ) (hω : 0 ≤ ω) (hs : ω*δ ≤ Real.pi/3) :
    0 < (∫ t : ℝ, (h δ t:ℂ)*Complex.exp (((ω*t:ℝ):ℂ)*Complex.I)).re :=
  (mul_pos (by norm_num : (0:ℝ)<1/2) (h_integral_pos hδ)).trans_le (fourier_re_lower hδ hω hs)

theorem fourier_uniform {M : ℝ} (hM : 0 ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ω ∈ Icc 0 M,
      0 < (∫ t : ℝ, (h δ t:ℂ)*Complex.exp (((ω*t:ℝ):ℂ)*Complex.I)).re := by
  let δ := Real.pi/(3*(1+M))
  have hd : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,hd,fun ω hω => fourier_re_pos hd hω.1 ?_⟩
  calc
    ω*δ ≤ (1+M)*δ := mul_le_mul_of_nonneg_right (by linarith [hω.2] : ω≤1+M) hd.le
    _ = Real.pi/3 := by dsimp [δ]; field_simp

end LiLiuSpectralTest
end

section
open MeasureTheory Finset Complex

namespace LiLiuSpectralOperator

theorem test_forces_false (K : Fin 2 → ℝ → Fin 2 → ℝ → ℂ) (R : ℝ)
    (bound : ∀ g : Fin 2 × ℝ → ℂ, (∑ i : Fin 2, ∫ t : ℝ, ‖g (i,t)‖^2) ≤ 1 →
      (∑ i : Fin 2, ∫ t : ℝ, ‖∑ j : Fin 2, ∫ u : ℝ, K i t j u * g (j,u)‖^2) ≤ R)
    (T F : ℝ → ℂ) (hz : ∀ a : ℝ, (∫ t : ℝ, ‖(a:ℂ)*T t‖^2) = 0)
    (hout : ∀ t, (∫ u : ℝ, K 1 t 1 u * T u) = F t)
    (hpos : 0 < ∫ t : ℝ, ‖F t‖^2) : False := by
  apply scaling_contradiction (R:=R) hpos
  intro a ha
  let g : Fin 2 × ℝ → ℂ := fun x => if x.1 = 1 then (a:ℂ)*T x.2 else 0
  have hinput : (∑ i : Fin 2, ∫ t : ℝ, ‖g (i,t)‖^2) ≤ 1 := by
    rw [Fin.sum_univ_two]
    change (∫ _t : ℝ, ‖(0:ℂ)‖ ^ 2) + (∫ t : ℝ, ‖(a:ℂ)*T t‖^2) ≤ 1
    rw [hz a]
    simp
  have H := bound g hinput
  rw [Fin.sum_univ_two] at H
  have h0 : 0 ≤ ∫ t : ℝ, ‖∑ j : Fin 2, ∫ u : ℝ, K 0 t j u * g (j,u)‖^2 :=
    integral_nonneg (fun _ => sq_nonneg _)
  have he (t : ℝ) : (∑ j : Fin 2, ∫ u : ℝ, K 1 t j u * g (j,u)) = (a:ℂ)*F t := by
    simp only [Fin.sum_univ_two, g, Fin.zero_ne_one, ite_false, ite_true, mul_zero,
      integral_zero, zero_add]
    rw [← hout, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    ring
  have hr : (∫ t : ℝ, ‖∑ j : Fin 2, ∫ u : ℝ, K 1 t j u * g (j,u)‖^2)
      = a^2*(∫ t : ℝ, ‖F t‖^2) := by
    simp_rw [he, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact integral_const_mul _ _
  rw [hr] at H
  linarith

end LiLiuSpectralOperator
end

section
open MeasureTheory Set Filter Finset Complex

namespace LiLiuSpectralOperator

noncomputable def ld {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (z : ℂ) : ℂ :=
  deriv (DirichletCharacter.LFunction χ) z / DirichletCharacter.LFunction χ z

theorem continuous_ld {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    Continuous (fun t : ℝ => ld χ ((1/2:ℂ)+line t)) := by
  have hd : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) ({1}ᶜ : Set ℂ) := by
    intro z hz
    exact (χ.differentiableAt_LFunction z (.inl hz)).differentiableWithinAt
  have ho : IsOpen ({1}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have hs (t : ℝ) : (1/2:ℂ)+line t ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    norm_num [line] at this
  have hline : Continuous (fun t : ℝ => (1/2:ℂ)+line t) := continuous_const.add line_continuous
  apply continuous_iff_continuousAt.mpr
  intro t
  have hd' := ((hd.deriv ho).continuousOn.continuousAt (ho.mem_nhds (hs t))).comp
    (x:=t) hline.continuousAt
  have hl' := (hd.continuousOn.continuousAt (ho.mem_nhds (hs t))).comp
    (x:=t) hline.continuousAt
  have hn := LFunction_ne_zero_of_half_lt_re N χ ((1/2:ℂ)+line t) (by norm_num [line]) (.inr (hs t))
  exact hd'.div hl' hn

theorem compact_mul_integrable {f g : ℝ → ℂ} (hf : Continuous f)
    (hg : Integrable g) (hc : HasCompactSupport g) :
    Integrable (fun t => f t * g t) := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  apply (hg.norm.const_mul C).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  filter_upwards with t
  change ‖f t * g t‖ ≤ C * ‖g t‖
  rw [norm_mul]
  by_cases h : g t = 0
  · simp [h]
  · exact mul_le_mul_of_nonneg_right (hC t <| subset_tsupport _ h) (norm_nonneg _)

theorem orthogonal_tests {ι : Type*} [Fintype ι] (f : ι → ℝ → ℂ)
    (hf : ∀ i, Continuous (f i)) (B : Fin (Fintype.card ι + 1) → ℝ → ℂ)
    (hB : ∀ j, Integrable (B j)) (hK : ∀ j, HasCompactSupport (B j)) :
    ∃ c : Fin (Fintype.card ι + 1) → ℂ, c ≠ 0 ∧
      ∀ i, (∫ t : ℝ, f i t * (∑ j, c j * B j t)) = 0 := by
  classical
  obtain ⟨c,hc,hA⟩ := LiLiuSpectralRank.finite_cancellation
    (fun j i => ∫ t : ℝ, f i t * B j t)
  refine ⟨c,hc,?_⟩
  intro i
  calc
    _ = ∫ t : ℝ, ∑ j, c j * (f i t * B j t) := by
      apply integral_congr_ae
      filter_upwards with t
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    _ = ∑ j, c j * (∫ t : ℝ, f i t * B j t) := by
      rw [integral_finsetSum _ (fun j _ => (compact_mul_integrable (hf i) (hB j) (hK j)).const_mul _)]
      simp only [integral_const_mul]
    _ = 0 := hA i

theorem finite_kernel_zero {ι : Type*} [Fintype ι] (f : ι → ℝ → ℂ) (a : ι → ℂ)
    (G : ℝ → ℂ) (hi : ∀ i, Integrable (fun t => f i t * G t))
    (hz : ∀ i, (∫ t : ℝ, f i t * G t) = 0) :
    (∫ t : ℝ, (∑ i, a i * f i t) * G t) = 0 := by
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul _)]
  simp only [integral_const_mul,hz,mul_zero,Finset.sum_const_zero]

end LiLiuSpectralOperator
end

section
open Finset MeasureTheory Set
open LiLiuSpectralTest

namespace LiLiuSpectralTranslate

noncomputable def step (m : ℕ) : ℝ := 1/(((m:ℝ)+1)*Real.log 3)

theorem step_pos (m : ℕ) : 0 < step m := by
  unfold step
  positivity [Real.log_pos (by norm_num : (1:ℝ)<3)]

noncomputable def G {m : ℕ} (c : Fin m → ℂ) (δ a t : ℝ) : ℂ :=
  ∑ j, c j * (h δ (t-(j:ℕ)*a) : ℂ)

theorem G_integrable {m : ℕ} (c : Fin m → ℂ) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    Integrable (G c δ a) := by
  exact integrable_finsetSum _ (fun j _ => (((h_integrable hδ).comp_sub_right ((j:ℕ)*a)).ofReal.const_mul (c j)))

theorem G_compact {m : ℕ} (c : Fin m → ℂ) {δ a : ℝ} (ha : 0 ≤ a) :
    HasCompactSupport (G c δ a) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=0) (b:=(m:ℝ)*a+δ))
  intro t ht
  contrapose ht
  apply Function.notMem_support.mpr
  unfold G
  apply sum_eq_zero
  intro j _
  have hno : t-(j:ℕ)*a ∉ Ioo 0 δ := by
    intro hj
    apply ht
    have hj0 : 0 ≤ ((j:ℕ):ℝ)*a := mul_nonneg (by positivity) ha
    have hjm := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j.isLt.le : ((j:ℕ):ℝ) ≤ m) ha
    exact ⟨by linarith [hj.1],by linarith [hj.2]⟩
  simp [h,hno]

theorem G_local {m : ℕ} (c : Fin m → ℂ) {δ a t : ℝ} (ha : 0 < a) (hsep : δ ≤ a)
    (j : Fin m) (ht : t-(j:ℕ)*a ∈ Ioo 0 δ) :
    G c δ a t = c j*(h δ (t-(j:ℕ)*a):ℂ) := by
  unfold G
  apply sum_eq_single j
  · intro k _ hkj
    have hne : k.val ≠ j.val := fun hex => hkj (Fin.ext hex)
    have disj : t-(k:ℕ)*a ∉ Ioo 0 δ := by
      intro hk
      rcases lt_or_gt_of_ne hne with hl|hr
      · have hh : (k:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast hl
        have b := mul_le_mul_of_nonneg_right hh ha.le
        nlinarith only [b,ht.1,hk.2,hsep]
      · have hh : (j:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast hr
        have b := mul_le_mul_of_nonneg_right hh ha.le
        nlinarith only [b,ht.2,hk.1,hsep]
    simp [h,disj]
  · simp

noncomputable def weight (t : ℝ) : ℂ :=
  1+star (((1/8:ℝ):ℂ)+(t:ℂ)*Complex.I)

theorem weight_ge (t : ℝ) : 1 ≤ ‖weight t‖ := by
  calc
    (1:ℝ) ≤ (weight t).re := by norm_num [weight,Complex.add_re,Complex.mul_re]
    _ ≤ _ := Complex.re_le_norm _

theorem input_square_not_integrable {m : ℕ} {c : Fin m → ℂ} (hc : c ≠ 0)
    {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hs : δ ≤ a) {b : ℂ} (hb : b ≠ 0) :
    ¬Integrable (fun t : ℝ => ‖b*(weight t*G c δ a t)‖^2) := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra! hh
    exact hc (funext hh)
  let A := ‖b*c j‖^2
  have hA : 0 < A := by dsimp [A]; positivity [norm_pos_iff.mpr (mul_ne_zero hb hj)]
  let f (t : ℝ) := ‖h δ (t-(j:ℕ)*a)‖^2
  have hf : AEStronglyMeasurable f volume :=
    (((h_integrable hδ).comp_sub_right ((j:ℕ)*a)).aestronglyMeasurable.norm.pow 2)
  intro hi
  have hAf : Integrable (fun t : ℝ => A*f t) := by
    apply hi.mono' (hf.const_mul A)
    apply Filter.Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hA.le (sq_nonneg _))]
    by_cases ht : t-(j:ℕ)*a ∈ Ioo 0 δ
    · rw [G_local c ha hs j ht]
      dsimp [A,f]
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
      have wh : (1:ℝ) ≤ ‖weight t‖^2 := by nlinarith [weight_ge t,sq_nonneg (‖weight t‖-1)]
      nlinarith only [mul_le_mul_of_nonneg_right wh
        (show 0 ≤ ‖b‖^2*‖c j‖^2*|h δ (t-(j:ℕ)*a)|^2 by positivity)]
    · simp [h,ht]; positivity
  have hfint : Integrable f := (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hA.ne') f).mp hAf
  have shift := hfint.comp_add_right ((j:ℕ)*a)
  apply h_square_not_integrable hδ
  simpa [f] using shift

theorem input_square_zero {m : ℕ} (c : Fin m → ℂ) {δ a : ℝ}
    (hδ : 0 < δ) (ha : 0 < a) (hs : δ ≤ a) (b : ℂ) :
    (∫ t : ℝ, ‖b*(weight t*G c δ a t)‖^2) = 0 := by
  by_cases hc : c = 0
  · simp [hc,G]
  by_cases hb : b = 0
  · simp [hb]
  exact integral_undef (input_square_not_integrable hc hδ ha hs hb)

noncomputable def phase (ω t : ℝ) : ℂ := Complex.exp (((ω*t:ℝ):ℂ)*Complex.I)

private theorem phase_add (ω t u : ℝ) :
    phase ω (t+u) = phase ω t * phase ω u := by
  simp [phase,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem fourier_factor {m : ℕ} (c : Fin m → ℂ) {δ : ℝ} (hδ : 0 < δ) (a ω : ℝ) :
    (∫ t : ℝ, G c δ a t * phase ω t) =
      (∫ t : ℝ, (h δ t:ℂ)*phase ω t) * ∑ j : Fin m, c j * phase ω ((j:ℕ)*a) := by
  let F (j : Fin m) (t : ℝ) := c j*(h δ (t-(j:ℕ)*a):ℂ)*phase ω t
  have hF (j : Fin m) : Integrable (F j) := by
    apply ((((h_integrable hδ).comp_sub_right ((j:ℕ)*a)).ofReal).const_mul (c j)).mul_bdd (c:=1)
    · exact (show Continuous (phase ω) by change Continuous (fun t : ℝ => Complex.exp (((ω*t:ℝ):ℂ)*Complex.I)); fun_prop).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun t => (Complex.norm_exp_ofReal_mul_I _).le)
  have hsingle (j : Fin m) : (∫ t : ℝ, F j t) =
      (∫ t : ℝ, (h δ t:ℂ)*phase ω t)*(c j*phase ω ((j:ℕ)*a)) := by
    let d : ℝ := (j:ℕ)*a
    have split (t : ℝ) : phase ω t = phase ω (t-d)*phase ω d := by
      rw [←phase_add,sub_add_cancel]
    calc
      _ = ∫ t : ℝ, ((h δ (t-d):ℂ)*phase ω (t-d))*(c j*phase ω d) := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro t
        dsimp only [F]
        rw [split t]
        change c j * (h δ (t-d):ℂ) * _ = _
        ring
      _ = (∫ t : ℝ, (h δ (t-d):ℂ)*phase ω (t-d))*(c j*phase ω d) := integral_mul_const ..
      _ = _ := by
        rw [show (∫ t : ℝ, (h δ (t-d):ℂ)*phase ω (t-d)) = ∫ t : ℝ, (h δ t:ℂ)*phase ω t from
          integral_sub_right_eq_self (fun t : ℝ => (h δ t:ℂ)*phase ω t) d]
  calc
    _ = ∫ t : ℝ, ∑ j : Fin m, F j t := by simp [G,F,Finset.sum_mul]
    _ = ∑ j : Fin m, ∫ t : ℝ, F j t := integral_finsetSum _ (fun j _ => hF j)
    _ = _ := by rw [Finset.mul_sum]; exact sum_congr rfl (fun j _ => hsingle j)

noncomputable def frequency {m : ℕ} (k : Fin m) : ℝ := ((k:ℕ)+1:ℝ)*Real.log 3

private theorem phase_step {m : ℕ} (j k : Fin m) :
    phase (frequency k) ((j:ℕ)*step m) =
      Complex.exp ((LiLiuSpectralRank.sample m k:ℂ)*Complex.I)^(j:ℕ) := by
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hr : frequency k * ((j:ℕ)*step m) = (j:ℕ)*LiLiuSpectralRank.sample m k := by
    unfold frequency step LiLiuSpectralRank.sample
    field_simp
  unfold phase
  rw [←Complex.exp_nat_mul,hr]
  push_cast
  ring_nf

theorem choose_width (m : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < step m ∧ (m:ℝ)*Real.log 3*δ ≤ Real.pi/3 := by
  have hs := step_pos m
  have hl := Real.log_pos (by norm_num : (1:ℝ)<3)
  refine ⟨step m/2,by linarith,by linarith,?_⟩
  calc
    (m:ℝ)*Real.log 3*(step m/2) ≤ ((m:ℝ)+1)*Real.log 3*(step m/2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) hl.le
    _ = 1/2 := by unfold step; field_simp
    _ ≤ Real.pi/3 := by linarith [Real.pi_gt_three]

theorem detected {m : ℕ} {c : Fin m → ℂ} (hc : c ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hs : (m:ℝ)*Real.log 3*δ ≤ Real.pi/3) :
    ∃ k : Fin m, (∫ t : ℝ, G c δ (step m) t * phase (frequency k) t) ≠ 0 := by
  obtain ⟨k,hk⟩ := LiLiuSpectralRank.detected_coefficient hc
  refine ⟨k,?_⟩
  rw [fourier_factor c hδ]
  simp_rw [phase_step]
  apply mul_ne_zero _ hk
  have hl := Real.log_pos (by norm_num : (1:ℝ)<3)
  have hω : 0 ≤ frequency k := by unfold frequency; positivity
  have hkm : ((k:ℕ):ℝ)+1 ≤ m := by exact_mod_cast k.isLt
  have hbound : frequency k * δ ≤ Real.pi/3 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkm hl.le) hδ.le).trans hs
  have hr := fourier_re_pos hδ hω hbound
  intro hz
  change (∫ t : ℝ, (h δ t:ℂ)*phase (frequency k) t).re > 0 at hr
  rw [hz] at hr
  simp at hr

end LiLiuSpectralTranslate
end

section
open MeasureTheory Set Finset
open LiLiuSpectralTest LiLiuSpectralTranslate LiLiuSpectralOperator

namespace LiLiuSpectralWitness

theorem exists_test (N : ℕ) [NeZero N] :
    ∃ g : ℝ → ℂ, Integrable g ∧ HasCompactSupport g ∧
      (∀ b : ℝ, (∫ t : ℝ, ‖(b:ℂ)*(weight t*g t)‖^2) = 0) ∧
      (∀ χ : DirichletCharacter ℂ N,
        (∫ t : ℝ, star (ld χ ((1/2:ℂ)+line t))*g t) = 0) ∧
      (∃ j : ℕ, 0 < j ∧
        (∫ t : ℝ, g t * Complex.exp ((((j:ℝ)*Real.log 3*t:ℝ):ℂ)*Complex.I)) ≠ 0) := by
  classical
  let m := Fintype.card (DirichletCharacter ℂ N) + 1
  let a := step m
  have ha : 0 < a := step_pos m
  obtain ⟨δ,hδ,hsep,hs⟩ := choose_width m
  let B (j : Fin m) (t : ℝ) : ℂ := (h δ (t-(j:ℕ)*a):ℂ)
  have hB (j : Fin m) : Integrable (B j) :=
    ((h_integrable hδ).comp_sub_right ((j:ℕ)*a)).ofReal
  have hK (j : Fin m) : HasCompactSupport (B j) := by
    let d : ℝ := (j:ℕ)*a
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=d) (b:=d+δ))
    intro t ht
    contrapose ht
    apply Function.notMem_support.mpr
    have hno : t-d ∉ Ioo 0 δ := by
      intro htd
      exact ht ⟨by linarith [htd.1],by linarith [htd.2]⟩
    change (h δ (t-d):ℂ) = 0
    simp [h,hno]
  let f (χ : DirichletCharacter ℂ N) (t : ℝ) := star (ld χ ((1/2:ℂ)+line t))
  have hf (χ : DirichletCharacter ℂ N) : Continuous (f χ) := (continuous_ld χ).star
  obtain ⟨c,hc,horth⟩ := orthogonal_tests f hf B hB hK
  refine ⟨G c δ a,G_integrable c hδ a,G_compact c ha.le,
    fun b => input_square_zero c hδ ha hsep.le (b:ℂ),horth,?_⟩
  obtain ⟨k,hk⟩ := detected hc hδ hs
  refine ⟨(k:ℕ)+1,by omega,?_⟩
  simpa only [phase,frequency,Nat.cast_add,Nat.cast_one] using hk

end LiLiuSpectralWitness
end

section
open MeasureTheory Complex
open LiLiuSpectralSeries
open scoped ComplexConjugate

namespace LiLiuSpectralGram
noncomputable section

def line (t : ℝ) : ℂ := (1/8:ℂ) + (t:ℂ)*I
def osc (n : ℕ) (t : ℝ) : ℂ := Complex.exp (((Real.log (n:ℝ)*t:ℝ):ℂ)*I)
def mass (N n : ℕ) : ℝ := coeff N n / Real.exp (Real.log (n:ℝ)*(5/4))
def four (G : ℝ → ℂ) (n : ℕ) : ℂ := ∫ t : ℝ, G t * osc n t
def out (N : ℕ) (G : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ u : ℝ, Dser N (line t + star (line u))*G u

theorem osc_cont (n : ℕ) : Continuous (osc n) := by unfold osc; fun_prop
@[simp] theorem norm_osc (n : ℕ) (t : ℝ) : ‖osc n t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem mass_nonneg (N n : ℕ) : 0 ≤ mass N n :=
  div_nonneg (coeff_nonneg ..) (Real.exp_pos _).le

theorem term_eq (N n : ℕ) (t u : ℝ) :
    Dterm N n (line t + star (line u)) = (mass N n:ℂ) * conj (osc n t) * osc n u := by
  by_cases hn : n=0
  · subst n
    simp [mass,coeff,Dterm,ArithmeticFunction.map_zero]
  by_cases hc : n.Coprime N
  · have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
    have hlog : Complex.log (n:ℂ) = (Real.log (n:ℝ):ℂ) := by
      simp
    simp only [Dterm,mass,coeff,ite_eq_left hc, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.cpow_def_of_ne_zero hn',
      hlog, osc, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, line,
      Complex.star_def, map_add, map_div₀, map_one, map_ofNat]
    simp only [div_eq_mul_inv, ← Complex.exp_neg, mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  · simp [Dterm, mass, coeff, hc]

theorem mass_summable (N : ℕ) : Summable (mass N) := by
  have h := Dterm_summable_norm N (w:=line 0+star (line 0)) (by norm_num [line])
  convert h using 1
  ext n
  rw [term_eq]
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mass_nonneg N n)]

theorem four_bound (G : ℝ → ℂ) (n : ℕ) : ‖four G n‖ ≤ ∫ t : ℝ, ‖G t‖ := by
  have hn := norm_integral_le_integral_norm (μ:=volume) (fun t : ℝ => G t * osc n t)
  simpa [four,norm_mul] using hn

private theorem exchange {a : ℕ → ℂ} (ha : Summable (fun n => ‖a n‖))
    {G : ℝ → ℂ} (hG : Integrable G) {v : ℕ → ℝ → ℂ}
    (hv : ∀ n, Continuous (v n)) (hu : ∀ n t, ‖v n t‖=1) :
    (∫ t : ℝ, ∑' n, a n * (G t * v n t)) = ∑' n, a n * (∫ t : ℝ, G t * v n t) := by
  have hi n : Integrable (fun t => a n * (G t * v n t)) :=
    (hG.mul_bdd (c:=1) (hv n).aestronglyMeasurable
      (ae_of_all _ fun t => (hu n t).le)).const_mul _
  have hsum : Summable (fun n => ∫ t : ℝ, ‖a n * (G t * v n t)‖) := by
    simpa only [norm_mul,hu,mul_one,integral_const_mul] using ha.mul_right (∫t:ℝ, ‖G t‖)
  rw [← integral_tsum_of_summable_integral_norm hi hsum]
  simp only [integral_const_mul]

theorem out_expansion (N : ℕ) {G : ℝ → ℂ} (hG : Integrable G) (t : ℝ) :
    out N G t = ∑' n, ((mass N n:ℂ) * conj (osc n t)) * four G n := by
  have ha : Summable (fun n => ‖(mass N n:ℂ)*conj (osc n t)‖) := by
    simpa only [norm_mul, RCLike.norm_conj, norm_osc, mul_one,Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (mass_nonneg N _)] using mass_summable N
  calc _ = ∫ u : ℝ, ∑' n, ((mass N n:ℂ)*conj (osc n t)) * (G u*osc n u) := by
         unfold out
         apply integral_congr_ae
         exact ae_of_all _ fun u => by
           change (∑' n, Dterm N n (line t + star (line u))) * G u = _
           rw [← tsum_mul_right]
           apply tsum_congr
           intro n
           rw [term_eq]
           ring
       _ = _ := exchange ha hG osc_cont norm_osc

theorem out_continuous (N : ℕ) {G : ℝ → ℂ} (hG : Integrable G) : Continuous (out N G) := by
  have h := continuous_tsum (f:=fun n t => ((mass N n:ℂ)*conj (osc n t))*four G n)
    (fun n => (continuous_const.mul (Complex.continuous_conj.comp (osc_cont n))).mul continuous_const)
    ((mass_summable N).mul_right (∫t:ℝ,‖G t‖)) (fun n t => by
      simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_nonneg N n)] using
        mul_le_mul_of_nonneg_left (four_bound G n) (mass_nonneg N n))
  simpa only [← out_expansion N hG] using h

theorem out_bounded (N : ℕ) {G : ℝ → ℂ} (hG : Integrable G) :
    ∃ B : ℝ, ∀ t, ‖out N G t‖ ≤ B := by
  let b := ∫ t : ℝ, ‖G t‖
  refine ⟨∑' n, mass N n * b, fun t => ?_⟩
  rw [out_expansion N hG t]
  apply tsum_of_norm_bounded ((mass_summable N).mul_right b).hasSum
  intro n
  simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_nonneg N n)] using
    mul_le_mul_of_nonneg_left (four_bound G n) (mass_nonneg N n)

theorem energy (N : ℕ) {G : ℝ → ℂ} (hG : Integrable G) :
    (∫ t : ℝ, out N G t * conj (G t)) = ((∑' n, mass N n * ‖four G n‖^2 : ℝ) : ℂ) := by
  have ha : Summable (fun n => ‖(mass N n:ℂ)*four G n‖) := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      ((mass_summable N).mul_right (∫t:ℝ, ‖G t‖))
    simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_nonneg N n)] using
      mul_le_mul_of_nonneg_left (four_bound G n) (mass_nonneg N n)
  have hg : Integrable (fun t : ℝ => conj (G t)) := by
    refine hG.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hG.1) ?_
    exact ae_of_all _ fun t => by simp
  have vcont n : Continuous (fun t => conj (osc n t)) := Complex.continuous_conj.comp (osc_cont n)
  calc _ = ∫ t : ℝ, ∑' n, ((mass N n:ℂ)*four G n) * (conj (G t) * conj (osc n t)) := by
         apply integral_congr_ae
         exact ae_of_all _ fun t => by
           change out N G t * conj (G t) = _
           rw [out_expansion N hG, ← tsum_mul_right]
           apply tsum_congr
           intro n
           ring
       _ = ∑' n, ((mass N n:ℂ)*four G n) * (∫t:ℝ, conj (G t) * conj (osc n t)) :=
          exchange ha hg vcont (fun n t => by simp)
       _ = _ := by
         rw [Complex.ofReal_tsum]
         apply tsum_congr
         intro n
         simp only [← map_mul,integral_conj,Complex.ofReal_mul,Complex.ofReal_pow]
         change ((mass N n:ℂ) * four G n) * conj (four G n) = _
         rw [mul_assoc,Complex.mul_conj']

theorem out_nonzero_of_three (K j : ℕ) (hj : 0<j) {G : ℝ→ℂ} (hG : Integrable G)
    (hf : (∫u:ℝ,G u*Complex.exp (((((j:ℝ)*Real.log 3)*u:ℝ):ℂ)*I)) ≠ 0) :
    ∃ t : ℝ, out (2^K) G t ≠ 0 := by
  let N := 2^K
  have hfour : four G (3^j) ≠ 0 := by
    simpa [four,osc,Nat.cast_pow,Real.log_pow] using hf
  have hcoef : 0 < mass N (3^j) := by
    have hprime : Nat.Prime 3 := by decide
    have hN : ¬3 ∣ N := by
      intro h
      exact (show ¬3 ∣ 2 by decide) (hprime.dvd_of_dvd_pow h)
    exact div_pos (coeff_prime_pow_pos hprime hN hj) (Real.exp_pos _)
  let b := ∫t:ℝ,‖G t‖
  have hsum : Summable (fun n => mass N n * ‖four G n‖^2) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (mass_nonneg ..) (sq_nonneg _))
      (fun n => ?_) ((mass_summable N).mul_right (b^2))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (four_bound G n) _) (mass_nonneg ..)
  have hp : 0 < ∑' n, mass N n * ‖four G n‖^2 :=
    (mul_pos hcoef (sq_pos_of_pos (norm_pos_iff.mpr hfour))).trans_le
      (hsum.le_tsum (3^j) (fun n _ => mul_nonneg (mass_nonneg ..) (sq_nonneg _)))
  by_contra! hzero
  have he := energy N hG
  simp only [show ∀t, out N G t = 0 from hzero,zero_mul,integral_zero] at he
  exact hp.ne' (Complex.ofReal_eq_zero.mp he.symm)

end
end LiLiuSpectralGram
end

section
open Finset MeasureTheory Complex
open LiLiuSpectralOperator LiLiuSpectralSeries
open scoped ComplexConjugate

namespace LiLiuSpectralRow
noncomputable section

def Ph (N : ℕ) [NeZero N] (s z : ℂ) : ℂ :=
  (2/(N.totient:ℂ)) * ∑ χ : DirichletCharacter ℂ N,
    if χ (-1:ZMod N) = -1 then ld χ ((1/2:ℂ)+s)*star (ld χ ((1/2:ℂ)+z)) else 0

theorem line_eq (u : ℝ) : line u = LiLiuSpectralGram.line u := by
  simp [line, LiLiuSpectralGram.line]

private theorem continuous_D_row (N : ℕ) (t : ℝ) :
    Continuous (fun u => Dser N (line t + star (line u))) := by
  simp only [line_eq]
  let v := LiLiuSpectralGram.osc
  let a := LiLiuSpectralGram.mass N
  have H := continuous_tsum (f:=fun n u => (a n:ℂ)*conj (v n t)*v n u)
    (fun n => continuous_const.mul (LiLiuSpectralGram.osc_cont n)) (LiLiuSpectralGram.mass_summable N)
    (fun n u => by
      simp [a,v, Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (LiLiuSpectralGram.mass_nonneg N n)])
  convert H using 1
  ext u
  apply tsum_congr
  intro n
  exact LiLiuSpectralGram.term_eq N n t u

theorem row {N : ℕ} [NeZero N] {G : ℝ → ℂ} (hG : Integrable G) (hc : HasCompactSupport G)
    (hz : ∀ χ : DirichletCharacter ℂ N,
      (∫ u : ℝ, star (ld χ ((1/2:ℂ)+line u)) * G u) = 0) (t : ℝ) :
    (∫ u : ℝ, ((Ph N (line t) (line u) - Dser N (line t + star (line u))) /
      ((1 + line t) * (1 + star (line u)))) * ((1 + star (line u)) * G u)) =
      -LiLiuSpectralGram.out N G t / (1 + line t) := by
  classical
  let f (χ : DirichletCharacter ℂ N) (u : ℝ) := star (ld χ ((1/2:ℂ)+line u))
  let a (χ : DirichletCharacter ℂ N) := if χ (-1:ZMod N) = -1 then
    (2/(N.totient:ℂ)) * ld χ ((1/2:ℂ)+line t) else 0
  have hf (χ : DirichletCharacter ℂ N) : Continuous (f χ) := (continuous_ld χ).star
  have heq (u : ℝ) : Ph N (line t) (line u) = ∑ χ, a χ * f χ u := by
    rw [Ph,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    by_cases h : χ (-1:ZMod N) = -1
    · simp only [a,f,ite_eq_left h,mul_assoc]
    · simp only [a,f,ite_eq_right h,mul_zero,zero_mul]
  have hp : Continuous (fun u => Ph N (line t) (line u)) := by
    simp only [heq]
    exact continuous_finsetSum _ fun χ _ => continuous_const.mul (hf χ)
  have hzero : (∫ u:ℝ, Ph N (line t) (line u)*G u) = 0 := by
    simp only [heq]
    exact finite_kernel_zero f a G (fun χ => compact_mul_integrable (hf χ) hG hc) hz
  have ho : (∫ u:ℝ, Dser N (line t + star (line u))*G u) = LiLiuSpectralGram.out N G t := by
    simp only [line_eq, LiLiuSpectralGram.out]
  have cancel (P D A B v : ℂ) (ha : A ≠ 0) (hb : B ≠ 0) :
      ((P-D)/(A*B))*(B*v) = A⁻¹*(P*v-D*v) := by
    field_simp [ha,hb]
  calc
    _ = ∫ u:ℝ, (1+line t)⁻¹ * (Ph N (line t) (line u)*G u -
        Dser N (line t+star (line u))*G u) := by
          apply integral_congr_ae
          filter_upwards with u
          exact cancel _ _ _ _ _ (den_ne t) (den_star_ne u)
    _ = _ := by
          rw [integral_const_mul,integral_sub (compact_mul_integrable hp hG hc)
            (compact_mul_integrable (continuous_D_row N t) hG hc),hzero,ho]
          ring

end
end LiLiuSpectralRow
end

section
open MeasureTheory Finset

theorem Conjectures.Cuts.Refute3b538edaab3251e40f95b467 : ¬ (by
  classical
  exact let SS : ℕ → ℝ := fun N =>
      2 * (∏' p : {p : ℕ // p.Prime ∧ 2 < p},
        (1 - 1 / ((p.val : ℝ) - 1) ^ 2)) *
        ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    let width : (ℕ → ℝ) → ℕ → ℝ := fun h N =>
      (h N) ^ 2 * (Real.log N) ^ 3 / ((N : ℝ) * SS N)
    let localGRH : ℕ → Prop := fun N =>
      ∀ (d : ℕ) [NeZero d], d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2
    ∃ h : ℕ → ℝ, (∀ N : ℕ, 0 < h N) ∧
    Filter.Tendsto h Filter.atTop Filter.atTop ∧
    ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N → localGRH N →
      width h N ≤ 1 / 4 ∧
      let line : Fin 2 → ℝ → ℂ := fun i t =>
        ((if i = 0 then 1 / Real.log (N : ℝ) else 1 / 8 : ℝ) : ℂ) + (t : ℂ) * Complex.I
      let logDeriv : DirichletCharacter ℂ N → ℂ → ℂ := fun χ s =>
        deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s
      let Ph : ℂ → ℂ → ℂ := fun s z =>
        (2 / (N.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ N,
          if χ (-1 : ZMod N) = -1 then
            logDeriv χ ((1 / 2 : ℂ) + s) * star (logDeriv χ ((1 / 2 : ℂ) + z))
          else 0
      let Dser : ℂ → ℂ := fun w =>
        ∑' n : ℕ, if Nat.Coprime n N then
          ((ArithmeticFunction.vonMangoldt n : ℝ) ^ 2 : ℂ) / ((n : ℂ) ^ (1 + w)) else 0
      let Beta : ℂ → ℂ → ℂ := fun a b =>
        Complex.Gamma a * Complex.Gamma b / Complex.Gamma (a + b)
      let Kminus : ℂ → ℂ → ℂ := fun s z =>
        Beta ((1 / 2 : ℂ) - s) (s + z) + Beta ((1 / 2 : ℂ) - z) (s + z) -
          Beta ((1 / 2 : ℂ) - s) ((1 / 2 : ℂ) - z)
      let Sser : ℂ → ℂ := fun w =>
        ∑' k : ℕ, if 0 < k then ((SS (k * N) : ℝ) : ℂ) / ((k : ℂ) ^ w) else 0
      let Kmodel : ℂ → ℂ → ℂ := fun s z =>
        ((N : ℂ) ^ (-(s + z))) * Sser (s + z) * Kminus s z
      let K : ℂ → ℂ → ℂ := fun s z =>
        (Ph s z - Dser (s + star z) - Kmodel s (star z)) / ((1 + s) * (1 + star z))
      ∀ g : Fin 2 × ℝ → ℂ,
        (∑ i : Fin 2, ∫ t : ℝ, ‖g (i, t)‖ ^ 2) ≤ 1 →
        (∑ i : Fin 2, ∫ t : ℝ,
          ‖∑ j : Fin 2, ∫ t' : ℝ, K (line i t) (line j t') * g (j, t')‖ ^ 2) ≤
          (SS N / (2 * h N * Real.sqrt (1 - width h N))) ^ 2) := by
  classical
  intro H
  obtain ⟨h, _, _, N₀, hbound⟩ := H
  let k := N₀+1
  let N : ℕ := 2^k
  letI : NeZero N := ⟨pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)⟩
  have hn : N₀ ≤ N := by
    exact (Nat.le_succ _).trans (Nat.lt_two_pow_self (n:=k)).le
  have he : Even N := by
    refine ⟨2^N₀, ?_⟩
    simp [N,k,pow_succ,Nat.mul_two]
  have hgrh : ∀ (d : ℕ) [NeZero d], d ∣ N → ∀ χ : DirichletCharacter ℂ d,
      χ.IsPrimitive → ∀ s : ℂ, 0 < s.re → s.re < 1 →
        DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2 := by
    intro d _ _ χ _ s hs hs' hz
    exact LFunction_eq_zero_re d χ s hs hs' hz
  have HB := (hbound N hn he hgrh).2
  let ℓ : Fin 2 → ℝ → ℂ := fun i t =>
    ((if i = 0 then 1 / Real.log (N : ℝ) else 1 / 8 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  let beta : ℂ → ℂ → ℂ := fun a b => Complex.Gamma a * Complex.Gamma b / Complex.Gamma (a+b)
  let minus : ℂ → ℂ → ℂ := fun s z =>
    beta ((1/2:ℂ)-s) (s+z) + beta ((1/2:ℂ)-z) (s+z) - beta ((1/2:ℂ)-s) ((1/2:ℂ)-z)
  let model : ℂ → ℂ → ℂ := fun s z =>
    (N:ℂ)^(-(s+z)) * LiLiuSpectralSeries.Sser N (s+z) * minus s z
  let K : Fin 2 → ℝ → Fin 2 → ℝ → ℂ := fun i t j u =>
    let s := ℓ i t
    let z := ℓ j u
    (LiLiuSpectralRow.Ph N s z - LiLiuSpectralSeries.Dser N (s+star z) - model s (star z)) /
      ((1+s)*(1+star z))
  have hl (t : ℝ) : ℓ 1 t = LiLiuSpectralOperator.line t := by
    simp [ℓ,LiLiuSpectralOperator.line]
  have hmodel (t u : ℝ) : model (LiLiuSpectralOperator.line t) (star (LiLiuSpectralOperator.line u)) = 0 := by
    have hz := LiLiuSpectralSeries.Sser_eq_zero N
      (w:=LiLiuSpectralOperator.line t+star (LiLiuSpectralOperator.line u))
      (by norm_num [LiLiuSpectralOperator.line])
    simp only [model,hz,mul_zero,zero_mul]
  obtain ⟨G,hG,hc,hz,horth,j,hj,hfour⟩ := LiLiuSpectralWitness.exists_test N
  obtain ⟨u,hu⟩ := LiLiuSpectralGram.out_nonzero_of_three k j hj hG hfour
  obtain ⟨B,hB⟩ := LiLiuSpectralGram.out_bounded N hG
  have hpos := LiLiuSpectralOperator.output_positive (LiLiuSpectralGram.out_continuous N hG) hB hu
  apply LiLiuSpectralOperator.test_forces_false K _ HB
    (fun u => LiLiuSpectralTranslate.weight u * G u)
    (fun t => -LiLiuSpectralGram.out N G t / (1 + LiLiuSpectralOperator.line t)) hz
  · intro t
    simp only [K,hl,hmodel,sub_zero,LiLiuSpectralTranslate.weight]
    exact LiLiuSpectralRow.row hG hc horth t
  · simpa only [neg_div,norm_neg] using hpos
end

end
