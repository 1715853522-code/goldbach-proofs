import Mathlib

open Filter Set
open scoped Topology

namespace RatiosPointwiseProof

noncomputable section

def zetaAtModulus (q : ℕ) (s : ℂ) : ℂ :=
  riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))

def eulerProduct (q : ℕ) (a b c d : ℂ) : ℂ :=
  ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then
    ((1 - (p : ℂ) ^ (-c - d)) *
      (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) /
      ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1

def zetaProduct (q : ℕ) (a b c d : ℂ) : ℂ :=
  zetaAtModulus q (a + b) * zetaAtModulus q (c + d) /
    (zetaAtModulus q (a + d) * zetaAtModulus q (b + c)) * eulerProduct q a b c d

def primitive (q : ℕ) [NeZero q] : Finset (DirichletCharacter ℂ q) := by
  classical
  exact Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)

def parityCount (q : ℕ) [NeZero q] (e : ℕ) : ℕ := by
  classical
  exact ((primitive q).filter (fun χ => χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card

def gammaFactor (q e : ℕ) (s : ℂ) : ℂ :=
  ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - s) *
    Complex.Gamma ((1 - s + (e : ℂ)) / 2) / Complex.Gamma ((s + (e : ℂ)) / 2)

def dualCoefficient (q : ℕ) [NeZero q] (a b : ℂ) : ℂ :=
  (parityCount q 0 : ℂ) * gammaFactor q 0 a * gammaFactor q 0 b +
    (parityCount q 1 : ℂ) * gammaFactor q 1 a * gammaFactor q 1 b

def mainTerm (q : ℕ) [NeZero q] (a b s t : ℂ) : ℂ :=
  ((primitive q).card : ℂ) * zetaProduct q a b s t +
    dualCoefficient q a b * zetaProduct q (1 - b) (1 - a) s t

def ratiosSum (q : ℕ) [NeZero q] (a b s t : ℂ) : ℂ :=
  ∑ χ ∈ primitive q, DirichletCharacter.LFunction χ a * DirichletCharacter.LFunction (star χ) b /
    (DirichletCharacter.LFunction χ s * DirichletCharacter.LFunction (star χ) t)

def height (a b s t : ℂ) : ℝ :=
  max (max |a.im| |b.im|) (max |s.im| |t.im|)

def pointwiseBound (ω η ε B C : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q], 1 < q → ∀ (a b s t : ℂ),
    a.re = 1 / 2 → b.re = 1 / 2 → s.re = 1 / 2 + η → t.re = 1 / 2 + η →
    height a b s t ≤ 100 * Real.log (2 * (q : ℝ)) →
    ‖ratiosSum q a b s t - mainTerm q a b s t‖ ≤
      C * (q : ℝ) ^ (1 - ω + ε) * (1 + height a b s t) ^ B

def ratiosPremise (ω : ℝ) : Prop :=
  ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ η : ℝ, 0 < η → η < η₀ →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ pointwiseBound ω η ε B C

def modulus (n : ℕ) : ℕ := 2 ^ (n + 2)

instance (n : ℕ) : NeZero (modulus n) := ⟨pow_ne_zero _ (by decide)⟩

def center : ℂ := ((1 / 2 : ℝ) : ℂ)

def shift (v : ℝ) : ℂ := (v : ℂ) * Complex.I

def numeratorArg (v : ℝ) : ℂ := center + shift v

def denominatorArg (η : ℝ) : ℂ := center + (η : ℂ)

def primitiveCount (n : ℕ) : ℕ := (primitive (modulus n)).card

def normalizedMain (η : ℝ) (n : ℕ) (v : ℝ) : ℂ :=
  mainTerm (modulus n) (numeratorArg v) center (denominatorArg η) (denominatorArg η) /
    (primitiveCount n : ℂ)

def normalizedSum (η : ℝ) (n : ℕ) (v : ℝ) : ℂ :=
  ratiosSum (modulus n) (numeratorArg v) center (denominatorArg η) (denominatorArg η) /
    (primitiveCount n : ℂ)

def mainDifference (η : ℝ) (n : ℕ) (v : ℝ) : ℂ :=
  normalizedMain η n v - normalizedMain η 0 v

def regularFactor (η v : ℝ) : ℂ :=
  zetaAtModulus 4 (denominatorArg η + denominatorArg η) /
    (zetaAtModulus 4 (numeratorArg v + denominatorArg η) *
      zetaAtModulus 4 (center + denominatorArg η)) *
    eulerProduct 4 (numeratorArg v) center (denominatorArg η) (denominatorArg η)

def normalizedDual (n : ℕ) (u : ℂ) : ℂ :=
  dualCoefficient (modulus n) (center + u) center / (primitiveCount n : ℂ)

end

end RatiosPointwiseProof

namespace RatiosPointwiseProof

private theorem primitiveCount_eq (n : ℕ) : primitiveCount n = 2 ^ n := by
  classical
  let r : ℕ := 2 ^ (n + 1)
  letI : NeZero r := ⟨pow_ne_zero _ (by decide)⟩
  have hr : r ∣ modulus n := ⟨2, pow_succ 2 (n + 1)⟩
  have hlt : r < modulus n := by
    change 2 ^ (n + 1) < (2 : ℕ) ^ (n + 2)
    exact pow_lt_pow_right₀ (by decide) (by omega)
  have hImage :
      (Finset.univ.filter (fun χ : DirichletCharacter ℂ (modulus n) => ¬ χ.IsPrimitive)) =
        Finset.univ.image (DirichletCharacter.changeLevel (R := ℂ) hr) := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hn
      obtain ⟨k, hk, hcond⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (show χ.conductor ∣ 2 ^ (n + 2) from χ.conductor_dvd_level)
      have hk' : k ≤ n + 1 := by
        by_contra h
        have heq : k = n + 2 := by omega
        apply hn
        change χ.conductor = 2 ^ (n + 2)
        simpa only [heq] using hcond
      have hd : χ.conductor ∣ r := (Nat.dvd_prime_pow Nat.prime_two).mpr ⟨k, hk', hcond⟩
      obtain ⟨_, ψ, hψ⟩ := (DirichletCharacter.mem_conductorSet_iff_conductor_dvd χ hr).mpr hd
      exact ⟨ψ, hψ.symm⟩
    · rintro ⟨ψ, rfl⟩
      intro hp
      rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_changeLevel] at hp
      have hc := Nat.le_of_dvd (NeZero.pos r) ψ.conductor_dvd_level
      omega
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (DirichletCharacter ℂ (modulus n))))
    (fun χ => χ.IsPrimitive)
  change primitiveCount n +
    (Finset.univ.filter (fun χ : DirichletCharacter ℂ (modulus n) => ¬ χ.IsPrimitive)).card = _
    at hpart
  rw [hImage, Finset.card_image_of_injOn
    (DirichletCharacter.changeLevel_injective (R := ℂ) hr).injOn] at hpart
  simp only [Finset.card_univ, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] at hpart
  have htot : (modulus n).totient = 2 ^ (n + 1) := by
    simpa only [modulus, Nat.reduceSub, mul_one] using
      Nat.totient_prime_pow_succ Nat.prime_two (n + 1)
  have htotr : r.totient = 2 ^ n := by
    simpa only [r, Nat.reduceSub, mul_one] using Nat.totient_prime_pow_succ Nat.prime_two n
  rw [htot, htotr, pow_succ] at hpart
  omega

private theorem parityCount_add (q : ℕ) [NeZero q] :
    parityCount q 0 + parityCount q 1 = (primitive q).card := by
  classical
  have hp := Finset.card_filter_add_card_filter_not (s := primitive q)
    (fun χ => χ (-1 : ZMod q) = (1 : ℂ))
  have hfilter :
      (primitive q).filter (fun χ => ¬ χ (-1 : ZMod q) = (1 : ℂ)) =
        (primitive q).filter (fun χ => χ (-1 : ZMod q) = (-1 : ℂ)) := by
    ext χ
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro _
    constructor
    · intro h
      rcases χ.even_or_odd with hEven | hOdd
      · exact (h hEven).elim
      · exact hOdd
    · intro hOdd
      rw [hOdd]
      norm_num
  rw [hfilter] at hp
  simpa only [parityCount, pow_zero, pow_one] using hp

private theorem modulus_eq (n : ℕ) : modulus n = 4 * 2 ^ n := by
  rw [modulus, pow_add, mul_comm]
  rfl

private theorem modulus_primeFactors (n : ℕ) : (modulus n).primeFactors = {2} :=
  Nat.primeFactors_prime_pow (by omega) Nat.prime_two

private theorem prime_dvd_modulus (n : ℕ) {p : ℕ} (hp : p.Prime) :
    p ∣ modulus n ↔ p = 2 := by
  have h := Nat.mem_primeFactors_of_ne_zero (p := p) (NeZero.ne (modulus n))
  simpa [modulus_primeFactors, hp] using h.symm

private theorem zetaAtModulus_eq (n : ℕ) (z : ℂ) :
    zetaAtModulus (modulus n) z = riemannZeta z * (1 - (2 : ℂ) ^ (-z)) := by
  simp [zetaAtModulus, modulus_primeFactors]

private theorem eulerProduct_eq (n : ℕ) (a b c d : ℂ) :
    eulerProduct (modulus n) a b c d = eulerProduct 4 a b c d := by
  unfold eulerProduct
  apply tprod_congr
  intro p
  by_cases hp : Nat.Prime p
  · have h : p ∣ modulus n ↔ p ∣ 4 :=
      (prime_dvd_modulus n hp).trans (prime_dvd_modulus 0 hp).symm
    simp only [h]
  · simp [hp]

private theorem continuous_normalizedSum (η : ℝ) (n : ℕ) :
    ContinuousAt (normalizedSum η n) 0 := by
  unfold normalizedSum ratiosSum
  apply ContinuousAt.div_const
  apply tendsto_finsetSum
  intro χ _
  have hc : center ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    norm_num [center] at hre
  have hL : ContinuousAt (DirichletCharacter.LFunction χ) center :=
    (DirichletCharacter.differentiableAt_LFunction χ center (Or.inl hc)).continuousAt
  have ha : ContinuousAt numeratorArg 0 := by unfold numeratorArg shift; fun_prop
  have ha₀ : numeratorArg 0 = center := by simp [numeratorArg, shift]
  rw [← ha₀] at hL
  exact ((hL.comp ha).mul_const _).div_const _

end RatiosPointwiseProof

namespace RatiosPointwiseProof

private theorem normalizedErrorBound
    (hCount : ∀ n : ℕ, primitiveCount n = 2 ^ n)
    {ω η B C : ℝ} (h : pointwiseBound ω η ω B C)
    (n : ℕ) {v : ℝ} (hv : |v| ≤ 100 * Real.log (2 * (modulus n : ℝ))) :
    ‖normalizedSum η n v - normalizedMain η n v‖ ≤ 4 * C * (1 + |v|) ^ B := by
  have hq : modulus n = 4 * primitiveCount n := by
    rw [hCount n]
    exact modulus_eq n
  have hm : 0 < primitiveCount n := by rw [hCount n]; positivity
  have hq' : 1 < modulus n := by rw [hq]; omega
  have ha : (numeratorArg v).re = 1 / 2 := by
    simp [numeratorArg, center, shift, Complex.add_re, Complex.mul_re]
  have hb : center.re = 1 / 2 := by simp [center]
  have hc : (denominatorArg η).re = 1 / 2 + η := by
    simp [denominatorArg, center, Complex.add_re]
  have hh : height (numeratorArg v) center (denominatorArg η) (denominatorArg η) = |v| := by
    simp [height, numeratorArg, denominatorArg, center, shift, Complex.add_im, Complex.mul_im]
  have h' := h (modulus n) hq' (numeratorArg v) center (denominatorArg η) (denominatorArg η)
    ha hb hc hc (hh.symm ▸ hv)
  rw [hh, show 1 - ω + ω = 1 by ring, Real.rpow_one] at h'
  unfold normalizedSum normalizedMain
  rw [← sub_div, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ (show (0 : ℝ) < (primitiveCount n : ℝ) by exact_mod_cast hm)).mpr
  convert h' using 1
  rw [hq, Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem upperLimitBound
    (hCount : ∀ n : ℕ, primitiveCount n = 2 ^ n)
    (hSum : ∀ η : ℝ, ∀ n : ℕ, ContinuousAt (normalizedSum η n) 0)
    (ω : ℝ) (hω : 0 < ω) (h : ratiosPremise ω) :
    ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ n : ℕ, ∀ L : ℂ, mainDifference η n 0 = 0 →
      Tendsto (mainDifference η n) (𝓝[≠] (0 : ℝ)) (𝓝 L) → ‖L‖ ≤ R := by
  obtain ⟨η₀, hη₀, B, hB, h⟩ := h
  let η := η₀ / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hηlt : η < η₀ := by dsimp [η]; linarith
  obtain ⟨C, _, hC⟩ := h η hη hηlt ω hω
  have hheight (n : ℕ) : 0 < 100 * Real.log (2 * (modulus n : ℝ)) := by
    have hm : 0 < (2 : ℕ) ^ n := by positivity
    have hq := modulus_eq n
    have hq' : (1 : ℝ) < (modulus n : ℝ) := by
      exact_mod_cast (show 1 < modulus n by rw [hq]; omega)
    exact mul_pos (by norm_num) (Real.log_pos (by linarith))
  refine ⟨η, hη, 16 * C, ?_⟩
  intro n L hz hL
  let S : ℝ → ℂ := fun v => normalizedSum η n v - normalizedSum η 0 v
  have hS : ContinuousAt S 0 := (hSum η n).sub (hSum η 0)
  have hE (v : ℝ)
      (hv : |v| ≤ 100 * Real.log (2 * (modulus n : ℝ)))
      (hv₀ : |v| ≤ 100 * Real.log (2 * (modulus 0 : ℝ))) :
      ‖S v - mainDifference η n v‖ ≤ 8 * C * (1 + |v|) ^ B := by
    have heq : S v - mainDifference η n v =
        (normalizedSum η n v - normalizedMain η n v) -
          (normalizedSum η 0 v - normalizedMain η 0 v) := by
      dsimp [S, mainDifference]
      ring
    rw [heq]
    calc
      _ ≤ ‖normalizedSum η n v - normalizedMain η n v‖ +
          ‖normalizedSum η 0 v - normalizedMain η 0 v‖ := norm_sub_le _ _
      _ ≤ 4 * C * (1 + |v|) ^ B + 4 * C * (1 + |v|) ^ B :=
        (add_le_add (normalizedErrorBound hCount hC n hv) (normalizedErrorBound hCount hC 0 hv₀))
      _ = _ := by ring
  have hS0 : ‖S 0‖ ≤ 8 * C := by
    simpa only [hz, sub_zero, abs_zero, add_zero, Real.one_rpow, mul_one] using
      hE 0 (by simpa using (hheight n).le) (by simpa using (hheight 0).le)
  have hnear (k : ℕ) : ∀ᶠ v in 𝓝[≠] (0 : ℝ), |v| ≤ 100 * Real.log (2 * (modulus k : ℝ)) := by
    have ha : Tendsto (fun v : ℝ => |v|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact ha.eventually_le_const (hheight k)
  have hR : Tendsto (fun v : ℝ => 8 * C * (1 + |v|) ^ B)
      (𝓝[≠] (0 : ℝ)) (𝓝 (8 * C)) := by
    have hc : ContinuousAt (fun v : ℝ => 1 + |v|) 0 := by fun_prop
    have hpow := (hc.rpow_const (Or.inr hB)).const_mul (8 * C)
    simpa using hpow.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun v => S v - mainDifference η n v)
      (𝓝[≠] (0 : ℝ)) (𝓝 (S 0 - L)) :=
    (hS.tendsto.mono_left nhdsWithin_le_nhds).sub hL
  have hS0L : ‖S 0 - L‖ ≤ 8 * C := by
    apply le_of_tendsto_of_tendsto hlim.norm hR
    filter_upwards [hnear n, hnear 0] with v hv hv₀ using hE v hv hv₀
  calc
    ‖L‖ = ‖S 0 - (S 0 - L)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖S 0‖ + ‖S 0 - L‖ := norm_sub_le _ _
    _ ≤ 16 * C := by linarith

end RatiosPointwiseProof

namespace RatiosPointwiseProof

private noncomputable def gammaQuotient (e : ℕ) (u : ℂ) : ℂ :=
  Complex.Gamma ((center - u + (e : ℂ)) / 2) /
    Complex.Gamma ((center + u + (e : ℂ)) / 2)

private noncomputable def parityWeight (n e : ℕ) : ℂ :=
  (parityCount (modulus n) e : ℂ) / (primitiveCount n : ℂ)

private theorem center_eq : center = (1 : ℂ) / 2 := by
  norm_num [center]

private theorem gamma_arg_pos (e : ℕ) : 0 < ((center + (e : ℂ)) / 2).re := by
  have he : 0 ≤ (e : ℝ) := Nat.cast_nonneg e
  simp [center, Complex.add_re, Complex.div_ofNat_re]
  linarith

private theorem gammaQuotient_zero (e : ℕ) : gammaQuotient e 0 = 1 := by
  unfold gammaQuotient
  simp only [sub_zero, add_zero]
  exact div_self (Complex.Gamma_ne_zero_of_re_pos (gamma_arg_pos e))

private theorem gammaQuotient_differentiable (e : ℕ) :
    DifferentiableAt ℂ (gammaQuotient e) 0 := by
  let f : ℂ → ℂ := fun u => (center - u + (e : ℂ)) / 2
  let g : ℂ → ℂ := fun u => (center + u + (e : ℂ)) / 2
  have hf : DifferentiableAt ℂ f 0 := by dsimp only [f]; fun_prop
  have hg : DifferentiableAt ℂ g 0 := by dsimp only [g]; fun_prop
  have hfRe : 0 < (f 0).re := by simpa only [f, sub_zero] using gamma_arg_pos e
  have hgRe : 0 < (g 0).re := by simpa only [g, add_zero] using gamma_arg_pos e
  have hfGamma : DifferentiableAt ℂ (Complex.Gamma ∘ f) 0 :=
    DifferentiableAt.comp 0
      (Complex.hasDerivAt_Gamma_of_re_pos hfRe).differentiableAt hf
  have hgGamma : DifferentiableAt ℂ (Complex.Gamma ∘ g) 0 :=
    DifferentiableAt.comp 0
      (Complex.hasDerivAt_Gamma_of_re_pos hgRe).differentiableAt hg
  change DifferentiableAt ℂ ((Complex.Gamma ∘ f) / (Complex.Gamma ∘ g)) 0
  exact hfGamma.div hgGamma (Complex.Gamma_ne_zero_of_re_pos hgRe)

private theorem gammaFactor_eq (q e : ℕ) (u : ℂ) :
    gammaFactor q e (center + u) =
      ((q : ℂ) / (Real.pi : ℂ)) ^ (-u) * gammaQuotient e u := by
  unfold gammaFactor gammaQuotient
  rw [show 1 / 2 - (center + u) = -u by rw [center_eq]; ring,
    show 1 - (center + u) = center - u by rw [center_eq]; ring, mul_div_assoc]

private theorem gammaFactor_center (q e : ℕ) : gammaFactor q e center = 1 := by
  simpa only [add_zero, neg_zero, Complex.cpow_zero, gammaQuotient_zero, mul_one] using
    gammaFactor_eq q e 0

private theorem normalizedDual_eq (n : ℕ) (u : ℂ) :
    normalizedDual n u = ((modulus n : ℂ) / (Real.pi : ℂ)) ^ (-u) *
      (parityWeight n 0 * gammaQuotient 0 u + parityWeight n 1 * gammaQuotient 1 u) := by
  simp only [normalizedDual, dualCoefficient, gammaFactor_eq, gammaFactor_center, mul_one,
    parityWeight, div_eq_mul_inv]
  ring

private theorem normalizedDualAnalysis
    (hCount : ∀ n : ℕ, primitiveCount n = 2 ^ n)
    (hParity : ∀ n : ℕ, parityCount (modulus n) 0 + parityCount (modulus n) 1 =
      primitiveCount n) :
    ∃ D : ℝ, ∀ n : ℕ, normalizedDual n 0 = 1 ∧
      ∃ δ : ℂ, ‖δ‖ ≤ D ∧ HasDerivAt (normalizedDual n)
        (-(Real.log ((modulus n : ℝ) / Real.pi) : ℂ) + δ) 0 := by
  let d₀ := deriv (gammaQuotient 0) 0
  let d₁ := deriv (gammaQuotient 1) 0
  refine ⟨‖d₀‖ + ‖d₁‖, fun n => ?_⟩
  have hm : 0 < primitiveCount n := by rw [hCount n]; positivity
  have hreal : (0 : ℝ) < (primitiveCount n : ℝ) := by exact_mod_cast hm
  have hc : (primitiveCount n : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hw : parityWeight n 0 + parityWeight n 1 = 1 := by
    unfold parityWeight
    rw [← add_div, ← Nat.cast_add, hParity n, div_self hc]
  have hw₀ : ‖parityWeight n 0‖ ≤ 1 := by
    rw [parityWeight, norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_one hreal]
    exact_mod_cast (show parityCount (modulus n) 0 ≤ primitiveCount n by
      have h := hParity n
      omega)
  have hw₁ : ‖parityWeight n 1‖ ≤ 1 := by
    rw [parityWeight, norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_one hreal]
    exact_mod_cast (show parityCount (modulus n) 1 ≤ primitiveCount n by
      have h := hParity n
      omega)
  refine ⟨?_, parityWeight n 0 * d₀ + parityWeight n 1 * d₁, ?_, ?_⟩
  · simp only [normalizedDual_eq, neg_zero, Complex.cpow_zero, gammaQuotient_zero, mul_one, hw]
  · calc
      _ ≤ ‖parityWeight n 0 * d₀‖ + ‖parityWeight n 1 * d₁‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_mul, norm_mul]
        exact (add_le_add (mul_le_of_le_one_left (norm_nonneg _) hw₀)
          (mul_le_of_le_one_left (norm_nonneg _) hw₁))
  · let c : ℂ := (modulus n : ℂ) / (Real.pi : ℂ)
    have hc' : c ≠ 0 := by
      have hq : (modulus n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne (modulus n)
      exact div_ne_zero hq (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hlog : Complex.log c = (Real.log ((modulus n : ℝ) / Real.pi) : ℂ) := by
      rw [Complex.ofReal_log (by positivity), Complex.ofReal_div, Complex.ofReal_natCast]
    have hp : HasDerivAt (fun u : ℂ => c ^ (-u)) (-Complex.log c) 0 := by
      simpa only [Pi.neg_apply, id_eq, neg_zero, Complex.cpow_zero, one_mul, mul_neg, mul_one] using
        ((hasDerivAt_id (0 : ℂ)).neg.const_cpow (Or.inl hc'))
    have hmix :=
      (((gammaQuotient_differentiable 0).hasDerivAt.const_mul (parityWeight n 0)).add
        ((gammaQuotient_differentiable 1).hasDerivAt.const_mul (parityWeight n 1)))
    rw [show normalizedDual n = _ from funext (normalizedDual_eq n)]
    have hmul := hp.fun_mul hmix
    simpa only [Pi.add_apply, hlog, gammaQuotient_zero, mul_one, hw, neg_zero, Complex.cpow_zero,
      one_mul, d₀, d₁] using hmul

end RatiosPointwiseProof

namespace RatiosPointwiseProof

private noncomputable def eulerCorrection (η : ℝ) (p : ℕ) (v : ℝ) : ℂ :=
  if Nat.Prime p ∧ ¬ p ∣ 4 then
    ((1 - (p : ℂ) ^ (-denominatorArg η - denominatorArg η)) *
      (1 - (p : ℂ) ^ (-numeratorArg v - denominatorArg η) -
        (p : ℂ) ^ (-center - denominatorArg η) + (p : ℂ) ^ (-denominatorArg η - denominatorArg η))) /
      ((1 - (p : ℂ) ^ (-numeratorArg v - denominatorArg η)) *
        (1 - (p : ℂ) ^ (-center - denominatorArg η))) - 1
  else 0

private theorem norm_cpow_le_inv {p : ℕ} (hp : 1 < p) {s : ℂ} (hs : s.re ≤ -1) :
    ‖(p : ℂ) ^ s‖ ≤ (p : ℝ)⁻¹ := by
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
    ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.le) hs

private theorem euler_correction_control {η : ℝ} (hη : 0 < η) (p : ℕ) :
    Continuous (eulerCorrection η p) ∧
      (∀ v : ℝ, ‖eulerCorrection η p v‖ ≤ 8 * ((p : ℝ) ^ 2)⁻¹) ∧
      (∀ v : ℝ, ‖eulerCorrection η p v‖ < 1) := by
  by_cases hp : Nat.Prime p ∧ ¬ p ∣ 4
  · have hp3 : 3 ≤ p := by
      have htwo := hp.1.two_le
      by_contra h
      have heq : p = 2 := by omega
      exact hp.2 (by rw [heq]; decide)
    let x (v : ℝ) : ℂ := (p : ℂ) ^ (-numeratorArg v - denominatorArg η)
    let y : ℂ := (p : ℂ) ^ (-center - denominatorArg η)
    let z : ℂ := (p : ℂ) ^ (-denominatorArg η - denominatorArg η)
    let r : ℝ := (p : ℝ)⁻¹
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hr' : r ≤ 1 / 3 := by
      change (p : ℝ)⁻¹ ≤ 1 / 3
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp3)
    have hx (v : ℝ) : ‖x v‖ ≤ r := by
      apply norm_cpow_le_inv hp.1.one_lt
      simp [numeratorArg, denominatorArg, center, shift, Complex.sub_re, Complex.neg_re,
        Complex.add_re, Complex.mul_re]
      linarith
    have hy : ‖y‖ ≤ r := by
      apply norm_cpow_le_inv hp.1.one_lt
      simp [denominatorArg, center, Complex.sub_re, Complex.neg_re, Complex.add_re]
      linarith
    have hz : ‖z‖ ≤ r := by
      apply norm_cpow_le_inv hp.1.one_lt
      simp [denominatorArg, center, Complex.sub_re, Complex.neg_re, Complex.add_re]
      linarith
    have hxd (v : ℝ) : 1 / 2 ≤ ‖1 - x v‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (x v)
      rw [norm_one] at h
      linarith [hx v]
    have hyd : 1 / 2 ≤ ‖1 - y‖ := by
      have h := norm_sub_norm_le (1 : ℂ) y
      rw [norm_one] at h
      linarith
    have hxn (v : ℝ) : 1 - x v ≠ 0 :=
      norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hxd v))
    have hyn : 1 - y ≠ 0 :=
      norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hyd)
    have heq (v : ℝ) : eulerCorrection η p v =
        -((x v - z) * (y - z) / ((1 - x v) * (1 - y))) := by
      unfold eulerCorrection
      rw [ite_eq_left hp]
      change (1 - z) * (1 - x v - y + z) / ((1 - x v) * (1 - y)) - 1 = _
      field_simp [hxn v, hyn]
      ring
    have hyz : ‖y - z‖ ≤ r := by
      have hcast (s : ℝ) : (p : ℂ) ^ (s : ℂ) = (((p : ℝ) ^ s : ℝ) : ℂ) :=
        by simpa only [Complex.ofReal_natCast] using (Complex.ofReal_cpow (Nat.cast_nonneg p) s).symm
      have hy' : y = (((p : ℝ) ^ (-1 - η) : ℝ) : ℂ) := by
        rw [← hcast]
        change (p : ℂ) ^ (-center - denominatorArg η) = _
        congr 1
        push_cast
        norm_num [denominatorArg, center] <;> ring
      have hz' : z = (((p : ℝ) ^ (-1 - 2 * η) : ℝ) : ℂ) := by
        rw [← hcast]
        change (p : ℂ) ^ (-denominatorArg η - denominatorArg η) = _
        congr 1
        push_cast
        norm_num [denominatorArg, center] <;> ring
      have hcomp : (p : ℝ) ^ (-1 - 2 * η) ≤ (p : ℝ) ^ (-1 - η) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.1.one_lt.le) (by linarith)
      rw [hy', hz', ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hcomp)]
      have hyabs : ‖y‖ = (p : ℝ) ^ (-1 - η) := by
        rw [hy', Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [hyabs] at hy
      linarith [Real.rpow_nonneg (Nat.cast_nonneg p) (-1 - 2 * η)]
    have hcorr (v : ℝ) : ‖eulerCorrection η p v‖ ≤ 8 * r ^ 2 := by
      rw [heq, norm_neg, norm_div, norm_mul, norm_mul]
      have hden : (1 / 2 : ℝ) * (1 / 2) ≤ ‖1 - x v‖ * ‖1 - y‖ :=
        mul_le_mul (hxd v) hyd (by norm_num) (norm_nonneg _)
      have hpos : 0 < ‖1 - x v‖ * ‖1 - y‖ := by nlinarith
      apply (div_le_iff₀ hpos).mpr
      have hxz : ‖x v - z‖ ≤ 2 * r := (norm_sub_le _ _).trans (by linarith [hx v])
      calc
        _ ≤ (2 * r) * r := mul_le_mul hxz hyz (norm_nonneg _) (by positivity)
        _ = (8 * r ^ 2) * ((1 / 2) * (1 / 2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
    have hxcont : Continuous x := by
      apply (continuous_const_cpow' (show (p : ℂ) ≠ 0 by exact_mod_cast hp.1.ne_zero)).comp
      unfold numeratorArg shift
      fun_prop
    refine ⟨?_, ?_, ?_⟩
    · rw [show eulerCorrection η p = _ from funext heq]
      have hnum : Continuous (fun v : ℝ => (x v - z) * (y - z)) :=
        (hxcont.sub continuous_const).mul continuous_const
      have hden : Continuous (fun v : ℝ => (1 - x v) * (1 - y)) :=
        (continuous_const.sub hxcont).mul continuous_const
      exact (hnum.div hden (fun v => mul_ne_zero (hxn v) hyn)).neg
    · intro v
      simpa only [r, inv_pow] using hcorr v
    · intro v
      have hsq : r ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ hr hr' _
      linarith [hcorr v]
  · have he : eulerCorrection η p = fun _ : ℝ => (0 : ℂ) := by
      funext v
      simp [eulerCorrection, hp]
    rw [he]
    refine ⟨continuous_const, ?_, ?_⟩
    · intro v
      simp only [norm_zero]
      positivity
    · intro v
      norm_num

private theorem eulerProduct_slice_eq (η v : ℝ) :
    eulerProduct 4 (numeratorArg v) center (denominatorArg η) (denominatorArg η) =
      ∏' p : ℕ, (1 + eulerCorrection η p v) := by
  unfold eulerProduct eulerCorrection
  apply tprod_congr
  intro p
  split_ifs <;> ring

private theorem eulerProduct_slice_properties {η : ℝ} (hη : 0 < η) :
    ContinuousAt
      (fun v : ℝ => eulerProduct 4 (numeratorArg v) center
        (denominatorArg η) (denominatorArg η)) 0 ∧
    eulerProduct 4 (numeratorArg 0) center (denominatorArg η) (denominatorArg η) ≠ 0 := by
  let f := eulerCorrection η
  have hu : Summable (fun p : ℕ => 8 * ((p : ℝ) ^ 2)⁻¹) :=
    ((Real.summable_nat_pow_inv (p := 2)).mpr (by decide)).mul_left 8
  have hb : ∀ p v, ‖f p v‖ ≤ 8 * ((p : ℝ) ^ 2)⁻¹ :=
    fun p => (euler_correction_control hη p).2.1
  have hc : ∀ p, Continuous (f p) := fun p => (euler_correction_control hη p).1
  have hprod : HasProdUniformlyOn (fun p v => 1 + f p v)
      (fun v => ∏' p : ℕ, (1 + f p v)) (Icc (-1 : ℝ) 1) :=
    hu.hasProdUniformlyOn_one_add isCompact_Icc
      (Filter.Eventually.of_forall (fun p v _ => hb p v)) (fun p => (hc p).continuousOn)
  have hfinite (S : Finset ℕ) :
      ContinuousOn (fun v : ℝ => ∏ p ∈ S, (1 + f p v)) (Icc (-1 : ℝ) 1) := by
    apply continuousOn_finsetProd S
    intro p _
    have hp : Continuous (fun v : ℝ => 1 + f p v) := continuous_const.add (hc p)
    exact hp.continuousOn
  have hOn : ContinuousOn (fun v => ∏' p : ℕ, (1 + f p v)) (Icc (-1 : ℝ) 1) :=
    hprod.tendstoUniformlyOn.continuousOn (Filter.Eventually.of_forall hfinite).frequently
  have hAt : ContinuousAt (fun v : ℝ => ∏' p : ℕ, (1 + f p v)) 0 := by
    have hmem : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    exact (hOn 0 hmem).continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  have hnz : (∏' p : ℕ, (1 + f p 0)) ≠ 0 := by
    apply tprod_one_add_ne_zero_of_summable
    · intro p he
      have hf : f p 0 = -1 := by linear_combination he
      have hh := (euler_correction_control hη p).2.2 0
      change ‖f p 0‖ < 1 at hh
      simp [hf] at hh
    · exact hu.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => hb p 0)
  have heq : (fun v : ℝ => eulerProduct 4 (numeratorArg v) center
      (denominatorArg η) (denominatorArg η)) = fun v : ℝ => ∏' p : ℕ, (1 + f p v) :=
    funext (eulerProduct_slice_eq η)
  exact ⟨heq.symm ▸ hAt, by rwa [eulerProduct_slice_eq]⟩

private theorem zetaFour_eq (s : ℂ) :
    zetaAtModulus 4 s = riemannZeta s * (1 - (2 : ℂ) ^ (-s)) := by
  have h : (4 : ℕ).primeFactors = {2} := by
    change ((2 : ℕ) ^ 2).primeFactors = {2}
    exact Nat.primeFactors_prime_pow (by decide) Nat.prime_two
  simp [zetaAtModulus, h]

private theorem zetaFour_ne_zero {s : ℂ} (hs : 1 < s.re) : zetaAtModulus 4 s ≠ 0 := by
  rw [zetaFour_eq]
  refine mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re hs) (sub_ne_zero.mpr ?_)
  intro h
  have hb := norm_cpow_le_inv (p := 2) (by decide) (s := -s) (by simp; linarith)
  change ‖(2 : ℂ) ^ (-s)‖ ≤ (2 : ℝ)⁻¹ at hb
  rw [← h, norm_one] at hb
  norm_num at hb

private theorem continuous_zetaFour_factor :
    Continuous (fun s : ℂ => 1 - (2 : ℂ) ^ (-s)) :=
  continuous_const.sub ((continuous_const_cpow' (by norm_num)).comp continuous_neg)

private theorem continuousAt_zetaFour {s : ℂ} (hs : s ≠ 1) :
    ContinuousAt (zetaAtModulus 4) s := by
  simp only [show zetaAtModulus 4 = _ from funext zetaFour_eq]
  exact (differentiableAt_riemannZeta hs).continuousAt.mul continuous_zetaFour_factor.continuousAt

private theorem regularFactor_properties {η : ℝ} (hη : 0 < η) :
    ContinuousAt (regularFactor η) 0 ∧ regularFactor η 0 ≠ 0 := by
  obtain ⟨ha, ha₀⟩ := eulerProduct_slice_properties hη
  have h₁ : 1 < (numeratorArg 0 + denominatorArg η).re := by
    simp [numeratorArg, shift, denominatorArg, center, Complex.add_re]
    linarith
  have h₂ : 1 < (center + denominatorArg η).re := by
    simp [denominatorArg, center, Complex.add_re]
    linarith
  have h₃ : 1 < (denominatorArg η + denominatorArg η).re := by
    simp [denominatorArg, center, Complex.add_re]
    linarith
  have hn : numeratorArg 0 + denominatorArg η ≠ 1 := by
    intro he
    simp [he] at h₁
  have hc : ContinuousAt (fun v => numeratorArg v + denominatorArg η) 0 := by
    unfold numeratorArg shift
    fun_prop
  have hz : ContinuousAt (fun v : ℝ => zetaAtModulus 4 (numeratorArg v + denominatorArg η)) 0 :=
    (continuousAt_zetaFour hn).comp'
      (f := fun v : ℝ => numeratorArg v + denominatorArg η) (x := 0) hc
  constructor
  · unfold regularFactor
    exact (continuousAt_const.div (hz.mul continuousAt_const)
      (mul_ne_zero (zetaFour_ne_zero h₁) (zetaFour_ne_zero h₂))).mul ha
  · unfold regularFactor
    exact mul_ne_zero (div_ne_zero (zetaFour_ne_zero h₃)
      (mul_ne_zero (zetaFour_ne_zero h₁) (zetaFour_ne_zero h₂))) ha₀

end RatiosPointwiseProof

namespace RatiosPointwiseProof

private theorem eulerProduct_swap (q : ℕ) (a b d : ℂ) :
    eulerProduct q a b d d = eulerProduct q b a d d := by
  unfold eulerProduct
  apply tprod_congr
  intro p
  split_ifs
  · let x := (p : ℂ) ^ (-a - d)
    let y := (p : ℂ) ^ (-b - d)
    let z := (p : ℂ) ^ (-d - d)
    change (1 - z) * (1 - x - y + z) / ((1 - x) * (1 - y)) =
      (1 - z) * (1 - y - x + z) / ((1 - y) * (1 - x))
    rw [show 1 - x - y + z = 1 - y - x + z by ring, mul_comm (1 - x) (1 - y)]
  · rfl

private theorem zetaProduct_swap (q : ℕ) (a b d : ℂ) :
    zetaProduct q a b d d = zetaProduct q b a d d := by
  unfold zetaProduct
  rw [eulerProduct_swap q a b d, add_comm a b,
    mul_comm (zetaAtModulus q (a + d)) (zetaAtModulus q (b + d))]

private theorem mainDifference_eq
    (hCount : ∀ n : ℕ, primitiveCount n = 2 ^ n)
    (hZeta : ∀ n : ℕ, ∀ z : ℂ, zetaAtModulus (modulus n) z = zetaAtModulus 4 z)
    (hEuler : ∀ n : ℕ, ∀ a b c d : ℂ, eulerProduct (modulus n) a b c d = eulerProduct 4 a b c d)
    (η : ℝ) (n : ℕ) (v : ℝ) :
    mainDifference η n v = (normalizedDual n (shift v) - normalizedDual 0 (shift v)) *
      zetaAtModulus 4 (1 - shift v) * regularFactor η (-v) := by
  have hs (v : ℝ) : numeratorArg v + center = 1 + shift v := by
    norm_num [numeratorArg, center] <;> ring
  have hz (k : ℕ) (v : ℝ) : zetaProduct (modulus k) (numeratorArg v) center
      (denominatorArg η) (denominatorArg η) = zetaAtModulus 4 (1 + shift v) * regularFactor η v := by
    simp only [zetaProduct, regularFactor, hZeta, hEuler, hs]
    ring
  have hc : 1 - center = center := by norm_num [center]
  have ha : 1 - numeratorArg v = numeratorArg (-v) := by
    norm_num [numeratorArg, center, shift] <;> ring
  have hneg : 1 + shift (-v) = 1 - shift v := by
    unfold shift
    rw [Complex.ofReal_neg, neg_mul, sub_eq_add_neg]
  have hn (k : ℕ) : normalizedMain η k v = zetaAtModulus 4 (1 + shift v) * regularFactor η v +
      normalizedDual k (shift v) * (zetaAtModulus 4 (1 - shift v) * regularFactor η (-v)) := by
    have hmNat : primitiveCount k ≠ 0 := by rw [hCount k]; exact pow_ne_zero _ (by decide)
    have hm : (primitiveCount k : ℂ) ≠ 0 := by exact_mod_cast hmNat
    rw [normalizedMain, mainTerm, hc, ha, zetaProduct_swap _ center (numeratorArg (-v)),
      hz, hz, hneg, normalizedDual]
    rw [add_div, show (primitive (modulus k)).card = primitiveCount k from rfl,
      mul_div_cancel_left₀ _ hm, mul_div_right_comm]
    simp only [numeratorArg]
  rw [mainDifference, hn n, hn 0]
  ring

private theorem tendsto_affine_punctured (a c : ℂ) (hc : c ≠ 0) :
    Tendsto (fun v : ℝ => a + (v : ℂ) * c) (𝓝[≠] (0 : ℝ)) (𝓝[≠] a) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · have h : ContinuousAt (fun v : ℝ => a + (v : ℂ) * c) 0 := by fun_prop
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with v hv
    have hv' : v ≠ 0 := hv
    simp [hc, hv']

private theorem tendsto_zetaFour_residue
    (hFour : ∀ z : ℂ, zetaAtModulus 4 z = riemannZeta z * (1 - (2 : ℂ) ^ (-z))) :
    Tendsto (fun v : ℝ => shift v * zetaAtModulus 4 (1 - shift v))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-(1 / 2 : ℂ))) := by
  have hv : Tendsto (fun v : ℝ => 1 - shift v) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (1 : ℂ)) :=
    (tendsto_affine_punctured 1 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)).congr
      (fun v => by simp [shift, sub_eq_add_neg])
  have hζ := riemannZeta_residue_one.comp hv
  have hcts : Continuous (fun s : ℂ => 1 - (2 : ℂ) ^ (-s)) :=
    continuous_const.sub ((continuous_const_cpow' (by norm_num)).comp continuous_neg)
  have hcts' : Tendsto (fun s : ℂ => 1 - (2 : ℂ) ^ (-s)) (𝓝 (1 : ℂ)) (𝓝 (1 / 2 : ℂ)) :=
    hcts.tendsto' 1 (1 / 2) (by norm_num [Complex.cpow_neg])
  have hfactor := hcts'.comp (hv.mono_right nhdsWithin_le_nhds)
  have hlim := (hζ.mul hfactor).neg
  rw [one_mul] at hlim
  refine hlim.congr (fun v => ?_)
  simp only [Function.comp_apply, hFour]
  ring

private theorem tendsto_log_modulus :
    Tendsto (fun n : ℕ => Real.log ((modulus n : ℝ) / Real.pi)) atTop atTop := by
  have hp : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hq : Tendsto (fun n : ℕ => (modulus n : ℝ) / Real.pi) atTop atTop := by
    refine (hp.atTop_mul_const (show 0 < 4 / Real.pi by positivity)).congr (fun n => ?_)
    simp [modulus, pow_add] <;> ring
  exact Real.tendsto_log_atTop.comp hq

private theorem lowerLimitBound
    (hDiff : ∀ (η : ℝ) (n : ℕ) (v : ℝ),
      mainDifference η n v = (normalizedDual n (shift v) - normalizedDual 0 (shift v)) *
        zetaAtModulus 4 (1 - shift v) * regularFactor η (-v))
    (hDual : ∃ D : ℝ, ∀ n : ℕ, normalizedDual n 0 = 1 ∧
      ∃ δ : ℂ, ‖δ‖ ≤ D ∧ HasDerivAt (normalizedDual n)
        (-(Real.log ((modulus n : ℝ) / Real.pi) : ℂ) + δ) 0)
    (hRegular : ∀ η : ℝ, 0 < η → ContinuousAt (regularFactor η) 0 ∧ regularFactor η 0 ≠ 0)
    (hFour : ∀ z : ℂ, zetaAtModulus 4 z = riemannZeta z * (1 - (2 : ℂ) ^ (-z)))
    (η : ℝ) (hη : 0 < η) (R : ℝ) :
    ∃ n : ℕ, ∃ L : ℂ, mainDifference η n 0 = 0 ∧
      Tendsto (mainDifference η n) (𝓝[≠] (0 : ℝ)) (𝓝 L) ∧ R < ‖L‖ := by
  obtain ⟨D, hd⟩ := hDual
  obtain ⟨hP, hPne⟩ := hRegular η hη
  have hzero (n : ℕ) : normalizedDual n 0 = 1 := (hd n).1
  choose δ hδ hDeriv using fun n => (hd n).2
  let d (n : ℕ) : ℂ := -(Real.log ((modulus n : ℝ) / Real.pi) : ℂ) + δ n
  have hPos : 0 < 1 / 2 * ‖regularFactor η 0‖ :=
    mul_pos (by norm_num) (norm_pos_iff.mpr hPne)
  let T := R / (1 / 2 * ‖regularFactor η 0‖)
  obtain ⟨n, hn⟩ := (tendsto_log_modulus.eventually_gt_atTop (T + D + ‖d 0‖)).exists
  have hLarge : T < ‖d n - d 0‖ := by
    have hx := Complex.re_le_norm (-(d n - d 0))
    rw [norm_neg, Complex.neg_re, Complex.sub_re] at hx
    have hy := (Complex.re_le_norm (δ n)).trans (hδ n)
    have hz := Complex.re_le_norm (-(d 0))
    rw [norm_neg, Complex.neg_re] at hz
    have hr : (d n).re = -Real.log ((modulus n : ℝ) / Real.pi) + (δ n).re := by
      simp [d, Complex.add_re, Complex.neg_re]
    linarith
  let L := (d n - d 0) * (-(1 / 2 : ℂ)) * regularFactor η 0
  refine ⟨n, L, ?_, ?_, ?_⟩
  · simp only [hDiff, shift, Complex.ofReal_zero, zero_mul, hzero, sub_self]
  · have hD : Tendsto (fun u : ℂ => (normalizedDual n u - normalizedDual 0 u) / u)
        (𝓝[≠] (0 : ℂ)) (𝓝 (d n - d 0)) := by
      simpa only [slope_fun_def_field, Pi.sub_apply, hzero, sub_self, sub_zero] using
        ((hDeriv n).sub (hDeriv 0)).tendsto_slope
    have hU : Tendsto shift (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      unfold shift
      simpa only [zero_add] using tendsto_affine_punctured 0 Complex.I Complex.I_ne_zero
    have hN : Tendsto (fun v : ℝ => -v) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hlim := ((hD.comp hU).mul (tendsto_zetaFour_residue hFour)).mul (hP.tendsto.comp hN)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv' : v ≠ 0 := hv
    have hx : shift v ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hv') Complex.I_ne_zero
    change (normalizedDual n (shift v) - normalizedDual 0 (shift v)) / shift v *
      (shift v * zetaAtModulus 4 (1 - shift v)) * regularFactor η (-v) = mainDifference η n v
    rw [hDiff]
    field_simp [hx] <;> ring
  · have hhalf : ‖-(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num [norm_div]
    dsimp only [L]
    rw [norm_mul, norm_mul, hhalf, mul_assoc]
    exact (div_lt_iff₀ hPos).mp hLarge

end RatiosPointwiseProof

namespace RatiosPointwiseProof

private theorem ratiosPremise_false (ω : ℝ) (hω : 0 < ω) (h : ratiosPremise ω) : False := by
  obtain ⟨η, hη, R, hR⟩ := upperLimitBound primitiveCount_eq continuous_normalizedSum ω hω h
  have hz : ∀ n : ℕ, ∀ z : ℂ, zetaAtModulus (modulus n) z = zetaAtModulus 4 z :=
    fun n z => (zetaAtModulus_eq n z).trans (zetaFour_eq z).symm
  have hD := normalizedDualAnalysis primitiveCount_eq (fun n => parityCount_add (modulus n))
  obtain ⟨n, L, hzero, hL, hlt⟩ := lowerLimitBound
    (mainDifference_eq primitiveCount_eq hz eulerProduct_eq) hD
    (fun _ hη => regularFactor_properties hη) zetaFour_eq η hη R
  exact (not_lt_of_ge (hR n L hzero hL)) hlt

end RatiosPointwiseProof

theorem Conjectures.Goldbach.RatiosConditionalPointwise :
  (by
  classical
  exact let C₀ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
    let SS := fun N : ℕ => 2 * C₀ * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let Zq := fun (q : ℕ) (a b c d : ℂ) => ζq q (a + b) * ζq q (c + d) / (ζq q (a + d) * ζq q (b + c)) * Aq q a b c d
    let prim := fun (q : ℕ) [NeZero q] => Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let Me := fun (q : ℕ) [NeZero q] (e : ℕ) => ((prim q).filter (fun χ => χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card
    let Xqe := fun (q e : ℕ) (s : ℂ) => ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - s) * Complex.Gamma ((1 - s + (e : ℂ)) / 2) / Complex.Gamma ((s + (e : ℂ)) / 2)
    let Hq := fun (q : ℕ) [NeZero q] (a b : ℂ) => (Me q 0 : ℂ) * Xqe q 0 a * Xqe q 0 b + (Me q 1 : ℂ) * Xqe q 1 a * Xqe q 1 b
    let Mq := fun (q : ℕ) [NeZero q] (a b s t : ℂ) => ((prim q).card : ℂ) * Zq q a b s t + Hq q a b * Zq q (1 - b) (1 - a) s t
    ∀ ω : ℝ, 0 < ω → ω ≤ 1 / 2 →
      (∃ η₀ : ℝ, 0 < η₀ ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ η : ℝ, 0 < η → η < η₀ → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (q : ℕ) [NeZero q], 1 < q → ∀ (a b s t : ℂ), a.re = 1 / 2 → b.re = 1 / 2 → s.re = 1 / 2 + η → t.re = 1 / 2 + η →
          max (max |a.im| |b.im|) (max |s.im| |t.im|) ≤ 100 * Real.log (2 * (q : ℝ)) →
          ‖(∑ χ ∈ prim q, DirichletCharacter.LFunction χ a * DirichletCharacter.LFunction (star χ) b /
              (DirichletCharacter.LFunction χ s * DirichletCharacter.LFunction (star χ) t)) - Mq q a b s t‖ ≤
            C * (q : ℝ) ^ (1 - ω + ε) * (1 + max (max |a.im| |b.im|) (max |s.im| |t.im|)) ^ B) →
      (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (z : ℂ), 0 < z.re → z.re < 1 → DirichletCharacter.LFunction χ z = 0 → z.re = 1 / 2) →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
        |(∑ m ∈ Finset.range (N + 1), (ArithmeticFunction.vonMangoldt m : ℝ) * (ArithmeticFunction.vonMangoldt (N - m) : ℝ)) - (N : ℝ) * SS N| ≤ C * (N : ℝ) ^ (1 - ω + ε)) := by
  classical
  dsimp only
  intro ω hω _ hRatio _
  exact (RatiosPointwiseProof.ratiosPremise_false ω hω hRatio).elim
