import Mathlib
import Main
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Cuts.Cut2b10b8639224c243c3d4ea32
import Conjectures.Cuts.Cutd359700e53e1a7ddb4c89e2b
import Conjectures.Cuts.Cuta490c0aff63ad1c67964ea37

/-!
Goldbach values of a quartic with prescribed prime residues, under GRH

Blueprint for L-goldbach-quartic-progression-goldbach-values and its descendants. Everything reduces
through verified cuts to one window inequality (theorem `QuarticGRH.window_general`): for a set `A`
of indices whose targets lie in `(X/2, X]`, are even, compatible with the residues, and have no
representation `p + q` with `p` in the class `a` modulo `d`,

  `|A|^8 ≤ C N^(2+η) ∫ |∑_{n ∈ A} e(-m_n t)|^8 dt`.

Proof: the damped von Mangoldt series `F` of the verified module, its restriction `F_a` to the class
`a` modulo `d`, the arc model `V` of `F`, and a twisted product model `T` (on the arc at `c/q` it is
`twistAmp d a q c * mu(q)/phi(q) / z^2`). Then `F_a F - T = F_a (F - V) + (F_a V - T)`; both terms are
bounded by a three factor Hoelder inequality with exponents `(8/3, 2, 8)` from the pointwise GRH bound
`X^(3/4+η)` and energies `X^(1+η)`; the coefficient of `T` at an even target is at least `c X / phi(d)`
(twisted singular series identity), and the coefficient of `F_a F` at an exceptional target is
`O(X^(1/2+η))`.
-/

namespace QuarticGRH

open GoldbachDensity GoldbachDensityCircle MeasureTheory AddCircle

/-! ### Definitions -/

/-- Cutoff data at the scale `X`: Dirichlet level `M`, major arc level `Q` (about `X^(1/4)`). -/
def Cutoffs (X : ℝ) (M Q : ℕ) : Prop :=
  256 ≤ X ∧ 0 < Q ∧ Q ≤ M ∧ (M:ℝ) ≤ Real.sqrt X ∧ 2*(Q:ℝ)*Q < X ∧
    1/((M:ℝ)+1) ≤ 2/Real.sqrt X ∧ (Q:ℝ)/X ≤ 2/Real.sqrt X ∧ X ≤ (Q:ℝ)^4 ∧
    X/(Q:ℝ) ≤ X^(3/4:ℝ) ∧ (Q:ℝ) ≤ 2*X^(1/4:ℝ)

/-- The damped von Mangoldt series `F`. -/
noncomputable def primeSeries (X : ℝ) : AddCircle (1:ℝ) → ℂ :=
  positiveFrequencySeries (mangoldtWeight X)

/-- The damped von Mangoldt weight restricted to the class `a` modulo `d`. -/
noncomputable def classWeight (X : ℝ) (d a n : ℕ) : ℂ :=
  if n % d = a then mangoldtWeight X n else 0

/-- The series `F_a` of the class `a` modulo `d`. -/
noncomputable def classSeries (X : ℝ) (d a : ℕ) : AddCircle (1:ℝ) → ℂ :=
  positiveFrequencySeries (classWeight X d a)

/-- The arc model `V` of `F` with both cutoffs equal to `Q`. -/
noncomputable def arcMain (X : ℝ) (Q : ℕ) : AddCircle (1:ℝ) → ℂ :=
  arcModel X (Q:ℝ) Q (majorProfile X)

/-- The indicator of the union of the major arcs, as an arc model with constant profile. -/
noncomputable def arcMask (X : ℝ) (Q : ℕ) : AddCircle (1:ℝ) → ℂ :=
  arcModel X (Q:ℝ) Q (fun _ _ => (1:ℂ))

/-- The exponential sum over the targets `μ n`, `n ∈ A`, with negative frequencies. -/
noncomputable def kernel (A : Finset ℕ) (μ : ℕ → ℕ) (x : AddCircle (1:ℝ)) : ℂ :=
  ∑ n ∈ A, fourier (-(μ n : ℤ)) x

/-- Amplitude of `F_a` at the fraction `c/q`: the mean of `e(c u / q)` over the units `u` modulo
`q d`, restricted to `u = a` modulo `d`. -/
noncomputable def twistAmp (d a q c : ℕ) : ℂ :=
  (∑ u ∈ (Finset.range (q*d)).filter (fun u => u.Coprime (q*d) ∧ u % d = a),
    Complex.exp (2*Real.pi*Complex.I*c*u/q)) / ((q*d).totient : ℂ)

/-- The phase on `ZMod (q d)` whose unit mean is `twistAmp`. -/
noncomputable def classPhase (d a q c : ℕ) (u : ZMod (q*d)) : ℂ :=
  if u.val % d = a then Complex.exp (2*Real.pi*Complex.I*c*u.val/q) else 0

/-- One arc of the twisted product model. -/
noncomputable def twistTerm (X : ℝ) (Q d a : ℕ) (i : ℕ × ℕ) (x : AddCircle (1:ℝ)) : ℂ :=
  if |arcCoordinate i x| ≤ arcWidth X Q i.1 then
    twistAmp d a i.1 i.2 / (((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*((arcCoordinate i x : ℝ):ℂ)*Complex.I) *
      majorProfile X i.1 (arcCoordinate i x)
  else 0

/-- The twisted product model `T`, the model of `F_a F`. -/
noncomputable def twistModel (X : ℝ) (Q d a : ℕ) (x : AddCircle (1:ℝ)) : ℂ :=
  ∑ i ∈ majorArcIndices Q, twistTerm X Q d a i x

/-- Arithmetic factor of the denominator `q` in the coefficient of `T` at `n`. -/
noncomputable def twistMass (d a n q : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ) *
    ∑ c ∈ (Finset.range q).filter (fun c => c.Coprime q), rationalPhase n q c * twistAmp d a q c

/-- The coefficient of the module with the singular series at `n'` and the frequency `n`. -/
noncomputable def twistCoefficient (X : ℝ) (P n' n : ℕ) : ℂ :=
  ∑ s ∈ (primesThrough P).powerset, if modulusOf s ≤ P then
    (localProduct n' s : ℂ) * dampedArcIntegral X P (modulusOf s) n else 0

/-! ### Proved helpers -/

theorem classWeight_norm_le (X : ℝ) (d a n : ℕ) : ‖classWeight X d a n‖ ≤ ‖mangoldtWeight X n‖ := by
  unfold classWeight
  split_ifs
  · exact le_rfl
  · simp

theorem classWeight_summable {X : ℝ} (hX : 1 ≤ X) (d a : ℕ) :
    Summable (fun n => ‖classWeight X d a n‖) :=
  (mangoldtWeight_summable hX).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => classWeight_norm_le X d a n)

theorem primeSeries_continuous {X : ℝ} (hX : 1 ≤ X) : Continuous (primeSeries X) :=
  series_continuous (mangoldtWeight_summable hX)

theorem classSeries_continuous {X : ℝ} (hX : 1 ≤ X) (d a : ℕ) : Continuous (classSeries X d a) :=
  series_continuous (classWeight_summable hX d a)

theorem kernel_continuous (A : Finset ℕ) (μ : ℕ → ℕ) : Continuous (kernel A μ) := by
  unfold kernel
  exact continuous_finsetSum _ (fun n _ => (fourier (-(μ n : ℤ))).continuous)

theorem memLp_of_continuous {f : AddCircle (1:ℝ) → ℂ} (hf : Continuous f) (p : ENNReal) :
    MemLp f p haarAddCircle :=
  hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem arcMain_memLp {X : ℝ} (hX : 0 < X) (Q : ℕ) (p : ENNReal) :
    MemLp (arcMain X Q) p haarAddCircle :=
  arcModel_memLp X Q Q _ (majorProfile_continuous hX) p

theorem arcMask_memLp (X : ℝ) (Q : ℕ) (p : ENNReal) : MemLp (arcMask X Q) p haarAddCircle :=
  arcModel_memLp X Q Q _ (fun _ => continuous_const) p

theorem twistMass_nonSquarefree (d a n : ℕ) {q : ℕ} (h : ¬ Squarefree q) : twistMass d a n q = 0 := by
  simp [twistMass, ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]

theorem twistModel_eq_of_mem {X : ℝ} {Q : ℕ} (d a : ℕ) (hX : 0 < X) (hsmall : 2*(Q:ℝ)*Q < X)
    (x : AddCircle (1:ℝ)) {i : ℕ × ℕ} (hi : i ∈ majorArcIndices Q)
    (h : |arcCoordinate i x| ≤ arcWidth X Q i.1) :
    twistModel X Q d a x = twistAmp d a i.1 i.2 /
      (((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*((arcCoordinate i x : ℝ):ℂ)*Complex.I) *
        majorProfile X i.1 (arcCoordinate i x) := by
  unfold twistModel
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp [twistTerm, h]
  · intro j hj hne
    have hnot : ¬ |arcCoordinate j x| ≤ arcWidth X Q j.1 := by
      intro h'
      exact hne (unique_arc_of_equal_lifts hX (Nat.cast_nonneg Q) hsmall hj hi h' h
        ((lift_arcCoordinate j x).trans (lift_arcCoordinate i x).symm))
    simp [twistTerm, hnot]

theorem twistModel_eq_zero_of_not_mem {X : ℝ} {Q : ℕ} (d a : ℕ) (x : AddCircle (1:ℝ))
    (h : ∀ i ∈ majorArcIndices Q, arcWidth X Q i.1 < |arcCoordinate i x|) :
    twistModel X Q d a x = 0 :=
  Finset.sum_eq_zero fun i hi => by simp [twistTerm, not_le.mpr (h i hi)]

/-- Verified statement Task0b85519af4cac30b2dd95686 (compatible targets: prescribing both residues
is the same as prescribing the first), proved here again to save a module. -/
theorem pair_iff_single :
    ∀ (x1 : ℤ) (x2 x3 x4 : ℕ), x3 < x2 → x4 < x2 → ↑x2 ∣ x1 - ↑x3 - ↑x4 →
      ((∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ ↑x8 + ↑x9 = x1 ∧ x8 % x2 = x3 ∧ x9 % x2 = x4) ↔
       ∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ ↑x8 + ↑x9 = x1 ∧ x8 % x2 = x3) := by
  intro x1 x2 x3 x4 hx3 hx4 hdvd
  constructor
  · rintro ⟨p, q, hp, hq, hsum, hpm, _⟩
    exact ⟨p, q, hp, hq, hsum, hpm⟩
  · rintro ⟨p, q, hp, hq, hsum, hpm⟩
    refine ⟨p, q, hp, hq, hsum, hpm, ?_⟩
    obtain ⟨k, hk⟩ := hdvd
    have hdiv : (x2 : ℤ) ∣ (q : ℤ) - (x4 : ℤ) := by
      refine ⟨k - (p / x2 : ℕ), ?_⟩
      have hpdiv : p = x2 * (p / x2) + x3 := by
        have := Nat.div_add_mod p x2
        omega
      have hpz : (p : ℤ) = (x2 : ℤ) * ((p / x2 : ℕ) : ℤ) + (x3 : ℤ) := by exact_mod_cast hpdiv
      have h1 : (q : ℤ) - (x4 : ℤ) = (x1 - (x3 : ℤ) - (x4 : ℤ)) - ((p : ℤ) - (x3 : ℤ)) := by omega
      rw [h1, hk, hpz]
      have h2 : (x2 : ℤ) * ((p / x2 : ℕ) : ℤ) + (x3 : ℤ) - (x3 : ℤ) =
          (x2 : ℤ) * ((p / x2 : ℕ) : ℤ) := by omega
      rw [h2, ← Int.mul_sub]
    have hmod0 : ((q : ℤ) - (x4 : ℤ)) % (x2 : ℤ) = 0 := Int.emod_eq_zero_of_dvd hdiv
    have hqm : (q : ℤ) % (x2 : ℤ) = (x4 : ℤ) % (x2 : ℤ) :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hmod0
    have hx4m : (x4 : ℤ) % (x2 : ℤ) = (x4 : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hx4m] at hqm
    have hqcast : ((q % x2 : ℕ) : ℤ) = (q : ℤ) % (x2 : ℤ) := Int.natCast_emod q x2
    omega

/-! ### Cutoffs, pointwise bound, energies -/

theorem arc_cutoffs (P₀ : ℕ) : ∃ X₀ : ℝ, 256 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∃ M Q : ℕ, P₀ ≤ Q ∧ Cutoffs X M Q := by
  refine ⟨max 256 ((P₀:ℝ)^4), le_max_left .., ?_⟩
  intro X hcut
  have hX := (le_max_left 256 ((P₀:ℝ)^4)).trans hcut
  have hP := (le_max_right 256 ((P₀:ℝ)^4)).trans hcut
  have hX' : 0<X := by linarith
  let s := Real.sqrt X
  let t := Real.sqrt s
  let M := ⌊s⌋₊
  let Q := ⌊t⌋₊+1
  have hs : s^2=X := Real.sq_sqrt hX'.le
  have hs₀ : 0<s := Real.sqrt_pos.mpr hX'
  have ht : t^2=s := Real.sq_sqrt hs₀.le
  have ht₀ : 0<t := Real.sqrt_pos.mpr hs₀
  have ht4 : t^4 = X := by calc
    _ = (t^2)^2 := by ring
    _ = _ := by rw [ht,hs]
  have ht4le : 4 ≤ t := by
    apply le_of_pow_le_pow_left₀ (by decide : 4≠0) ht₀.le
    norm_num; linarith only [ht4,hX]
  have hQ : t<(Q:ℝ) := by simpa [Q] using Nat.lt_floor_add_one t
  have hQ' : (Q:ℝ)≤t+1 := by simpa [Q] using add_le_add_left (Nat.floor_le ht₀.le) 1
  have hQ₀ : 0<Q := by dsimp [Q]; omega
  have hQM : Q≤M := Nat.le_floor (hQ'.trans (by nlinarith only [ht,ht4le,sq_nonneg (t-2)]))
  have hPQ : (P₀:ℝ)≤t := by
    apply le_of_pow_le_pow_left₀ (by decide : 4≠0) ht₀.le
    rw [ht4]; exact hP
  have hsmall : 2*(Q:ℝ)*Q < X := by
    have hh : (Q:ℝ)^2 ≤ (t+1)^2 := pow_le_pow_left₀ (by positivity) hQ' 2
    have hh' : 2*(t+1)^2 ≤ 4*s := by nlinarith only [ht,ht4le,sq_nonneg (t-3)]
    have hs4 : 4<s := by nlinarith only [ht,ht4le,sq_nonneg (t-2)]
    nlinarith only [hh,hh',hs,mul_pos hs₀ (sub_pos.mpr hs4)]
  have hsM : s < (M:ℝ)+1 := Nat.lt_floor_add_one s
  have hQle : (Q:ℝ) ≤ s := (Nat.cast_le.mpr hQM).trans (Nat.floor_le hs₀.le)
  have htPow : t = X^(1/4:ℝ) := by
    dsimp [t,s]; rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hX'.le]; norm_num
  have hxPow : X / t = X^(3/4:ℝ) := by
    rw [htPow, show (3/4:ℝ) = 1-1/4 by norm_num, Real.rpow_sub hX',Real.rpow_one]
  refine ⟨M,Q,by exact_mod_cast hPQ.trans hQ.le,hX,hQ₀,hQM,Nat.floor_le hs₀.le,hsmall,?_,?_,?_,?_,?_⟩
  · exact (div_le_div_iff₀ (by positivity) hs₀).2 (by linarith only [hsM,show 0 ≤ (M:ℝ) by positivity])
  · apply (div_le_div_iff₀ hX' hs₀).2
    nlinarith only [mul_le_mul_of_nonneg_right hQle hs₀.le,hs,hX'.le]
  · rw [← ht4]; exact pow_le_pow_left₀ ht₀.le hQ.le 4
  · rw [← hxPow]; exact div_le_div_of_nonneg_left hX'.le ht₀ hQ.le
  · rw [← htPow]; linarith only [hQ',ht4le]

theorem sup_error {ε : ℝ} (he : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (M Q : ℕ), Cutoffs X M Q →
    ∀ x : AddCircle (1:ℝ), ‖primeSeries X x - arcMain X Q x‖ ≤ C * X^(3/4+ε) := by
  obtain ⟨L,hL,Hloc⟩ := rational_arc_error LFunction_eq_zero_re he
  obtain ⟨B,hB,Hminor⟩ := minor_profile_bound he
  refine ⟨L+B,by positivity,?_⟩
  rintro X M Q ⟨h256,hQ,hQM,hMs,hs,hdir,hwidth,hpow,hsize,hQup⟩
  have h1 : (1:ℝ)≤X := by linarith
  have hp : 0<X := by linarith
  have hsup := global_error_of_rational_approximations (primeSeries X) (majorProfile X)
    hp (Nat.cast_nonneg Q) hs (hQ.trans_le hQM) hQM hdir hwidth
    (show 0 ≤ B*X^(3/4+ε) from mul_nonneg hB.le (Real.rpow_nonneg hp.le _))
    (A:=L*X^(3/4+ε))
    (fun i hi b hb => by
      obtain ⟨hq,hqM,_,ha⟩ := mem_majorArcIndices.mp hi
      exact Hloc X i b h256 hq ha ((Nat.cast_le.mpr hqM).trans hMs) hb)
    (fun i hi b _ hminor => by
      obtain ⟨hq,hqM,_,_⟩ := mem_majorArcIndices.mp hi
      exact Hminor hp hq hQ (((Nat.cast_le.mpr hqM).trans hMs).trans
        (Real.sqrt_le_self_iff.mpr (Or.inr h1))) hsize hminor)
  intro x
  have h := hsup x
  unfold arcMain
  calc _ ≤ L*X^(3/4+ε)+B*X^(3/4+ε) := h
    _ = _ := by ring

theorem series_energy_power {ε : ℝ} (he : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
    (∫ t, ‖primeSeries X t‖^2 ∂haarAddCircle) ≤ C * X^(1+ε) := by
  have he2 : 0<ε/2 := half_pos he
  refine ⟨2*((ε/2)⁻¹+2)^2,by positivity,?_⟩
  intro X hx
  have hx0 := zero_lt_one.trans_le hx
  have h1 := Real.one_le_rpow hx he2.le
  have hl := Real.log_le_rpow_div hx0.le he2
  rw [div_eq_mul_inv] at hl
  have hlog : Real.log X+2 ≤ ((ε/2)⁻¹+2)*X^(ε/2) := by nlinarith only [hl,h1]
  have hs := pow_le_pow_left₀ (by linarith [Real.log_nonneg hx]) hlog 2
  have hp : (X^(ε/2))^2 = X^ε := by
    rw [sq,← Real.rpow_add hx0,add_halves]
  rw [mul_pow,hp] at hs
  unfold primeSeries
  apply (mangoldt_series_energy hx).trans
  rw [Real.rpow_add hx0,Real.rpow_one]
  calc
    _ ≤ (((ε/2)⁻¹+2)^2*X^ε)*(2*X) := mul_le_mul hs (by linarith) (by linarith) (by positivity)
    _ = _ := by ring

theorem energy_bounds {ε : ℝ} (he : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (M Q : ℕ), Cutoffs X M Q →
    (∫ t, ‖arcMain X Q t‖^2 ∂haarAddCircle) ≤ C * X^(1+ε) ∧
    (∫ t, ‖primeSeries X t - arcMain X Q t‖^2 ∂haarAddCircle) ≤ C * X^(1+ε) := by
  obtain ⟨A,hA,HA⟩ := series_energy_power he
  obtain ⟨B,hB,HB⟩ := major_model_energy he
  refine ⟨2*(A+B),by positivity,?_⟩
  rintro X M Q ⟨h256,hQ,hQM,hMs,hs,hdir,hwidth,hpow,hsize,hQup⟩
  have hx : (1:ℝ) ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hQX : (Q:ℝ) ≤ X :=
    ((Nat.cast_le.mpr hQM).trans hMs).trans (Real.sqrt_le_self_iff.mpr (Or.inr hx))
  have hp : 0 ≤ X^(1+ε) := Real.rpow_nonneg hx0.le _
  have hVE : (∫ t, ‖arcMain X Q t‖^2 ∂haarAddCircle) ≤ B*X^(1+ε) :=
    HB hx (Nat.cast_nonneg Q) hQX hs
  have hFE : (∫ t, ‖primeSeries X t‖^2 ∂haarAddCircle) ≤ A*X^(1+ε) := HA X hx
  have hF : MemLp (primeSeries X) 2 haarAddCircle :=
    memLp_of_continuous (primeSeries_continuous hx) 2
  have hV : MemLp (arcMain X Q) 2 haarAddCircle := arcMain_memLp hx0 Q 2
  have hF' : Integrable (fun t => ‖primeSeries X t‖^2) haarAddCircle := hF.norm.integrable_sq
  have hV' : Integrable (fun t => ‖arcMain X Q t‖^2) haarAddCircle := hV.norm.integrable_sq
  have hsub : MemLp (fun t => primeSeries X t - arcMain X Q t) 2 haarAddCircle := hF.sub hV
  have hI : (∫ t, ‖primeSeries X t - arcMain X Q t‖^2 ∂haarAddCircle) ≤
      ∫ t, 2*(‖primeSeries X t‖^2+‖arcMain X Q t‖^2) ∂haarAddCircle := by
    apply integral_mono hsub.norm.integrable_sq ((hF'.add hV').const_mul 2)
    intro t
    change ‖primeSeries X t - arcMain X Q t‖^2 ≤ 2*(‖primeSeries X t‖^2+‖arcMain X Q t‖^2)
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (primeSeries X t) (arcMain X Q t)) 2
    nlinarith only [h,sq_nonneg (‖primeSeries X t‖-‖arcMain X Q t‖)]
  rw [integral_const_mul,integral_add hF' hV'] at hI
  have hAp := mul_nonneg hA.le hp
  have hBp := mul_nonneg hB.le hp
  constructor
  · linarith only [hVE,hAp,hBp]
  · linarith only [hI,hVE,hFE]

theorem class_series_energy_aux1 {w : ℕ → ℂ} (hw : Summable (fun n => ‖w n‖)) :
    Summable (fun n => ‖w n‖^2) := by
  refine (hw.mul_left (∑' n, ‖w n‖)).of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (hw.le_tsum n (fun _ _ => norm_nonneg _)) (norm_nonneg _)

theorem class_series_energy {X : ℝ} (hX : 1 ≤ X) (d a : ℕ) :
    (∫ t, ‖classSeries X d a t‖^2 ∂haarAddCircle) ≤ ∫ t, ‖primeSeries X t‖^2 ∂haarAddCircle := by
  unfold classSeries primeSeries
  rw [series_energy (classWeight_summable hX d a), series_energy (mangoldtWeight_summable hX)]
  exact (class_series_energy_aux1 (classWeight_summable hX d a)).tsum_le_tsum
    (fun n => pow_le_pow_left₀ (norm_nonneg _) (classWeight_norm_le X d a n) 2)
    (class_series_energy_aux1 (mangoldtWeight_summable hX))

theorem arc_mask_bounds_aux1 {X r s Q : ℝ} (hr : 0 < r) (hs : 0 < s) (hQ0 : 0 ≤ Q)
    (hs2 : s^2 = r) (hr2 : r*r = X) (hQ : Q ≤ 2*s) : Q * (2*Q/X) ≤ 8 * r⁻¹ := by
  subst hr2
  have hQ2 : Q*Q ≤ 4*r := by nlinarith
  have h8 : 8 * r⁻¹ * (r*r) = 8*r := by field_simp
  rw [show Q * (2*Q/(r*r)) = 2*(Q*Q)/(r*r) by ring, div_le_iff₀ (mul_pos hr hr), h8]
  linarith

theorem arc_mask_bounds {X : ℝ} {M Q : ℕ} (hc : Cutoffs X M Q) :
    (∀ x : AddCircle (1:ℝ), ‖arcMask X Q x‖ ≤ 1) ∧
      (∫ x, ‖arcMask X Q x‖^2 ∂haarAddCircle) ≤ 8 * X^(-(1/2):ℝ) := by
  obtain ⟨hX, -, -, -, hs, -, -, -, -, hQ4⟩ := hc
  have hX0 : (0:ℝ) < X := by linarith
  have hQ0 : (0:ℝ) ≤ (Q:ℝ) := Nat.cast_nonneg Q
  refine ⟨fun x => ?_, ?_⟩
  · unfold arcMask
    by_cases h : ∃ i ∈ majorArcIndices Q, |arcCoordinate i x| ≤ arcWidth X Q i.1
    · obtain ⟨i, hi, hh⟩ := h
      rw [arcModel_eq_of_mem _ hX0 hQ0 hs x hi hh, norm_one]
    · push Not at h
      rw [arcModel_eq_zero_of_not_mem _ x h, norm_zero]
      exact zero_le_one
  · unfold arcMask
    rw [arcModel_energy X Q Q _ (fun _ => continuous_const) hX0 hQ0 hs, sum_arcIndices]
    have hterm : ∀ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        (∫ t : ℝ in -(arcWidth X Q q)..arcWidth X Q q, ‖(1:ℂ)‖^2) ≤ 2*(Q:ℝ)/X := by
      intro q hq
      have hq0 : (0:ℝ) < q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
      have hint : (∫ t : ℝ in -(arcWidth X Q q)..arcWidth X Q q, ‖(1:ℂ)‖^2) =
          2 * arcWidth X Q q := by
        rw [norm_one, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one]
        ring
      have hcard : (((Finset.range q).filter (fun a => a.Coprime q)).card : ℝ) ≤ q := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range q).le
      rw [Finset.sum_const, nsmul_eq_mul, hint]
      unfold arcWidth
      have hw : 0 ≤ 2 * ((Q:ℝ) / ((q:ℝ) * X)) := by positivity
      calc _ ≤ (q:ℝ) * (2 * ((Q:ℝ) / ((q:ℝ) * X))) := mul_le_mul_of_nonneg_right hcard hw
        _ = 2 * (Q:ℝ) / X := by field_simp
    have hs2 : (X^(1/4:ℝ))^2 = X^(1/2:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
    have hr2 : X^(1/2:ℝ) * X^(1/2:ℝ) = X := by
      rw [← Real.rpow_add hX0]; norm_num
    calc _ ≤ ∑ q ∈ Finset.Icc 1 Q, 2*(Q:ℝ)/X := Finset.sum_le_sum hterm
      _ = (Q:ℝ) * (2*(Q:ℝ)/X) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ 8 * (X^(1/2:ℝ))⁻¹ := arc_mask_bounds_aux1 (Real.rpow_pos_of_pos hX0 _)
        (Real.rpow_pos_of_pos hX0 _) hQ0 hs2 hr2 hQ4
      _ = 8 * X^(-(1/2):ℝ) := by rw [Real.rpow_neg hX0.le]

/-! ### Coefficients of the product series on exceptional targets -/

theorem product_series_coefficient {w₁ w₂ : ℕ → ℂ} (h₁ : Summable (fun n => ‖w₁ n‖))
    (h₂ : Summable (fun n => ‖w₂ n‖)) (k : ℕ) :
    fourierCoeff (fun t => positiveFrequencySeries w₁ t * positiveFrequencySeries w₂ t) (k : ℤ) =
      ∑ j ∈ Finset.range (k+1), w₁ j * w₂ (k-j) := by
  let b := fun n => ∑ j ∈ Finset.range (n+1), w₁ j * w₂ (n-j)
  have hb : Summable (fun n => ‖b n‖) := summable_norm_sum_mul_range_of_summable_norm h₁ h₂
  have hfun : (fun t => positiveFrequencySeries w₁ t * positiveFrequencySeries w₂ t) =
      positiveFrequencySeries b := by
    funext t
    have hn (n : ℕ) : ‖fourier (n : ℤ) t‖ = 1 := by
      rw [fourier_apply]
      exact Circle.norm_coe _
    let a₁ := fun n : ℕ => w₁ n * fourier (n : ℤ) t
    let a₂ := fun n : ℕ => w₂ n * fourier (n : ℤ) t
    have ha₁ : Summable (fun n => ‖a₁ n‖) := by
      simpa only [a₁, norm_mul, hn, mul_one] using h₁
    have ha₂ : Summable (fun n => ‖a₂ n‖) := by
      simpa only [a₂, norm_mul, hn, mul_one] using h₂
    change (∑' n : ℕ, a₁ n) * (∑' n : ℕ, a₂ n) = _
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha₁ ha₂]
    apply tsum_congr
    intro n
    dsimp only [b, positiveFrequencySeries]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    have H : (j:ℤ) + (↑(n-j):ℤ) = n := by have := Finset.mem_range.mp hj; omega
    rw [← H, fourier_add]
    dsimp only [a₁, a₂]
    ring
  rw [hfun, series_coefficient_nat hb]

theorem class_product_coefficient {X : ℝ} (hX : 1 ≤ X) (d a m : ℕ) :
    fourierCoeff (fun t => classSeries X d a t * primeSeries X t) (m : ℤ) =
      ((Real.exp (-(m:ℝ)/X) * ∑ j ∈ (Finset.range (m+1)).filter (fun j => j % d = a),
        ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (m-j) : ℝ) : ℂ) := by
  unfold classSeries primeSeries
  rw [product_series_coefficient (classWeight_summable hX d a) (mangoldtWeight_summable hX),
    Finset.mul_sum, Complex.ofReal_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j hj
  have hle : j ≤ m := by have := Finset.mem_range.mp hj; omega
  have hE : Real.exp (-(j:ℝ)/X)*Real.exp (-(↑(m-j):ℝ)/X) = Real.exp (-(m:ℝ)/X) := by
    rw [← Real.exp_add,Nat.cast_sub hle]
    congr 1
    ring
  unfold classWeight mangoldtWeight
  split_ifs with h
  · rw [← Complex.ofReal_mul,← hE]
    congr 1
    ring
  · rw [zero_mul]

theorem exceptional_class_bound_aux1 (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), (if k.Prime then (0:ℝ) else ArithmeticFunction.vonMangoldt k) =
      Chebyshev.psi n - Chebyshev.theta n := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
  have hset : Finset.range (n+1) = insert 0 (Finset.Ioc 0 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]
    omega
  rw [hset, Finset.sum_insert Finset.left_notMem_Ioc]
  simp only [Nat.not_prime_zero, ite_false, ArithmeticFunction.map_zero, zero_add]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : k.Prime
  · simp only [h, ite_true, not_true_eq_false, ite_false]
  · simp only [h, ite_false, not_false_eq_true, ite_true]

theorem exceptional_class_bound {d a m : ℕ} (hm : 1 ≤ m)
    (hex : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m ∧ p % d = a) :
    ∑ j ∈ (Finset.range (m+1)).filter (fun j => j % d = a),
        ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (m-j) ≤
      2 * (Chebyshev.psi m - Chebyshev.theta m) * Real.log m := by
  have hl : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have hlog (k : ℕ) (hk : k ≤ m) : ArithmeticFunction.vonMangoldt k ≤ Real.log m := by
    rcases Nat.eq_zero_or_pos k with rfl | hk₀
    · rw [ArithmeticFunction.map_zero]
      exact hl
    · exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast hk₀) (by exact_mod_cast hk))
  have hnn (k : ℕ) : 0 ≤ (if k.Prime then (0:ℝ) else ArithmeticFunction.vonMangoldt k) := by
    split_ifs
    · exact le_rfl
    · exact ArithmeticFunction.vonMangoldt_nonneg
  have hpoint (k : ℕ) (hk : k ∈ (Finset.range (m+1)).filter (fun j => j % d = a)) :
      ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (m-k) ≤
        (if k.Prime then (0:ℝ) else ArithmeticFunction.vonMangoldt k) * Real.log m +
          (if (m-k).Prime then (0:ℝ) else ArithmeticFunction.vonMangoldt (m-k)) * Real.log m := by
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
    have hkm := Nat.le_of_lt_succ (Finset.mem_range.mp hk1)
    by_cases hp : k.Prime
    · have hq : ¬(m-k).Prime := fun h => hex ⟨k, m-k, hp, h, by omega, hk2⟩
      rw [ite_eq_left hp, ite_eq_right hq, zero_mul, zero_add, mul_comm (ArithmeticFunction.vonMangoldt k)]
      exact mul_le_mul_of_nonneg_left (hlog k hkm) ArithmeticFunction.vonMangoldt_nonneg
    · rw [ite_eq_right hp]
      exact (mul_le_mul_of_nonneg_left (hlog (m-k) (Nat.sub_le _ _))
        ArithmeticFunction.vonMangoldt_nonneg).trans
          (le_add_of_nonneg_right (mul_nonneg (hnn _) hl))
  have href : (∑ k ∈ Finset.range (m+1),
      (if (m-k).Prime then (0:ℝ) else ArithmeticFunction.vonMangoldt (m-k))) =
        ∑ k ∈ Finset.range (m+1), (if k.Prime then (0:ℝ) else ArithmeticFunction.vonMangoldt k) := by
    have h := Finset.sum_range_reflect
      (fun k : ℕ => if k.Prime then (0:ℝ) else ArithmeticFunction.vonMangoldt k) (m+1)
    simpa only [Nat.add_sub_cancel] using h
  calc
    _ ≤ ∑ k ∈ (Finset.range (m+1)).filter (fun j => j % d = a),
          ((if k.Prime then (0:ℝ) else ArithmeticFunction.vonMangoldt k) * Real.log m +
            (if (m-k).Prime then (0:ℝ) else ArithmeticFunction.vonMangoldt (m-k)) * Real.log m) :=
        Finset.sum_le_sum hpoint
    _ ≤ ∑ k ∈ Finset.range (m+1),
          ((if k.Prime then (0:ℝ) else ArithmeticFunction.vonMangoldt k) * Real.log m +
            (if (m-k).Prime then (0:ℝ) else ArithmeticFunction.vonMangoldt (m-k)) * Real.log m) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun k _ _ => add_nonneg (mul_nonneg (hnn _) hl) (mul_nonneg (hnn _) hl))
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, href,
        exceptional_class_bound_aux1]
      ring

theorem exceptional_coefficient_bound {ε : ℝ} (he : 0 < ε) : ∃ C : ℝ, 0 < C ∧
    ∀ (X : ℝ) (d a m : ℕ), 1 ≤ X → 1 ≤ m → (m:ℝ) ≤ X →
      (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m ∧ p % d = a) →
      ‖fourierCoeff (fun t => classSeries X d a t * primeSeries X t) (m : ℤ)‖ ≤ C * X^(1/2+ε) := by
  obtain ⟨K, hK⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hA : (0:ℝ) < max K 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨2 * max K 1 / ε, div_pos (mul_pos two_pos hA) he, ?_⟩
  intro X d a m hX hm hmX hex
  have hX0 : (0:ℝ) < X := lt_of_lt_of_le zero_lt_one hX
  have hm1 : (1:ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hS := exceptional_class_bound hm hex
  have hS0 : 0 ≤ ∑ j ∈ (Finset.range (m+1)).filter (fun j => j % d = a),
      ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (m-j) :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  have hexp : Real.exp (-(m:ℝ)/X) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hX0.le)
  have hE0 : 0 ≤ Real.exp (-(m:ℝ)/X) *
      ∑ j ∈ (Finset.range (m+1)).filter (fun j => j % d = a),
        ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (m-j) :=
    mul_nonneg (Real.exp_pos _).le hS0
  have hlogm : Real.log m ≤ X^ε/ε :=
    (Real.log_le_log (by linarith) hmX).trans (Real.log_le_rpow_div hX0.le he)
  have hlog0 : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hpsi : Chebyshev.psi m - Chebyshev.theta m ≤ max K 1 * X^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (hK m).trans (mul_le_mul (le_max_left K 1) (Real.sqrt_le_sqrt hmX)
      (Real.sqrt_nonneg _) hA.le)
  rw [class_product_coefficient hX, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hE0,
    Real.rpow_add hX0]
  calc _ ≤ 1 * (2 * (Chebyshev.psi m - Chebyshev.theta m) * Real.log m) :=
        mul_le_mul hexp hS hS0 zero_le_one
    _ ≤ 1 * (2 * (max K 1 * X^(1/2:ℝ)) * (X^ε/ε)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hpsi zero_le_two) hlogm
          hlog0 (mul_nonneg zero_le_two (mul_nonneg hA.le (Real.rpow_nonneg hX0.le _))))
          zero_le_one
    _ = 2 * max K 1 / ε * (X^(1/2:ℝ) * X^ε) := by ring

/-! ### Hoelder inequality and the passage from coefficient sums to integrals -/

theorem cauchy_schwarz_sq {u v : AddCircle (1:ℝ) → ℝ} (hu : MemLp u 2 haarAddCircle)
    (hv : MemLp v 2 haarAddCircle) :
    (∫ x, u x * v x ∂haarAddCircle)^2 ≤
      (∫ x, (u x)^2 ∂haarAddCircle) * ∫ x, (v x)^2 ∂haarAddCircle := by
  have h1 : Integrable (fun x => (u x)^2) haarAddCircle := hu.integrable_sq
  have h2 : Integrable (fun x => (v x)^2) haarAddCircle := hv.integrable_sq
  have h3 : Integrable (fun x => u x * v x) haarAddCircle := hu.integrable_mul hv
  have key : ∀ t : ℝ, 0 ≤ (∫ x, (u x)^2 ∂haarAddCircle) * (t * t) +
      (-(2 * ∫ x, u x * v x ∂haarAddCircle)) * t + ∫ x, (v x)^2 ∂haarAddCircle := by
    intro t
    have h6 : Integrable (fun x => t * t * (u x)^2) haarAddCircle := h1.const_mul (t*t)
    have h7 : Integrable (fun x => 2 * t * (u x * v x)) haarAddCircle := h3.const_mul (2*t)
    have h8 : Integrable (fun x => t * t * (u x)^2 - 2 * t * (u x * v x)) haarAddCircle :=
      h6.sub h7
    have h4 : (∫ x, (t * t * (u x)^2 - 2 * t * (u x * v x) + (v x)^2) ∂haarAddCircle) =
        (∫ x, (u x)^2 ∂haarAddCircle) * (t * t) +
          (-(2 * ∫ x, u x * v x ∂haarAddCircle)) * t + ∫ x, (v x)^2 ∂haarAddCircle := by
      rw [integral_add h8 h2, integral_sub h6 h7, integral_const_mul, integral_const_mul]
      ring
    rw [← h4]
    refine integral_nonneg (fun x => ?_)
    show 0 ≤ t * t * (u x)^2 - 2 * t * (u x * v x) + (v x)^2
    nlinarith [sq_nonneg (t * u x - v x)]
  have h5 := discrim_le_zero key
  unfold discrim at h5
  nlinarith [h5]

theorem holder_three_aux1 {u w : AddCircle (1:ℝ) → ℝ} (hu : MemLp u 2 haarAddCircle)
    (hw : Continuous w) : MemLp (fun x => u x * w x) 2 haarAddCircle := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  refine MemLp.of_le_mul (c := M) hu (hu.aestronglyMeasurable.mul hw.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  calc ‖u x * w x‖ = ‖w x‖ * ‖u x‖ := (norm_mul _ _).trans (mul_comm _ _)
    _ ≤ M * ‖u x‖ := mul_le_mul_of_nonneg_right (hM x (Set.mem_univ x)) (norm_nonneg _)

theorem holder_three_aux2 {I A B C P R T S : ℝ} (h1 : I^2 ≤ B*P) (h2 : P^2 ≤ A*R) (hR : 0 ≤ R)
    (h3 : R ≤ S*T) (h4 : T^2 ≤ A*C) : I^8 ≤ S^2 * A^3 * B^4 * C := by
  have k1 : (I^2)^4 ≤ (B*P)^4 := pow_le_pow_left₀ (sq_nonneg _) h1 4
  have k2 : (P^2)^2 ≤ (A*R)^2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
  have k3 : R^2 ≤ (S*T)^2 := pow_le_pow_left₀ hR h3 2
  calc I^8 = (I^2)^4 := by ring
    _ ≤ (B*P)^4 := k1
    _ = B^4 * (P^2)^2 := by ring
    _ ≤ B^4 * (A*R)^2 := mul_le_mul_of_nonneg_left k2 (by positivity)
    _ = B^4 * A^2 * R^2 := by ring
    _ ≤ B^4 * A^2 * (S*T)^2 := mul_le_mul_of_nonneg_left k3 (by positivity)
    _ = B^4 * A^2 * S^2 * T^2 := by ring
    _ ≤ B^4 * A^2 * S^2 * (A*C) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = S^2 * A^3 * B^4 * C := by ring

theorem holder_three {f g h : AddCircle (1:ℝ) → ℂ} {S : ℝ}
    (hf : MemLp f 2 haarAddCircle) (hg : MemLp g 2 haarAddCircle) (hh : Continuous h)
    (hS : ∀ x, ‖f x‖ ≤ S) :
    (∫ x, ‖f x‖ * ‖g x‖ * ‖h x‖ ∂haarAddCircle)^8 ≤
      S^2 * (∫ x, ‖f x‖^2 ∂haarAddCircle)^3 * (∫ x, ‖g x‖^2 ∂haarAddCircle)^4 *
        ∫ x, ‖h x‖^8 ∂haarAddCircle := by
  have ha : MemLp (fun x => ‖f x‖) 2 haarAddCircle := hf.norm
  have hb : MemLp (fun x => ‖g x‖) 2 haarAddCircle := hg.norm
  have hc : MemLp (fun x => ‖h x‖^4) 2 haarAddCircle :=
    (hh.norm.pow 4).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : (∫ x, ‖g x‖ * (‖f x‖ * ‖h x‖) ∂haarAddCircle)^2 ≤
      (∫ x, ‖g x‖^2 ∂haarAddCircle) * ∫ x, (‖f x‖ * ‖h x‖)^2 ∂haarAddCircle :=
    cauchy_schwarz_sq hb (holder_three_aux1 ha hh.norm)
  have h2 : (∫ x, ‖f x‖ * (‖f x‖ * ‖h x‖^2) ∂haarAddCircle)^2 ≤
      (∫ x, ‖f x‖^2 ∂haarAddCircle) * ∫ x, (‖f x‖ * ‖h x‖^2)^2 ∂haarAddCircle :=
    cauchy_schwarz_sq ha (holder_three_aux1 ha (hh.norm.pow 2))
  have h4 : (∫ x, ‖f x‖ * ‖h x‖^4 ∂haarAddCircle)^2 ≤
      (∫ x, ‖f x‖^2 ∂haarAddCircle) * ∫ x, (‖h x‖^4)^2 ∂haarAddCircle :=
    cauchy_schwarz_sq ha hc
  have hi : Integrable (fun x => S * (‖f x‖ * ‖h x‖^4)) haarAddCircle :=
    ((holder_three_aux1 ha (hh.norm.pow 4)).integrable one_le_two).const_mul S
  have h3 : (∫ x, (‖f x‖ * ‖h x‖^2)^2 ∂haarAddCircle) ≤
      S * ∫ x, ‖f x‖ * ‖h x‖^4 ∂haarAddCircle := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) hi (ae_of_all _ fun x => ?_)
    have h0 : 0 ≤ ‖f x‖ * ‖h x‖^4 := by positivity
    calc (‖f x‖ * ‖h x‖^2)^2 = ‖f x‖ * (‖f x‖ * ‖h x‖^4) := by ring
      _ ≤ S * (‖f x‖ * ‖h x‖^4) := mul_le_mul_of_nonneg_right (hS x) h0
  have hR : 0 ≤ ∫ x, (‖f x‖ * ‖h x‖^2)^2 ∂haarAddCircle :=
    integral_nonneg fun x => sq_nonneg _
  have e1 : (∫ x, ‖g x‖ * (‖f x‖ * ‖h x‖) ∂haarAddCircle) =
      ∫ x, ‖f x‖ * ‖g x‖ * ‖h x‖ ∂haarAddCircle := by
    congr 1 with x
    ring
  have e2 : (∫ x, ‖f x‖ * (‖f x‖ * ‖h x‖^2) ∂haarAddCircle) =
      ∫ x, (‖f x‖ * ‖h x‖)^2 ∂haarAddCircle := by
    congr 1 with x
    ring
  have e4 : (∫ x, (‖h x‖^4)^2 ∂haarAddCircle) = ∫ x, ‖h x‖^8 ∂haarAddCircle := by
    congr 1 with x
    ring
  rw [e1] at h1
  rw [e2] at h2
  rw [e4] at h4
  exact holder_three_aux2 h1 h2 hR h3 h4

theorem sum_fourierCoeff (A : Finset ℕ) (μ : ℕ → ℕ) (G : AddCircle (1:ℝ) → ℂ)
    (hG : Integrable G haarAddCircle) :
    ∑ n ∈ A, fourierCoeff G (μ n : ℤ) = ∫ x, kernel A μ x * G x ∂haarAddCircle := by
  have h := integral_finsetSum A (fun n _ => hG.fourier_smul (-(μ n : ℤ)))
  have h2 : ∀ x, ∑ n ∈ A, fourier (-(μ n : ℤ)) x • G x = kernel A μ x * G x := by
    intro x
    unfold kernel
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun n _ => rfl)
  exact h.symm.trans (integral_congr_ae (Filter.Eventually.of_forall h2))

theorem kernel_moment (A : Finset ℕ) (ν : ℕ → ℤ) :
    (∫ x : AddCircle (1:ℝ), ‖∑ n ∈ A, fourier (-(ν n)) x‖^8 ∂haarAddCircle) =
      ∫ t in Set.Icc (0:ℝ) 1, ‖∑ n ∈ A, Complex.exp (((-(ν n) : ℤ) : ℂ) *
        (2 * (Real.pi:ℂ) * Complex.I) * (t : ℂ))‖^8 := by
  have hv : (haarAddCircle : Measure (AddCircle (1:ℝ))) = volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have hp := AddCircle.integral_preimage 1 0
    (fun x : AddCircle (1:ℝ) => ‖∑ n ∈ A, fourier (-(ν n)) x‖^8)
  rw [zero_add] at hp
  rw [hv, ← hp, setIntegral_congr_set
    (MeasureTheory.Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := (0:ℝ)) (b := 1))]
  refine setIntegral_congr_fun measurableSet_Icc (fun t _ => ?_)
  have hs : (∑ n ∈ A, fourier (-(ν n)) (t : AddCircle (1:ℝ))) =
      ∑ n ∈ A, Complex.exp (((-(ν n) : ℤ) : ℂ) * (2 * (Real.pi:ℂ) * Complex.I) * (t : ℂ)) := by
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [fourier_coe_apply, Complex.ofReal_one]
    congr 1
    ring
  exact congrArg (fun z : ℂ => ‖z‖^8) hs

/-! ### The class series on the major arcs -/

theorem zero_or_unit_arc_bound_aux1 {q : ℕ} [NeZero q] (G : ZMod q → ℂ) (w : ℕ → ℂ) (z : ℂ) (B : ℝ)
    (hw : Summable (fun n => ‖w n‖)) (hG : ∀ u, G u = 0 ∨ ‖G u‖ = 1)
    (H : ∀ g : ZMod q → ℂ, (∀ u, ‖g u‖ = 1) →
      ‖(∑' n : ℕ, g (n : ZMod q) * w n) -
        charCoefficient (fun u : (ZMod q)ˣ => g (u : ZMod q)) 1 * z‖ ≤ B) :
    ‖(∑' n : ℕ, G (n : ZMod q) * w n) -
      charCoefficient (fun u : (ZMod q)ˣ => G (u : ZMod q)) 1 * z‖ ≤ B := by
  obtain ⟨g₁, g₂, h₁, h₂, hG2⟩ : ∃ g₁ g₂ : ZMod q → ℂ, (∀ u, ‖g₁ u‖ = 1) ∧
      (∀ u, ‖g₂ u‖ = 1) ∧ ∀ u, G u = (g₁ u + g₂ u)/2 := by
    classical
    refine ⟨fun u => if G u = 0 then 1 else G u, fun u => if G u = 0 then -1 else G u, ?_, ?_, ?_⟩
    · intro u
      show ‖(if G u = 0 then (1:ℂ) else G u)‖ = 1
      split_ifs with h
      · exact norm_one
      · exact (hG u).resolve_left h
    · intro u
      show ‖(if G u = 0 then (-1:ℂ) else G u)‖ = 1
      split_ifs with h
      · rw [norm_neg, norm_one]
      · exact (hG u).resolve_left h
    · intro u
      show G u = ((if G u = 0 then (1:ℂ) else G u) + (if G u = 0 then (-1:ℂ) else G u))/2
      split_ifs with h
      · rw [h]; ring
      · ring
  have hs : ∀ g : ZMod q → ℂ, (∀ u, ‖g u‖ = 1) →
      Summable (fun n : ℕ => g (n : ZMod q) * w n) := by
    intro g hg
    refine Summable.of_norm_bounded hw (fun n => le_of_eq ?_)
    rw [norm_mul, hg, one_mul]
  have hT : (∑' n : ℕ, G (n : ZMod q) * w n) =
      ((∑' n : ℕ, g₁ (n : ZMod q) * w n) + ∑' n : ℕ, g₂ (n : ZMod q) * w n)/2 := by
    rw [← (hs g₁ h₁).tsum_add (hs g₂ h₂), ← tsum_div_const]
    refine tsum_congr fun n => ?_
    rw [hG2]; ring
  have hc : charCoefficient (fun u : (ZMod q)ˣ => G (u : ZMod q)) 1 =
      (charCoefficient (fun u : (ZMod q)ˣ => g₁ (u : ZMod q)) 1 +
        charCoefficient (fun u : (ZMod q)ˣ => g₂ (u : ZMod q)) 1)/2 := by
    unfold charCoefficient
    beta_reduce
    rw [← add_div, div_right_comm]
    congr 1
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hG2]; ring
  have B₁ := H g₁ h₁
  have B₂ := H g₂ h₂
  rw [hT, hc]
  generalize (∑' n : ℕ, g₁ (n : ZMod q) * w n) = A₁ at B₁ ⊢
  generalize (∑' n : ℕ, g₂ (n : ZMod q) * w n) = A₂ at B₂ ⊢
  generalize charCoefficient (fun u : (ZMod q)ˣ => g₁ (u : ZMod q)) 1 = c₁ at B₁ ⊢
  generalize charCoefficient (fun u : (ZMod q)ˣ => g₂ (u : ZMod q)) 1 = c₂ at B₂ ⊢
  have e : (A₁ + A₂)/2 - (c₁ + c₂)/2 * z = ((A₁ - c₁*z) + (A₂ - c₂*z))/2 := by ring
  rw [e, norm_div, Complex.norm_two]
  have h3 := norm_add_le (A₁ - c₁*z) (A₂ - c₂*z)
  linarith

theorem zero_or_unit_arc_bound {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧
    ∀ {X : ℝ} {q : ℕ} [NeZero q] {b : ℝ}, 256 ≤ X → (q:ℝ) ≤ Real.sqrt X →
      |b| ≤ (2/Real.sqrt X)/q → ∀ G : ZMod q → ℂ, (∀ u, G u = 0 ∨ ‖G u‖ = 1) →
      ‖(∑' n : ℕ, G (n : ZMod q) *
          arcDampedWeight (((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(b:ℂ)*Complex.I) n) -
        charCoefficient (fun u : (ZMod q)ˣ => G (u : ZMod q)) 1 *
          (((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(b:ℂ)*Complex.I)⁻¹‖ ≤ C * X^(3/4+η) := by
  obtain ⟨C,hC,H⟩ := additive_dirichlet_arc_bound LFunction_eq_zero_re hη
  refine ⟨C,hC,?_⟩
  intro X q _ b hX hq hb G hG
  have hw : Summable (fun n : ℕ =>
      ‖arcDampedWeight (((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(b:ℂ)*Complex.I) n‖) :=
    (mangoldtWeight_summable (by linarith)).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => le_of_eq (norm_arcDampedWeight X b n))
  refine zero_or_unit_arc_bound_aux1 G _ _ _ hw hG (fun g hg => ?_)
  have h := H hX hq hb g hg
  exact h

theorem class_series_on_arc_aux1 (d q c n : ℕ) (hq : 0 < q) :
    Complex.exp (2*Real.pi*Complex.I*c*((n % (q*d) : ℕ) : ℂ)/q) =
      Complex.exp (2*Real.pi*Complex.I*c*(n:ℂ)/q) := by
  have hq' : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have h : ((q*d*(n/(q*d)) + n % (q*d) : ℕ) : ℂ) = (n:ℂ) := by rw [Nat.div_add_mod]
  have h2 : 2*Real.pi*Complex.I*c*(n:ℂ)/q =
      2*Real.pi*Complex.I*c*((n % (q*d) : ℕ) : ℂ)/q +
        ((c*d*(n/(q*d)) : ℕ) : ℂ) * (2*Real.pi*Complex.I) := by
    rw [← h, div_eq_iff hq', add_mul, div_mul_cancel₀ _ hq']
    push_cast
    ring
  rw [h2, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem class_series_on_arc_aux2 (X b : ℝ) (q c n : ℕ) :
    mangoldtWeight X n * fourier (n:ℤ) ((b + arcCenter (q,c) : ℝ) : AddCircle (1:ℝ)) =
      Complex.exp (2*Real.pi*Complex.I*c*(n:ℂ)/q) *
        arcDampedWeight (((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(b:ℂ)*Complex.I) n := by
  rw [arcDampedWeight, mangoldtWeight, arcCenter, fourier_coe_apply, Complex.ofReal_mul,
    Complex.ofReal_exp, mul_assoc ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ),
    mul_left_comm (Complex.exp _) ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ),
    ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem class_series_on_arc (X b : ℝ) (d a q c : ℕ) (hq : 0 < q) (hd : 0 < d) :
    classSeries X d a ((b + arcCenter (q,c) : ℝ) : AddCircle (1:ℝ)) =
      ∑' n : ℕ, classPhase d a q c (n : ZMod (q*d)) *
        arcDampedWeight (((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(b:ℂ)*Complex.I) n := by
  unfold classSeries positiveFrequencySeries
  apply tsum_congr
  intro n
  have hv : ((n : ZMod (q*d))).val = n % (q*d) := ZMod.val_natCast (q*d) n
  have hm : (n % (q*d)) % d = n % d := Nat.mod_mod_of_dvd n (dvd_mul_left d q)
  unfold classWeight classPhase
  rw [hv, hm]
  by_cases h : n % d = a
  · rw [ite_eq_left h, ite_eq_left h, class_series_on_arc_aux1 d q c n hq]
    exact class_series_on_arc_aux2 X b q c n
  · rw [ite_eq_right h, ite_eq_right h, zero_mul, zero_mul]

theorem classPhase_coefficient (d a q c : ℕ) [NeZero (q*d)] :
    charCoefficient (fun u : (ZMod (q*d))ˣ => classPhase d a q c (u : ZMod (q*d))) 1 =
      twistAmp d a q c := by
  unfold charCoefficient twistAmp
  congr 1
  rw [← Finset.filter_filter, Finset.sum_filter]
  apply Finset.sum_bij (fun (u : (ZMod (q*d))ˣ) _ => (u : ZMod (q*d)).val)
  · intro u _
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩
  · intro u _ v _ h
    exact Units.ext (ZMod.val_injective _ h)
  · intro n hn
    obtain ⟨hn, hc⟩ := Finset.mem_filter.mp hn
    exact ⟨ZMod.unitOfCoprime n hc, Finset.mem_univ _, by
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)]⟩
  · intro u _
    rw [MulChar.one_apply_coe, map_one, mul_one]
    rfl

theorem class_arc_error {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧
    ∀ (X : ℝ) (d a : ℕ) (i : ℕ × ℕ) (b : ℝ), 256 ≤ X → 0 < d → 0 < i.1 →
      ((i.1*d : ℕ) : ℝ) ≤ Real.sqrt X → |b| ≤ (2/Real.sqrt X)/((i.1*d : ℕ) : ℝ) →
      ‖classSeries X d a ((b + arcCenter i : ℝ) : AddCircle (1:ℝ)) -
        twistAmp d a i.1 i.2 / (((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(b:ℂ)*Complex.I)‖ ≤ C * X^(3/4+η) := by
  obtain ⟨C, hC, h⟩ := zero_or_unit_arc_bound hη
  refine ⟨C, hC, ?_⟩
  intro X d a i b hX hd hq hN hb
  have : NeZero (i.1*d) := ⟨(Nat.mul_pos hq hd).ne'⟩
  have hG : ∀ u : ZMod (i.1*d), classPhase d a i.1 i.2 u = 0 ∨ ‖classPhase d a i.1 i.2 u‖ = 1 := by
    intro u
    unfold classPhase
    split_ifs
    · right
      have e : (2*Real.pi*Complex.I*i.2*u.val/i.1 : ℂ) =
          ((2*Real.pi*i.2*u.val/i.1 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [e, Complex.norm_exp_ofReal_mul_I]
    · left; rfl
  have h1 := h (X := X) (q := i.1*d) (b := b) hX hN hb (classPhase d a i.1 i.2) hG
  have h2 := class_series_on_arc X b d a i.1 i.2 hq hd
  rw [← h2, classPhase_coefficient, ← div_eq_mul_inv] at h1
  exact h1

theorem class_model_pointwise_aux1 {X s Q q d : ℝ} (hs : 0 < s) (hss : s*s = X) (hq : 0 < q)
    (hd : 0 < d) (hQd : Q*d ≤ s) : Q/(q*X) ≤ (2/s)/(q*d) := by
  subst hss
  rw [div_div, div_le_div_iff₀ (mul_pos hq (mul_pos hs hs)) (mul_pos hs (mul_pos hq hd))]
  nlinarith [mul_nonneg (mul_nonneg hq.le hs.le) (sub_nonneg.2 (hQd.trans (by linarith : s ≤ 2*s)))]

theorem class_model_pointwise {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧
    ∀ (X : ℝ) (M Q d a : ℕ), Cutoffs X M Q → 0 < d → (Q:ℝ)*d ≤ Real.sqrt X →
      ∀ x : AddCircle (1:ℝ),
        ‖classSeries X d a x * arcMain X Q x - twistModel X Q d a x‖ ≤
          C * X^(3/4+η) * ‖arcMask X Q x‖ * ‖arcMain X Q x‖ := by
  obtain ⟨C, hC, hE⟩ := class_arc_error hη
  refine ⟨C, hC, ?_⟩
  intro X M Q d a hc hd hQd x
  obtain ⟨hX256, -, -, -, hsmall, -, -, -, -, -⟩ := hc
  have hX : (0:ℝ) < X := by linarith
  have hQ0 : (0:ℝ) ≤ (Q:ℝ) := Nat.cast_nonneg Q
  by_cases h : ∃ i ∈ majorArcIndices Q, |arcCoordinate i x| ≤ arcWidth X Q i.1
  · obtain ⟨i, hi, hh⟩ := h
    obtain ⟨hq, hqQ, -, -⟩ := mem_majorArcIndices.mp hi
    have hs : 0 < Real.sqrt X := Real.sqrt_pos.2 hX
    have hq' : (0:ℝ) < (i.1:ℝ) := by exact_mod_cast hq
    have hd' : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
    have hqQ' : (i.1:ℝ) ≤ (Q:ℝ) := by exact_mod_cast hqQ
    have hcast : ((i.1*d : ℕ) : ℝ) = (i.1:ℝ)*(d:ℝ) := Nat.cast_mul _ _
    have h1 : ((i.1*d : ℕ) : ℝ) ≤ Real.sqrt X := by
      rw [hcast]
      exact (mul_le_mul_of_nonneg_right hqQ' hd'.le).trans hQd
    have h2 : arcWidth X Q i.1 ≤ (2/Real.sqrt X)/((i.1*d : ℕ) : ℝ) := by
      rw [hcast]
      exact class_model_pointwise_aux1 hs (Real.mul_self_sqrt hX.le) hq' hd' hQd
    have hE' := hE X d a i (arcCoordinate i x) hX256 hd hq h1 (hh.trans h2)
    rw [lift_arcCoordinate] at hE'
    have hV : arcMain X Q x = majorProfile X i.1 (arcCoordinate i x) :=
      arcModel_eq_of_mem (majorProfile X) hX hQ0 hsmall x hi hh
    have hK : arcMask X Q x = 1 :=
      arcModel_eq_of_mem (fun _ _ => (1:ℂ)) hX hQ0 hsmall x hi hh
    rw [twistModel_eq_of_mem d a hX hsmall x hi hh, hV, hK, ← sub_mul, norm_mul, norm_one,
      mul_one]
    exact mul_le_mul_of_nonneg_right hE' (norm_nonneg _)
  · have h' : ∀ i ∈ majorArcIndices Q, arcWidth X Q i.1 < |arcCoordinate i x| :=
      fun i hi => not_le.mp (fun hh => h ⟨i, hi, hh⟩)
    have hV : arcMain X Q x = 0 := arcModel_eq_zero_of_not_mem (majorProfile X) x h'
    rw [hV, twistModel_eq_zero_of_not_mem d a x h']
    simp only [mul_zero, sub_zero, norm_zero, le_refl]

/-! ### The error between the coefficient sums -/

theorem twistModel_memLp {X : ℝ} (hX : 0 < X) (Q d a : ℕ) (p : ENNReal) :
    MemLp (twistModel X Q d a) p haarAddCircle := by
  refine memLp_finsetSum (majorArcIndices Q) (f := twistTerm X Q d a) (fun i _ => ?_)
  have hd : Continuous (fun b : ℝ => ((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(b:ℂ)*Complex.I) :=
    continuous_const.sub ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  have hn : Continuous (fun _ : ℝ => twistAmp d a i.1 i.2) := continuous_const
  have hW : Continuous (fun b : ℝ => twistAmp d a i.1 i.2 /
      (((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(b:ℂ)*Complex.I) * majorProfile X i.1 b) :=
    (hn.div hd (phase_den_ne hX)).mul (majorProfile_continuous hX i.1)
  exact arcTerm_memLp X (Q:ℝ) (fun _ b => twistAmp d a i.1 i.2 /
      (((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(b:ℂ)*Complex.I) * majorProfile X i.1 b) i hW p

theorem error_integral_bound {X : ℝ} {M Q : ℕ} (hc : Cutoffs X M Q) (d a : ℕ) {S : ℝ}
    (hS : ∀ x : AddCircle (1:ℝ), ‖classSeries X d a x * arcMain X Q x - twistModel X Q d a x‖ ≤
      S * ‖arcMask X Q x‖ * ‖arcMain X Q x‖) (A : Finset ℕ) (μ : ℕ → ℕ) :
    ‖∑ n ∈ A, fourierCoeff (twistModel X Q d a) (μ n : ℤ) -
        ∑ n ∈ A, fourierCoeff (fun t => classSeries X d a t * primeSeries X t) (μ n : ℤ)‖ ≤
      (∫ x, ‖primeSeries X x - arcMain X Q x‖ * ‖classSeries X d a x‖ * ‖kernel A μ x‖
        ∂haarAddCircle) +
      ∫ x, ‖(S:ℂ) * arcMask X Q x‖ * ‖arcMain X Q x‖ * ‖kernel A μ x‖ ∂haarAddCircle := by
  have hX : (256:ℝ) ≤ X := hc.1
  have hX0 : (0:ℝ) < X := by linarith
  have hX1 : (1:ℝ) ≤ X := by linarith
  have hF : Continuous (primeSeries X) := primeSeries_continuous hX1
  have hFa : Continuous (classSeries X d a) := classSeries_continuous hX1 d a
  have hK : Continuous (kernel A μ) := kernel_continuous A μ
  have hKt : MemLp (kernel A μ) ⊤ haarAddCircle := memLp_of_continuous hK ⊤
  have hT : Integrable (twistModel X Q d a) haarAddCircle :=
    memLp_one_iff_integrable.mp (twistModel_memLp hX0 Q d a 1)
  have hP : Integrable (fun t => classSeries X d a t * primeSeries X t) haarAddCircle :=
    memLp_one_iff_integrable.mp (memLp_of_continuous (hFa.mul hF) 1)
  have hV : Integrable (arcMain X Q) haarAddCircle :=
    memLp_one_iff_integrable.mp (arcMain_memLp hX0 Q 1)
  have hKT : Integrable (fun x => kernel A μ x * twistModel X Q d a x) haarAddCircle :=
    hT.mul_of_top_right hKt
  have hKP : Integrable (fun x => kernel A μ x * (classSeries X d a x * primeSeries X x))
      haarAddCircle :=
    memLp_one_iff_integrable.mp (memLp_of_continuous (hK.mul (hFa.mul hF)) 1)
  have hD : Integrable (fun x => primeSeries X x - arcMain X Q x) haarAddCircle :=
    (memLp_one_iff_integrable.mp (memLp_of_continuous hF 1)).sub hV
  have h1 : Integrable (fun x => ‖primeSeries X x - arcMain X Q x‖ * ‖classSeries X d a x‖ *
      ‖kernel A μ x‖) haarAddCircle := by
    have h := ((hD.mul_of_top_left (memLp_of_continuous hFa ⊤)).mul_of_top_left hKt).norm
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    show ‖(primeSeries X x - arcMain X Q x) * classSeries X d a x * kernel A μ x‖ =
      ‖primeSeries X x - arcMain X Q x‖ * ‖classSeries X d a x‖ * ‖kernel A μ x‖
    rw [norm_mul, norm_mul]
  have h2 : Integrable (fun x => ‖(S:ℂ) * arcMask X Q x‖ * ‖arcMain X Q x‖ * ‖kernel A μ x‖)
      haarAddCircle := by
    have h := ((hV.mul_of_top_right ((arcMask_memLp X Q ⊤).const_mul (S:ℂ))).mul_of_top_left
      hKt).norm
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    show ‖(S:ℂ) * arcMask X Q x * arcMain X Q x * kernel A μ x‖ =
      ‖(S:ℂ) * arcMask X Q x‖ * ‖arcMain X Q x‖ * ‖kernel A μ x‖
    rw [norm_mul, norm_mul]
  have hpt : ∀ x, ‖kernel A μ x * twistModel X Q d a x -
      kernel A μ x * (classSeries X d a x * primeSeries X x)‖ ≤
      ‖primeSeries X x - arcMain X Q x‖ * ‖classSeries X d a x‖ * ‖kernel A μ x‖ +
        ‖(S:ℂ) * arcMask X Q x‖ * ‖arcMain X Q x‖ * ‖kernel A μ x‖ := by
    intro x
    have e : kernel A μ x * twistModel X Q d a x -
        kernel A μ x * (classSeries X d a x * primeSeries X x) =
        -((primeSeries X x - arcMain X Q x) * classSeries X d a x * kernel A μ x +
          (classSeries X d a x * arcMain X Q x - twistModel X Q d a x) * kernel A μ x) := by
      ring
    have e1 : ‖(primeSeries X x - arcMain X Q x) * classSeries X d a x * kernel A μ x‖ =
        ‖primeSeries X x - arcMain X Q x‖ * ‖classSeries X d a x‖ * ‖kernel A μ x‖ := by
      rw [norm_mul, norm_mul]
    have e2 : ‖(classSeries X d a x * arcMain X Q x - twistModel X Q d a x) * kernel A μ x‖ =
        ‖classSeries X d a x * arcMain X Q x - twistModel X Q d a x‖ * ‖kernel A μ x‖ :=
      norm_mul _ _
    have e3 : ‖(S:ℂ) * arcMask X Q x‖ = |S| * ‖arcMask X Q x‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [e, norm_neg]
    refine (norm_add_le _ _).trans (add_le_add e1.le ?_)
    rw [e2, e3]
    exact mul_le_mul_of_nonneg_right ((hS x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self S) (norm_nonneg _)) (norm_nonneg _)))
      (norm_nonneg _)
  rw [sum_fourierCoeff A μ _ hT, sum_fourierCoeff A μ _ hP, ← integral_sub hKT hKP]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_add h1 h2]
  exact integral_mono (hKT.sub hKP).norm (h1.add h2) hpt

theorem error_eighth_power_aux1 {X ε : ℝ} (hX : 1 ≤ X) (he : 0 < ε) :
    (X^(3/4+ε/12))^2 * (X^(1+ε/12))^3 * (X^(1+ε/12))^4 ≤ X^(17/2+ε) ∧
    (X^(3/4+ε/12))^8 * (X^(-(1/2):ℝ))^3 * (X^(1+ε/12))^4 ≤ X^(17/2+ε) := by
  have h0 : 0 < X := by linarith
  constructor
  · rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h0.le,
      ← Real.rpow_mul h0.le, ← Real.rpow_mul h0.le, ← Real.rpow_add h0, ← Real.rpow_add h0]
    apply Real.rpow_le_rpow_of_exponent_le hX
    push_cast
    linarith
  · rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h0.le,
      ← Real.rpow_mul h0.le, ← Real.rpow_mul h0.le, ← Real.rpow_add h0, ← Real.rpow_add h0]
    apply Real.rpow_le_rpow_of_exponent_le hX
    push_cast
    linarith

theorem error_eighth_power_aux2 {n I1 I2 J D G W Mk Cs Ce Cf Cp p e m Y : ℝ}
    (hn : n ≤ I1 + I2) (hn0 : 0 ≤ n) (hI1 : 0 ≤ I1) (hI2 : 0 ≤ I2) (hJ : 0 ≤ J)
    (hD0 : 0 ≤ D) (hG0 : 0 ≤ G) (hW0 : 0 ≤ W) (hMk0 : 0 ≤ Mk)
    (hCs : 0 < Cs) (hCe : 0 < Ce) (hCf : 0 < Cf) (hCp : 0 < Cp) (hp : 0 < p) (he : 0 < e)
    (hm : 0 < m)
    (h1 : I1^8 ≤ (Cs*p)^2 * D^3 * G^4 * J)
    (h2 : I2^8 ≤ (Cp*p)^2 * ((Cp*p)^2 * Mk)^3 * W^4 * J)
    (hD : D ≤ Ce*e) (hG : G ≤ Cf*e) (hW : W ≤ Ce*e) (hMk : Mk ≤ 8*m)
    (hx2 : p^2 * e^3 * e^4 ≤ Y) (hx3 : p^8 * m^3 * e^4 ≤ Y) :
    n^8 ≤ 128*(Cs^2*Ce^3*Cf^4+512*Cp^8*Ce^4) * Y * J := by
  have a1 : I1^8 ≤ Cs^2*Ce^3*Cf^4 * Y * J := by
    calc I1^8 ≤ (Cs*p)^2 * D^3 * G^4 * J := h1
      _ ≤ (Cs*p)^2 * (Ce*e)^3 * (Cf*e)^4 * J := by gcongr
      _ = Cs^2*Ce^3*Cf^4 * (p^2*e^3*e^4) * J := by ring
      _ ≤ Cs^2*Ce^3*Cf^4 * Y * J := by gcongr
  have a2 : I2^8 ≤ 512*Cp^8*Ce^4 * Y * J := by
    calc I2^8 ≤ (Cp*p)^2 * ((Cp*p)^2 * Mk)^3 * W^4 * J := h2
      _ ≤ (Cp*p)^2 * ((Cp*p)^2 * (8*m))^3 * (Ce*e)^4 * J := by gcongr
      _ = 512*Cp^8*Ce^4 * (p^8*m^3*e^4) * J := by ring
      _ ≤ 512*Cp^8*Ce^4 * Y * J := by gcongr
  have a3 := add_pow_le hI1 hI2 8
  have a4 := pow_le_pow_left₀ hn0 hn 8
  have a5 : (2:ℝ)^(8-1) = 128 := by norm_num
  rw [a5] at a3
  linarith

theorem error_eighth_power {ε : ℝ} (he : 0 < ε) : ∃ C : ℝ, 0 < C ∧
    ∀ (X : ℝ) (M Q d a : ℕ) (A : Finset ℕ) (μ : ℕ → ℕ), Cutoffs X M Q → 0 < d →
      (Q:ℝ)*d ≤ Real.sqrt X →
      ‖∑ n ∈ A, fourierCoeff (twistModel X Q d a) (μ n : ℤ) -
        ∑ n ∈ A, fourierCoeff (fun t => classSeries X d a t * primeSeries X t) (μ n : ℤ)‖^8 ≤
        C * X^(17/2+ε) * ∫ x, ‖kernel A μ x‖^8 ∂haarAddCircle := by
  have hη : 0 < ε/12 := by positivity
  obtain ⟨Cp,hCp,Hp⟩ := class_model_pointwise hη
  obtain ⟨Cs,hCs,Hs⟩ := sup_error hη
  obtain ⟨Ce,hCe,He⟩ := energy_bounds hη
  obtain ⟨Cf,hCf,Hf⟩ := series_energy_power hη
  refine ⟨128*(Cs^2*Ce^3*Cf^4+512*Cp^8*Ce^4),by positivity,?_⟩
  intro X M Q d a A μ hc hd hQd
  have hx1 : (1:ℝ) ≤ X := by linarith [hc.1]
  have hx0 : (0:ℝ) < X := by linarith
  obtain ⟨hVE,hDE⟩ := He X M Q hc
  have hGE := (class_series_energy hx1 d a).trans (Hf X hx1)
  obtain ⟨hm1,hmE⟩ := arc_mask_bounds hc
  obtain ⟨hx2,hx3⟩ := error_eighth_power_aux1 hx1 he
  have hp0 : 0 < X^(3/4+ε/12) := Real.rpow_pos_of_pos hx0 _
  have he0 : 0 < X^(1+ε/12) := Real.rpow_pos_of_pos hx0 _
  have hm0 : 0 < X^(-(1/2):ℝ) := Real.rpow_pos_of_pos hx0 _
  have hS0 : 0 ≤ Cp*X^(3/4+ε/12) := by positivity
  have hb := error_integral_bound hc d a (Hp X M Q d a hc hd hQd) A μ
  have hF : MemLp (primeSeries X) 2 haarAddCircle :=
    memLp_of_continuous (primeSeries_continuous hx1) 2
  have hV : MemLp (arcMain X Q) 2 haarAddCircle := arcMain_memLp hx0 Q 2
  have hK := kernel_continuous A μ
  have h1 := holder_three (f := fun x => primeSeries X x - arcMain X Q x) (hF.sub hV)
    (memLp_of_continuous (classSeries_continuous hx1 d a) 2) hK (Hs X M Q hc)
  have h2 := holder_three (f := fun x => ((Cp*X^(3/4+ε/12) : ℝ) : ℂ) * arcMask X Q x)
    (S := Cp*X^(3/4+ε/12)) ((arcMask_memLp X Q 2).const_mul _) hV hK (fun x => by
      rw [norm_mul, Complex.norm_of_nonneg hS0]
      exact mul_le_of_le_one_right hS0 (hm1 x))
  have hI : (∫ x, ‖((Cp*X^(3/4+ε/12) : ℝ) : ℂ) * arcMask X Q x‖^2 ∂haarAddCircle) =
      (Cp*X^(3/4+ε/12))^2 * ∫ x, ‖arcMask X Q x‖^2 ∂haarAddCircle := by
    rw [← integral_const_mul]
    congr 1
    ext x
    rw [norm_mul, Complex.norm_of_nonneg hS0, mul_pow]
  rw [hI] at h2
  exact error_eighth_power_aux2 hb (norm_nonneg _) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) hCs hCe hCf hCp hp0 he0 hm0
    h1 h2 hDE hGE hVE hmE hx2 hx3

/-! ### The coefficient of the twisted model -/

theorem arc_piece_coeff (i : ℕ × ℕ) (w : ℝ) (φ : ℝ → ℂ) (hw : 0 ≤ w) (hsmall : w < 1/2) (k : ℤ) :
    fourierCoeff (fun x : AddCircle (1:ℝ) =>
        if |arcCoordinate i x| ≤ w then φ (arcCoordinate i x) else 0) k =
      fourier (-k) (arcCenter i : AddCircle (1:ℝ)) *
        ∫ t : ℝ in -w..w, fourier (-k) (t : AddCircle (1:ℝ)) * φ t := by
  have he : (fun x : AddCircle (1:ℝ) =>
      if |arcCoordinate i x| ≤ w then φ (arcCoordinate i x) else 0) =
      fun x => AddCircle.liftIoc 1 (-1/2:ℝ) ((Set.Icc (-w) w).indicator φ)
        (x - (arcCenter i : AddCircle (1:ℝ))) := by
    funext x
    change _ = (Set.Icc (-w) w).indicator φ (arcCoordinate i x)
    by_cases h : |arcCoordinate i x| ≤ w
    · rw [ite_eq_left h, Set.indicator_of_mem (abs_le.mp h)]
    · rw [ite_eq_right h, Set.indicator_of_notMem (fun ht => h (abs_le.mpr ht))]
  rw [he, fourierCoeff_translate (arcCenter i : AddCircle (1:ℝ))
    (AddCircle.liftIoc 1 (-1/2:ℝ) ((Set.Icc (-w) w).indicator φ)) k]
  congr 1
  rw [fourierCoeff_eq_intervalIntegral _ _ (-1/2:ℝ)]
  simp only [div_one, one_smul]
  have eqI : (∫ t : ℝ in (-1/2:ℝ)..(-1/2+1:ℝ), fourier (-k) (t : AddCircle (1:ℝ)) •
        AddCircle.liftIoc 1 (-1/2:ℝ) ((Set.Icc (-w) w).indicator φ) (t : AddCircle (1:ℝ))) =
      ∫ t : ℝ in (-1/2:ℝ)..(-1/2+1:ℝ), (Set.Icc (-w) w).indicator
        (fun s : ℝ => fourier (-k) (s : AddCircle (1:ℝ)) * φ s) t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with t ht
    rw [Set.uIoc_of_le (by norm_num)] at ht
    rw [AddCircle.liftIoc_coe_apply ht, smul_eq_mul]
    by_cases h : t ∈ Set.Icc (-w) w
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
  rw [eqI, intervalIntegral.integral_of_le (by norm_num),
    integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    intervalIntegral.integral_of_le (by linarith)]
  have hsub : Set.Icc (-w) w ⊆ Set.Ioc (-1/2:ℝ) (-1/2+1) :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [Set.inter_eq_left.mpr hsub]
  exact setIntegral_congr_set Ioc_ae_eq_Icc.symm

theorem twistModel_coeff_aux1 {X : ℝ} (hX : 0 < X) (Q d a : ℕ) (i : ℕ × ℕ) :
    Integrable (twistTerm X Q d a i) haarAddCircle := by
  have hd : Continuous (fun b : ℝ => ((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(b:ℂ)*Complex.I) :=
    continuous_const.sub ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  have hW : Continuous (fun t : ℝ => twistAmp d a i.1 i.2 /
      (((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(t:ℂ)*Complex.I) * majorProfile X i.1 t) :=
    (continuous_const.div hd (phase_den_ne hX)).mul (majorProfile_continuous hX _)
  exact memLp_one_iff_integrable.mp
    (arcTerm_memLp X Q (fun _ t => twistAmp d a i.1 i.2 /
      (((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(t:ℂ)*Complex.I) * majorProfile X i.1 t) i hW 1)

theorem twistModel_coeff_aux2 (X : ℝ) (Q q n : ℕ) (A : ℂ) :
    (∫ t : ℝ in -(arcWidth X Q q)..arcWidth X Q q,
      fourier (-(n:ℤ)) (t : AddCircle (1:ℝ)) *
        (A / (((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(t:ℂ)*Complex.I) * majorProfile X q t)) =
      A * (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
        dampedArcIntegral X Q q n := by
  unfold dampedArcIntegral
  dsimp only
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  have hF : fourier (-(n:ℤ)) (t : AddCircle (1:ℝ)) =
      Complex.exp ((↑(-2*Real.pi*t*n):ℂ)*Complex.I) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring
  rw [hF, majorProfile]
  generalize (((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(t:ℂ)*Complex.I) = z
  ring

theorem twistModel_coeff_aux3 (q c n : ℕ) :
    fourier (-(n:ℤ)) (arcCenter (q,c) : AddCircle (1:ℝ)) = rationalPhase n q c := by
  rw [fourier_coe_apply, rationalPhase, arcCenter]
  push_cast
  congr 1
  ring

theorem twistModel_coeff {X : ℝ} {Q : ℕ} (hX : 0 < X) (hsmall : 2*(Q:ℝ)*Q < X) (d a n : ℕ) :
    fourierCoeff (twistModel X Q d a) (n : ℤ) =
      ∑ q ∈ Finset.Icc 1 Q, twistMass d a n q * dampedArcIntegral X Q q n := by
  have he : twistModel X Q d a = ∑ i ∈ majorArcIndices Q, twistTerm X Q d a i := by
    funext x
    simp only [twistModel, Finset.sum_apply]
  rw [he, fourierCoeff.sum _ _ (fun i _ => twistModel_coeff_aux1 hX Q d a i), Finset.sum_apply,
    sum_arcIndices]
  apply Finset.sum_congr rfl
  intro q hq
  obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
  unfold twistMass
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  have h1 : fourierCoeff (twistTerm X Q d a (q,c)) (n:ℤ) = _ :=
    arc_piece_coeff (q,c) (arcWidth X Q q) (fun t : ℝ => twistAmp d a q c /
      (((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(t:ℂ)*Complex.I) * majorProfile X q t)
      (div_nonneg (Nat.cast_nonneg Q) (mul_nonneg (Nat.cast_nonneg q) hX.le))
      (arcWidth_lt_half hX (Nat.cast_nonneg Q) hsmall
        (Nat.lt_of_lt_of_le Nat.zero_lt_one hq1) hqQ) (n:ℤ)
  rw [h1, twistModel_coeff_aux3, twistModel_coeff_aux2]
  ring

theorem sum_squarefree_moduli (P : ℕ) (τ I : ℕ → ℂ) (hτ : ∀ q, ¬ Squarefree q → τ q = 0) :
    (∑ q ∈ Finset.Icc 1 P, τ q * I q) =
      ∑ s ∈ (primesThrough P).powerset, if modulusOf s ≤ P then
        τ (modulusOf s) * I (modulusOf s) else 0 := by
  let T := (Finset.Icc 1 P).filter Squarefree
  let U := ((primesThrough P).powerset).filter (fun s => modulusOf s ≤ P)
  have hprime {s : Finset ℕ} (hs : s ∈ U) : ∀ p ∈ s, Nat.Prime p :=
    fun p hp => (Finset.mem_filter.mp
      ((Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1) hp)).2
  have hF {s : Finset ℕ} (hs : s ∈ U) : (modulusOf s).primeFactors = s :=
    Nat.primeFactors_prod (hprime hs)
  have heq : T = U.image modulusOf := by
    ext q
    constructor
    · intro h
      obtain ⟨hi, hsq⟩ := Finset.mem_filter.mp h
      obtain ⟨hql, hqu⟩ := Finset.mem_Icc.mp hi
      have he : modulusOf q.primeFactors = q := Nat.prod_primeFactors_of_squarefree hsq
      refine Finset.mem_image.mpr ⟨q.primeFactors,
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, by rwa [he]⟩, he⟩
      intro p hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hqu)),
          (Nat.mem_primeFactors.mp hp).1⟩
    · intro h
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
      have hsqp := Nat.squarefree_prod_primeFactors (modulusOf s)
      rw [hF hs] at hsqp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Finset.prod_pos (fun p hp => (hprime hs p hp).pos),
          (Finset.mem_filter.mp hs).2⟩, hsqp⟩
  have hinj : Set.InjOn modulusOf (U : Set (Finset ℕ)) := by
    intro s hs t ht he
    exact (hF hs).symm.trans ((congrArg Nat.primeFactors he).trans (hF ht))
  calc
    _ = ∑ q ∈ T, τ q * I q := by
      symm
      apply Finset.sum_subset (Finset.filter_subset ..)
      intro q hq hnq
      have hs : ¬ Squarefree q := fun h => hnq (Finset.mem_filter.mpr ⟨hq, h⟩)
      rw [hτ q hs, zero_mul]
    _ = ∑ s ∈ U, τ (modulusOf s) * I (modulusOf s) := by
      rw [heq, Finset.sum_image hinj]
    _ = _ := Finset.sum_filter ..

/-! ### The twisted singular series -/

theorem range_mul_sum (p N : ℕ) (f : ℕ → ℂ) :
    ∑ v ∈ Finset.range (p*N), f v =
      ∑ u ∈ Finset.range N, ∑ t ∈ Finset.range p, f (u + N*t) := by
  induction p with
  | zero =>
    simp only [Nat.zero_mul, Finset.range_zero, Finset.sum_empty, Finset.sum_const_zero]
  | succ p ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_range_succ, Nat.mul_comm p N, Nat.add_comm (N*p) u]

theorem prime_fiber_sum_aux1 {p N : ℕ} (hp : p.Prime) (hN : ¬ p ∣ N) (u : ℕ) (m : ℤ) :
    ∃ a : ℕ, a < p ∧ ∀ t : ℕ, t < p → ((p:ℤ) ∣ m - ((u + N*t : ℕ) : ℤ) ↔ t = a) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hN' : (N : ZMod p) ≠ 0 := fun h => hN ((ZMod.natCast_eq_zero_iff N p).mp h)
  refine ⟨(((m : ZMod p) - (u : ZMod p)) * (N : ZMod p)⁻¹).val, ZMod.val_lt _, fun t ht => ?_⟩
  have key : ((m - ((u + N*t : ℕ) : ℤ) : ℤ) : ZMod p) =
      (m : ZMod p) - ((u : ZMod p) + (N : ZMod p) * (t : ZMod p)) := by
    rw [Int.cast_sub, Int.cast_natCast, Nat.cast_add, Nat.cast_mul]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, key]
  constructor
  · intro h
    have h2 : (t : ZMod p) = ((m : ZMod p) - (u : ZMod p)) * (N : ZMod p)⁻¹ :=
      (eq_mul_inv_iff_mul_eq₀ hN').mpr (by linear_combination -h)
    rw [← h2, ZMod.val_natCast, Nat.mod_eq_of_lt ht]
  · intro h
    rw [h, ZMod.natCast_zmod_val]
    linear_combination (-((m : ZMod p) - (u : ZMod p))) * mul_inv_cancel₀ hN'

theorem prime_fiber_sum {p N : ℕ} (hp : p.Prime) (hN : ¬ p ∣ N) (u n : ℕ) :
    ∑ t ∈ (Finset.range p).filter (fun t => ¬ p ∣ u + N*t),
      ((if (p:ℤ) ∣ (n:ℤ) - ((u + N*t : ℕ) : ℤ) then (p:ℂ) else 0) - 1) =
      if p ∣ n then -((p:ℂ) - 1) else 1 := by
  obtain ⟨a, ha, h0⟩ := prime_fiber_sum_aux1 hp hN u 0
  obtain ⟨b, hb, h1⟩ := prime_fiber_sum_aux1 hp hN u (n:ℤ)
  have h0' : ∀ t : ℕ, t < p → (p ∣ u + N*t ↔ t = a) := fun t ht => by
    rw [← h0 t ht, zero_sub, dvd_neg, Int.natCast_dvd_natCast]
  have hF : (Finset.range p).filter (fun t => ¬ p ∣ u + N*t) = (Finset.range p).erase a := by
    ext t
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
    constructor
    · rintro ⟨ht, h⟩
      exact ⟨fun e => h ((h0' t ht).mpr e), ht⟩
    · rintro ⟨hne, ht⟩
      exact ⟨ht, fun h => hne ((h0' t ht).mp h)⟩
  have hab : p ∣ n ↔ b = a := by
    have hb1 : (p:ℤ) ∣ (n:ℤ) - ((u + N*b : ℕ) : ℤ) := (h1 b hb).mpr rfl
    rw [← h0' b hb, ← Int.natCast_dvd_natCast (m := p) (n := n),
      ← Int.natCast_dvd_natCast (m := p) (n := u + N*b)]
    constructor
    · intro h
      have h3 := dvd_sub h hb1
      rwa [sub_sub_cancel] at h3
    · intro h
      have h3 := dvd_add hb1 h
      rwa [sub_add_cancel] at h3
  have hm : b ∈ (Finset.range p).erase a ↔ ¬ p ∣ n := by
    rw [Finset.mem_erase, Finset.mem_range, hab]
    exact ⟨fun h => h.1, fun h => ⟨h, hb⟩⟩
  have hI : ∀ t ∈ (Finset.range p).erase a,
      (if (p:ℤ) ∣ (n:ℤ) - ((u + N*t : ℕ) : ℤ) then (p:ℂ) else 0) =
        if t = b then (p:ℂ) else 0 := by
    intro t ht
    have ht' := Finset.mem_range.mp (Finset.mem_of_mem_erase ht)
    by_cases h : t = b
    · rw [ite_eq_left ((h1 t ht').mpr h), ite_eq_left h]
    · have h' : ¬ (p:ℤ) ∣ (n:ℤ) - ((u + N*t : ℕ) : ℤ) := fun e => h ((h1 t ht').mp e)
      rw [ite_eq_right h', ite_eq_right h]
  rw [hF, Finset.sum_sub_distrib, Finset.sum_congr rfl hI, Finset.sum_ite_eq', Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_range.mpr ha), Finset.card_range, nsmul_eq_mul, mul_one,
    Nat.cast_sub hp.one_le, Nat.cast_one]
  by_cases h : p ∣ n
  · rw [ite_eq_left h, ite_eq_right (fun e => hm.mp e h), zero_sub]
  · rw [ite_eq_right h, ite_eq_left (hm.mpr h)]
    ring

theorem unit_lift_sum {p N d a : ℕ} (hp : p.Prime) (hN : 0 < N) (hd : d ∣ N) (G H : ℕ → ℂ)
    (hG : ∀ u t : ℕ, G (u + N*t) = G u) :
    ∑ v ∈ (Finset.range (p*N)).filter (fun v => v.Coprime (p*N) ∧ v % d = a), H v * G v =
      ∑ u ∈ (Finset.range N).filter (fun u => u.Coprime N ∧ u % d = a),
        G u * ∑ t ∈ (Finset.range p).filter (fun t => ¬ p ∣ u + N*t), H (u + N*t) := by
  rw [Finset.sum_filter, range_mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hm : ∀ t : ℕ, (u + N*t) % d = u % d := by
    intro t
    obtain ⟨e, he⟩ := hd
    rw [he, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  have hc : ∀ t : ℕ, (u + N*t).Coprime (p*N) ↔ ¬ p ∣ u + N*t ∧ u.Coprime N := by
    intro t
    rw [Nat.coprime_mul_iff_right, Nat.coprime_comm, hp.coprime_iff_not_dvd,
      Nat.coprime_add_mul_left_left]
  by_cases h : u.Coprime N ∧ u % d = a
  · rw [ite_eq_left h, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h2 : p ∣ u + N*t
    · have h4 : ¬ ((u + N*t).Coprime (p*N) ∧ (u + N*t) % d = a) := by
        rw [hc]
        exact fun h3 => h3.1.1 h2
      rw [ite_eq_right h4, ite_eq_right (not_not.mpr h2)]
    · have h4 : (u + N*t).Coprime (p*N) ∧ (u + N*t) % d = a := by
        rw [hc, hm]
        exact ⟨⟨h2, h.1⟩, h.2⟩
      rw [ite_eq_left h4, ite_eq_left h2, hG, mul_comm]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun t _ => ?_
    have h4 : ¬ ((u + N*t).Coprime (p*N) ∧ (u + N*t) % d = a) := by
      rw [hc, hm]
      exact fun h3 => h ⟨h3.1.2, h3.2⟩
    rw [ite_eq_right h4]

theorem unit_class_count_aux1 {d a : ℕ} (ha : a < d) (hcop : a.Coprime d) :
    (Finset.range (1 * d)).filter (fun u => u.Coprime (1 * d) ∧ u % d = a) = {a} := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, one_mul]
  constructor
  · rintro ⟨hu, -, h⟩
    rw [Nat.mod_eq_of_lt hu] at h
    exact h
  · rintro rfl
    exact ⟨ha, hcop, Nat.mod_eq_of_lt ha⟩

theorem unit_class_count_aux2 {d a n p M : ℕ} (hd : 0 < d) (hcop : a.Coprime d)
    (hna : ∀ r : ℕ, r.Prime → r ∣ d → ¬ ((r:ℤ) ∣ (n:ℤ) - (a:ℤ)))
    (hp : p.Prime) (hM : 0 < M) (hpM : ¬ p ∣ M) (G : ℕ → ℂ)
    (hG : ∀ u t : ℕ, G (u + (M*d)*t) = G u) :
    ∑ v ∈ (Finset.range (p*(M*d))).filter (fun v => v.Coprime (p*(M*d)) ∧ v % d = a),
      ((if (p:ℤ) ∣ (n:ℤ) - (v:ℤ) then (p:ℂ) else 0) - 1) * G v =
    (if p ∣ d then -(p:ℂ) else if p ∣ n then -((p:ℂ) - 1) else 1) *
      ∑ u ∈ (Finset.range (M*d)).filter (fun u => u.Coprime (M*d) ∧ u % d = a), G u := by
  have hin : ∀ u ∈ (Finset.range (M*d)).filter (fun u => u.Coprime (M*d) ∧ u % d = a),
      ∑ t ∈ (Finset.range p).filter (fun t => ¬ p ∣ u + (M*d)*t),
        ((if (p:ℤ) ∣ (n:ℤ) - ((u + (M*d)*t : ℕ) : ℤ) then (p:ℂ) else 0) - 1) =
      (if p ∣ d then -(p:ℂ) else if p ∣ n then -((p:ℂ) - 1) else 1) := by
    intro u hu
    obtain ⟨-, -, hua⟩ := Finset.mem_filter.mp hu
    by_cases hpd : p ∣ d
    · rw [ite_eq_left hpd]
      have hpdz : (p:ℤ) ∣ (d:ℤ) := Int.natCast_dvd_natCast.mpr hpd
      have hu' : (u:ℤ) = (d:ℤ) * ((u / d : ℕ):ℤ) + (a:ℤ) := by
        have h0 := Nat.div_add_mod u d
        rw [hua] at h0
        rw [← Nat.cast_mul, ← Nat.cast_add, h0]
      have h1 : (p:ℤ) ∣ (u:ℤ) - (a:ℤ) := by
        have h2 : (u:ℤ) - (a:ℤ) = (d:ℤ) * ((u / d : ℕ):ℤ) := by rw [hu']; ring
        rw [h2]
        exact Dvd.dvd.mul_right hpdz _
      have hH : ∀ t : ℕ, ¬ (p:ℤ) ∣ (n:ℤ) - ((u + (M*d)*t : ℕ):ℤ) := by
        intro t h
        apply hna p hp hpd
        have h3 : (n:ℤ) - (a:ℤ) = ((n:ℤ) - ((u + (M*d)*t : ℕ):ℤ)) +
            (((u:ℤ) - (a:ℤ)) + (d:ℤ) * ((M:ℤ) * (t:ℤ))) := by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]; ring
        rw [h3]
        exact dvd_add h (dvd_add h1 (Dvd.dvd.mul_right hpdz _))
      have hF : (Finset.range p).filter (fun t => ¬ p ∣ u + (M*d)*t) = Finset.range p := by
        apply Finset.filter_true_of_mem
        intro t _ h
        have hpu : p ∣ u :=
          (Nat.dvd_add_left (Dvd.dvd.mul_right (Dvd.dvd.mul_left hpd M) t)).mp h
        have hpa : p ∣ a := by
          rw [← hua]
          exact (Nat.dvd_mod_iff hpd).mpr hpu
        exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hcop hpa hpd)
      have hc : ∀ t ∈ Finset.range p,
          ((if (p:ℤ) ∣ (n:ℤ) - ((u + (M*d)*t : ℕ):ℤ) then (p:ℂ) else 0) - 1) = -1 := by
        intro t _
        rw [ite_eq_right (hH t), zero_sub]
      rw [hF, Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_neg, mul_one]
    · rw [ite_eq_right hpd]
      exact prime_fiber_sum hp (fun h => (hp.dvd_mul.mp h).elim hpM hpd) u n
  rw [unit_lift_sum hp (Nat.mul_pos hM hd) (dvd_mul_left d M) G
    (fun v => (if (p:ℤ) ∣ (n:ℤ) - (v:ℤ) then (p:ℂ) else 0) - 1) hG, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u hu => ?_)
  rw [hin u hu, mul_comm]

theorem unit_class_count {d a n : ℕ} (hd : 0 < d) (ha : a < d) (hcop : a.Coprime d)
    (hna : ∀ p : ℕ, p.Prime → p ∣ d → ¬ ((p:ℤ) ∣ (n:ℤ) - (a:ℤ))) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) :
    ∑ u ∈ (Finset.range (modulusOf S * d)).filter
        (fun u => u.Coprime (modulusOf S * d) ∧ u % d = a),
      ∏ p ∈ S, ((if (p:ℤ) ∣ (n:ℤ) - (u:ℤ) then (p:ℂ) else 0) - 1) =
      ∏ p ∈ S, (if p ∣ d then -(p:ℂ) else if p ∣ n then -((p:ℂ) - 1) else 1) := by
  induction S using Finset.induction_on with
  | empty =>
    have h1 : modulusOf (∅ : Finset ℕ) = 1 := by
      unfold modulusOf
      exact Finset.prod_empty
    rw [h1, unit_class_count_aux1 ha hcop]
    simp only [Finset.prod_empty, Finset.sum_singleton]
  | insert p S hp ih =>
    have hP : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hM : 0 < modulusOf S := by
      unfold modulusOf
      exact Finset.prod_pos (fun q hq => (hS' q hq).pos)
    have hpM : ¬ p ∣ modulusOf S := by
      unfold modulusOf
      apply hP.coprime_iff_not_dvd.mp
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hP (hS' q hq)).mpr (fun e => hp (e ▸ hq))
    have hmod : modulusOf (insert p S) * d = p * (modulusOf S * d) := by
      unfold modulusOf
      rw [Finset.prod_insert hp, mul_assoc]
    have hG : ∀ u t : ℕ,
        (∏ q ∈ S, ((if (q:ℤ) ∣ (n:ℤ) - ((u + (modulusOf S * d) * t : ℕ):ℤ) then (q:ℂ)
          else 0) - 1)) =
        ∏ q ∈ S, ((if (q:ℤ) ∣ (n:ℤ) - (u:ℤ) then (q:ℂ) else 0) - 1) := by
      intro u t
      refine Finset.prod_congr rfl (fun q hq => ?_)
      have hq1 : q ∣ modulusOf S := by
        unfold modulusOf
        exact Finset.dvd_prod_of_mem (fun x => x) hq
      have hqM : (q:ℤ) ∣ ((modulusOf S * d : ℕ):ℤ) * (t:ℤ) :=
        Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr (Dvd.dvd.mul_right hq1 d)) _
      have h4 : (n:ℤ) - ((u + (modulusOf S * d) * t : ℕ):ℤ) =
          ((n:ℤ) - (u:ℤ)) - ((modulusOf S * d : ℕ):ℤ) * (t:ℤ) := by
        rw [Nat.cast_add, Nat.cast_mul]; ring
      have hiff : (q:ℤ) ∣ (n:ℤ) - ((u + (modulusOf S * d) * t : ℕ):ℤ) ↔
          (q:ℤ) ∣ (n:ℤ) - (u:ℤ) := by
        rw [h4]
        exact dvd_sub_left hqM
      rw [if_congr hiff rfl rfl]
    rw [hmod]
    simp only [Finset.prod_insert hp]
    rw [← ih hS']
    exact unit_class_count_aux2 hd hcop hna hP hM hpM
      (fun u => ∏ q ∈ S, ((if (q:ℤ) ∣ (n:ℤ) - (u:ℤ) then (q:ℂ) else 0) - 1)) hG

theorem twistMass_unit_sum_aux1 (n q d c u : ℕ) (hq : 0 < q) (hu : u ≤ q*d) :
    rationalPhase n q c * Complex.exp (2*Real.pi*Complex.I*c*u/q) =
      rationalPhase (n + q*d - u) q c := by
  unfold rationalPhase
  have hq' : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have h1 : ((n + q*d - u : ℕ) : ℂ) = (n:ℂ) + (q:ℂ)*(d:ℂ) - (u:ℂ) := by
    rw [Nat.cast_sub (le_trans hu (Nat.le_add_left _ _)), Nat.cast_add, Nat.cast_mul]
  have h3 : (q:ℂ)*(d:ℂ)/(q:ℂ) = (d:ℂ) := mul_div_cancel_left₀ _ hq'
  have h2 : -2*(Real.pi:ℂ)*Complex.I*((n:ℂ) + (q:ℂ)*(d:ℂ) - (u:ℂ))*(c:ℂ)/(q:ℂ) =
      (-2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*(c:ℂ)/(q:ℂ) + 2*(Real.pi:ℂ)*Complex.I*(c:ℂ)*(u:ℂ)/(q:ℂ)) +
        ((-((d*c : ℕ) : ℤ) : ℤ) : ℂ) * (2*(Real.pi:ℂ)*Complex.I) := by
    rw [Int.cast_neg, Int.cast_natCast, Nat.cast_mul]
    calc -2*(Real.pi:ℂ)*Complex.I*((n:ℂ) + (q:ℂ)*(d:ℂ) - (u:ℂ))*(c:ℂ)/(q:ℂ)
        = (-2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*(c:ℂ)/(q:ℂ) +
            2*(Real.pi:ℂ)*Complex.I*(c:ℂ)*(u:ℂ)/(q:ℂ)) +
          -(((q:ℂ)*(d:ℂ)/(q:ℂ))*(c:ℂ)) * (2*(Real.pi:ℂ)*Complex.I) := by ring
      _ = _ := by rw [h3]
  rw [h1, h2, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem twistMass_unit_sum_aux2 (n q d u : ℕ) (S : Finset ℕ) (hq : 0 < q) (hu : u ≤ q*d)
    (hdiv : ∀ p ∈ S, p ∣ q)
    (hR : ∀ m : ℕ, ∑ c ∈ (Finset.range q).filter (fun c => c.Coprime q), rationalPhase m q c =
      ∏ p ∈ S, ((if p ∣ m then (p:ℂ) else 0) - 1)) :
    ∑ c ∈ (Finset.range q).filter (fun c => c.Coprime q),
        rationalPhase n q c * Complex.exp (2*Real.pi*Complex.I*c*u/q) =
      ∏ p ∈ S, ((if (p:ℤ) ∣ (n:ℤ) - (u:ℤ) then (p:ℂ) else 0) - 1) := by
  rw [Finset.sum_congr rfl (fun c _ => twistMass_unit_sum_aux1 n q d c u hq hu), hR]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have hpq : (p:ℤ) ∣ ((q*d : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Dvd.dvd.mul_right (hdiv p hp) d)
  have hiff : p ∣ n + q*d - u ↔ (p:ℤ) ∣ (n:ℤ) - (u:ℤ) := by
    rw [← Int.natCast_dvd_natCast, Nat.cast_sub (le_trans hu (Nat.le_add_left _ _)), Nat.cast_add,
      show ((n:ℤ) + ((q*d : ℕ):ℤ) - (u:ℤ)) = ((n:ℤ) - (u:ℤ)) + ((q*d : ℕ):ℤ) by ring]
    exact dvd_add_left hpq
  by_cases h : p ∣ n + q*d - u
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]

theorem twistMass_unit_sum (d a n : ℕ) (hd : 0 < d) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    twistMass d a n (modulusOf S) =
      ((ArithmeticFunction.moebius (modulusOf S) : ℤ) : ℂ) / ((modulusOf S).totient : ℂ) /
        ((modulusOf S * d).totient : ℂ) *
      ∑ u ∈ (Finset.range (modulusOf S * d)).filter
          (fun u => u.Coprime (modulusOf S * d) ∧ u % d = a),
        ∏ p ∈ S, ((if (p:ℤ) ∣ (n:ℤ) - (u:ℤ) then (p:ℂ) else 0) - 1) := by
  have hq : 0 < modulusOf S := Finset.prod_pos (fun p hp => (hS p hp).pos)
  have hdiv : ∀ p ∈ S, p ∣ modulusOf S := fun p hp => Finset.dvd_prod_of_mem (fun x => x) hp
  have hR : ∀ m : ℕ, ∑ c ∈ (Finset.range (modulusOf S)).filter (fun c => c.Coprime (modulusOf S)),
      rationalPhase m (modulusOf S) c = ∏ p ∈ S, ((if p ∣ m then (p:ℂ) else 0) - 1) :=
    fun m => squarefree_ramanujan_sum S hS m
  have key : ∀ u ∈ (Finset.range (modulusOf S * d)).filter
      (fun u => u.Coprime (modulusOf S * d) ∧ u % d = a),
      ∑ c ∈ (Finset.range (modulusOf S)).filter (fun c => c.Coprime (modulusOf S)),
        rationalPhase n (modulusOf S) c *
          Complex.exp (2*Real.pi*Complex.I*c*u/(modulusOf S)) =
      ∏ p ∈ S, ((if (p:ℤ) ∣ (n:ℤ) - (u:ℤ) then (p:ℂ) else 0) - 1) :=
    fun u hu => twistMass_unit_sum_aux2 n (modulusOf S) d u S hq
      (Finset.mem_range.mp (Finset.mem_filter.mp hu).1).le hdiv hR
  unfold twistMass twistAmp
  rw [← Finset.sum_congr rfl key, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [← Finset.mul_sum]
  ring

theorem totient_support_mul {d : ℕ} (hd : 0 < d) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    ((modulusOf S * d).totient : ℂ) =
      (d.totient : ℂ) * ∏ p ∈ S, (if p ∣ d then (p:ℂ) else (p:ℂ) - 1) := by
  induction S using Finset.induction_on with
  | empty =>
    have hm : modulusOf (∅ : Finset ℕ) * d = d := by
      unfold modulusOf
      rw [Finset.prod_empty, Nat.one_mul]
    rw [hm, Finset.prod_empty, mul_one]
  | insert p S hp ih =>
    have hP := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hm : modulusOf (insert p S) * d = p * (modulusOf S * d) := by
      unfold modulusOf
      rw [Finset.prod_insert hp, Nat.mul_assoc]
    rw [hm, Finset.prod_insert hp]
    by_cases h : p ∣ d
    · rw [ite_eq_left h, Nat.totient_mul_of_dvd (Dvd.dvd.mul_left h (modulusOf S)), Nat.cast_mul,
        ih hS']
      ring
    · have hnd : ¬ p ∣ modulusOf S * d := by
        intro hdv
        rcases (Nat.Prime.dvd_mul hP).mp hdv with h1 | h1
        · have h2 : p ∣ ∏ q ∈ S, q := h1
          obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hP.prime (fun q : ℕ => q)).mp h2
          have e : p = q := (Nat.prime_dvd_prime_iff_eq hP (hS' q hq)).mp hpq
          rw [e] at hp
          exact hp hq
        · exact h h1
      rw [ite_eq_right h, Nat.totient_mul_of_prime_of_not_dvd hP hnd, Nat.cast_mul, ih hS',
        Nat.cast_sub hP.one_le, Nat.cast_one]
      ring

theorem moebius_totient_support (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    ((ArithmeticFunction.moebius (modulusOf S) : ℤ) : ℂ) / ((modulusOf S).totient : ℂ) =
      ∏ p ∈ S, (-1 / ((p:ℂ) - 1)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    change ((ArithmeticFunction.moebius (∏ q ∈ (∅ : Finset ℕ), q) : ℤ) : ℂ) /
      ((∏ q ∈ (∅ : Finset ℕ), q).totient : ℂ) = _
    rw [Finset.prod_empty, Finset.prod_empty, ArithmeticFunction.moebius_apply_one,
      Nat.totient_one, Int.cast_one, Nat.cast_one, div_one]
  | insert p S hp ih =>
    have hP := hS p (Finset.mem_insert_self ..)
    have hS' : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hc : Nat.Coprime p (∏ q ∈ S, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hP (hS' q hq)).mpr (fun e => hp (e ▸ hq))
    have h := ih hS'
    change ((ArithmeticFunction.moebius (∏ q ∈ S, q) : ℤ) : ℂ) /
      ((∏ q ∈ S, q).totient : ℂ) = _ at h
    change ((ArithmeticFunction.moebius (∏ q ∈ insert p S, q) : ℤ) : ℂ) /
      ((∏ q ∈ insert p S, q).totient : ℂ) = _
    rw [Finset.prod_insert hp, Finset.prod_insert hp,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc, Nat.totient_mul hc,
      Nat.totient_prime hP, ArithmeticFunction.moebius_apply_prime hP, ← h,
      Nat.cast_mul, Nat.cast_sub hP.one_le, Nat.cast_one, Int.cast_mul, Int.cast_neg,
      Int.cast_one, mul_div_mul_comm]

theorem twistMass_support_aux1 (x : ℂ) {y : ℂ} (hy : y ≠ 0) : 1 / x = -1 / x / y * -y := by
  calc 1 / x = 1 / x * (y / y) := by rw [div_self hy, mul_one]
    _ = -1 / x / y * -y := by ring

theorem twistMass_support_aux2 {p : ℕ} (hp : p.Prime) (d n : ℕ) :
    ((localTerm (n*d) p : ℝ) : ℂ) = -1 / ((p:ℂ) - 1) / (if p ∣ d then (p:ℂ) else (p:ℂ) - 1) *
      (if p ∣ d then -(p:ℂ) else if p ∣ n then -((p:ℂ) - 1) else 1) := by
  have h0 : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h1 : (p:ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr hp.ne_one)
  unfold localTerm
  by_cases hpd : p ∣ d
  · rw [ite_eq_left (Dvd.dvd.mul_left hpd n), ite_eq_left hpd, ite_eq_left hpd]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_natCast]
    exact twistMass_support_aux1 _ h0
  · rw [ite_eq_right hpd, ite_eq_right hpd]
    by_cases hpn : p ∣ n
    · rw [ite_eq_left (Dvd.dvd.mul_right hpn d), ite_eq_left hpn]
      simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_natCast]
      exact twistMass_support_aux1 _ h1
    · rw [ite_eq_right (fun h => (hp.dvd_mul.mp h).elim hpn hpd), ite_eq_right hpn]
      simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_natCast,
        Complex.ofReal_neg, Complex.ofReal_pow]
      rw [mul_one, div_div, ← sq]

theorem twistMass_support {d a n : ℕ} (hd : 0 < d) (ha : a < d) (hcop : a.Coprime d)
    (hna : ∀ p : ℕ, p.Prime → p ∣ d → ¬ ((p:ℤ) ∣ (n:ℤ) - (a:ℤ))) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) :
    twistMass d a n (modulusOf S) = (localProduct (n*d) S : ℂ) / (d.totient : ℂ) := by
  rw [twistMass_unit_sum d a n hd S hS, unit_class_count hd ha hcop hna S hS,
    totient_support_mul hd S hS, moebius_totient_support S hS]
  unfold localProduct
  rw [Complex.ofReal_prod]
  conv_rhs => rw [Finset.prod_congr rfl (fun p hp => twistMass_support_aux2 (hS p hp) d n),
    Finset.prod_mul_distrib, Finset.prod_div_distrib]
  ring

theorem twistModel_coeff_support {X : ℝ} {Q : ℕ} (hX : 0 < X) (hsmall : 2*(Q:ℝ)*Q < X)
    {d a n : ℕ} (hd : 0 < d) (ha : a < d) (hcop : a.Coprime d)
    (hna : ∀ p : ℕ, p.Prime → p ∣ d → ¬ ((p:ℤ) ∣ (n:ℤ) - (a:ℤ))) :
    fourierCoeff (twistModel X Q d a) (n : ℤ) =
      twistCoefficient X Q (n*d) n / (d.totient : ℂ) := by
  rw [twistModel_coeff hX hsmall d a n,
    sum_squarefree_moduli Q (twistMass d a n) (fun q => dampedArcIntegral X Q q n)
      (fun q h => twistMass_nonSquarefree d a n h)]
  unfold twistCoefficient
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun s hs => ?_)
  have hS : ∀ p ∈ s, Nat.Prime p := fun p hp =>
    (Finset.mem_filter.mp (Finset.mem_powerset.mp hs hp)).2
  split_ifs with h
  · rw [twistMass_support hd ha hcop hna s hS]
    ring
  · simp

/-! ### Lower bound for the coefficient of the twisted model -/

theorem twistCoefficient_error {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ {X : ℝ} {P n' n : ℕ}, 0 < X → 0 < P → 0 < n' → 0 < n →
    ‖twistCoefficient X P n' n -
      ((truncatedSingular n' P * (n * Real.exp (-(n:ℝ)/X)) : ℝ) : ℂ)‖ ≤
      2*X/Real.sqrt P * (A*(n':ℝ)^ε) := by
  obtain ⟨A, hA, hweight⟩ := weighted_euler_bound hε
  refine ⟨A, hA, ?_⟩
  intro X P n' n hX hP hn' hn
  have hPr : 0 < (P:ℝ) := Nat.cast_pos.mpr hP
  have hPs := Real.sqrt_pos.mpr hPr
  have heq : twistCoefficient X P n' n -
      ((truncatedSingular n' P * (n * Real.exp (-(n:ℝ)/X)) : ℝ) : ℂ) =
      ∑ s ∈ (primesThrough P).powerset, if modulusOf s ≤ P then
        (localProduct n' s : ℂ) * (dampedArcIntegral X P (modulusOf s) n -
          ((n * Real.exp (-(n:ℝ)/X) : ℝ) : ℂ)) else 0 := by
    unfold twistCoefficient truncatedSingular
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : modulusOf s ≤ P
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, mul_sub]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, Complex.ofReal_zero, zero_mul, sub_zero]
  have herr (s : Finset ℕ) (hs : s ∈ (primesThrough P).powerset) :
      ‖(if modulusOf s ≤ P then (localProduct n' s : ℂ) *
        (dampedArcIntegral X P (modulusOf s) n - ((n * Real.exp (-(n:ℝ)/X) : ℝ) : ℂ)) else 0)‖ ≤
      (2*X/Real.sqrt P) * (Real.sqrt (modulusOf s) * |localProduct n' s|) := by
    have hq : 0 < modulusOf s := Finset.prod_pos fun _ hp =>
      (Finset.mem_filter.mp ((Finset.mem_powerset.mp hs) hp)).2.pos
    have hqr : 0 < (modulusOf s:ℝ) := Nat.cast_pos.mpr hq
    split_ifs with h
    · have hcut := truncated_archimedean_error (inv_pos.mpr hX)
        (Nat.cast_pos.mpr hn : (0:ℝ) < (n:ℝ)) (div_pos hPr (mul_pos hqr hX))
      have hv : (((n:ℝ):ℂ)) * Complex.exp ((-(X⁻¹:ℝ):ℂ) * ((n:ℝ):ℂ)) =
          ((n * Real.exp (-(n:ℝ)/X) : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_exp]
        congr 2
        rw [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_inv]
        ring
      rw [hv] at hcut
      have hcut' : ‖dampedArcIntegral X P (modulusOf s) n -
          ((n * Real.exp (-(n:ℝ)/X) : ℝ) : ℂ)‖ ≤ 2*(modulusOf s:ℝ)*X/P :=
        hcut.trans_eq (by rw [div_div_eq_mul_div]; ring)
      have hsqr := Real.sq_sqrt hPr.le
      have hsqq := Real.sq_sqrt hqr.le
      have hsl := Real.sqrt_le_sqrt (by exact_mod_cast h : (modulusOf s:ℝ) ≤ P)
      have hbound : 2*(modulusOf s:ℝ)*X/P ≤ 2*X/Real.sqrt P * Real.sqrt (modulusOf s) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hPr hPs]
        have ht := mul_le_mul_of_nonneg_left hsl (Real.sqrt_nonneg (modulusOf s))
        calc
          _ = (2*X*Real.sqrt (P:ℝ)) * (Real.sqrt (modulusOf s) * Real.sqrt (modulusOf s)) := by
            rw [← sq, hsqq]; ring
          _ ≤ (2*X*Real.sqrt (P:ℝ)) * (Real.sqrt (modulusOf s) * Real.sqrt (P:ℝ)) :=
            mul_le_mul_of_nonneg_left ht (by positivity)
          _ = _ := by linear_combination (2*X*Real.sqrt (modulusOf s)) * hsqr
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      apply (mul_le_mul_of_nonneg_left (hcut'.trans hbound) (abs_nonneg _)).trans_eq
      ring
    · rw [norm_zero]
      positivity
  rw [heq]
  apply (norm_sum_le ..).trans ((Finset.sum_le_sum herr).trans _)
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [weighted_singular_sum]
  exact hweight n' P hn'

theorem truncated_singular_half :
    ∃ P₀ : ℕ, ∀ P : ℕ, P₀ ≤ P → ∀ n : ℕ, 0 < n → n ≤ P^8 → Even n →
      1/2 ≤ truncatedSingular n P := by
  obtain ⟨C,hC,herr⟩ := truncated_singular_error (by norm_num : (0:ℝ)<1/32)
  have htop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.mp (htop.eventually_ge_atTop (2*C))
  refine ⟨max 2 K,?_⟩
  intro P hP n hn hsize heven
  obtain ⟨hp,hk⟩ := max_le_iff.mp hP
  have hp₀ : 0 < (P:ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hsp := Real.sqrt_pos.mpr hp₀
  have hu : (n:ℝ)^(1/32:ℝ) ≤ (P:ℝ)^(1/4:ℝ) := by
    apply (Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hsize : (n:ℝ) ≤ (P:ℝ)^8) (by norm_num : 0 ≤ (1/32:ℝ))).trans_eq
    rw [← Real.rpow_natCast (P:ℝ) 8,← Real.rpow_mul hp₀.le]
    norm_num
  have hv : (P:ℝ)^(1/4:ℝ)*(P:ℝ)^(1/4:ℝ) = Real.sqrt P := by
    rw [← Real.rpow_add hp₀,Real.sqrt_eq_rpow]; norm_num
  have hB : C*(n:ℝ)^(1/32:ℝ)/Real.sqrt P ≤ 1/2 := by
    apply (div_le_iff₀ hsp).2
    have hh := hK P hk
    change 2*C ≤ (P:ℝ)^(1/4:ℝ) at hh
    nlinarith only [mul_le_mul_of_nonneg_left hu hC.le,
      mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hp₀.le (1/4)),hv]
  have hh := (abs_le.mp ((herr n P hn (by omega)).trans hB)).2
  have hl := singular_product_lower heven P hp
  have hp₂ : 2 ≤ (P:ℝ) := by exact_mod_cast hp
  have hg : 1 ≤ (P:ℝ)/((P:ℝ)-1) := (le_div_iff₀ (by linarith)).2 (by linarith)
  linarith

theorem twistCoefficient_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ, ∀ (P n' n : ℕ) (X : ℝ), P₀ ≤ P → 0 < X →
      X/2 ≤ n → (n:ℝ) ≤ X → 0 < n' → n' ≤ P^8 → Even n' →
      c*X ≤ (twistCoefficient X P n' n).re := by
  obtain ⟨A,hA,hErr⟩ := twistCoefficient_error (by norm_num : 0 < (1/32:ℝ))
  obtain ⟨P₁,hPos⟩ := truncated_singular_half
  let c := Real.exp (-1)/8
  have hc : 0 < c := by unfold c; positivity
  have ht := (tendsto_rpow_atTop (show 0<(1/4:ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨P₂,hP₂⟩ := Filter.eventually_atTop.mp (ht.eventually_ge_atTop (2*A/c))
  refine ⟨c,hc,max 2 (max P₁ P₂),?_⟩
  intro P n' n X hP hX hhalf hnx hn' hsize heven
  have hn : 0<n := by exact_mod_cast (show 0<(n:ℝ) by linarith)
  have hPr : 0<(P:ℝ) := by exact_mod_cast (by omega : 0<P)
  have hs := Real.sqrt_pos.mpr hPr
  have h₁ := hPos P (by omega) n' hn' hsize heven
  have h₂ := hP₂ P (by omega)
  change 2*A/c ≤ (P:ℝ)^(1/4:ℝ) at h₂
  have hsmall : (n':ℝ)^(1/32:ℝ) ≤ (P:ℝ)^(1/4:ℝ) := by
    apply (Real.rpow_le_rpow (Nat.cast_nonneg n') (by exact_mod_cast hsize : (n':ℝ)≤(P:ℝ)^8)
      (by norm_num : 0 ≤ (1/32:ℝ))).trans_eq
    rw [← Real.rpow_natCast (P:ℝ) 8,← Real.rpow_mul hPr.le]
    norm_num
  have hsq : (P:ℝ)^(1/4:ℝ)*(P:ℝ)^(1/4:ℝ) = Real.sqrt P := by
    rw [← Real.rpow_add hPr,Real.sqrt_eq_rpow]; norm_num
  have hnum : 2*A*(n':ℝ)^(1/32:ℝ) ≤ c*Real.sqrt P := calc
    _ ≤ (c*(P:ℝ)^(1/4:ℝ))*(P:ℝ)^(1/4:ℝ) :=
      mul_le_mul (by linarith only [(div_le_iff₀ hc).mp h₂]) hsmall (by positivity) (by positivity)
    _ = _ := by rw [mul_assoc,hsq]
  have hmajor := hErr hX (by omega : 0<P) hn' hn
  have herr : 2*X/Real.sqrt P*(A*(n':ℝ)^(1/32:ℝ)) ≤ c*X := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hs]
    linarith only [mul_le_mul_of_nonneg_left hnum hX.le]
  have he : Real.exp (-1) ≤ Real.exp (-(n:ℝ)/X) :=
    Real.exp_le_exp.mpr ((le_div_iff₀ hX).mpr (by linarith))
  have hnon : 0 ≤ truncatedSingular n' P := by linarith
  have h0 : 2*c*X = 1/2*(X/2*Real.exp (-1)) := by simp only [c]; ring
  have htarget : 2*c*X ≤ truncatedSingular n' P*(n*Real.exp (-(n:ℝ)/X)) := by
    rw [h0]
    exact mul_le_mul h₁ (mul_le_mul hhalf he (Real.exp_pos _).le (Nat.cast_nonneg _))
      (by positivity) hnon
  have hre := (Complex.abs_re_le_norm _).trans (hmajor.trans herr)
  rw [Complex.sub_re,Complex.ofReal_re] at hre
  linarith only [htarget,(abs_le.mp hre).1]

theorem model_coefficient_lower : ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ, ∀ (X : ℝ) (M Q d a b m : ℕ),
    Cutoffs X M Q → P₀ ≤ Q → 0 < d → (d:ℝ) ≤ X → a < d → a.Coprime d → b.Coprime d →
    (d:ℤ) ∣ (m:ℤ) - (a:ℤ) - (b:ℤ) → Even m → X < 2*(m:ℝ) → (m:ℝ) ≤ X →
    c*X/(d:ℝ) ≤ (fourierCoeff (twistModel X Q d a) (m : ℤ)).re := by
  obtain ⟨c, hc, P₀, h⟩ := twistCoefficient_lower
  refine ⟨c, hc, P₀, ?_⟩
  intro X M Q d a b m hC hP hd hdX ha hcop hb hdvd hev hm1 hm2
  obtain ⟨h256, -, -, -, hsmall, -, -, hXQ, -, -⟩ := hC
  have hX : 0 < X := by linarith
  have hna : ∀ p : ℕ, p.Prime → p ∣ d → ¬ ((p:ℤ) ∣ (m:ℤ) - (a:ℤ)) := by
    intro p hp hpd hpm
    have h1 : (p:ℤ) ∣ (m:ℤ) - (a:ℤ) - (b:ℤ) := (Int.natCast_dvd_natCast.mpr hpd).trans hdvd
    have h3 := Int.dvd_sub hpm h1
    have h4 : (m:ℤ) - (a:ℤ) - ((m:ℤ) - (a:ℤ) - (b:ℤ)) = (b:ℤ) := by ring
    rw [h4] at h3
    have h5 : p ∣ Nat.gcd b d := Nat.dvd_gcd (Int.natCast_dvd_natCast.mp h3) hpd
    rw [Nat.Coprime.gcd_eq_one hb] at h5
    exact hp.one_lt.ne' (Nat.dvd_one.mp h5)
  rw [twistModel_coeff_support hX hsmall hd ha hcop hna, Complex.div_natCast_re]
  have hmpos : 0 < m := by
    have h6 : (0:ℝ) < (m:ℝ) := by linarith
    exact Nat.cast_pos.mp h6
  have hmd : m * d ≤ Q^8 := by
    have h7 : (m:ℝ) * (d:ℝ) ≤ (Q:ℝ)^8 := by
      calc (m:ℝ) * (d:ℝ) ≤ X * X := mul_le_mul hm2 hdX (Nat.cast_nonneg d) hX.le
        _ ≤ (Q:ℝ)^4 * (Q:ℝ)^4 := mul_le_mul hXQ hXQ hX.le (pow_nonneg (Nat.cast_nonneg Q) 4)
        _ = (Q:ℝ)^8 := by ring
    refine (Nat.cast_le (α := ℝ)).mp ?_
    rw [Nat.cast_mul, Nat.cast_pow]
    exact h7
  have key := h Q (m*d) m X hP hX (by linarith) hm2 (Nat.mul_pos hmpos hd) hmd (hev.mul_right d)
  have htot : 0 < (d.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)
  have htle : (d.totient : ℝ) ≤ (d:ℝ) := Nat.cast_le.mpr (Nat.totient_le d)
  calc c*X/(d:ℝ) ≤ c*X/(d.totient:ℝ) :=
        div_le_div_of_nonneg_left (mul_pos hc hX).le htot htle
    _ ≤ (twistCoefficient X Q (m*d) m).re / (d.totient:ℝ) :=
        div_le_div_of_nonneg_right key htot.le

/-! ### Assembly of the window inequality -/

theorem window_at_scale_aux1 {Z c X d C₁ C₂ Y J D : ℝ} (hc : 0 < c) (hX : 0 < X) (hd : 0 < d)
    (hZ : 0 ≤ Z) (hK : 2*C₂/c*d*Y ≤ X) (h1 : Z*(c*X/d) ≤ D + Z*(C₂*Y))
    (h2 : D^8 ≤ C₁*(X^8*Y)*J) : Z^8 ≤ C₁*(2/c)^8*d^8*Y*J := by
  have e1 : 2*C₂/c*d*Y = 2*C₂*d*Y/c := by ring
  rw [e1, div_le_iff₀ hc] at hK
  have e2 : Z*(c*X/d) = Z*(c*X)/d := by ring
  rw [e2, div_le_iff₀ hd] at h1
  have h3 : Z*(2*C₂*d*Y) ≤ Z*(X*c) := mul_le_mul_of_nonneg_left hK hZ
  have h4 : Z*(c*X) ≤ 2*d*D := by linarith
  have h5 : (Z*(c*X))^8 ≤ (2*d*D)^8 :=
    pow_le_pow_left₀ (mul_nonneg hZ (mul_pos hc hX).le) h4 8
  have h6 : 2^8*d^8*D^8 ≤ 2^8*d^8*(C₁*(X^8*Y)*J) :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg (pow_pos two_pos 8).le (pow_pos hd 8).le)
  have e3 : C₁*(2/c)^8*d^8*Y*J = 2^8*d^8*C₁*Y*J/c^8 := by
    rw [div_pow]
    ring
  rw [e3, le_div_iff₀ (pow_pos hc 8)]
  refine le_of_mul_le_mul_right ?_ (pow_pos hX 8)
  calc Z^8*c^8*X^8 = (Z*(c*X))^8 := by ring
    _ ≤ (2*d*D)^8 := h5
    _ = 2^8*d^8*D^8 := by ring
    _ ≤ 2^8*d^8*(C₁*(X^8*Y)*J) := h6
    _ = 2^8*d^8*C₁*Y*J*X^8 := by ring

theorem window_at_scale {ε : ℝ} (he : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∃ P₀ : ℕ, ∃ K : ℝ,
    ∀ (X : ℝ) (M Q d a b : ℕ), Cutoffs X M Q → P₀ ≤ Q → 0 < d → (d:ℝ) ≤ X →
    (Q:ℝ)*d ≤ Real.sqrt X → K*(d:ℝ)*X^(1/2+ε) ≤ X → a < d → a.Coprime d → b.Coprime d →
    ∀ (A : Finset ℕ) (μ : ℕ → ℕ),
      (∀ n ∈ A, X < 2*(μ n : ℝ) ∧ (μ n : ℝ) ≤ X ∧ Even (μ n) ∧
        (d:ℤ) ∣ (μ n : ℤ) - (a:ℤ) - (b:ℤ) ∧
        ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = μ n ∧ p % d = a) →
      (A.card : ℝ)^8 ≤ C * (d:ℝ)^8 * X^(1/2+ε) * ∫ x, ‖kernel A μ x‖^8 ∂haarAddCircle := by
  obtain ⟨c, hc, P₀, hlow⟩ := model_coefficient_lower
  obtain ⟨C₁, hC₁, herr⟩ := error_eighth_power he
  obtain ⟨C₂, hC₂, hexc⟩ := exceptional_coefficient_bound he
  refine ⟨C₁*(2/c)^8, mul_pos hC₁ (pow_pos (div_pos two_pos hc) 8), P₀, 2*C₂/c, ?_⟩
  intro X M Q d a b hcut hP hd hdX hQd hK had hca hcb A μ hA
  have hX : (256:ℝ) ≤ X := hcut.1
  have hX0 : (0:ℝ) < X := by linarith
  have hdr : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have h1 : (A.card:ℝ) * (c*X/d) ≤
      ‖∑ n ∈ A, fourierCoeff (twistModel X Q d a) (μ n : ℤ)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.re_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun n hn => by
      obtain ⟨g1, g2, g3, g4, _⟩ := hA n hn
      exact hlow X M Q d a b (μ n) hcut hP hd hdX had hca hcb g4 g3 g1 g2
  have h2 : ‖∑ n ∈ A, fourierCoeff (fun t => classSeries X d a t * primeSeries X t)
      (μ n : ℤ)‖ ≤ (A.card:ℝ) * (C₂ * X^(1/2+ε)) := by
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun n hn => by
      obtain ⟨g1, g2, _, _, g5⟩ := hA n hn
      have g6 : 1 ≤ μ n := Nat.one_le_cast.mp (by linarith : (1:ℝ) ≤ (μ n : ℝ))
      exact hexc X d a (μ n) (by linarith) g6 g2 g5
  have h3 := norm_sub_norm_le (∑ n ∈ A, fourierCoeff (twistModel X Q d a) (μ n : ℤ))
    (∑ n ∈ A, fourierCoeff (fun t => classSeries X d a t * primeSeries X t) (μ n : ℤ))
  have h4 := herr X M Q d a A μ hcut hd hQd
  have h5 : X^(17/2+ε) = X^8 * X^(1/2+ε) := by
    rw [show (17/2+ε : ℝ) = ((8:ℕ):ℝ) + (1/2+ε) by rw [Nat.cast_ofNat]; ring,
      Real.rpow_add hX0, Real.rpow_natCast]
  rw [h5] at h4
  exact window_at_scale_aux1 hc hX0 hdr (Nat.cast_nonneg _) hK (by linarith) h4

theorem log_power_small (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (K : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K * (1 + Real.log N)^k ≤ (N:ℝ)^δ := by
  have hk : (0:ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = δ / ((k + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact div_pos hδ hk
  have hsd : δ = s * ((k + 1 : ℕ) : ℝ) := by rw [hs, div_mul_cancel₀ δ hk.ne']
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 + 1 / s := ⟨_, rfl⟩
  have hc0 : 0 < c := by have := one_div_pos.mpr hs0; linarith
  have hT0 : 0 ≤ |K| * c ^ k := mul_nonneg (abs_nonneg K) (pow_nonneg hc0.le k)
  refine ⟨⌈(|K| * c ^ k) ^ s⁻¹⌉₊ + 1, fun N hN => ?_⟩
  have hN1 : (1:ℝ) ≤ N := Nat.one_le_cast.mpr (le_trans (Nat.le_add_left 1 _) hN)
  have hNT : (|K| * c ^ k) ^ s⁻¹ ≤ N :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (Nat.le_add_right _ 1) hN))
  have hN0 : (0:ℝ) ≤ N := le_trans zero_le_one hN1
  have hy1 : 1 ≤ (N:ℝ) ^ s := Real.one_le_rpow hN1 hs0.le
  have hlog : Real.log N ≤ (N:ℝ) ^ s / s := Real.log_le_rpow_div hN0 hs0
  have hl0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have h1 : 1 + Real.log N ≤ c * (N:ℝ) ^ s := by
    have : c * (N:ℝ) ^ s = (N:ℝ) ^ s + (N:ℝ) ^ s / s := by rw [hc]; ring
    linarith
  have h2 : (1 + Real.log N) ^ k ≤ c ^ k * ((N:ℝ) ^ s) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) h1 k
  have h3 : |K| * c ^ k ≤ (N:ℝ) ^ s := by
    have h4 := Real.rpow_le_rpow (Real.rpow_nonneg hT0 _) hNT hs0.le
    rwa [Real.rpow_inv_rpow hT0 hs0.ne'] at h4
  have h5 : (N:ℝ) ^ δ = ((N:ℝ) ^ s) ^ (k + 1) := by
    rw [hsd, Real.rpow_mul hN0, Real.rpow_natCast]
  have h6 : 0 ≤ (1 + Real.log N) ^ k := pow_nonneg (by linarith) k
  have h7 : 0 ≤ ((N:ℝ) ^ s) ^ k := pow_nonneg (by linarith) k
  calc K * (1 + Real.log N) ^ k ≤ |K| * (1 + Real.log N) ^ k :=
        mul_le_mul_of_nonneg_right (le_abs_self K) h6
    _ ≤ |K| * (c ^ k * ((N:ℝ) ^ s) ^ k) := mul_le_mul_of_nonneg_left h2 (abs_nonneg K)
    _ = (|K| * c ^ k) * ((N:ℝ) ^ s) ^ k := by ring
    _ ≤ (N:ℝ) ^ s * ((N:ℝ) ^ s) ^ k := mul_le_mul_of_nonneg_right h3 h7
    _ = (N:ℝ) ^ δ := by rw [h5]; ring

theorem size_conditions (k U : ℕ) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/8) (X₀ K : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ X : ℕ, N^4 ≤ X → X ≤ U*N^4 → ∀ d : ℕ, 1 ≤ d →
      (d:ℝ) ≤ (1 + Real.log N)^k →
      2 ≤ N ∧ X₀ ≤ (X:ℝ) ∧ 2*(X:ℝ)^(1/4:ℝ)*d ≤ Real.sqrt X ∧ (d:ℝ) ≤ X ∧
        K*(d:ℝ)*(X:ℝ)^(1/2+ε) ≤ X ∧ (d:ℝ)^8*(X:ℝ)^(1/2+ε) ≤ (U:ℝ)*(N:ℝ)^(2+8*ε) := by
  obtain ⟨N₁, h1⟩ := log_power_small k (δ := 1) one_pos 2
  obtain ⟨N₂, h2⟩ := log_power_small k (δ := 3/2) (by norm_num) (max K 0)
  obtain ⟨N₃, h3⟩ := log_power_small (8*k) (δ := 4*ε) (by linarith) 1
  refine ⟨max (max 2 ⌈X₀⌉₊) (max N₁ (max N₂ N₃)), fun N hN X hX hXU d hd hdk => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN2, hNc⟩, hN1, hN2', hN3⟩ := hN
  have a1 := h1 N hN1
  have a2 := h2 N hN2'
  have a3 := h3 N hN3
  rw [Real.rpow_one] at a1
  rw [one_mul, pow_mul'] at a3
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : (0:ℝ) ≤ N := by linarith
  have hNp : (0:ℝ) < N := by linarith
  have hXr : (N:ℝ)^4 ≤ X := by exact_mod_cast hX
  have hXU' : (X:ℝ) ≤ U*(N:ℝ)^4 := by exact_mod_cast hXU
  have hN4 : (N:ℝ) ≤ (N:ℝ)^4 := le_self_pow₀ (by linarith) (by norm_num)
  have hXN : (N:ℝ) ≤ X := le_trans hN4 hXr
  have hXp : (0:ℝ) < X := by linarith
  have hX1 : (1:ℝ) ≤ X := by linarith
  have hd0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have hL : (0:ℝ) ≤ (1 + Real.log N)^k := le_trans hd0 hdk
  have hU1 : (1:ℝ) ≤ U := by
    have hU : 1 ≤ U := by
      rcases Nat.eq_zero_or_pos U with h | h
      · rw [h, zero_mul] at hXU
        have h4 : 0 < N^4 := pow_pos (by omega) 4
        omega
      · exact h
    exact_mod_cast hU
  have hq : (N:ℝ) ≤ (X:ℝ)^(1/4:ℝ) := by
    have e : ((N:ℝ)^4)^(1/4:ℝ) = N := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
      norm_num
    calc (N:ℝ) = ((N:ℝ)^4)^(1/4:ℝ) := e.symm
      _ ≤ (X:ℝ)^(1/4:ℝ) := Real.rpow_le_rpow (pow_nonneg hN0 4) hXr (by norm_num)
  have hq0 : (0:ℝ) ≤ (X:ℝ)^(1/4:ℝ) := le_trans hN0 hq
  have h32 : (N:ℝ)^(3/2:ℝ) ≤ (X:ℝ)^(1/2-ε) := by
    have e : ((N:ℝ)^4)^(3/8:ℝ) = (N:ℝ)^(3/2:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
      norm_num
    calc (N:ℝ)^(3/2:ℝ) = ((N:ℝ)^4)^(3/8:ℝ) := e.symm
      _ ≤ (X:ℝ)^(3/8:ℝ) := Real.rpow_le_rpow (pow_nonneg hN0 4) hXr (by norm_num)
      _ ≤ (X:ℝ)^(1/2-ε) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hs : (X:ℝ)^(1/2-ε) * (X:ℝ)^(1/2+ε) = X := by
    rw [← Real.rpow_add hXp, show (1/2-ε) + (1/2+ε) = 1 by ring, Real.rpow_one]
  have hp0 : (0:ℝ) ≤ (X:ℝ)^(1/2+ε) := Real.rpow_nonneg hXp.le _
  have hup : (X:ℝ)^(1/2+ε) ≤ U*(N:ℝ)^(2+4*ε) := by
    have e : ((N:ℝ)^4)^(1/2+ε) = (N:ℝ)^(2+4*ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
      congr 1
      push_cast
      ring
    have hUe : (U:ℝ)^(1/2+ε) ≤ U := by
      have hh := Real.rpow_le_rpow_of_exponent_le hU1 (show 1/2+ε ≤ 1 by linarith)
      rwa [Real.rpow_one] at hh
    calc (X:ℝ)^(1/2+ε) ≤ ((U:ℝ)*(N:ℝ)^4)^(1/2+ε) :=
          Real.rpow_le_rpow hXp.le hXU' (by linarith)
      _ = (U:ℝ)^(1/2+ε) * (N:ℝ)^(2+4*ε) := by
          rw [Real.mul_rpow (Nat.cast_nonneg U) (pow_nonneg hN0 4), e]
      _ ≤ U*(N:ℝ)^(2+4*ε) := mul_le_mul_of_nonneg_right hUe (Real.rpow_nonneg hN0 _)
  refine ⟨hN2, ?_, ?_, ?_, ?_, ?_⟩
  · have hc := Nat.le_ceil X₀
    have hc' : ((⌈X₀⌉₊ : ℕ) : ℝ) ≤ N := by exact_mod_cast hNc
    linarith
  · rw [Real.sqrt_eq_rpow, show (1/2:ℝ) = 1/4 + 1/4 by norm_num, Real.rpow_add hXp]
    have h2d : 2*(d:ℝ) ≤ (X:ℝ)^(1/4:ℝ) := by linarith
    calc 2*(X:ℝ)^(1/4:ℝ)*d = (X:ℝ)^(1/4:ℝ)*(2*d) := by ring
      _ ≤ (X:ℝ)^(1/4:ℝ)*(X:ℝ)^(1/4:ℝ) := mul_le_mul_of_nonneg_left h2d hq0
  · linarith
  · have hK : K*(d:ℝ) ≤ (X:ℝ)^(1/2-ε) := by
      have b1 : K*(d:ℝ) ≤ max K 0 * d := mul_le_mul_of_nonneg_right (le_max_left _ _) hd0
      have b2 : max K 0 * (d:ℝ) ≤ max K 0 * (1 + Real.log N)^k :=
        mul_le_mul_of_nonneg_left hdk (le_max_right _ _)
      linarith
    calc K*(d:ℝ)*(X:ℝ)^(1/2+ε) ≤ (X:ℝ)^(1/2-ε)*(X:ℝ)^(1/2+ε) :=
          mul_le_mul_of_nonneg_right hK hp0
      _ = X := hs
  · have hd8 : (d:ℝ)^8 ≤ (N:ℝ)^(4*ε) := le_trans (pow_le_pow_left₀ hd0 hdk 8) a3
    calc (d:ℝ)^8*(X:ℝ)^(1/2+ε) ≤ (N:ℝ)^(4*ε)*((U:ℝ)*(N:ℝ)^(2+4*ε)) :=
          mul_le_mul hd8 hup hp0 (Real.rpow_nonneg hN0 _)
      _ = (U:ℝ)*(N:ℝ)^(2+8*ε) := by
          have e2 : (N:ℝ)^(2+8*ε) = (N:ℝ)^(4*ε) * (N:ℝ)^(2+4*ε) := by
            rw [← Real.rpow_add hNp]
            congr 1
            ring
          rw [e2]
          ring

theorem window_general (k U : ℕ) {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → ∀ X : ℕ, N^4 ≤ X → X ≤ U*N^4 → ∀ d a b : ℕ, 1 ≤ d →
    (d:ℝ) ≤ (1 + Real.log N)^k → a < d → a.Coprime d → b.Coprime d →
    ∀ (A : Finset ℕ) (μ : ℕ → ℕ),
      (∀ n ∈ A, X < 2*μ n ∧ μ n ≤ X ∧ Even (μ n) ∧ (d:ℤ) ∣ (μ n : ℤ) - (a:ℤ) - (b:ℤ) ∧
        ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = μ n ∧ p % d = a) →
      (A.card : ℝ)^8 ≤ C * (N:ℝ)^(2+η) * ∫ x, ‖kernel A μ x‖^8 ∂haarAddCircle := by
  obtain ⟨ε, he, he', he8⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/8 ∧ 8*ε ≤ η :=
    ⟨min (η/8) (1/8), lt_min (by linarith) (by positivity), min_le_right _ _,
      by linarith [min_le_left (η/8) (1/8)]⟩
  obtain ⟨C, hC, P₀, K, H⟩ := window_at_scale he
  obtain ⟨X₀, -, Hc⟩ := arc_cutoffs P₀
  obtain ⟨N₀, HN⟩ := size_conditions k U he he' X₀ K
  refine ⟨C*((U:ℝ)+1), mul_pos hC (by linarith [(Nat.cast_nonneg U : (0:ℝ) ≤ U)]), N₀, ?_⟩
  intro N hN X hX1 hX2 d a b hd hdl ha hca hcb A μ hA
  obtain ⟨h2, hXX, hQd, hdX, hK, hfin⟩ := HN N hN X hX1 hX2 d hd hdl
  obtain ⟨M, Q, hPQ, hcut⟩ := Hc X hXX
  have hq : (Q:ℝ) ≤ 2*(X:ℝ)^(1/4:ℝ) := hcut.2.2.2.2.2.2.2.2.2
  have hQd' : (Q:ℝ)*d ≤ Real.sqrt X :=
    (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg d)).trans hQd
  have hw := H X M Q d a b hcut hPQ (by omega) hdX hQd' hK ha hca hcb A μ (fun n hn => by
    obtain ⟨h1, h3, h4, h5, h6⟩ := hA n hn
    exact ⟨by exact_mod_cast h1, Nat.cast_le.mpr h3, h4, h5, h6⟩)
  have hJ : 0 ≤ ∫ x, ‖kernel A μ x‖^8 ∂haarAddCircle :=
    integral_nonneg (fun x => pow_nonneg (norm_nonneg _) 8)
  have hN1 : (1:ℝ) ≤ N := Nat.one_le_cast.mpr (by omega)
  have hpow : (N:ℝ)^(2+8*ε) ≤ (N:ℝ)^(2+η) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hNp : 0 ≤ (N:ℝ)^(2+η) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hU : (0:ℝ) ≤ U := Nat.cast_nonneg U
  have h1 : (d:ℝ)^8*(X:ℝ)^(1/2+ε) ≤ ((U:ℝ)+1)*(N:ℝ)^(2+η) :=
    hfin.trans ((mul_le_mul_of_nonneg_left hpow hU).trans
      (mul_le_mul_of_nonneg_right (by linarith) hNp))
  calc (A.card:ℝ)^8
      ≤ C * (d:ℝ)^8 * (X:ℝ)^(1/2+ε) * ∫ x, ‖kernel A μ x‖^8 ∂haarAddCircle := hw
    _ = C * ((d:ℝ)^8 * (X:ℝ)^(1/2+ε)) * ∫ x, ‖kernel A μ x‖^8 ∂haarAddCircle := by ring
    _ ≤ C * (((U:ℝ)+1)*(N:ℝ)^(2+η)) * ∫ x, ‖kernel A μ x‖^8 ∂haarAddCircle :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC.le) hJ
    _ = C*((U:ℝ)+1) * (N:ℝ)^(2+η) * ∫ x, ‖kernel A μ x‖^8 ∂haarAddCircle := by ring

end QuarticGRH

/-! ### Verified inputs restated (proofs are the verified modules, see the plan) -/

namespace WeycherSingleBlock
open Finset Filter
open scoped Classical
noncomputable section

def compatible (m : ℤ) (d a b : ℕ) : Prop := (d:ℤ) ∣ m - a - b

def represented (m : ℤ) (d a : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p:ℤ) + q = m ∧ Nat.mod p d = a

def badIndices (P : Polynomial ℤ) (N d a b : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter fun n =>
    compatible (2*P.eval (n:ℤ)) d a b ∧ ¬ represented (2*P.eval (n:ℤ)) d a

theorem absorb_log_power (c : ℝ) (j : ℕ) {η : ℝ} (hη : 0<η) :
    ∀ᶠ n : ℕ in atTop, c*(1+Real.log n)^j ≤ (n:ℝ)^η := by
  have divb := ((isLittleO_log_rpow_rpow_atTop (j:ℝ) hη).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).bound
    (by positivity : 0 < 1/(max c 1 * 2^j))
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  filter_upwards [divb,hlog] with n hb hn
  change 1 ≤ Real.log (n:ℝ) at hn
  have hm : 0 < max c 1 := zero_lt_one.trans_le (le_max_right ..)
  have hp : 0 < max c 1*2^j := by positivity
  have cut : (Real.log n)^j ≤ 1/(max c 1*2^j)*(n:ℝ)^η := by
    simpa only [Function.comp_apply, Real.rpow_natCast, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (zero_le_one.trans hn) j),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) η)] using hb
  calc
    _ ≤ max c 1 * (2*Real.log n)^j := mul_le_mul (le_max_left ..)
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)
    _ = (max c 1*2^j)*(Real.log n)^j := by rw [mul_pow]; ring
    _ ≤ (max c 1*2^j)*(1/(max c 1*2^j)*(n:ℝ)^η) :=
      mul_le_mul_of_nonneg_left cut hp.le
    _ = _ := by field_simp

def indexBlock (P : Polynomial ℤ) (M d a b : ℕ) : Finset ℕ :=
  (badIndices P (2*M) d a b).filter (fun n => M ≤ n ∧ n < 2*M)

theorem log_window {N M : ℕ} (hm : 1≤M) (hn : 1≤N) (window : N ≤ M^2) (k : ℕ) :
    (1+Real.log N)^k ≤ (1+Real.log M)^(2*k) := by
  have m1 : (1:ℝ) ≤ M := by exact_mod_cast hm
  have n1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  have h := Real.log_le_log (zero_lt_one.trans_le n1)
    (show (N:ℝ)≤(M:ℝ)^2 by exact_mod_cast window)
  rw [Real.log_pow] at h
  norm_num at h
  rw [pow_mul]
  apply pow_le_pow_left₀ (by have := Real.log_nonneg n1; positivity)
  nlinarith [sq_nonneg (Real.log M)]

theorem log_blocks (N : ℕ) (hn : 1≤N) :
    ((Nat.log 2 N + 1:ℕ):ℝ) ≤ 3*(1+Real.log N) := by
  have n1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  have lb := Real.natLog_le_logb N 2
  rw [Real.logb] at lb
  have hl : (1/2:ℝ)≤Real.log 2 := by linarith [Real.log_two_gt_d9]
  have prod := (le_div_iff₀ (by linarith : (0:ℝ)<Real.log 2)).mp lb
  have pos := Nat.cast_nonneg (α:=ℝ) (Nat.log 2 N)
  push_cast
  nlinarith [mul_nonneg pos (sub_nonneg.mpr hl),Real.log_nonneg n1]

theorem count_index_blocks {P : Polynomial ℤ} {N d a b k : ℕ} {C r : ℝ}
    (hn : 2≤N) (hd : (d:ℝ)≤(1+Real.log N)^k) (hc : 1≤C) (hr : 1/2≤r)
    (blocks : ∀ M : ℕ, 2≤M → M≤N → (d:ℝ)≤(1+Real.log M)^(2*k) →
      ((indexBlock P M d a b).card:ℝ) ≤ C*(M:ℝ)^r) :
    ((badIndices P N d a b).card:ℝ) ≤ 3*C*(1+Real.log N)*(N:ℝ)^r := by
  classical
  let S := badIndices P N d a b
  let J := range (Nat.log 2 N+1)
  let row := fun j : ℕ => S.filter (fun n => Nat.log 2 n=j)
  have n1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have non : 0≤r := by linarith
  have scope {n : ℕ} (h : n∈S) : n∈Icc 1 N := (mem_filter.mp h).1
  have member {n j : ℕ} (h : n∈row j) : n∈Ico (2^j) (2*(2^j)) := by
    obtain ⟨hs,hj⟩ := mem_filter.mp h
    have nz : n≠0 := by have := (mem_Icc.mp (scope hs)).1; omega
    have lo := Nat.pow_log_le_self 2 nz
    have hi := Nat.lt_pow_succ_log_self (by decide : 1<2) n
    rw [hj] at lo hi
    exact mem_Ico.mpr ⟨lo,by simpa [pow_succ',Nat.succ_eq_add_one] using hi⟩
  have one (j : ℕ) (hj : j∈J) : ((row j).card:ℝ) ≤ C*(N:ℝ)^r := by
    let M := 2^j
    have m1 : 1≤M := Nat.one_le_pow _ _ (by decide)
    have mN : M≤N := (Nat.pow_le_pow_right (by decide : (0:ℕ)<2)
      (Nat.le_of_lt_succ (mem_range.mp hj))).trans (Nat.pow_log_le_self 2 (by omega))
    by_cases sm : M^2≤N
    · have cap : (row j).card ≤ M := (card_le_card (show row j ⊆ Ico M (2*M) from
        fun _ h => member h)).trans (by simp; omega)
      have ms : (M:ℝ) ≤ Real.sqrt N := by
        apply (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr
        exact_mod_cast sm
      calc
        _ ≤ (M:ℝ) := by exact_mod_cast cap
        _ ≤ Real.sqrt N := ms
        _ = (N:ℝ)^(1/2:ℝ) := Real.sqrt_eq_rpow _
        _ ≤ (N:ℝ)^r := Real.rpow_le_rpow_of_exponent_le n1 hr
        _ ≤ _ := (le_mul_iff_one_le_left (Real.rpow_pos_of_pos (zero_lt_one.trans_le n1) _)).mpr hc
    · have m2 : 2≤M := by by_contra! h; interval_cases M; omega
      have sub : row j ⊆ indexBlock P M d a b := by
        intro n h
        have hsrc := (mem_filter.mp h).1
        have hbox := mem_Ico.mp (member h)
        have hpos := (mem_Icc.mp (scope hsrc)).1
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos,hbox.2.le⟩,(mem_filter.mp hsrc).2⟩,hbox⟩
      calc
        _ ≤ ((indexBlock P M d a b).card:ℝ) := by exact_mod_cast card_le_card sub
        _ ≤ C*(M:ℝ)^r := blocks M m2 mN (hd.trans (log_window m1 (by omega) (by omega) k))
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast mN) non) (zero_le_one.trans hc)
  have partition : (∑ j∈J, ((row j).card:ℝ)) = (S.card:ℝ) := by
    have h := sum_fiberwise_of_maps_to (t:=J) (g:=Nat.log 2) (s:=S)
      (fun n hn => mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp (scope hn)).2)))
      (fun _ => (1:ℝ))
    simpa [row] using h
  change (S.card:ℝ) ≤ _
  rw [←partition]
  calc
    _ ≤ ∑ _j ∈ J, C*(N:ℝ)^r := sum_le_sum one
    _ = ((Nat.log 2 N +1:ℕ):ℝ)*(C*(N:ℝ)^r) := by simp [J]
    _ ≤ (3*(1+Real.log N))*(C*(N:ℝ)^r) :=
      mul_le_mul_of_nonneg_right (log_blocks N (by omega)) (by positivity)
    _ = _ := by ring


theorem frozen_from_index_blocks (P : Polynomial ℤ)
    (blocks : ∀ h : ℕ, ∀ η : ℝ, 0<η →
      ∃ C : ℝ, 0<C ∧ ∀ M : ℕ, 2≤M → ∀ d a b : ℕ, 2≤d →
      (d:ℝ)≤(1+Real.log M)^h → a<d → b<d → a.Coprime d → b.Coprime d →
      ((indexBlock P M d a b).card:ℝ) ≤ C*(M:ℝ)^(3/4+η:ℝ)) :
    ∀ k : ℕ, ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 2≤N → ∀ d a b : ℕ, 2≤d →
      (d:ℝ)≤(1+Real.log N)^k → a<d → b<d → a.Coprime d → b.Coprime d →
      let bad := fun n : ℕ => let m := 2*P.eval (n:ℤ)
        ((d:ℤ)∣m-(a:ℤ)-(b:ℤ)) ∧ ¬∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
          (p:ℤ)+(q:ℤ)=m ∧ Nat.mod p d=a
      (((Icc 1 N).filter bad).card:ℝ) ≤ C*(N:ℝ)^(3/4+ε:ℝ) := by
  classical
  intro k ε hε
  obtain ⟨c,hc,each⟩ := blocks (2*k) (ε/2) (half_pos hε)
  let c' := max 1 c
  have c1 : 1≤c' := le_max_left ..
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (absorb_log_power (3*c') 1 (half_pos hε))
  refine ⟨(N₀:ℝ)+1,by positivity,?_⟩
  intro N hN d a b d1 hd ha hb ac bc
  suffices h : ((badIndices P N d a b).card:ℝ) ≤ ((N₀:ℝ)+1)*(N:ℝ)^(3/4+ε:ℝ) by
    refine le_trans (le_of_eq ?_) h
    apply congrArg (fun t : Finset ℕ => (t.card : ℝ))
    ext n
    simp only [badIndices, Finset.mem_filter]
    rfl
  have n1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
  have np := zero_lt_one.trans_le n1
  have power : (1:ℝ) ≤ (N:ℝ)^(3/4+ε:ℝ) := Real.one_le_rpow n1 (by linarith)
  by_cases above : N₀≤N
  · have row (M : ℕ) (m2 : 2≤M) (_ : M≤N) (dm : (d:ℝ)≤(1+Real.log M)^(2*k)) :
        ((indexBlock P M d a b).card:ℝ) ≤ c'*(M:ℝ)^(3/4+ε/2:ℝ) :=
      (each M m2 d a b d1 dm ha hb ac bc).trans (mul_le_mul_of_nonneg_right
        (le_max_right ..) (by positivity))
    have cost := count_index_blocks hN hd c1 (r:=3/4+ε/2) (by linarith) row
    have L := hN₀ N above
    rw [pow_one] at L
    calc
      _ ≤ 3*c'*(1+Real.log N)*(N:ℝ)^(3/4+ε/2:ℝ) := cost
      _ ≤ (N:ℝ)^(ε/2)*(N:ℝ)^(3/4+ε/2:ℝ) :=
        mul_le_mul_of_nonneg_right L (by positivity)
      _ = (N:ℝ)^(3/4+ε:ℝ) := by rw [←Real.rpow_add np]; congr 1; ring
      _ ≤ _ := (le_mul_iff_one_le_left (zero_lt_one.trans_le power)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) N₀])
  · have small : (badIndices P N d a b).card ≤ N :=
      (card_filter_le ..).trans (by simp)
    calc
      _ ≤ (N₀:ℝ) := by exact_mod_cast small.trans (by omega : N≤N₀)
      _ ≤ (N₀:ℝ)+1 := by linarith
      _ ≤ _ := (le_mul_iff_one_le_right (by positivity)).mpr power


def lowerHeight (P : Polynomial ℤ) := ∑ i ∈ range 4, (P.coeff i).natAbs
def upperFactor (P : Polynomial ℤ) := 16*(2*P.leadingCoeff.natAbs+1)

theorem polynomial_window (P : Polynomial ℤ) (degree : P.natDegree=4) (lead : 0<P.leadingCoeff)
    {M n : ℕ} (large : 2*lowerHeight P+1 ≤ M) (low : M≤n) (high : n≤2*M) :
    ((M^4:ℕ):ℤ) ≤ 2*P.eval (n:ℤ) ∧
    2*P.eval (n:ℤ) ≤ ((upperFactor P*M^4:ℕ):ℤ) := by
  have n1 : 1≤n := by omega
  have z1 : (1:ℤ)≤n := by exact_mod_cast n1
  have np := zero_le_one.trans z1
  let T := ∑ i ∈ range 4, P.coeff i*(n:ℤ)^i
  have sum : P.eval (n:ℤ) = T+P.leadingCoeff*(n:ℤ)^4 := by
    rw [Polynomial.eval_eq_sum_range,degree,sum_range_succ]
    rw [show P.coeff 4=P.leadingCoeff from degree ▸ P.coeff_natDegree]
  have ab : |T| ≤ (lowerHeight P:ℤ)*(n:ℤ)^3 := by
    calc
      _ ≤ ∑ i ∈ range 4, |P.coeff i*(n:ℤ)^i| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ i ∈ range 4, (P.coeff i).natAbs*(n:ℤ)^3 := by
        refine sum_le_sum fun i hi => ?_
        rw [abs_mul,abs_of_nonneg (pow_nonneg np i),Int.natCast_natAbs]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ z1 (by have := mem_range.mp hi; omega)) (abs_nonneg _)
      _ = _ := by simp [lowerHeight,sum_mul]
  have th : 2*(lowerHeight P:ℤ) ≤ n := by exact_mod_cast (show 2*lowerHeight P≤n by omega)
  have len : 2*((lowerHeight P:ℤ)*(n:ℤ)^3) ≤ (n:ℤ)^4 := by
    convert mul_le_mul_of_nonneg_right th (pow_nonneg np 3) using 1 <;> ring
  have L : ((M^4:ℕ):ℤ) ≤ (n:ℤ)^4 := by exact_mod_cast Nat.pow_le_pow_left low 4
  have R : (n:ℤ)^4 ≤ 16*(M:ℤ)^4 := by
    calc
      _ ≤ (2*(M:ℤ))^4 := pow_le_pow_left₀ np (by exact_mod_cast high) 4
      _ = _ := by ring
  have lead1 : (1:ℤ)≤P.leadingCoeff := by omega
  have minor := abs_le.mp ab
  have big : (1:ℤ)*(n:ℤ)^4 ≤ P.leadingCoeff*(n:ℤ)^4 :=
    mul_le_mul_of_nonneg_right lead1 (pow_nonneg np 4)
  have coeff : 0≤2*P.leadingCoeff+1 := by omega
  have upper := mul_le_mul_of_nonneg_left R coeff
  rw [sum]
  refine ⟨L.trans (by nlinarith [minor.1]),?_⟩
  unfold upperFactor
  push_cast
  rw [abs_of_pos lead]
  nlinarith [minor.2]

def valueBlock (P : Polynomial ℤ) (M d a b X : ℕ) : Finset ℕ :=
  (indexBlock P M d a b).filter fun (n : ℕ) =>
    (X:ℤ) < 2*(2*P.eval (n:ℤ)) ∧ 2*P.eval (n:ℤ) ≤ (X:ℤ)

theorem value_cover {B U m : ℕ} (hB : 0<B) (hl : B ≤ m) (hu : m≤U*B) :
    ∃ z∈Icc 1 U, z*B < 2*m ∧ m≤z*B := by
  have hm : 0 < m := hB.trans_le hl
  let j := (m-1)/B
  have jlo : j*B ≤ m-1 := Nat.div_mul_le_self ..
  have jhi : m-1 < (j+1)*B := by
    have f : (m-1) % B < B := Nat.mod_lt _ hB
    have division_identity := Nat.mod_add_div (m-1) B
    dsimp [j]
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm ((m-1)/B) B]
    omega
  have small : j<U := by
    by_contra! h
    have big := Nat.mul_le_mul_right B h
    omega
  refine ⟨j+1,mem_Icc.mpr ⟨Nat.succ_pos j,Nat.succ_le_of_lt small⟩,?_,by omega⟩
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem index_le_value_sum (P : Polynomial ℤ) (degree : P.natDegree=4) (lead : 0<P.leadingCoeff)
    {M d a b : ℕ} (large : 2*lowerHeight P+1 ≤ M) :
    (indexBlock P M d a b).card ≤
      ∑ z∈Icc 1 (upperFactor P), (valueBlock P M d a b (z*M^4)).card := by
  classical
  have Mpos : 0<M := by omega
  have cap : indexBlock P M d a b ⊆ (Icc 1 (upperFactor P)).biUnion
      (fun z => valueBlock P M d a b (z*M^4)) := by
    intro n hn
    obtain ⟨hlo,hhi⟩ := (mem_filter.mp hn).2
    obtain ⟨lo,hi⟩ := polynomial_window P degree lead large hlo hhi.le
    let m := (2*P.eval (n:ℤ)).toNat
    have bot : (0:ℤ)≤2*P.eval (n:ℤ) := (Int.natCast_nonneg _).trans lo
    have eqm : (m:ℤ)=2*P.eval (n:ℤ) := Int.toNat_of_nonneg bot
    rw [←eqm] at lo hi
    obtain ⟨z,hz,one,two⟩ := value_cover (pow_pos Mpos 4)
      (show M^4 ≤ m by exact_mod_cast lo) (show m≤upperFactor P*M^4 by exact_mod_cast hi)
    refine mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hn,?_⟩⟩
    rw [←eqm]
    exact ⟨by exact_mod_cast one,by exact_mod_cast two⟩
  exact (card_le_card cap).trans (card_biUnion_le ..)


theorem index_block_from_values (P : Polynomial ℤ) (degree : P.natDegree=4) (lead : 0<P.leadingCoeff)
    {M d a b : ℕ} {B : ℝ} (large : 2*lowerHeight P+1 ≤ M)
    (vals : ∀ X : ℕ, M^4≤X → X≤upperFactor P*M^4 →
      ((valueBlock P M d a b X).card:ℝ) ≤ B) :
    ((indexBlock P M d a b).card:ℝ) ≤ (upperFactor P:ℝ)*B := by
  have h := index_le_value_sum P degree lead (d:=d) (a:=a) (b:=b) large
  calc
    _ ≤ ∑ z∈Icc 1 (upperFactor P), ((valueBlock P M d a b (z*M^4)).card:ℝ) := by exact_mod_cast h
    _ ≤ ∑ _z∈Icc 1 (upperFactor P), B := sum_le_sum fun z hz =>
      vals (z*M^4) (by simpa using Nat.mul_le_mul_right (M^4) (mem_Icc.mp hz).1)
        (Nat.mul_le_mul_right (M^4) (mem_Icc.mp hz).2)
    _ = _ := by simp

theorem frozen_from_value_blocks (P : Polynomial ℤ) (degree : P.natDegree=4) (lead : 0<P.leadingCoeff)
    (vals : ∀ k : ℕ, ∀ η : ℝ, 0<η → ∃ C : ℝ, 0<C ∧ ∃ M₀ : ℕ,
      ∀ M : ℕ, M₀≤M → 2≤M → ∀ X : ℕ, M^4≤X → X≤upperFactor P*M^4 →
      ∀ d a b : ℕ, 2≤d → (d:ℝ)≤(1+Real.log M)^k → a<d → b<d → a.Coprime d → b.Coprime d →
      ((valueBlock P M d a b X).card:ℝ) ≤ C*(M:ℝ)^(3/4+η:ℝ)) :
    ∀ k : ℕ, ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 2≤N → ∀ d a b : ℕ, 2≤d →
      (d:ℝ)≤(1+Real.log N)^k → a<d → b<d → a.Coprime d → b.Coprime d →
      let bad := fun n : ℕ => let m := 2*P.eval (n:ℤ)
        ((d:ℤ)∣m-(a:ℤ)-(b:ℤ)) ∧ ¬∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
          (p:ℤ)+(q:ℤ)=m ∧ Nat.mod p d=a
      (((Icc 1 N).filter bad).card:ℝ) ≤ C*(N:ℝ)^(3/4+ε:ℝ) := by
  apply frozen_from_index_blocks
  intro k η hη
  obtain ⟨C,hC,M₀,bound⟩ := vals k η hη
  let K := max M₀ (2*lowerHeight P+1)
  let U := (upperFactor P:ℝ)*C
  have U0 : 0≤U := mul_nonneg (Nat.cast_nonneg _) hC.le
  refine ⟨U+(K:ℝ)+1,by positivity,?_⟩
  intro M hm d a b d1 dm ha hb ac bc
  have m1 : (1:ℝ)≤M := by exact_mod_cast (show 1≤M by omega)
  have pw : (1:ℝ) ≤ (M:ℝ)^(3/4+η:ℝ) := Real.one_le_rpow m1 (by linarith)
  by_cases high : K≤M
  · have large := (le_max_right ..).trans high
    have above := (le_max_left ..).trans high
    have row := index_block_from_values P degree lead (d:=d) (a:=a) (b:=b) large
      (fun X xlo xhi => bound M above hm X xlo xhi d a b d1 dm ha hb ac bc)
    apply row.trans
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by dsimp [U]; linarith [Nat.cast_nonneg (α:=ℝ) K])
      (zero_le_one.trans pw)
  · have small : (indexBlock P M d a b).card ≤ M :=
      (card_le_card (show indexBlock P M d a b ⊆ Ico M (2*M) from
        fun _ h => mem_Ico.mpr (mem_filter.mp h).2)).trans (by simp; omega)
    calc
      _ ≤ (K:ℝ) := by exact_mod_cast small.trans (by omega : M≤K)
      _ ≤ U+(K:ℝ)+1 := by linarith
      _ ≤ _ := (le_mul_iff_one_le_right (by positivity)).mpr pw


theorem leanWindowForParent (P : Polynomial ℤ) (degree : P.natDegree = 4) (lead : 0 < P.leadingCoeff) (window : ∀ (k : ℕ) (η : ℝ), 0 < η → ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℕ,
  ∀ M : ℕ, M₀ ≤ M → 2 ≤ M → ∀ X : ℕ, M ^ 4 ≤ X →
  X ≤ (16 * (2 * P.leadingCoeff.natAbs + 1)) * M ^ 4 →
  ∀ d a b : ℕ, 2 ≤ d → (d : ℝ) ≤ (1 + Real.log M) ^ k →
  a < d → b < d → a.Coprime d → b.Coprime d →
  let localBad := fun n : ℕ =>
    let m : ℤ := 2 * P.eval (n : ℤ)
    (X : ℤ) < 2 * m ∧ m ≤ (X : ℤ) ∧ (d : ℤ) ∣ m - a - b ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ℤ) + q = m ∧ p % d = a
  ∀ [DecidablePred localBad],
    (((Finset.Ico M (2 * M)).filter localBad).card : ℝ) ≤ C * (M : ℝ) ^ (3/4 + η)
) : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 < C ∧
  ∀ N : ℕ, 2 ≤ N → ∀ d a b : ℕ, 2 ≤ d → (d : ℝ) ≤ (1 + Real.log N) ^ k →
  a < d → b < d → a.Coprime d → b.Coprime d →
  let bad := fun n : ℕ =>
    let m : ℤ := 2 * P.eval (n : ℤ)
    (d : ℤ) ∣ m - a - b ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ℤ) + q = m ∧ p % d = a
  ∀ [DecidablePred bad],
    (((Finset.Icc 1 N).filter bad).card : ℝ) ≤ C * (N : ℝ) ^ (3/4 + ε)
 := by
  classical
  have localBound : ∀ k : ℕ, ∀ η : ℝ, 0<η → ∃ C : ℝ, 0<C ∧ ∃ M₀ : ℕ,
      ∀ M : ℕ, M₀≤M → 2≤M → ∀ X : ℕ, M^4≤X → X≤upperFactor P*M^4 →
      ∀ d a b : ℕ, 2≤d → (d:ℝ)≤(1+Real.log M)^k → a<d → b<d → a.Coprime d → b.Coprime d →
      ((valueBlock P M d a b X).card:ℝ) ≤ C*(M:ℝ)^(3/4+η:ℝ) := by
    intro k η pos
    obtain ⟨C, cp, M₀, row⟩ := window k η pos
    refine ⟨C, cp, M₀, ?_⟩
    intro M big m2 X xlo xhi d a b d2 dm ha hb ac bc
    let pred (n : ℕ) := let m : ℤ := 2 * P.eval (n : ℤ)
      (X : ℤ) < 2*m ∧ m ≤ (X : ℤ) ∧ (d : ℤ) ∣ m - a - b ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ℤ) + q = m ∧ p % d = a
    have est : (((Ico M (2*M)).filter pred).card : ℝ) ≤ C*(M:ℝ)^(3/4+η:ℝ) :=
      row M big m2 X xlo xhi d a b d2 dm ha hb ac bc
    refine le_trans ?_ est
    apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    simp only [valueBlock, indexBlock, badIndices, mem_filter, mem_Icc, mem_Ico] at hn ⊢
    obtain ⟨⟨⟨_, compat, miss⟩, lo, hi⟩, vlo, vhi⟩ := hn
    exact ⟨⟨lo,hi⟩,vlo,vhi,compat,miss⟩
  intro k ε he
  obtain ⟨C, cp, full⟩ := frozen_from_value_blocks P degree lead localBound k ε he
  refine ⟨C, cp, ?_⟩
  intro N n2 d a b d2 dm ha hb ac bc
  dsimp only
  intro dec
  have est := full N n2 d a b d2 dm ha hb ac bc
  refine le_trans (le_of_eq ?_) est
  apply congrArg (fun t : Finset ℕ => (t.card : ℝ))
  ext n
  simp only [Finset.mem_filter]
  rfl

end
end WeycherSingleBlock

namespace WeycherSingleBlock
noncomputable section
theorem compactWindowForParent : ∀ (P : Polynomial ℤ), P.natDegree = 4 → 0 < P.leadingCoeff →
  let tgt := fun n : ℕ => 2 * P.eval (n : ℤ)
  let bad := fun (d a b n : ℕ) => (d : ℤ) ∣ tgt n - a - b ∧
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ℤ) + q = tgt n ∧ p % d = a
  let adm := fun (k M d a b : ℕ) => 2 ≤ d ∧ (d : ℝ) ≤ (1 + Real.log M) ^ k ∧
    a < d ∧ b < d ∧ a.Coprime d ∧ b.Coprime d
  let cost := fun (t : Finset ℕ) (d a b : ℕ) (v : ℝ) =>
    ∀ [DecidablePred (bad d a b)], ((t.filter (bad d a b)).card : ℝ) ≤ v
  let win := fun (M X : ℕ) => (Finset.Ico M (2*M)).filter fun n =>
    (X : ℤ) < 2 * tgt n ∧ tgt n ≤ X
  let U := 16 * (2 * P.leadingCoeff.natAbs + 1)
  let size := fun (C : ℝ) (N : ℕ) (e : ℝ) => C * (N : ℝ) ^ (3/4 + e)
  (∀ (k : ℕ) (η : ℝ), 0 < η → ∃ C : ℝ, ∃ L : ℕ, 0 < C ∧
    ∀ M X d a b : ℕ, (L ≤ M ∧ 2 ≤ M ∧ M^4 ≤ X ∧ X ≤ U*M^4 ∧ adm k M d a b) →
    cost (win M X) d a b (size C M η)) →
  ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ N d a b : ℕ, (2 ≤ N ∧ adm k N d a b) →
    cost (Finset.Icc 1 N) d a b (size C N ε) := by
  have h : ∀ (P : Polynomial ℤ), P.natDegree = 4 → 0 < P.leadingCoeff → (∀ (k : ℕ) (η : ℝ), 0 < η → ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℕ,
  ∀ M : ℕ, M₀ ≤ M → 2 ≤ M → ∀ X : ℕ, M ^ 4 ≤ X →
  X ≤ (16 * (2 * P.leadingCoeff.natAbs + 1)) * M ^ 4 →
  ∀ d a b : ℕ, 2 ≤ d → (d : ℝ) ≤ (1 + Real.log M) ^ k →
  a < d → b < d → a.Coprime d → b.Coprime d →
  let localBad := fun n : ℕ =>
    let m : ℤ := 2 * P.eval (n : ℤ)
    (X : ℤ) < 2 * m ∧ m ≤ (X : ℤ) ∧ (d : ℤ) ∣ m - a - b ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ℤ) + q = m ∧ p % d = a
  ∀ [DecidablePred localBad],
    (((Finset.Ico M (2 * M)).filter localBad).card : ℝ) ≤ C * (M : ℝ) ^ (3/4 + η)
) → (∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 < C ∧
  ∀ N : ℕ, 2 ≤ N → ∀ d a b : ℕ, 2 ≤ d → (d : ℝ) ≤ (1 + Real.log N) ^ k →
  a < d → b < d → a.Coprime d → b.Coprime d →
  let bad := fun n : ℕ =>
    let m : ℤ := 2 * P.eval (n : ℤ)
    (d : ℤ) ∣ m - a - b ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ℤ) + q = m ∧ p % d = a
  ∀ [DecidablePred bad],
    (((Finset.Icc 1 N).filter bad).card : ℝ) ≤ C * (N : ℝ) ^ (3/4 + ε)
) := leanWindowForParent
  classical
  intro P degree lead
  dsimp only
  intro hw k e he
  have winOld : ∀ (k : ℕ) (η : ℝ), 0 < η → ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℕ,
  ∀ M : ℕ, M₀ ≤ M → 2 ≤ M → ∀ X : ℕ, M ^ 4 ≤ X →
  X ≤ (16 * (2 * P.leadingCoeff.natAbs + 1)) * M ^ 4 →
  ∀ d a b : ℕ, 2 ≤ d → (d : ℝ) ≤ (1 + Real.log M) ^ k →
  a < d → b < d → a.Coprime d → b.Coprime d →
  let localBad := fun n : ℕ =>
    let m : ℤ := 2 * P.eval (n : ℤ)
    (X : ℤ) < 2 * m ∧ m ≤ (X : ℤ) ∧ (d : ℤ) ∣ m - a - b ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ℤ) + q = m ∧ p % d = a
  ∀ [DecidablePred localBad],
    (((Finset.Ico M (2 * M)).filter localBad).card : ℝ) ≤ C * (M : ℝ) ^ (3/4 + η)
 := by
    intro k η he
    obtain ⟨C,L,c0,row⟩ := hw k η he
    refine ⟨C,c0,L,?_⟩
    intro M lm m2 X xlo xhi d a b d2 dm ha hb ac bc
    dsimp only
    intro dec
    apply le_trans _ (row M X d a b ⟨lm,m2,xlo,xhi,d2,dm,ha,hb,ac,bc⟩)
    apply le_of_eq
    apply congrArg (fun t : Finset ℕ => (t.card : ℝ))
    ext n
    simp only [Finset.mem_filter, and_assoc]
  obtain ⟨C,cp,global⟩ := h P degree lead winOld k e he
  refine ⟨C,cp,?_⟩
  rintro N d a b ⟨n2,d2,dm,ha,hb,ac,bc⟩
  intro dec
  exact global N n2 d a b d2 dm ha hb ac bc

end
end WeycherSingleBlock

theorem QuarticGRH.block_window_input : (∀ (x1 : Polynomial ℤ),   x1.natDegree = (4 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       have x4 : ℕ → ℤ := fun (x4 : ℕ) => (2 : ℤ) * Polynomial.eval (↑x4) x1;       have x5 : ℕ → ℕ → ℕ → ℕ → Prop := fun (x5 x6 x7 x8 : ℕ) => ↑x5 ∣ x4 x8 - ↑x6 - ↑x7 ∧ ¬∃ (x9 : ℕ) (x10 : ℕ), Nat.Prime x9 ∧ Nat.Prime x10 ∧ ↑x9 + ↑x10 = x4 x8 ∧ x9 % x5 = x6;       have x6 : ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun (x6 x7 x8 x9 x10 : ℕ) => (2 : ℕ) ≤ x8 ∧ ↑x8 ≤ ((1 : ℝ) + Real.log ↑x7) ^ x6 ∧ x9 < x8 ∧ x10 < x8 ∧ x9.Coprime x8 ∧ x10.Coprime x8;       have x7 : Finset ℕ → ℕ → ℕ → ℕ → ℝ → Prop := fun (x7 : Finset ℕ) (x8 x9 x10 : ℕ) (x11 : ℝ) => ∀ [x12 : DecidablePred (x5 x8 x9 x10)], ↑(Finset.filter (x5 x8 x9 x10) x7).card ≤ x11;       have x8 : ℕ → ℕ → Finset ℕ := fun (x8 x9 : ℕ) => {x10 ∈ Finset.Ico x8 ((2 : ℕ) * x8) | ↑x9 < (2 : ℤ) * x4 x10 ∧ x4 x10 ≤ ↑x9};       have x9 : ℕ := (16 : ℕ) * ((2 : ℕ) * x1.leadingCoeff.natAbs + (1 : ℕ));       have x10 : ℝ → ℕ → ℝ → ℝ := fun (x10 : ℝ) (x11 : ℕ) (x12 : ℝ) => x10 * ↑x11 ^ ((3 / 4 : ℝ) + x12);       (∀ (x11 : ℕ) (x12 : ℝ), (0 : ℝ) < x12 → ∃ (x14 : ℝ) (x15 : ℕ), (0 : ℝ) < x14 ∧ ∀ (x16 x17 x18 x19 x20 : ℕ), x15 ≤ x16 ∧ (2 : ℕ) ≤ x16 ∧ x16 ^ (4 : ℕ) ≤ x17 ∧ x17 ≤ x9 * x16 ^ (4 : ℕ) ∧ x6 x11 x16 x18 x19 x20 → x7 (x8 x16 x17) x18 x19 x20 (x10 x14 x16 x12)) → ∀ (x12 : ℕ) (x13 : ℝ), (0 : ℝ) < x13 → ∃ (x15 : ℝ), (0 : ℝ) < x15 ∧ ∀ (x16 x17 x18 x19 : ℕ), (2 : ℕ) ≤ x16 ∧ x6 x12 x16 x17 x18 x19 → x7 (Finset.Icc (1 : ℕ) x16) x17 x18 x19 (x10 x15 x16 x13)) := by
  exact WeycherSingleBlock.compactWindowForParent

namespace WeycherSparseQuartic

namespace CubicDivisor
open Finset Filter Asymptotics
open scoped BigOperators Topology

/-- Divisor growth estimate from the verified B13 far-inner arithmetic cuts,
adapted there from goldbach-proofs PR #2468, revision
3d9be84b446f4e30f46b52e1c83dc7e49e4535d9 (Apache-2.0). -/
private theorem divisorPower (K : ℕ) (hK : 0<K) :
    ∃ C : ℝ,1≤C ∧ ∀ n : ℕ, 0<n → (n.divisors.card:ℝ)^K ≤ C*n := by
  have hl := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) K (by norm_num : (1:ℝ)<2)).bound (by norm_num : (0:ℝ)<1)
  obtain ⟨E,hE⟩ := eventually_atTop.mp hl
  let c : ℝ := (2:ℝ)^K*((E:ℝ)+1)^K
  have hc : 1≤c := by
    dsimp [c]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) E]))
  have small (e : ℕ) : ((e:ℝ)+1)^K ≤ c*(2:ℝ)^e := by
    by_cases he : e<E
    · have hle : ((e:ℝ)+1)^K ≤ ((E:ℝ)+1)^K := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show e+1≤E+1 by omega)) _
      have h2 : (1:ℝ)≤2^K := one_le_pow₀ (by norm_num)
      have h3 : (1:ℝ)≤2^e := one_le_pow₀ (by norm_num)
      exact hle.trans ((le_mul_of_one_le_left (by positivity) h2).trans (le_mul_of_one_le_right (by positivity) h3))
    · have hs := hE (e+1) (by omega)
      simp only [Real.norm_eq_abs, Nat.cast_add, Nat.cast_one, abs_of_nonneg (pow_nonneg (by positivity : 0 ≤ (e : ℝ) + 1) K), one_mul, pow_succ] at hs
      rw [abs_of_nonneg (by positivity)] at hs
      have hK1 : (2:ℝ)≤2^K := by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hK)
      have hE1 : (1:ℝ)≤((E:ℝ)+1)^K := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) E])
      have hc2 : (2:ℝ)≤c := hK1.trans (le_mul_of_one_le_right (by positivity) hE1)
      exact hs.trans (by nlinarith [mul_le_mul_of_nonneg_right hc2 (by positivity : 0≤(2:ℝ)^e)])
  let P : ℕ := 2^K
  refine ⟨c^P,one_le_pow₀ hc,?_⟩
  intro n hn
  have hprod : (∏ p ∈ n.primeFactors,(p:ℝ)^(n.factorization p))=n := by
    exact_mod_cast (by simpa [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne' :
      (∏ p ∈ n.primeFactors,p^(n.factorization p))=n)
  have hlocal (p : ℕ) (hp : p∈n.primeFactors) :
      ((n.factorization p:ℝ)+1)^K ≤ (if p<P then c else 1)*(p:ℝ)^(n.factorization p) := by
    have h2 : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs with h
    · exact (small _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h2 _) (by linarith))
    · rw [one_mul]
      have he : ∀ e : ℕ,(e:ℝ)+1 ≤ (2:ℝ)^e := by
        intro e; induction e with
        | zero => norm_num
        | succ e ih => push_cast; rw [pow_succ]; linarith [show (0:ℝ)≤e by positivity]
      calc
        _ ≤ ((2:ℝ)^n.factorization p)^K := pow_le_pow_left₀ (by positivity) (he _) _
        _ = ((2:ℝ)^K)^n.factorization p := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 2^K≤p by omega)) _
  have hcount : ((n.primeFactors.filter (·<P)).card)≤P := by
    have : n.primeFactors.filter (·<P)⊆range P := fun _ h => mem_range.mpr (mem_filter.mp h).2
    simpa using card_le_card this
  have hfactor : (∏ p ∈ n.primeFactors, if p<P then c else 1)≤c^P := by
    rw [←prod_filter,prod_const]; exact pow_le_pow_right₀ hc hcount
  rw [Nat.card_divisors hn.ne',Nat.cast_prod,←prod_pow]
  simp only [Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p<P then c else 1)*(p:ℝ)^(n.factorization p) :=
      prod_le_prod₀ (fun _ _ => by positivity) hlocal
    _ ≤ _ := by rw [prod_mul_distrib,hprod]; exact mul_le_mul_of_nonneg_right hfactor (by positivity)

theorem divisor_envelope (k : ℕ) (hk : 0 < k) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n m : ℕ, m ≤ n →
    (m.divisors.card : ℝ) ≤ C * (n : ℝ) ^ (1 / (k : ℝ) : ℝ) := by
  obtain ⟨C, CLower, estimate⟩ := divisorPower k hk
  let p : ℝ := 1 / (k : ℝ)
  have CNonnegative : 0 ≤ C := zero_le_one.trans CLower
  refine ⟨C ^ p, Real.one_le_rpow CLower (by unfold p; positivity), fun n m upper => ?_⟩
  by_cases mPositive : 0 < m
  · have mReal : (m : ℝ) ≤ n := by exact_mod_cast upper
    have standard := (estimate m mPositive).trans (mul_le_mul_of_nonneg_left mReal CNonnegative)
    have powered := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg m.divisors.card) k) standard
      (show 0 ≤ p by dsimp [p]; positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m.divisors.card),
      Real.mul_rpow CNonnegative (Nat.cast_nonneg n)] at powered
    have kReal : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have kp : (k : ℝ) * p = 1 := by unfold p; field_simp
    rw [kp, Real.rpow_one] at powered
    exact powered
  · have mZero : m = 0 := by omega
    subst m
    simp only [Nat.divisors_zero, Finset.card_empty, Nat.cast_zero]
    positivity


/-- The squared count of signed divisor choices for a cubic-size integer
is subpolynomial in the ambient interval length. -/
theorem uniform (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ D : ℤ,
      D.natAbs ≤ K*M^3 →
        (2*(D.natAbs.divisors.card:ℝ))^2 ≤ C*(M:ℝ)^ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (6/ε)
  have hk0 : 0 < (k:ℝ) := (by positivity : 0 < 6/ε).trans hk
  have hkpos : 0 < k := by exact_mod_cast hk0
  have hexp : 6*(1/(k:ℝ)) ≤ ε := by
    have h := (div_lt_iff₀ hε).mp hk
    rw [mul_one_div, div_le_iff₀ hk0]
    linarith
  let δ : ℝ := 1/(k:ℝ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C,hC,H⟩ := divisor_envelope k hkpos
  have hCp : 0 < C := by linarith
  refine ⟨(2*C*((K:ℝ)+1)^δ)^2, by positivity, ?_⟩
  intro M hM D hD
  have hMK : D.natAbs ≤ (K+1)*M^3 :=
    hD.trans (Nat.mul_le_mul_right _ (Nat.le_succ K))
  have h := H ((K+1)*M^3) D.natAbs hMK
  change (D.natAbs.divisors.card:ℝ) ≤ C*(((K+1)*M^3 : ℕ):ℝ)^δ at h
  push_cast at h
  rw [Real.mul_rpow (by positivity) (by positivity), ←Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg M)] at h
  have hbase : (1:ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  calc
    (2*(D.natAbs.divisors.card:ℝ))^2 ≤
        (2*(C*(((K:ℝ)+1)^δ * (M:ℝ)^((3:ℝ)*δ))))^2 := by
          gcongr
          norm_num at h
          exact h
    _ = (2*C*((K:ℝ)+1)^δ)^2 * (M:ℝ)^(6*δ) := by
      have H2 : ((M:ℝ)^((3:ℝ)*δ))^(2:ℕ) = (M:ℝ)^(6*δ) := by
        rw [←Real.rpow_natCast, ←Real.rpow_mul (Nat.cast_nonneg M)]
        norm_num
        ring_nf
      linear_combination (2*C*((K:ℝ)+1)^δ)^2*H2
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase hexp) (sq_nonneg _)
end CubicDivisor

namespace QuarticGoldbachProgressions
open Finset MeasureTheory
open scoped BigOperators Classical ComplexConjugate
noncomputable section

def mode (k : ℤ) (t : ℝ) : ℂ := Complex.exp (((k:ℂ)*(2*Real.pi*Complex.I))*(t:ℂ))

theorem mode_mul (k l : ℤ) (t : ℝ) : mode k t * mode l t = mode (k+l) t := by
  unfold mode
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem mode_mean (k : ℤ) :
    (∫ t in (0:ℝ)..1, mode k t) = (if k=0 then 1 else 0) := by
  by_cases h : k=0
  · subst k
    simp [mode]
  · have hk : (k:ℂ) ≠ 0 := by exact_mod_cast h
    have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    unfold mode
    rw [integral_exp_mul_complex (mul_ne_zero hk (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero))]
    simp [h, Complex.exp_int_mul_two_pi_mul_I]

theorem mode_conj (k : ℤ) (t : ℝ) : conj (mode k t) = mode (-k) t := by
  unfold mode
  rw [←Complex.exp_conj]
  congr 1
  simp only [map_mul, map_intCast, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Int.cast_neg]
  ring

def charSum {ι : Type*} (A : Finset ι) (F : ι → ℤ) (x : ℝ) := ∑ a ∈ A, mode (F a) x

theorem double_charSum {ι : Type*} (A : Finset ι) (F : ι → ℤ) (x : ℝ) :
    charSum A F x ^ 2 = charSum (A ×ˢ A) (fun i => F i.1 + F i.2) x := by
  unfold charSum
  rw [pow_two, sum_product]
  simp_rw [←mode_mul]
  exact sum_mul_sum ..

theorem collision_energy {ι : Type*} (A : Finset ι) (F : ι → ℤ) :
    (∫ t in (0:ℝ)..1, ‖charSum A F t‖^2) =
    (((A ×ˢ A).filter fun z => F z.1 = F z.2).card : ℝ) := by
  classical
  let U := A ×ˢ A
  have point (x : ℝ) : ((‖charSum A F x‖^2 : ℝ):ℂ) =
      ∑ z ∈ U, mode (F z.1 - F z.2) x := by
    rw [←Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]
    dsimp [U,charSum]
    rw [map_sum, sum_mul_sum, sum_product]
    simp only [mode_conj,mode_mul,sub_eq_add_neg]
  apply Complex.ofReal_injective
  rw [←intervalIntegral.integral_ofReal]
  simp_rw [point]
  rw [intervalIntegral.integral_finsetSum (s:=U) (fun z _ =>
    (show Continuous (mode (F z.1 - F z.2)) by unfold mode; fun_prop).intervalIntegrable ..)]
  simp_rw [mode_mean, sub_eq_zero]
  simpa only [U, Complex.ofReal_natCast] using
    (show (∑ z ∈ U, if F z.1=F z.2 then (1:ℂ) else 0) =
        (((U.filter fun z => F z.1=F z.2).card:ℕ):ℂ) by
      rw [←sum_filter]; simp)

theorem eighth_as_collisions {ι : Type*} (A : Finset ι) (F : ι → ℤ) :
    let U := (A ×ˢ A) ×ˢ (A ×ˢ A)
    let G := fun v : (ι×ι)×(ι×ι) => F v.1.1 + F v.1.2 + (F v.2.1 + F v.2.2)
    (∫ t in (0:ℝ)..1, ‖charSum A F t‖^8) =
      (((U ×ˢ U).filter fun z => G z.1=G z.2).card : ℝ) := by
  dsimp only
  refine Eq.trans ?_ (collision_energy ((A ×ˢ A) ×ˢ (A ×ˢ A))
    (fun v => F v.1.1 + F v.1.2 + (F v.2.1 + F v.2.2)))
  apply intervalIntegral.integral_congr
  intro x _
  have m := double_charSum (A ×ˢ A) (fun i => F i.1+F i.2) x
  rw [←double_charSum A F x] at m
  dsimp only
  rw [←m, norm_pow, norm_pow]
  ring

end
end QuarticGoldbachProgressions

namespace QuarticProgressionMoment
open Finset Polynomial
noncomputable section

def quartic (a b c d e x : ℤ) := a*x^4+b*x^3+c*x^2+d*x+e

abbrev Quad := (ℤ × ℤ) × (ℤ × ℤ)

def linear (t : Quad) := t.1.1+t.1.2-t.2.1-t.2.2

def defect (F : ℤ → ℤ) (t : Quad) := F t.1.1+F t.1.2-F t.2.1-F t.2.2

def offsets (t : Quad) := (t.1.1-t.2.1,t.1.1-t.2.2)

def quadCoef (a b c u v : ℤ) := (4*a*u^2+6*a*u*v+4*a*v^2-3*b*(u+v)+2*c)

theorem mixed_difference (a b c d e x u v : ℤ) :
    quartic a b c d e x + quartic a b c d e (x-u-v) -
      quartic a b c d e (x-u) - quartic a b c d e (x-v) =
    u*v*(12*a*x^2+(6*b-12*a*(u+v))*x+quadCoef a b c u v) := by
  unfold quartic quadCoef
  ring

theorem defect_offsets (a b c d e : ℤ) (t : Quad) (ht : linear t=0) :
    defect (quartic a b c d e) t = (offsets t).1*(offsets t).2*
      (12*a*t.1.1^2+(6*b-12*a*((offsets t).1+(offsets t).2))*t.1.1+
        quadCoef a b c (offsets t).1 (offsets t).2) := by
  obtain ⟨⟨x,y⟩,z,w⟩ := t
  change x+y-z-w=0 at ht
  dsimp [offsets,defect]
  convert mixed_difference a b c d e x (x-z) (x-w) using 1; grind

private def signedDivisors (n : ℕ) : Finset ℤ :=
  (n.divisors.image (fun k : ℕ => (k:ℤ))) ∪ (n.divisors.image (fun k : ℕ => -(k:ℤ)))

private theorem signed_mem {k l : ℤ} (dvd : k ∣ l) (hl : l ≠ 0) : k ∈ signedDivisors l.natAbs := by
  obtain ⟨y,hy⟩ := dvd
  have mem := Nat.mem_divisors.mpr ⟨(show k.natAbs ∣ l.natAbs from ⟨y.natAbs, by rw [hy,Int.natAbs_mul]⟩), Int.natAbs_ne_zero.mpr hl⟩
  by_cases hk : 0≤k
  · exact mem_union_left _ (mem_image.mpr ⟨_,mem,by rw [Int.natCast_natAbs,abs_of_nonneg hk]⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨_,mem,by rw [Int.natCast_natAbs,abs_of_neg (lt_of_not_ge hk),neg_neg]⟩)

private theorem signed_card (n : ℕ) : (signedDivisors n).card ≤ 2*n.divisors.card :=
  (card_union_le ..).trans ((add_le_add card_image_le card_image_le).trans_eq (two_mul _).symm)

private theorem roots_two (A B C : ℤ) (hA : A ≠ 0) :
    ∃ R : Finset ℤ, R.card ≤ 2 ∧ ∀ x, A*x^2+B*x+C=0 → x∈R := by
  classical
  let p : ℤ[X] := Polynomial.C A * X^2 + Polynomial.C B * X + Polynomial.C C
  have coef : p.coeff 2 = A := by simp only [p,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num
  have pn : p ≠ 0 := by intro h; rw [h] at coef; simp_all
  refine ⟨p.roots.toFinset,?_,?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans (by dsimp [p]; compute_degree))
  · intro x hx
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots pn).2
    simpa [p,Polynomial.IsRoot] using hx

private theorem single_offsets {a b c d e l : ℤ} (ha : a≠0) (hl : l≠0)
    (Y : Finset Quad) (lin : ∀ t∈Y, linear t=0) (val : ∀ t∈Y, defect (quartic a b c d e) t=l)
    (u v : ℤ) : (Y.filter fun t => offsets t=(u,v)).card ≤ 2 := by
  classical
  let Y' := Y.filter fun t => offsets t=(u,v)
  by_cases em : Y'.Nonempty
  · have eqn (t : Quad) (ht:t∈Y') :
        u*v*(12*a*t.1.1^2+(6*b-12*a*(u+v))*t.1.1+quadCoef a b c u v)=l := by
      obtain ⟨mem,off⟩ := mem_filter.mp ht
      simpa only [off] using ((defect_offsets a b c d e t (lin t mem)).symm.trans (val t mem))
    obtain ⟨z,hz⟩ := em
    have uv : u*v≠0 := by intro bad; have witness:=eqn z hz; rw [bad,zero_mul] at witness; exact hl witness.symm
    obtain ⟨R,card,contains⟩ := roots_two (u*v*(12*a)) (u*v*(6*b-12*a*(u+v))) (u*v*quadCoef a b c u v-l) (by exact mul_ne_zero uv (mul_ne_zero (by decide) ha))
    refine (card_le_card_of_injOn (fun t : Quad => t.1.1) (fun t ht => contains _ (by linarith only [eqn t ht])) ?_).trans card
    intro t ht z hz zz
    obtain ⟨⟨i,j⟩,k,m⟩:=t
    obtain ⟨⟨i',j'⟩,k',m'⟩:=z
    obtain ⟨ht,ot⟩ := mem_filter.mp ht
    obtain ⟨hz,oz⟩ := mem_filter.mp hz
    have lt := lin _ ht
    have lz := lin _ hz
    simp only [offsets,Prod.mk.injEq] at ot oz
    dsimp [linear] at lt lz
    change i=i' at zz
    simp only [Prod.mk.injEq]; omega
  · change Y'.card ≤ 2
    simp [not_nonempty_iff_eq_empty.mp em]

theorem nonzero_slice {a b c d e l : ℤ} (ha : a≠0) (hl:l≠0)
    (Y : Finset Quad) (lin : ∀ t∈Y, linear t=0) (val : ∀ t∈Y, defect (quartic a b c d e) t=l) :
    Y.card ≤ 2*(2*l.natAbs.divisors.card)^2 := by
  classical
  let V := signedDivisors l.natAbs
  have map : (Y:Set Quad).MapsTo offsets (V ×ˢ V : Finset _) := by
    intro t ht
    have h := (defect_offsets a b c d e t (lin t ht)).symm.trans (val t ht)
    refine mem_product.mpr ⟨signed_mem ?_ hl,signed_mem ?_ hl⟩
    · rw [←h]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
    · rw [←h]; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  rw [card_eq_sum_card_fiberwise map]
  calc
    _ ≤ ∑ _p ∈ V ×ˢ V, 2 := sum_le_sum (fun ⟨u,v⟩ _ => single_offsets ha hl Y lin val u v)
    _ = 2*(V.card)^2 := by simp [pow_two, Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (signed_card _) _)

end
end QuarticProgressionMoment


namespace QuarticProgressionMoment
open Finset Polynomial
noncomputable section

private theorem poly_roots (p : ℤ[X]) {k:ℕ} (hp:p≠0) (hd:p.natDegree≤k) :
    ∃ R : Finset ℤ, R.card ≤ k ∧ ∀ x, p.eval x=0 → x∈R := by
  classical
  exact ⟨p.roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans hd),
    fun x h => Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).2 h)⟩

private theorem quartic_roots (a b c d e : ℤ) (ha : a ≠ 0) :
    ∃ R : Finset ℤ, R.card ≤ 4 ∧ ∀ x, quartic a b c d e x=0 → x∈R := by
  let p : ℤ[X] := C a*X^4+C b*X^3+C c*X^2+C d*X+C e
  have cf : p.coeff 4=a := by simp only [p,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num
  have hp : p≠0 := by intro eqn; rw [eqn] at cf; simp_all
  obtain ⟨R,cap,mem⟩ := poly_roots p hp (show p.natDegree ≤ 4 by dsimp [p]; compute_degree)
  exact ⟨R,cap,fun x eqn => mem x (by simpa [p,quartic] using eqn)⟩

private theorem cubic_roots (a b c d : ℤ) (ha : a ≠ 0) :
    ∃ R : Finset ℤ, R.card ≤ 3 ∧ ∀ x, a*x^3+b*x^2+c*x+d=0 → x∈R := by
  let p : ℤ[X] := C a*X^3+C b*X^2+C c*X+C d
  have cf : p.coeff 3=a := by simp only [p,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num
  have hp : p≠0 := by intro eqn; rw [eqn] at cf; simp_all
  obtain ⟨R,cap,mem⟩ := poly_roots p hp (show p.natDegree ≤ 3 by dsimp [p]; compute_degree)
  exact ⟨R,cap,fun x eqn => mem x (by simpa [p] using eqn)⟩

theorem zero_slice {a b c d e : ℤ} (ha:a≠0) (A:Finset ℤ) (Y:Finset Quad)
    (sub : ∀ t∈Y, t.1∈A ×ˢ A) (lin : ∀ t∈Y, linear t=0) (val : ∀ t∈Y, defect (quartic a b c d e) t=0) :
    Y.card ≤ 4*A.card^2 := by
  classical
  rw [card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=A ×ˢ A) sub]
  calc
    _ ≤ ∑ _xy∈A ×ˢ A, 4 := by
      refine sum_le_sum fun ⟨x,y⟩ _ => ?_
      let s := x+y
      let F := quartic a b c d e
      obtain ⟨R,size,mem⟩ := quartic_roots (2*a) (-4*a*s) (6*a*s^2+3*b*s+2*c)
        (-4*a*s^3-3*b*s^2-2*c*s) (a*s^4+b*s^3+c*s^2+d*s+2*e-F x-F y) (mul_ne_zero (by decide) ha)
      have eqs (u:Quad) (hu:u∈Y.filter (fun t => t.1=(x,y))) : u.1=(x,y) ∧ u.2.2=s-u.2.1 := by
        have ⟨hy,he⟩ := mem_filter.mp hu
        have h:=lin u hy
        unfold linear at h
        rw [he] at h
        exact ⟨he,by dsimp [s]; dsimp at h; omega⟩
      refine (card_le_card_of_injOn (fun t : Quad => t.2.1) (fun t ht => ?_) ?_).trans size
      · obtain ⟨lx,rx⟩ := eqs t ht
        have h := val t (mem_filter.mp ht).1
        unfold defect at h
        rw [lx,rx] at h
        apply mem
        dsimp [F,quartic] at h ⊢
        linarith only [h]
      · intro t ht v hv eqn
        obtain ⟨l₁,r₁⟩ := eqs t ht
        obtain ⟨l₂,r₂⟩ := eqs v hv
        change t.2.1=v.2.1 at eqn
        exact Prod.ext (l₁.trans l₂.symm) (Prod.ext eqn (by rw [r₁,r₂,eqn]))
    _ = _ := by simp [pow_two]; ring

def firstDifference (F : ℤ→ℤ) (t : ℤ×ℤ) := F t.1 - F t.2

theorem nonzero_difference {a b c d e l : ℤ} (ha:a≠0) (hl:l≠0) (Y:Finset (ℤ×ℤ))
    (val : ∀ t∈Y, firstDifference (quartic a b c d e) t=l) : Y.card ≤ 3*(2*l.natAbs.divisors.card) := by
  classical
  let shift (t : ℤ×ℤ) := t.1-t.2
  let V := signedDivisors l.natAbs
  let F := quartic a b c d e
  have diff (x u:ℤ) : F x-F (x-u)=u*(4*a*x^3+(-6*a*u+3*b)*x^2+(4*a*u^2-3*b*u+2*c)*x+(-a*u^3+b*u^2-c*u+d)) := by
    dsimp [F,quartic]; ring
  have wit (t : ℤ×ℤ) (ht:t∈Y) : shift t*(4*a*t.1^3+(-6*a*shift t+3*b)*t.1^2+(4*a*(shift t)^2-3*b*shift t+2*c)*t.1+(-a*(shift t)^3+b*(shift t)^2-c*shift t+d))=l := by
    rw [←diff,show t.1-shift t=t.2 by dsimp [shift]; ring]
    exact val t ht
  have map : (Y:Set _).MapsTo shift V := by
    intro t ht
    apply signed_mem _ hl
    rw [←wit t ht]
    exact dvd_mul_right ..
  rw [card_eq_sum_card_fiberwise map]
  calc
    _ ≤ ∑ _u ∈ V, 3 := by
      refine sum_le_sum fun u hu => ?_
      let Y' := Y.filter (fun z => shift z=u)
      by_cases he : Y'.Nonempty
      · obtain ⟨z,hz⟩ := he
        have hv := wit z (mem_filter.mp hz).1
        rw [(mem_filter.mp hz).2] at hv
        have up : u≠0 := by intro bad; rw [bad,zero_mul] at hv; exact hl hv.symm
        obtain ⟨R,size,mem⟩ := cubic_roots (u*(4*a)) (u*(-6*a*u+3*b))
          (u*(4*a*u^2-3*b*u+2*c)) (u*(-a*u^3+b*u^2-c*u+d)-l) (mul_ne_zero up (mul_ne_zero (by decide) ha))
        refine (card_le_card_of_injOn (fun t : ℤ×ℤ => t.1) (fun t ht => ?_) ?_).trans size
        · have eqn := wit t (mem_filter.mp ht).1
          rw [(mem_filter.mp ht).2] at eqn
          exact mem t.1 (by linarith only [eqn])
        · intro t ht v hv eqn
          have a1 := (mem_filter.mp ht).2; have a2 := (mem_filter.mp hv).2
          dsimp [shift] at a1 a2
          change t.1=v.1 at eqn
          exact Prod.ext eqn (by omega)
      · change Y'.card ≤ 3
        simp [not_nonempty_iff_eq_empty.mp he]
    _ ≤ _ := by simp only [sum_const,nsmul_eq_mul]; nlinarith [signed_card l.natAbs]

theorem zero_difference {a b c d e : ℤ} (ha:a≠0) (A:Finset ℤ) (Y:Finset (ℤ×ℤ))
    (sub : ∀ t∈Y, t.1∈A) (val : ∀ t∈Y, firstDifference (quartic a b c d e) t=0) : Y.card ≤ 4*A.card := by
  classical
  rw [card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=A) sub]
  calc
    _ ≤ ∑ _x∈A, 4 := by
      refine sum_le_sum fun x _ => ?_
      obtain ⟨R,size,mem⟩ := quartic_roots a b c d (e-quartic a b c d e x) ha
      refine (card_le_card_of_injOn (fun t : ℤ×ℤ => t.2) (fun t ht => ?_) ?_).trans size
      · have h := val t (mem_filter.mp ht).1
        unfold firstDifference at h
        rw [(mem_filter.mp ht).2] at h
        exact mem _ (by unfold quartic at h ⊢; linarith only [h])
      · intro t ht u hu eqn
        exact Prod.ext ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm) eqn
    _ = _ := by simp; ring
end
end QuarticProgressionMoment

namespace QuarticProgressionCount
open Finset Set
noncomputable section

abbrev Quad := (ℤ × ℤ) × (ℤ × ℤ)

def population (A : Finset ℤ) := (A ×ˢ A) ×ˢ (A ×ˢ A)
def pairValue (F : ℤ → ℤ) (t : ℤ × ℤ) := F t.1+F t.2
def total (F : ℤ → ℤ) (t : Quad) := pairValue F t.1+pairValue F t.2
def firstLinear (t : Quad) := t.1.1+t.1.2
def defect (F : ℤ → ℤ) (t : Quad) := F t.1.1+F t.1.2-F t.2.1-F t.2.2
def linear (t : Quad) := t.1.1+t.1.2-t.2.1-t.2.2

def matchSet {α β κ : Type*} [DecidableEq κ] (A : Finset α) (B : Finset β) (f : α → κ) (g : β → κ) :=
  (A ×ˢ B).filter (fun z => f z.1 = g z.2)

theorem match_count {α β κ : Type*} [DecidableEq κ] (A : Finset α) (B : Finset β) (f : α → κ) (g : β → κ) :
    (matchSet A B f g).card = ∑ b∈B, (A.filter fun a => f a=g b).card := by
  classical
  simp only [matchSet,card_eq_sum_ones,sum_filter,sum_product]
  rw [sum_comm]

theorem match_by_color {α κ τ : Type*} [DecidableEq κ] [DecidableEq τ]
    (A : Finset α) (f : α→κ) (g : α→τ) (C : Finset τ) (hC : (A:Set α).MapsTo g C) :
    (matchSet A A f f).card ≤ C.card * (matchSet A A (fun x => (f x,g x)) (fun x => (f x,g x))).card := by
  classical
  let V := A.image f
  let B (v:κ) := A.filter fun x => f x=v
  let D (v:κ) (c:τ) := (B v).filter fun x => g x=c
  have equal (v:κ) : (B v).card = ∑ c∈C, (D v c).card :=
    card_eq_sum_card_fiberwise fun x hx => hC ((mem_filter.mp hx).1)
  have grouped (s : Finset α) (T : α→ℕ) (v : κ) (const : ∀ x∈B v, T x=s.card) :
      ∑ x∈B v, T x = (B v).card*s.card := by
    calc
      _ = ∑ _x∈B v, s.card := sum_congr rfl const
      _ = _ := by simp
  have span : (A:Set α).MapsTo f V := fun x hx => mem_image_of_mem _ hx
  have lhs : (matchSet A A f f).card = ∑ v∈V, ((B v).card)^2 := by
    rw [match_count,←sum_fiberwise_of_maps_to span]
    refine sum_congr rfl fun v hv => ?_
    change (∑ x∈B v, _) = _
    rw [grouped (B v) _ v (by intro x hx; rw [(mem_filter.mp hx).2])]
    ring
  have rhs : (matchSet A A (fun x => (f x,g x)) (fun x => (f x,g x))).card =
      ∑ v∈V, ∑ c∈C, ((D v c).card)^2 := by
    rw [match_count,←sum_fiberwise_of_maps_to span]
    refine sum_congr rfl fun v hv => ?_
    have cg : ((B v):Set α).MapsTo g C := fun x hx => hC ((mem_filter.mp hx).1)
    rw [←sum_fiberwise_of_maps_to cg]
    refine sum_congr rfl fun c hc => ?_
    change (∑ x∈D v c, _)=_
    have val (x:α) (hx:x∈D v c) :
        (A.filter fun a => (f a,g a)=(f x,g x)) = D v c := by
      have ⟨bx,gx⟩ := mem_filter.mp hx
      have fx := (mem_filter.mp bx).2
      ext y
      simp [D,B,fx,gx,and_assoc]
    simp only [sum_congr rfl (fun x hx => congrArg card (val x hx)),sum_const,nsmul_eq_mul,pow_two,Nat.cast_id]
  rw [lhs,rhs,mul_sum]
  exact sum_le_sum fun v _ => by rw [equal]; exact sq_sum_le_card_mul_sum_sq ..

private def rotate (r : Quad × Quad) : Quad × Quad := ((r.1.1,r.2.1),(r.2.2,r.1.2))
private def unrotate (r : Quad × Quad) : Quad × Quad := ((r.1.1,r.2.2),(r.1.2,r.2.1))

theorem zero_slice_reindex (A : Finset ℤ) (F : ℤ→ℤ) :
    (matchSet (population A) (population A) (fun x => (total F x,firstLinear x))
      (fun x => (total F x,firstLinear x))).card =
    (matchSet ((population A).filter fun x => linear x=0) (population A) (defect F) (defect F)).card := by
  classical
  let L := matchSet (population A) (population A) (fun x => (total F x,firstLinear x))
      (fun x => (total F x,firstLinear x))
  let R := matchSet ((population A).filter fun x => linear x=0) (population A) (defect F) (defect F)
  have forward (r : Quad×Quad) : r∈L ↔ rotate r∈R := by
    simp only [L,R,matchSet,population,rotate,mem_filter,mem_product,Prod.mk.injEq,total,pairValue,linear,firstLinear,defect]
    grind
  exact card_bij' (fun r _ => rotate r) (fun r _ => unrotate r)
    (fun r h => (forward r).mp h) (fun r h => (forward (unrotate r)).mpr h) (fun _ _ => rfl) (fun _ _ => rfl)

end
end QuarticProgressionCount


namespace QuarticProgressionCount
open Finset
noncomputable section

theorem match_zero_tail {α β : Type*} (A : Finset α) (B : Finset β) (f : α→ℤ) (g : β→ℤ)
    (z h : ℕ) (zero : (A.filter fun a => f a=0).card ≤ z)
    (tail : ∀ b∈B, g b ≠ 0 → (A.filter fun a => f a=g b).card ≤ h) :
    (matchSet A B f g).card ≤ z*(B.filter fun b => g b=0).card+h*B.card := by
  classical
  rw [match_count]
  calc
    _ ≤ ∑ b∈B, ((if g b=0 then z else 0) + h) := by
      refine sum_le_sum fun b hb => ?_
      by_cases is0 : g b=0
      · simpa [is0] using zero.trans (Nat.le_add_right z h)
      · simpa [is0] using tail b hb is0
    _ = _ := by simp [sum_add_distrib, Finset.sum_ite, Nat.mul_comm]

private def diffRotate (t : Quad) : Quad := ((t.1.1,t.2.1),(t.2.2,t.1.2))
private def diffUnrotate (t : Quad) : Quad := ((t.1.1,t.2.2),(t.1.2,t.2.1))

theorem fourth_reindex (A : Finset ℤ) (F : ℤ→ℤ) :
    ((population A).filter fun y => defect F y=0).card =
      (matchSet (A ×ˢ A) (A ×ˢ A) (QuarticProgressionMoment.firstDifference F)
        (QuarticProgressionMoment.firstDifference F)).card := by
  classical
  let L := (population A).filter (fun y => defect F y=0)
  let R := matchSet (A ×ˢ A) (A ×ˢ A) (QuarticProgressionMoment.firstDifference F) (QuarticProgressionMoment.firstDifference F)
  have fwd (t : Quad) : t∈L ↔ diffRotate t∈R := by
    simp only [L,R,matchSet,population,diffRotate,defect,QuarticProgressionMoment.firstDifference]
    grind
  exact card_bij' (fun t _ => diffRotate t) (fun t _ => diffUnrotate t)
    (fun t h => (fwd t).mp h) (fun t h => (fwd (diffUnrotate t)).mpr h)
    (fun _ _ => rfl) (fun _ _ => rfl)

theorem quartic_energy (a b c d e : ℤ) (ha:a≠0) (A : Finset ℤ) (N D : ℕ)
    (box : ∀ x∈A, 0≤x ∧ x≤(N:ℤ))
    (div₁ : ∀ t∈A ×ˢ A, let j := QuarticProgressionMoment.firstDifference (QuarticProgressionMoment.quartic a b c d e) t;
      j≠0 → j.natAbs.divisors.card ≤ D)
    (div₂ : ∀ t∈population A, let j := defect (QuarticProgressionMoment.quartic a b c d e) t;
      j≠0 → j.natAbs.divisors.card ≤ D) :
    let F := QuarticProgressionMoment.quartic a b c d e
    (matchSet (population A) (population A) (total F) (total F)).card ≤
      (2*N+1)*(64+24*D+8*D^2)*A.card^4 := by
  classical
  let F := QuarticProgressionMoment.quartic a b c d e
  let U := population A
  let P := A ×ˢ A
  let E := U.filter fun t => linear t=0
  let f := QuarticProgressionMoment.firstDifference F
  have zeroDif : (P.filter fun t => f t=0).card ≤ 4*A.card :=
    QuarticProgressionMoment.zero_difference ha A _ (fun t ht => (mem_product.mp (mem_filter.mp ht).1).1)
      (fun t ht => (mem_filter.mp ht).2)
  have fourth : (U.filter fun t => defect F t=0).card ≤ (16+6*D)*A.card^2 := by
    rw [show U=population A from rfl,fourth_reindex]
    have r := match_zero_tail P P f f (4*A.card) (3*(2*D)) zeroDif (by
      intro t ht hn
      have bound := QuarticProgressionMoment.nonzero_difference ha hn (P.filter fun x => f x=f t)
        (fun x hx => (mem_filter.mp hx).2)
      exact bound.trans (by gcongr; exact div₁ t ht hn))
    apply r.trans
    calc
      _ ≤ 4*A.card*(4*A.card)+3*(2*D)*P.card := by gcongr
      _ = _ := by simp [P]; ring
  have zeroSim : (E.filter fun t => defect F t=0).card ≤ 4*A.card^2 :=
    QuarticProgressionMoment.zero_slice ha A _ (fun t ht => (mem_product.mp (mem_filter.mp (mem_filter.mp ht).1).1).1)
      (fun t ht => (mem_filter.mp (mem_filter.mp ht).1).2) (fun t ht => (mem_filter.mp ht).2)
  have all := match_zero_tail E U (defect F) (defect F) (4*A.card^2) (2*(2*D)^2) zeroSim (by
    intro t ht hn
    have h := QuarticProgressionMoment.nonzero_slice ha hn (E.filter fun x => defect F x=defect F t)
      (fun x hx => (mem_filter.mp (mem_filter.mp hx).1).2) (fun x hx => (mem_filter.mp hx).2)
    exact h.trans (by gcongr; exact div₂ t ht hn))
  let C := Finset.Icc (0:ℤ) (2*N)
  have colors : (U : Set Quad).MapsTo firstLinear C := by
    intro t ht
    have pair := (mem_product.mp ht).1
    obtain ⟨bx,by'⟩ := mem_product.mp pair
    obtain ⟨xl,xr⟩ := box _ bx
    obtain ⟨yl,yr⟩ := box _ by'
    exact mem_Icc.mpr ⟨by dsimp [firstLinear]; omega, by dsimp [firstLinear]; omega⟩
  have cuts := match_by_color U (total F) firstLinear C colors
  rw [show U=population A from rfl,zero_slice_reindex] at cuts
  apply cuts.trans
  have cn : C.card=2*N+1 := by simp [C,Int.card_Icc]; omega
  rw [cn]
  calc
    _ ≤ (2*N+1)*(4*A.card^2*(U.filter fun t => defect F t=0).card+2*(2*D)^2*U.card) := Nat.mul_le_mul_left _ all
    _ ≤ (2*N+1)*(4*A.card^2*((16+6*D)*A.card^2)+2*(2*D)^2*U.card) := by gcongr
    _ = _ := by simp [U,population]; ring

end
end QuarticProgressionCount


namespace QuarticProgressionCount
open Finset Polynomial QuarticProgressionMoment
noncomputable section

theorem eval_four (P : ℤ[X]) (hp:P.natDegree=4) (x:ℤ) :
    P.eval x = quartic (P.coeff 4) (P.coeff 3) (P.coeff 2) (P.coeff 1) (P.coeff 0) x := by
  rw [Polynomial.eval_eq_sum_range' (n:=5) (by omega)]
  simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one,quartic]
  ring

private theorem poly_size (a b c d e x : ℤ) {N : ℕ} (hN : 1≤N) (hx : x.natAbs ≤ N) :
    (quartic a b c d e x).natAbs ≤ (a.natAbs+b.natAbs+c.natAbs+d.natAbs+e.natAbs)*N^4 := by
  have p (j:ℕ) (hj:j≤4) : x.natAbs^j ≤ N^4 :=
    (Nat.pow_le_pow_left hx _).trans (Nat.pow_le_pow_right hN hj)
  have tri (k l m r s:ℤ) : (k+l+m+r+s).natAbs ≤ k.natAbs+l.natAbs+m.natAbs+r.natAbs+s.natAbs := by
    have a1:=Int.natAbs_add_le k l
    have a2:=Int.natAbs_add_le (k+l) m
    have a3:=Int.natAbs_add_le (k+l+m) r
    have a4:=Int.natAbs_add_le (k+l+m+r) s
    omega
  apply (tri _ _ _ _ _).trans
  simp only [Int.natAbs_mul,Int.natAbs_pow]
  calc
    _ ≤ a.natAbs*N^4+b.natAbs*N^4+c.natAbs*N^4+d.natAbs*N^4+e.natAbs*N^4 := by
      gcongr
      all_goals first | exact p _ (by decide) | simpa using p 1 (by decide) | exact Nat.le_mul_of_pos_right _ (pow_pos hN _)
    _ = _ := by ring

theorem polynomial_energy (P : ℤ[X]) (hp:P.natDegree=4) (ε:ℝ) (hε:0<ε) :
    ∃ C:ℝ, 0<C ∧ ∀ N:ℕ, 2≤N → ∀ A : Finset ℤ, (∀ x∈A, 0≤x ∧ x≤(N:ℤ)) →
      ((matchSet (population A) (population A) (total P.eval) (total P.eval)).card:ℝ) ≤
        C*(N:ℝ)^(1+ε)*(A.card:ℝ)^4 := by
  classical
  let a:=P.coeff 4; let b:=P.coeff 3; let c:=P.coeff 2; let d:=P.coeff 1; let e:=P.coeff 0
  let F:=quartic a b c d e
  let H:=a.natAbs+b.natAbs+c.natAbs+d.natAbs+e.natAbs
  have ha : a≠0 := by dsimp [a]; rw [←hp,Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hp)
  obtain ⟨C,C0,dist⟩ := CubicDivisor.uniform (4*H) (ε/2) (by positivity)
  refine ⟨3*(64+32*(1+C)),by positivity,?_⟩
  intro N hn A box
  have N1 : 1≤N := by omega
  have R1 : 1≤(N:ℝ) := by exact_mod_cast N1
  have Npos : 0<(N:ℝ) := zero_lt_one.trans_le R1
  let B:=4*H*N^4
  let R:=Finset.range (B+1)
  let D:=R.sup (fun v=>v.divisors.card)
  have bound {v:ℕ} (hv:v≤B) : v.divisors.card≤D := le_sup (f:=fun v:ℕ=>v.divisors.card) (mem_range.mpr (by omega))
  have fbd (x:ℤ) (hx:x∈A) : (F x).natAbs ≤ H*N^4 :=
    poly_size a b c d e x N1 (by obtain ⟨h₁,h₂⟩:=box x hx; exact_mod_cast (show (x.natAbs:ℤ)≤N by rw [Int.natCast_natAbs,abs_of_nonneg h₁]; exact h₂))
  have sub (u v:ℤ) : (u-v).natAbs ≤ u.natAbs+v.natAbs := by simpa [sub_eq_add_neg] using Int.natAbs_add_le u (-v)
  have bd₁ (z:ℤ×ℤ) (hz:z∈A ×ˢ A) : (firstDifference F z).natAbs ≤ B := by
    obtain ⟨xl,xr⟩:=mem_product.mp hz
    have e1 := fbd _ xl; have e2 := fbd _ xr
    have s:=sub (F z.1) (F z.2)
    dsimp [B,firstDifference]; rw [Nat.mul_assoc]; omega
  have bd₂ (t:QuarticProgressionCount.Quad) (ht:t∈population A) : (QuarticProgressionCount.defect F t).natAbs ≤ B := by
    obtain ⟨left,right⟩:=mem_product.mp ht
    obtain ⟨lx,ly⟩:=mem_product.mp left
    obtain ⟨rx,ry⟩:=mem_product.mp right
    have s1:=Int.natAbs_add_le (F t.1.1) (F t.1.2)
    have s2:=sub (F t.1.1+F t.1.2) (F t.2.1)
    have s3:=sub (F t.1.1+F t.1.2-F t.2.1) (F t.2.2)
    have b1:=fbd _ lx; have b2:=fbd _ ly; have b3:=fbd _ rx; have b4:=fbd _ ry
    dsimp [QuarticProgressionCount.defect,B]; rw [Nat.mul_assoc]; omega
  have E := quartic_energy a b c d e ha A N D box (fun z hz _ => bound (bd₁ z hz)) (fun t ht _ => bound (bd₂ t ht))
  have eqF : P.eval=F := funext (eval_four P hp)
  rw [eqF]
  apply (Nat.cast_le.mpr E).trans
  obtain ⟨v,hv,vD⟩ := exists_mem_eq_sup R (by simp [R]) (fun v:ℕ=>v.divisors.card)
  have vv : v≤B := Nat.lt_succ_iff.mp (mem_range.mp hv)
  have np : N^4 ≤ (N^2)^3 := by rw [←pow_mul]; exact Nat.pow_le_pow_right N1 (by decide)
  have h := dist (N^2) (by nlinarith) (v:ℤ) (by simpa [B] using vv.trans (Nat.mul_le_mul_left (4*H) np))
  have rr : ((N:ℝ)^2)^(ε/2)=(N:ℝ)^ε := by rw [←Real.rpow_natCast,←Real.rpow_mul Npos.le]; norm_num; congr 1; ring
  have D2 : (2*(D:ℝ))^2 ≤ C*(N:ℝ)^ε := by simpa only [D,vD,Int.natAbs_natCast,Nat.cast_pow,rr] using h
  have npow:=Real.one_le_rpow R1 hε.le
  have ds : 0≤(D:ℝ) := Nat.cast_nonneg _
  have s1 : (64+24*(D:ℝ)+8*(D:ℝ)^2) ≤ (64+32*(1+C))*(N:ℝ)^ε := by
    nlinarith [sq_nonneg ((D:ℝ)-1),mul_le_mul_of_nonneg_right C0.le (sub_nonneg.mpr npow)]
  push_cast
  rw [Real.rpow_add Npos,Real.rpow_one]
  calc
    _ ≤ (3*(N:ℝ))*((64+32*(1+C))*(N:ℝ)^ε)*(A.card:ℝ)^4 := by gcongr; linarith
    _ = _ := by ring
end
end QuarticProgressionCount

namespace QuarticGoldbachProgressions
open Finset MeasureTheory Polynomial QuarticProgressionCount
noncomputable section

/-- Eighth moment for every exceptional index set, using its actual cardinality. -/
theorem exceptional_eighth (P : ℤ[X]) (deg : P.natDegree=4) (η:ℝ) (eta : 0<η) :
    ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 2≤N → ∀ A : Finset ℕ, A ⊆ Icc 1 N →
      (∫ t in Set.Icc (0:ℝ) 1, ‖charSum A (fun i => -(2*P.eval (i:ℤ))) t‖^8) ≤
        C*(N:ℝ)^(1+η)*(A.card:ℝ)^4 := by
  let Q := Polynomial.C (-2:ℤ)*P
  have qdeg : Q.natDegree=4 := (Polynomial.natDegree_C_mul (by decide : (-2:ℤ)≠0)).trans deg
  obtain ⟨C,hC,bound⟩ := polynomial_energy Q qdeg η eta
  refine ⟨C,hC,?_⟩
  intro N hn A ha
  let B : Finset ℤ := A.map (Nat.castEmbedding : ℕ ↪ ℤ)
  have bx : ∀ x∈B, 0≤x ∧ x≤(N:ℤ) := by
    intro x hx
    obtain ⟨n,hn,rx⟩ := mem_map.mp hx
    subst x
    change (0:ℤ)≤n ∧ (n:ℤ)≤N
    exact ⟨Int.natCast_nonneg n, by exact_mod_cast (mem_Icc.mp (ha hn)).2⟩
  have sum_eq (t:ℝ) : charSum A (fun i => -(2*P.eval (i:ℤ))) t = charSum B Q.eval t := by
    dsimp only [charSum,B]
    rw [sum_map]
    refine sum_congr rfl fun i _ => ?_
    simp [Q, Nat.castEmbedding_apply]
  simp_rw [sum_eq]
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),eighth_as_collisions]
  let U := (B ×ˢ B) ×ˢ (B ×ˢ B)
  let f (x : (ℤ×ℤ)×(ℤ×ℤ)) := Q.eval x.1.1 + Q.eval x.1.2 + (Q.eval x.2.1 + Q.eval x.2.2)
  have eqn : ((U ×ˢ U).filter fun z => f z.1=f z.2) =
      matchSet (population B) (population B) (total Q.eval) (total Q.eval) := by
    ext x
    constructor <;> intro hx <;> exact Finset.mem_filter.mpr (Finset.mem_filter.mp hx)
  change (((U ×ˢ U).filter fun z => f z.1=f z.2).card:ℝ) ≤ _
  rw [eqn]
  simpa only [B,Finset.card_map] using bound N hn B bx

end
end QuarticGoldbachProgressions

open Finset MeasureTheory

theorem sparse_eighth : ∀ (P : Polynomial ℤ), P.natDegree = 4 →
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (∫ t in Set.Icc (0 : ℝ) 1,
        ‖∑ n ∈ A, Complex.exp
          ((((-(2 * P.eval (n : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) * (t : ℂ))‖ ^ (8 : ℕ))
        ≤ C * (N : ℝ) ^ (1 + η) * (A.card : ℝ) ^ (4 : ℕ) := by
  intro P deg η hη
  exact QuarticGoldbachProgressions.exceptional_eighth P deg η hη

end WeycherSparseQuartic

theorem QuarticGRH.eighth_moment_input : (∀ (x1 : Polynomial ℤ), x1.natDegree = (4 : ℕ) → ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ), (2 : ℕ) ≤ x6 → ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6, ∫ (x10 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ), ‖∑ x11 ∈ x8, Complex.exp (↑(-((2 : ℤ) * Polynomial.eval (↑x11) x1)) * ((2 : ℂ) * ↑Real.pi * Complex.I) * ↑x10)‖ ^ (8 : ℕ) ≤ x5 * ↑x6 ^ ((1 : ℝ) + x3) * ↑x8.card ^ (4 : ℕ)) := by
  exact WeycherSparseQuartic.sparse_eighth

/-! ### Final theorems -/

theorem chain_772f05a87922 : (∀ (x1 : Polynomial ℤ),   x1.natDegree = (4 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℕ) (x5 : ℝ),         (0 : ℝ) < x5 →           ∃ (x7 : ℝ),             (0 : ℝ) < x7 ∧               ∃ (x8 : ℕ),                 ∀ (x9 : ℕ),                   x8 ≤ x9 →                     (2 : ℕ) ≤ x9 →                       ∀ (x12 : ℕ),                         x9 ^ (4 : ℕ) ≤ x12 →                           x12 ≤ (16 : ℕ) * ((2 : ℕ) * x1.leadingCoeff.natAbs + (1 : ℕ)) * x9 ^ (4 : ℕ) →                             ∀ (x15 x16 x17 : ℕ),                               (2 : ℕ) ≤ x15 →                                 (↑x15 : ℝ) ≤ ((1 : ℝ) + Real.log (↑x9 : ℝ)) ^ x4 →                                   x16 < x15 →                                     x17 < x15 →                                       x16.Coprime x15 →                                         x17.Coprime x15 →                                           ∀ x24 ⊆ Finset.Ico x9 ((2 : ℕ) * x9),                                             (∀ x26 ∈ x24,                                                 have x28 : ℤ := (2 : ℤ) * Polynomial.eval (↑x26 : ℤ) x1;                                                 (↑x12 : ℤ) < (2 : ℤ) * x28 ∧ x28 ≤ (↑x12 : ℤ) ∧ (↑x15 : ℤ) ∣ x28 - (↑x16 : ℤ) - (↑x17 : ℤ) ∧ ¬∃ (x29 : ℕ) (x30 : ℕ), Nat.Prime x29 ∧ Nat.Prime x30 ∧ (↑x29 : ℤ) + (↑x30 : ℤ) = x28 ∧ x29 % x15 = x16) →                                               (↑x24.card : ℝ) ^ (8 : ℕ) ≤ x7 * (↑x9 : ℝ) ^ ((2 : ℝ) + x5) * ∫ (x27 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ), ‖∑ x28 ∈ x24, Complex.exp ((↑(-((2 : ℤ) * Polynomial.eval (↑x28 : ℤ) x1)) : ℂ) * ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I) * (↑x27 : ℂ))‖ ^ (8 : ℕ)) := by
  classical
  intro P hP hL k η hη
  obtain ⟨C, hC, N₀, h⟩ :=
    QuarticGRH.window_general k (16 * (2 * P.leadingCoeff.natAbs + 1)) hη
  refine ⟨C, hC, N₀, ?_⟩
  intro N hN₀ hN X hX1 hX2 d a b hd hdl ha hb hca hcb A hA hex
  have hval : ∀ n ∈ A, (((2 * P.eval (n:ℤ)).toNat : ℕ) : ℤ) = 2 * P.eval (n:ℤ) := by
    intro n hn
    obtain ⟨h1, -, -, -⟩ := hex n hn
    exact Int.toNat_of_nonneg (by omega)
  have key := h N hN₀ X hX1 hX2 d a b (by omega) hdl ha hca hcb A
    (fun n => (2 * P.eval (n:ℤ)).toNat) (by
      intro n hn
      obtain ⟨h1, h2, h3, h4⟩ := hex n hn
      have hc := hval n hn
      refine ⟨by omega, by omega, ⟨(P.eval (n:ℤ)).toNat, by omega⟩, by rw [hc]; exact h3, ?_⟩
      rintro ⟨p, q, hp, hq, hs, hm⟩
      exact h4 ⟨p, q, hp, hq, by rw [← hc]; exact_mod_cast hs, hm⟩)
  have hk : ∀ x : AddCircle (1:ℝ), QuarticGRH.kernel A (fun n => (2 * P.eval (n:ℤ)).toNat) x =
      ∑ n ∈ A, fourier (-(2 * P.eval (n:ℤ))) x := by
    intro x
    unfold QuarticGRH.kernel
    exact Finset.sum_congr rfl (fun n hn => by rw [hval n hn])
  simp only [hk] at key
  rw [QuarticGRH.kernel_moment A (fun n => 2 * P.eval (n:ℤ))] at key
  exact key

theorem chain_19941f198520 : (∀ (x1 : Polynomial ℤ),   x1.natDegree = (4 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℕ) (x5 : ℝ),         (0 : ℝ) < x5 →           ∃ (x7 : ℝ),             (0 : ℝ) < x7 ∧               ∀ (x8 : ℕ),                 (2 : ℕ) ≤ x8 →                   ∀ (x10 x11 x12 : ℕ),                     (2 : ℕ) ≤ x10 →                       (↑x10 : ℝ) ≤ ((1 : ℝ) + Real.log (↑x8 : ℝ)) ^ x4 →                         x11 < x10 →                           x12 < x10 →                             x11.Coprime x10 →                               x12.Coprime x10 →                                 have x19 : ℕ → Prop := fun (x19 : ℕ) =>                                   have x20 : ℤ := (2 : ℤ) * Polynomial.eval (↑x19 : ℤ) x1;                                   (↑x10 : ℤ) ∣ x20 - (↑x11 : ℤ) - (↑x12 : ℤ) ∧ ¬∃ (x21 : ℕ) (x22 : ℕ), Nat.Prime x21 ∧ Nat.Prime x22 ∧ (↑x21 : ℤ) + (↑x22 : ℤ) = x20 ∧ x21 % x10 = x11;                                 ∀ [x20 : DecidablePred x19], (↑(Finset.filter x19 (Finset.Icc (1 : ℕ) x8)).card : ℝ) ≤ x7 * (↑x8 : ℝ) ^ ((3 / 4 : ℝ) + x5)) := by
  exact Conjectures.Cuts.Cuta490c0aff63ad1c67964ea37 QuarticGRH.block_window_input
    QuarticGRH.eighth_moment_input chain_772f05a87922

theorem chain_fd7e9fa17e95 : (∀ (x1 : Polynomial ℤ),   x1.natDegree = (4 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℕ) (x5 : ℝ),         (0 : ℝ) < x5 →           ∃ (x7 : ℝ),             (0 : ℝ) < x7 ∧               ∀ (x8 : ℕ),                 (2 : ℕ) ≤ x8 →                   ∀ (x10 x11 x12 : ℕ),                     (2 : ℕ) ≤ x10 →                       (↑x10 : ℝ) ≤ ((1 : ℝ) + Real.log (↑x8 : ℝ)) ^ x4 →                         x11 < x10 →                           x12 < x10 →                             x11.Coprime x10 →                               x12.Coprime x10 →                                 have x19 : ℕ → Prop := fun (x19 : ℕ) =>                                   have x20 : ℤ := (2 : ℤ) * Polynomial.eval (↑x19 : ℤ) x1;                                   (↑x10 : ℤ) ∣ x20 - (↑x11 : ℤ) - (↑x12 : ℤ) ∧ ¬∃ (x21 : ℕ) (x22 : ℕ), Nat.Prime x21 ∧ Nat.Prime x22 ∧ (↑x21 : ℤ) + (↑x22 : ℤ) = x20 ∧ x21 % x10 = x11 ∧ x22 % x10 = x12;                                 ∀ [x20 : DecidablePred x19], (↑(Finset.filter x19 (Finset.Icc (1 : ℕ) x8)).card : ℝ) ≤ x7 * (↑x8 : ℝ) ^ ((3 / 4 : ℝ) + x5)) := by
  exact Conjectures.Cuts.Cutd359700e53e1a7ddb4c89e2b QuarticGRH.pair_iff_single
    chain_19941f198520

theorem chain_57f81e4241a4 : (∀ (x1 : Polynomial ℤ),   x1.natDegree = (4 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   ∀ (x9 x10 x11 : ℕ),                     x9 = (1 : ℕ) →                       x10 < x9 →                         x11 < x9 →                           x10.Coprime x9 →                             x11.Coprime x9 →                               have x17 : ℕ → Prop := fun (x17 : ℕ) =>                                 have x18 : ℤ := (2 : ℤ) * Polynomial.eval (↑x17 : ℤ) x1;                                 (↑x9 : ℤ) ∣ x18 - (↑x10 : ℤ) - (↑x11 : ℤ) ∧ ¬∃ (x19 : ℕ) (x20 : ℕ), Nat.Prime x19 ∧ Nat.Prime x20 ∧ (↑x19 : ℤ) + (↑x20 : ℤ) = x18 ∧ x19 % x9 = x10 ∧ x20 % x9 = x11;                               ∀ [x18 : DecidablePred x17], (↑(Finset.filter x17 (Finset.Icc (1 : ℕ) x7)).card : ℝ) ≤ x6 * (↑x7 : ℝ) ^ ((3 / 4 : ℝ) + x4)) := by
  classical
  intro P hP hL ε hε
  obtain ⟨C, hC, h⟩ := chain_fd7e9fa17e95 P hP hL 2 ε hε
  refine ⟨C, hC, ?_⟩
  intro N hN d a b hd ha hb hca hcb
  subst hd
  have ha0 : a = 0 := by omega
  have hb0 : b = 0 := by omega
  subst ha0
  subst hb0
  dsimp only
  intro inst
  have hlog : (2:ℝ) ≤ (1 + Real.log (N:ℝ))^2 := by
    have h2 : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
    have hl : Real.log 2 ≤ Real.log (N:ℝ) := Real.log_le_log (by norm_num) h2
    have hl2 : (0.6931471803:ℝ) < Real.log 2 := Real.log_two_gt_d9
    nlinarith
  have h2 := h N hN 2 1 1 (le_refl 2) hlog (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at h2
  refine le_trans ?_ h2
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro n hn
  rw [Finset.mem_filter] at hn ⊢
  refine ⟨hn.1, ?_, ?_⟩
  · refine ⟨Polynomial.eval (n:ℤ) P - 1, ?_⟩
    push_cast
    ring
  · rintro ⟨p, q, hp, hq, hs, -, -⟩
    exact hn.2.2 ⟨p, q, hp, hq, hs, Nat.mod_one p, Nat.mod_one q⟩

theorem Conjectures.Goldbach.QuarticProgressionGoldbachValues : (by
  classical
  exact ∀ P : Polynomial ℤ, P.natDegree=4 → 0<P.leadingCoeff → ∀ k : ℕ, ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 2≤N → ∀ d a b : ℕ, 1≤d → (d:ℝ) ≤ (1+Real.log (N:ℝ))^k → a<d → b<d → a.Coprime d → b.Coprime d → let bad := fun n : ℕ => let m := 2*P.eval (n:ℤ); ((d:ℤ) ∣ m-(a:ℤ)-(b:ℤ)) ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p:ℤ)+(q:ℤ)=m ∧ p %d=a ∧ q %d=b; (((Finset.Icc 1 N).filter bad).card:ℝ) ≤ C*(N:ℝ)^((3:ℝ)/4+ε)) := by
  exact Conjectures.Cuts.Cut2b10b8639224c243c3d4ea32 chain_57f81e4241a4
    chain_fd7e9fa17e95

