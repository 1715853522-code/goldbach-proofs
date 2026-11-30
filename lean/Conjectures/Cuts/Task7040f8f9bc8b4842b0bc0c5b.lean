import Mathlib
import Conjectures.Goldbach.BinaryShiftExceptionUnion
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.RhShortIntervalLarge
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Main

/-!
# Cut L-goldbach-cut-7040f8f9bc8b4842b0bc0c5b

Short windows `H^2 <= X`: the polylog saving persists above the `1/18 + eps` threshold.

Method.  The accepted module `Conjectures.Goldbach.WindowPowerException` (merged 2026-12-01) proves a
power saving for the Goldbach exceptional set on every window `X^(7/120+eps) <= H <= X`, by the
Saffari-Vaughan averaging of a GRH-conditional local minor-arc cell bound.  Its cell estimate
`WindowGrhFinish.all_cells` is proved for a threshold `a` only through the hypothesis `X^(1/20) <= H`,
which is available for every `a >= 1/20`; the final statement fixes `a = 7/120 + eps`.  Below, the
body of that accepted module is inlined (together with its own four module lines it reaches 17
community modules, one too many for the site's cap, so the module cannot be brought in directly),
and `all_cells` is re-run at the
threshold `a = 1/20 + eps`, which gives, for every `eps > 0`, a power saving
`E(X,H) <= C H^(1-delta)` on `X^(1/20+eps) <= H <= X`.  Since `1/20 < 1/18`, that saving covers the
task: for `H >= X^(1/20+eps')` it is used directly (`H^(-delta) <= X^(-delta(1/20+eps'))` is a log
saving), and for `X^(1/18+eps) <= H < X^(1/20+eps')` the window `[X-H, X]` sits in
`[X - ceil(X^(1/20+eps')), X]`, whose count is `C H'^(1-delta) <= C H X^(-gamma)` with
`gamma = 1/18 + eps - (1/20+eps')(1-delta) > 0`.

Adapted from `Conjectures.Goldbach.WindowPowerException` (accepted community module; the inlined
namespaces, the local cell estimate and the finishing reductions are its own, with the threshold
`7/120` replaced by `1/20`).
-/


/-! The local Bessel reduction uses the signed major arcs from Goldbach PR 4220. The character mean squares use the unit-strip zero count, the smoothed explicit formula, and the critical-line energy estimate in the community modules above. The real-to-fixed window argument is the Saffari–Vaughan averaging method. -/

namespace GoldbachWindowPower
open Finset
noncomputable section

def bad (n : ℕ) := Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n
noncomputable instance (n : ℕ) : Decidable (bad n) := Classical.propDecidable _
def reps (n : ℕ) := ((range (n+1)).filter (fun p => p.Prime ∧ (n-p).Prime)).card
def failed (X : ℕ) := (Ico X (2*X)).filter (fun m => Even m ∧
    0 < ((Icc 1 (Nat.log 2 X / 2)).filter (fun e => reps (m-2^e)=0)).card)
def window (X H : ℕ) := (Icc (X-H) X).filter bad
def badPrefix (N : ℕ) := (range N).filter bad

def ShiftBound : Prop := ∃ T : ℕ, ∀ X ≥ T, (failed X).card^5 ≤ X^4

private theorem zero_reps {m : ℕ} (h : bad m) : reps m = 0 := by
  unfold reps
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨hp, h₁,h₂⟩ := mem_filter.mp hp
  exact h.2 ⟨p,m-p,h₁,h₂, by have := mem_range.mp hp; omega⟩

/-- Every exception in the upper half of a badPrefix produces a failed center at
shift 2. Both endpoints work for odd badPrefix lengths as well. -/
theorem half_count (N : ℕ) (hN : 4≤N/2+2) :
    ((Ico (N/2) N).filter bad).card ≤ (failed (N/2+2)).card := by
  apply card_le_card_of_injOn (fun m => m+2)
  · intro m hm
    obtain ⟨hm,hbad⟩ := mem_filter.mp hm
    obtain ⟨hmlo,hmhi⟩ := mem_Ico.mp hm
    change m+2 ∈ failed (N/2+2)
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hbad.1.add (by decide : Even 2),?_⟩
    apply card_pos.mpr
    refine ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,?_⟩,?_⟩⟩
    · have l := Nat.le_log_of_pow_le (x:=2) (b:=2) (by decide) hN
      omega
    · simpa using zero_reps hbad
  · intro a _ b _ eq; simpa using eq

theorem prefix_split (N : ℕ) :
    (badPrefix N).card ≤ (badPrefix (N/2)).card + ((Ico (N/2) N).filter bad).card := by
  apply (card_le_card (t:=badPrefix (N/2) ∪ (Ico (N/2) N).filter bad) ?_).trans (card_union_le ..)
  intro m hm
  obtain ⟨hm,hb⟩ := mem_filter.mp hm
  by_cases lo : m < N/2
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr lo,hb⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,mem_range.mp hm⟩,hb⟩)

theorem global_from_shifts (bound : ShiftBound) :
    ∃ K : ℝ, 0<K ∧ ∀ N : ℕ, ((badPrefix N).card:ℝ) ≤ K*(N:ℝ)^((4:ℝ)/5) := by
  obtain ⟨T,hT⟩ := bound
  let a : ℝ := 4/5
  let r : ℝ := (1/2:ℝ)^a
  have ha : 0<a := by norm_num [a]
  have hr : r<1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  let M := 2*T+8
  let K : ℝ := max (M:ℝ) (1/(1-r))
  have hK₀ : 0<K := lt_of_lt_of_le (div_pos zero_lt_one (by linarith)) (le_max_right _ _)
  have hKM : (M:ℝ) ≤ K := le_max_left _ _
  have hKr : 1 ≤ K*(1-r) := (div_le_iff₀ (by linarith)).mp (le_max_right (M:ℝ) (1/(1-r)))
  refine ⟨K,hK₀,?_⟩
  intro N
  change ((badPrefix N).card:ℝ) ≤ K*(N:ℝ)^a
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases n0 : N=0
    · subst N; simp [badPrefix,Real.zero_rpow ha.ne']
    have n1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
    by_cases small : N≤M
    · have cardN : (badPrefix N).card ≤ N := (card_le_card (filter_subset ..)).trans_eq (card_range N)
      have nM : (N:ℝ) ≤ M := by exact_mod_cast small
      exact (show ((badPrefix N).card:ℝ) ≤ N by exact_mod_cast cardN).trans
        ((nM.trans hKM).trans (le_mul_of_one_le_right hK₀.le (Real.one_le_rpow n1 ha.le)))
    have mid : N/2+2≤N := by dsimp [M] at small; omega
    have enough : T≤N/2+2 := by dsimp [M] at small; omega
    have four : 4≤N/2+2 := by dsimp [M] at small; omega
    have hu := hT (N/2+2) enough
    have hu' : (((failed (N/2+2)).card:ℝ))^5 ≤ (N:ℝ)^4 := by
      exact_mod_cast hu.trans (Nat.pow_le_pow_left mid 4)
    have hp : ((failed (N/2+2)).card:ℝ) ≤ (N:ℝ)^a := by
      have zz := Real.rpow_le_rpow (by positivity) hu' (by norm_num : (0:ℝ)≤1/5)
      rw [←Real.rpow_natCast_mul (by positivity),←Real.rpow_natCast_mul (by positivity)] at zz
      norm_num [a] at zz ⊢
      exact zz
    have half : ((N/2:ℕ):ℝ) ≤ (1/2:ℝ)*N := by
      have x : (2:ℝ)*((N/2:ℕ):ℝ)≤N := by exact_mod_cast Nat.mul_div_le N 2
      linarith
    have rp := Real.rpow_le_rpow (by positivity) half ha.le
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg N)] at rp
    change ((N/2:ℕ):ℝ)^a ≤ r*(N:ℝ)^a at rp
    have hs : ((badPrefix N).card:ℝ) ≤ (badPrefix (N/2)).card + ((Ico (N/2) N).filter bad).card := by
      exact_mod_cast prefix_split N
    have hc : (((Ico (N/2) N).filter bad).card:ℝ) ≤ (failed (N/2+2)).card := by
      exact_mod_cast half_count N four
    calc
      _ ≤ _ := hs
      _ ≤ K*(r*(N:ℝ)^a)+(N:ℝ)^a := add_le_add
        ((ih (N/2) (Nat.div_lt_self (by omega) (by decide))).trans (mul_le_mul_of_nonneg_left rp hK₀.le))
        (hc.trans hp)
      _ ≤ _ := by nlinarith only [mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) a)
                                    (sub_nonneg.mpr hKr)]

theorem long_windows (bound : ShiftBound) {b : ℝ} (hb : 4/5 < b) :
    ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∀ X H : ℕ, 1≤X → (X:ℝ)^b ≤ H →
      ((window X H).card:ℝ) ≤ C*(H:ℝ)^(1-δ) := by
  obtain ⟨K,hK,hP⟩ := global_from_shifts bound
  let a : ℝ := 4/5
  have ha : 0<a := by norm_num [a]
  have bpos : 0<b := lt_trans ha hb
  have he : 0<a/b := div_pos ha bpos
  have hlt : a/b<1 := (div_lt_one bpos).mpr hb
  refine ⟨1-a/b, K*2^a,by linarith,by linarith,by positivity,?_⟩
  intro X H hX scale
  have sub : window X H ⊆ badPrefix (X+1) := by
    intro m hm
    obtain ⟨h,hb'⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp h).2; omega),hb'⟩
  have hxr : (0:ℝ)≤X := Nat.cast_nonneg X
  have hXr : 1≤(X:ℝ) := by exact_mod_cast hX
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hxr b) scale he.le
  rw [←Real.rpow_mul hxr, show b*(a/b)=a by field_simp] at hpow
  rw [show 1-(1-a/b)=a/b by ring]
  calc
    _ ≤ ((badPrefix (X+1)).card:ℝ) := by exact_mod_cast card_le_card sub
    _ ≤ _ := hP _
    _ ≤ K*(2*(X:ℝ))^a := by push_cast; gcongr; linarith
    _ = (K*2^a)*(X:ℝ)^a := by rw [Real.mul_rpow (by norm_num) hxr]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Spacing of points with q dividing C m, measured in the actual output
window. Translation by the first such point removes the endpoint X. -/
theorem local_multiples (X H C q : ℕ) (hC : 0<C) (hq : 0<q) :
    (((Icc (X-H) X).filter (fun m => q∣C*m)).card:ℝ) ≤ (C:ℝ)*H/q+1 := by
  classical
  let S := (Icc (X-H) X).filter (fun m => q∣C*m)
  change (S.card:ℝ) ≤ _
  by_cases ne : S.Nonempty
  · let m₀ := S.min' ne
    have hm₀ : m₀∈S := min'_mem S ne
    have hm₀div := (mem_filter.mp hm₀).2
    have hm₀lo := (mem_Icc.mp (mem_filter.mp hm₀).1).1
    let f := fun m : ℕ => C*(m-m₀)/q
    have dvd (m : ℕ) (hm : m∈S) : q∣C*(m-m₀) := by
      rw [Nat.mul_sub]
      exact Nat.dvd_sub (mem_filter.mp hm).2 hm₀div
    have map : (S:Set ℕ).MapsTo f (range (C*H/q+1)) := by
      intro m hm
      have hx := (mem_Icc.mp (mem_filter.mp hm).1).2
      have hdist : m-m₀≤H := by omega
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mul_le_mul_left C hdist)))
    have inj : Set.InjOn f S := by
      intro m hm n hn eq
      have z := congrArg (fun k : ℕ => k*q) eq
      change C*(m-m₀)/q*q = C*(n-m₀)/q*q at z
      rw [Nat.div_mul_cancel (dvd m hm),Nat.div_mul_cancel (dvd n hn)] at z
      have h₁ : m₀≤ m := min'_le _ _ hm
      have h₂ : m₀≤n := min'_le _ _ hn
      have := Nat.eq_of_mul_eq_mul_left hC z
      omega
    have hc := card_le_card_of_injOn f map inj
    rw [card_range] at hc
    have hqr : (0:ℝ)<q := by exact_mod_cast hq
    have hdiv : ((C*H/q:ℕ):ℝ) ≤ (C:ℝ)*H/q :=
      (le_div_iff₀ hqr).mpr (by exact_mod_cast Nat.div_mul_le_self (C*H) q)
    exact (show (S.card:ℝ) ≤ ((C*H/q:ℕ):ℝ)+1 by exact_mod_cast hc).trans (by linarith)
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]; positivity

/- Divisor classes and their finite grouping are adapted from
GoldbachSignedPairs.large_classModulus_card_le, Goldbach PR 4220. The spacing
argument above replaces its initial segment by an arbitrary translated window. -/
def divisorClass {ι : Type*} (S : Finset ι) (r : ι → ℕ) (C m : ℕ) : Finset ι :=
  S.filter (fun i => r i ∣ C*m)

def classModulus {ι : Type*} (S : Finset ι) (r : ι → ℕ) (C m : ℕ) : ℕ :=
  (divisorClass S r C m).lcm r

theorem classModulus_dvd {ι : Type*} (S : Finset ι) (r : ι → ℕ) (C m : ℕ) :
    classModulus S r C m ∣ C*m :=
  lcm_dvd (fun _ hi => (mem_filter.mp hi).2)

theorem local_classModulus {ι : Type*} (S : Finset ι) (r : ι → ℕ) {C X H : ℕ}
    (hC : 0 < C) {T : ℝ} (hT : 0 < T) :
    (((Icc (X-H) X).filter (fun m => T < (classModulus S r C m:ℝ))).card : ℝ) ≤
      (2:ℝ)^S.card*((C:ℝ)*H/T+1) := by
  classical
  let Z := (Icc (X-H) X).filter (fun m => T < (classModulus S r C m:ℝ))
  let W := S.powerset
  let key := divisorClass S r C
  have hmap : (Z : Set ℕ).MapsTo key W := by
    intro m _
    exact mem_powerset.mpr (filter_subset _ _)
  have hBound (A : Finset ι) (hA : A ∈ W) :
      ((Z.filter (fun m => key m=A)).card:ℝ) ≤ (C:ℝ)*H/T+1 := by
    let q := A.lcm r
    by_cases hq : T < (q:ℝ)
    · have hq0 : 0 < q := by exact_mod_cast hT.trans hq
      have hsub : Z.filter (fun m => key m=A) ⊆
          (Icc (X-H) X).filter (fun m => q ∣ C*m) := by
        intro m hm
        obtain ⟨hmZ,hEq⟩ := mem_filter.mp hm
        have hmem := (mem_filter.mp hmZ).1
        have hd := classModulus_dvd S r C m
        change (key m).lcm r ∣ C*m at hd
        rw [hEq] at hd
        exact mem_filter.mpr ⟨hmem,hd⟩
      have hcard : ((Z.filter (fun m => key m=A)).card:ℝ) ≤
          (((Icc (X-H) X).filter (fun m => q ∣ C*m)).card:ℝ) := by exact_mod_cast card_le_card hsub
      exact hcard.trans ((local_multiples X H C q hC hq0).trans
        (add_le_add (div_le_div_of_nonneg_left (by positivity) hT hq.le) le_rfl))
    · have hEmpty : Z.filter (fun m => key m=A) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro m hm
        obtain ⟨hmZ,hEq⟩ := mem_filter.mp hm
        have hM : T < (((key m).lcm r:ℕ):ℝ) := (mem_filter.mp hmZ).2
        rw [hEq] at hM
        exact hq hM
      rw [hEmpty,card_empty,Nat.cast_zero]
      positivity
  change (Z.card:ℝ) ≤ _
  calc
    _ = ∑ m ∈ Z,(1:ℝ) := by simp [nsmul_eq_mul]
    _ = ∑ A ∈ W, ∑ m ∈ Z.filter (fun m => key m=A),(1:ℝ) :=
      (sum_fiberwise_of_maps_to hmap _).symm
    _ = ∑ A ∈ W, ((Z.filter (fun m => key m=A)).card:ℝ) := by simp [nsmul_eq_mul]
    _ ≤ ∑ _A ∈ W,((C:ℝ)*H/T+1) := sum_le_sum hBound
    _ = _ := by simp [W,nsmul_eq_mul,card_powerset]; ring

/-- With a bounded number of capped modes, no lower bound on the size of the
window in terms of X is needed for this particular major-arc loss. -/
theorem mode_window {ι : Type*} (S : Finset ι) (r : ι → ℕ) {C X H Y M : ℕ}
    (hc : 0<C) (hm : S.card≤M) (hH : 1≤H) (hX : H≤X) :
    (((Icc (Y-H) Y).filter (fun m => (X:ℝ)^(81/400:ℝ) <
      (classModulus S r C m:ℝ))).card:ℝ) ≤
      ((2:ℝ)^M*((C:ℝ)+1))*(H:ℝ)^(319/400:ℝ) := by
  have hp : 0<(H:ℝ) := by exact_mod_cast (show 0<H by omega)
  have xp : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have h1 : (1:ℝ) ≤ H := by exact_mod_cast hH
  have a := local_classModulus (X:=Y) (H:=H) S r hc
    (Real.rpow_pos_of_pos xp (81/400:ℝ))
  have den := Real.rpow_le_rpow hp.le (by exact_mod_cast hX : (H:ℝ) ≤ X)
    (by norm_num : (0:ℝ)≤81/400)
  have ratio : (C:ℝ)*H/(X:ℝ)^(81/400:ℝ) ≤ (C:ℝ)*(H:ℝ)^(319/400:ℝ) := by
    calc
      _ ≤ (C:ℝ)*H/(H:ℝ)^(81/400:ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hp _) den
      _ = _ := by
        rw [mul_div_assoc]
        congr 1
        calc
          (H:ℝ)/(H:ℝ)^(81/400:ℝ) = (H:ℝ)^(1:ℝ)/(H:ℝ)^(81/400:ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [←Real.rpow_sub hp]; norm_num
  have hpow := Real.one_le_rpow h1 (by norm_num : (0:ℝ)≤319/400)
  have hcount : (2:ℝ)^S.card ≤ 2^M := pow_le_pow_right₀ (by norm_num) hm
  calc
    _ ≤ _ := a
    _ ≤ (2:ℝ)^M*((C:ℝ)*(H:ℝ)^(319/400:ℝ)+(H:ℝ)^(319/400:ℝ)) :=
      mul_le_mul hcount (add_le_add ratio hpow) (by positivity) (by positivity)
    _ = _ := by ring

/-- Only the negative real discrepancy on the actual exceptional targets is
charged. The square in the global Bessel estimate may therefore be replaced
by a smaller, one-sided local quantity. -/
theorem signed_window_count (I B : Finset ℕ) (M R : ℕ → ℂ) (s : ℝ) (hs : 0<s)
    (main : ∀ n∈I, bad n → n∉B → s≤(M n).re)
    (cancel : ∀ n∈I, bad n → M n + R n=0) :
    (((I.filter bad).card:ℝ) - (I ∩ B).card)*s^2 ≤
      ∑ n ∈ I.filter (fun n => bad n ∧ n∉B), (max (-(R n).re) 0)^2 := by
  classical
  let F := I.filter (fun n => bad n ∧ n∉B)
  have cover : I.filter bad ⊆ (I ∩ B) ∪ F := by
    intro n hn
    obtain ⟨hi,hb⟩ := mem_filter.mp hn
    by_cases hm : n∈B
    · exact mem_union_left _ (mem_inter.mpr ⟨hi,hm⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,hb,hm⟩)
  have hc : ((I.filter bad).card:ℝ) ≤ (I ∩ B).card + F.card := by
    exact_mod_cast (card_le_card cover).trans (card_union_le ..)
  calc
    _ ≤ (F.card:ℝ)*s^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = ∑ n ∈ F, s^2 := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hi,hb,hnB⟩ := mem_filter.mp hn
      have eq := congrArg Complex.re (cancel n hi hb)
      simp only [Complex.add_re, Complex.zero_re] at eq
      have h := main n hi hb hnB
      apply pow_le_pow_left₀ hs.le
      exact (show s ≤ -(R n).re by linarith).trans (le_max_left ..)

/-- Reduction from a genuinely local estimate in the central block to the
original endpoint quantifiers. One analytic block suffices when 8H ≤ Y. -/
def CentralEstimate (a : ℝ) : Prop :=
  ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ x Y H : ℕ, T≤x → 1≤H → H≤x →
    (x:ℝ)^a ≤ H → (∀ m∈Icc (Y-H) Y, 5*x≤2*m ∧ 2*m≤7*x) →
      ((window Y H).card:ℝ) ≤ C*(H:ℝ)^(1-δ)

theorem endpoint_reduction (bound : ShiftBound) (a : ℝ) (ha : 0<a) (short : CentralEstimate a) :
    ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ Y H : ℕ, T≤Y → H≤Y → (Y:ℝ)^a ≤ H →
      ((window Y H).card:ℝ) ≤ C*(H:ℝ)^(1-δ) := by
  obtain ⟨d₁,C₁,hd₁,hd₁',hC₁,T,hlocal⟩ := short
  obtain ⟨d₂,C₂,hd₂,hd₂',hC₂,hwide⟩ := long_windows bound (b:=9/10) (by norm_num)
  let d := min d₁ d₂
  refine ⟨d,max C₁ C₂,lt_min hd₁ hd₂,lt_of_le_of_lt (min_le_left ..) hd₁',
    lt_of_lt_of_le hC₁ (le_max_left ..),max (3*T+36) (8^10),?_⟩
  intro Y H hY _ hscale
  have hY₁ : (1:ℝ) ≤ Y := by exact_mod_cast (show 1≤Y by omega)
  have hHr : (1:ℝ)≤H := (Real.one_le_rpow hY₁ ha.le).trans hscale
  have hH : 1≤H := by exact_mod_cast hHr
  have weak (e C : ℝ) (hC : 0≤C) (hed : d≤e) (hCC : C ≤ max C₁ C₂) :
      C*(H:ℝ)^(1-e) ≤ max C₁ C₂*(H:ℝ)^(1-d) :=
    mul_le_mul hCC (Real.rpow_le_rpow_of_exponent_le hHr (by linarith)) (by positivity)
      (hC.trans hCC)
  by_cases near : 8*H≤Y
  · have mono : ((Y/3:ℕ):ℝ)^a ≤ (Y:ℝ)^a :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.div_le_self Y 3) ha.le
    apply (hlocal (Y/3) Y H (by omega) hH (by omega) (mono.trans hscale) ?_).trans
      (weak _ _ hC₁.le (min_le_left ..) (le_max_left ..))
    intro m hm
    obtain ⟨lo,hi⟩ := mem_Icc.mp hm
    omega
  · have huge : (8:ℝ)^10≤Y := by exact_mod_cast (le_trans (le_max_right ..) hY)
    have y0 : (0:ℝ)<Y := lt_of_lt_of_le zero_lt_one hY₁
    have hr := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤8^10) huge (by norm_num : (0:ℝ)≤1/10)
    rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤8)] at hr
    norm_num at hr
    have sz : (Y:ℝ) ≤ 8*H := by exact_mod_cast (show Y≤8*H by omega)
    have low : (Y:ℝ)^(9/10:ℝ) ≤ H := by
      have heq : (Y:ℝ)^(9/10:ℝ)*(Y:ℝ)^(1/10:ℝ) = Y := by
        rw [←Real.rpow_add y0]; norm_num
      nlinarith only [heq,sz,mul_nonneg (Real.rpow_nonneg y0.le (9/10))
                        (sub_nonneg.mpr hr)]
    exact (hwide Y H (by omega) low).trans (weak _ _ hC₂.le (min_le_right ..) (le_max_right ..))

/-- Local mean square with an exceptional set of moduli already accounted for.
Only even targets with zero prime-pair count enter the sum. -/
theorem central_from_moment (a : ℝ) (B : ℕ → Finset ℕ) (M R : ℕ → ℕ → ℂ)
    (c D U η : ℝ) (hc : 0<c) (hD : 0≤D) (hU : 0≤U) (hη : 0<η) (T : ℕ)
    (hmajor : ∀ x Y H : ℕ, T≤x → 1≤H → H≤x →
      (((Icc (Y-H) Y) ∩ B x).card:ℝ) ≤ D*(H:ℝ)^(319/400:ℝ))
    (hfloor : ∀ x m : ℕ, T≤x → 5*x≤2*m → 2*m≤7*x → bad m → m∉B x → c*x≤(M x m).re)
    (htotal : ∀ x m : ℕ, bad m → M x m + R x m = 0)
    (hmoment : ∀ x Y H : ℕ, T≤x → 1≤H → H≤x → (x:ℝ)^a ≤ H →
      (∀ m∈Icc (Y-H) Y, 5*x≤2*m ∧ 2*m≤7*x) →
      ∑ m ∈ (Icc (Y-H) Y).filter (fun m => bad m ∧ m∉B x), (max (-(R x m).re) 0)^2 ≤
        U*(x:ℝ)^2*(H:ℝ)^(1-η)) : CentralEstimate a := by
  let d := min (81/400:ℝ) η
  refine ⟨d,D+U/c^2+1,lt_min (by norm_num) hη,
    lt_of_le_of_lt (min_le_left ..) (by norm_num),by positivity,max T 1,?_⟩
  intro x Y H hx hH hHX hscale cent
  have hTx : T≤x := le_trans (le_max_left ..) hx
  have xp : 0<(x:ℝ) := by exact_mod_cast (show 0<x by omega)
  have h1 : (1:ℝ)≤H := by exact_mod_cast hH
  let I := Icc (Y-H) Y
  have card := signed_window_count I (B x) (M x) (R x) (c*x) (mul_pos hc xp)
    (fun m hm hb hn => hfloor x m hTx (cent m hm).1 (cent m hm).2 hb hn)
    (fun m _ hb => htotal x m hb)
  have budget := card.trans (hmoment x Y H hTx hH hHX hscale cent)
  have hfall : ((I.filter bad).card:ℝ) - (I ∩ B x).card ≤ U/c^2*(H:ℝ)^(1-η) := by
    apply (le_of_mul_le_mul_right (a:=(c*(x:ℝ))^2) ?_ (sq_pos_of_pos (mul_pos hc xp)))
    apply budget.trans_eq
    field_simp
  have mex := hmajor x Y H hTx hH hHX
  have first : (H:ℝ)^(319/400:ℝ) ≤ (H:ℝ)^(1-d) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by have h : d≤81/400 := min_le_left ..; linarith)
  have second : (H:ℝ)^(1-η) ≤ (H:ℝ)^(1-d) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by have h : d≤η := min_le_right ..; linarith)
  have hfall' := hfall.trans (mul_le_mul_of_nonneg_left second (div_nonneg hU (sq_nonneg c)))
  change ((I ∩ B x).card:ℝ) ≤ _ at mex
  change ((I.filter bad).card:ℝ) ≤ _
  have lim := mex.trans (mul_le_mul_of_nonneg_left first hD)
  linarith only [lim,hfall',Real.rpow_nonneg (Nat.cast_nonneg H) (1-d)]

open MeasureTheory
open scoped Interval

open scoped Classical

/-- Proper prime powers in a bounded weight cost only square-root scale
in period energy. This applies to the actual smooth prime weights. -/
theorem prime_power_energy (N : ℕ) (hN : 1≤N) (w : ℕ → ℝ) (hw : ∀ n, |w n|≤1) :
    (∑ n ∈ range (N+1), (w n*(ArithmeticFunction.vonMangoldt n -
      if n.Prime then Real.log n else 0))^2) ≤ 2*Real.sqrt N*(Real.log N)^2 := by
  classical
  let L (n : ℕ) := ArithmeticFunction.vonMangoldt n
  let S := (Ioc 0 N).filter (fun n => ¬ n.Prime)
  have err (n : ℕ) (hn : n∈Ioc 0 N) : (w n*(L n - if n.Prime then Real.log n else 0))^2 ≤
      if ¬n.Prime then Real.log N * L n else 0 := by
    obtain ⟨pos,upper⟩ := mem_Ioc.mp hn
    by_cases prime : n.Prime
    · simp [L,prime,ArithmeticFunction.vonMangoldt_apply_prime prime]
    · simp only [prime,ite_false,sub_zero,not_false_eq_true,ite_true,mul_pow]
      have lw : (w n)^2 ≤ 1 := by
        simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg (w n)) (hw n) 2
      have lim : L n ≤ Real.log N := ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast pos) (by exact_mod_cast upper))
      calc
        _ ≤ 1*(L n)^2 := mul_le_mul_of_nonneg_right lw (sq_nonneg _)
        _ ≤ _ := by rw [one_mul,pow_two]; exact mul_le_mul_of_nonneg_right lim ArithmeticFunction.vonMangoldt_nonneg
  rw [Nat.range_succ_eq_Icc_zero,← add_sum_Ioc_eq_sum_Icc (Nat.zero_le N)]
  simp only [ArithmeticFunction.map_zero,Nat.not_prime_zero,ite_false,sub_self,mul_zero,
    zero_pow (by decide : 2 ≠ 0),zero_add]
  have mass : (∑ n ∈ S, L n) = Chebyshev.psi N - Chebyshev.theta N := by
    simpa only [S,L,Nat.floor_natCast] using (Chebyshev.psi_sub_theta_eq_sum_not_prime (N:ℝ)).symm
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, if ¬n.Prime then Real.log N*L n else 0 := sum_le_sum err
    _ = Real.log N*∑ n ∈ S, L n := by rw [← sum_filter, ← mul_sum]
    _ ≤ Real.log N*(2*Real.sqrt N*Real.log N) := by
      rw [mass]
      exact mul_le_mul_of_nonneg_left (Chebyshev.psi_sub_theta_le (by exact_mod_cast hN))
        (Real.log_natCast_nonneg _)
    _ = _ := by ring

namespace LocalBessel
open Finset MeasureTheory Set Complex
open scoped BigOperators
def poly (N : ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (N+1), a k * GoldbachMovingWindows.wave k t

theorem poly_cont (N : ℕ) (a : ℕ → ℂ) : Continuous (poly N a) := by
  unfold poly GoldbachMovingWindows.wave
  fun_prop

theorem poly_decompose (N : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    poly N a t = GoldbachMovingWindows.series N (fun k => (a k).re) t +
      Complex.I * GoldbachMovingWindows.series N (fun k => (a k).im) t := by
  unfold poly GoldbachMovingWindows.series
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← Complex.re_add_im (a k)]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
    Complex.add_im, Complex.mul_im, zero_add, mul_one]
  ring

theorem poly_norm_sq_le (N : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ‖poly N a t‖ ^ 2 ≤
      2 * (‖GoldbachMovingWindows.series N (fun k => (a k).re) t‖ ^ 2 +
        ‖GoldbachMovingWindows.series N (fun k => (a k).im) t‖ ^ 2) := by
  rw [poly_decompose]
  have h := norm_add_le (GoldbachMovingWindows.series N (fun k => (a k).re) t)
    (Complex.I * GoldbachMovingWindows.series N (fun k => (a k).im) t)
  rw [norm_mul, Complex.norm_I, one_mul] at h
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖GoldbachMovingWindows.series N (fun k => (a k).re) t‖ -
    ‖GoldbachMovingWindows.series N (fun k => (a k).im) t‖)]

theorem sample_poly {N : ℕ} (hN : 0 < N) (a : ℕ → ℂ) (t : ℕ → ℝ)
    (ht : ∀ j < N, t j ∈ Icc ((j : ℝ)/N) (((j : ℝ)+1)/N)) :
    (∑ j ∈ range N, ‖poly N a (t j)‖ ^ 2) ≤
      2 * (1+4*Real.pi) * (N : ℝ) * ∑ k ∈ range (N+1), ‖a k‖ ^ 2 := by
  have hr := GoldbachMovingWindows.sample_series hN (fun k => (a k).re) t ht
  have hi := GoldbachMovingWindows.sample_series hN (fun k => (a k).im) t ht
  have hsum := Finset.sum_le_sum (s := range N) (fun j _ => poly_norm_sq_le N a (t j))
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have hnorm : (∑ k ∈ range (N+1), (a k).re ^ 2) +
      (∑ k ∈ range (N+1), (a k).im ^ 2) =
      ∑ k ∈ range (N+1), ‖a k‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simpa only [Complex.normSq_apply, pow_two] using (Complex.sq_norm (a k)).symm
  calc
    _ ≤ 2 * ((∑ j ∈ range N,
        ‖GoldbachMovingWindows.series N (fun k => (a k).re) (t j)‖ ^ 2) +
      (∑ j ∈ range N,
        ‖GoldbachMovingWindows.series N (fun k => (a k).im) (t j)‖ ^ 2)) := hsum
    _ ≤ 2 * ((1+4*Real.pi) * (N : ℝ) *
      (∑ k ∈ range (N+1), (a k).re ^ 2) +
      (1+4*Real.pi) * (N : ℝ) *
      (∑ k ∈ range (N+1), (a k).im ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add hr hi) (by norm_num)
    _ = _ := by rw [← mul_add, hnorm]; ring

/-- A nonnegative weight with mass at most E in every mesh cell acts on a
degree-N polynomial with norm at most an explicit constant times N E. -/
theorem weighted_poly_energy {N : ℕ} (hN : 0 < N) (a : ℕ → ℂ)
    (w : ℝ → ℝ) (E : ℝ) (hw : ∀ t, 0 ≤ w t) (hE : 0 ≤ E)
    (hwi : ∀ l r : ℝ, IntervalIntegrable w volume l r)
    (hloc : ∀ j < N, (∫ t in ((j : ℝ)/N)..(((j : ℝ)+1)/N), w t) ≤ E) :
    (∫ t in (0 : ℝ)..1, w t * ‖poly N a t‖ ^ 2) ≤
      E * (2 * (1+4*Real.pi) * (N : ℝ) * ∑ k ∈ range (N+1), ‖a k‖ ^ 2) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hp := (poly_cont N a).norm.pow 2
  have hmax (j : ℕ) : ∃ t ∈ Icc ((j : ℝ)/N) (((j : ℝ)+1)/N),
      ∀ u ∈ Icc ((j : ℝ)/N) (((j : ℝ)+1)/N),
        ‖poly N a u‖ ^ 2 ≤ ‖poly N a t‖ ^ 2 := by
    have hab : (j : ℝ)/N ≤ ((j : ℝ)+1)/N :=
      div_le_div_of_nonneg_right (by linarith) hNr.le
    obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr hab) hp.continuousOn
    exact ⟨t, ht, isMaxOn_iff.mp hm⟩
  choose t ht hbest using hmax
  have hi (l r : ℝ) : IntervalIntegrable (fun u => w u * ‖poly N a u‖ ^ 2)
      volume l r := (hwi l r).mul_continuousOn hp.continuousOn
  have hcell (j : ℕ) (hj : j ∈ range N) :
      (∫ u in ((j : ℝ)/N)..(((j : ℝ)+1)/N), w u * ‖poly N a u‖ ^ 2) ≤
      E * ‖poly N a (t j)‖ ^ 2 := by
    calc
      _ ≤ ∫ u in ((j : ℝ)/N)..(((j : ℝ)+1)/N), w u * ‖poly N a (t j)‖ ^ 2 := by
        apply intervalIntegral.integral_mono_on
          (div_le_div_of_nonneg_right (by linarith) hNr.le)
          (hi _ _) ((hwi _ _).mul_const _)
        intro u hu
        exact mul_le_mul_of_nonneg_left (hbest j u hu) (hw u)
      _ = (∫ u in ((j : ℝ)/N)..(((j : ℝ)+1)/N), w u) *
          ‖poly N a (t j)‖ ^ 2 := intervalIntegral.integral_mul_const _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (hloc j (mem_range.mp hj)) (sq_nonneg _)
  have hsplit : (∫ u in (0 : ℝ)..1, w u * ‖poly N a u‖ ^ 2) =
      ∑ j ∈ range N, ∫ u in ((j : ℝ)/N)..(((j : ℝ)+1)/N),
        w u * ‖poly N a u‖ ^ 2 := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j : ℕ => (j : ℝ)/N) (n := N) (fun _ _ => hi _ _)
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div,
      div_self hNr.ne'] using h.symm
  rw [hsplit]
  refine (Finset.sum_le_sum hcell).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sample_poly hN a t (fun j _ => ht j)) hE

def coeff (f : ℝ → ℂ) (k : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..1, f t * (starRingEnd ℂ) (GoldbachMovingWindows.wave k t)

theorem coefficient_duality (N : ℕ) (f : ℝ → ℂ)
    (hf : IntervalIntegrable f volume 0 1) :
    (∫ t in (0 : ℝ)..1, f t * (starRingEnd ℂ) (poly N (coeff f) t)) =
      ((∑ k ∈ range (N+1), ‖coeff f k‖ ^ 2 : ℝ) : ℂ) := by
  have hw (k : ℕ) : Continuous (GoldbachMovingWindows.wave k) := by
    unfold GoldbachMovingWindows.wave
    fun_prop
  have hint (k : ℕ) : IntervalIntegrable
      (fun t => f t * (starRingEnd ℂ) (GoldbachMovingWindows.wave k t)) volume 0 1 :=
    hf.mul_continuousOn (Complex.continuous_conj.comp (hw k)).continuousOn
  have hpoint (t : ℝ) : f t * (starRingEnd ℂ) (poly N (coeff f) t) =
      ∑ k ∈ range (N+1), (starRingEnd ℂ) (coeff f k) *
        (f t * (starRingEnd ℂ) (GoldbachMovingWindows.wave k t)) := by
    simp only [poly, map_sum, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum
    (fun k _ => (hint k).const_mul ((starRingEnd ℂ) (coeff f k))), Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [intervalIntegral.integral_const_mul]
  change (starRingEnd ℂ) (coeff f k) * coeff f k = _
  rw [mul_comm, Complex.mul_conj']
  norm_cast

/-- The short-window Bessel estimate. It is valid for any integrable complex
function.  Only its absolute mass in cells of width 1/N is needed. -/
theorem local_bessel {N : ℕ} (hN : 0 < N) (f : ℝ → ℂ)
    (hf : ∀ l r : ℝ, IntervalIntegrable f volume l r)
    (E : ℝ) (hE : 0 < E)
    (hloc : ∀ j < N,
      (∫ t in ((j : ℝ)/N)..(((j : ℝ)+1)/N), ‖f t‖) ≤ E) :
    (∑ k ∈ range (N+1), ‖coeff f k‖ ^ 2) ≤
      (2 * (1+4*Real.pi) * (N : ℝ) * E) * (∫ t in (0 : ℝ)..1, ‖f t‖) := by
  let A : ℝ := ∑ k ∈ range (N+1), ‖coeff f k‖ ^ 2
  let D : ℝ := 2 * (1+4*Real.pi) * (N : ℝ) * E
  let T := poly N (coeff f)
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hD : 0 < D := by dsimp [D]; positivity
  have hTc : Continuous T := poly_cont ..
  have hw (l r : ℝ) : IntervalIntegrable (fun t => ‖f t‖) volume l r := (hf l r).norm
  have hwT : IntervalIntegrable (fun t => ‖f t‖ * ‖T t‖) volume 0 1 :=
    (hw 0 1).mul_continuousOn hTc.norm.continuousOn
  have hwT2 : IntervalIntegrable (fun t => ‖f t‖ * ‖T t‖ ^ 2) volume 0 1 :=
    (hw 0 1).mul_continuousOn (hTc.norm.pow 2).continuousOn
  have hfirst : A ≤ ∫ t in (0 : ℝ)..1, ‖f t‖ * ‖T t‖ := by
    have hd := coefficient_duality N f (hf 0 1)
    have he : ‖((A : ℝ) : ℂ)‖ = A := by simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA]
    calc
      A = ‖((A : ℝ) : ℂ)‖ := he.symm
      _ = ‖∫ t in (0 : ℝ)..1, f t * (starRingEnd ℂ) (T t)‖ := by rw [hd]
      _ ≤ ∫ t in (0 : ℝ)..1, ‖f t * (starRingEnd ℂ) (T t)‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ = _ := by simp only [norm_mul, Complex.norm_conj]
  have hweighted : (∫ t in (0 : ℝ)..1, ‖f t‖ * ‖T t‖ ^ 2) ≤ D * A := by
    have h := weighted_poly_energy hN (coeff f) (fun t => ‖f t‖) E
      (fun _ => norm_nonneg _) hE.le hw hloc
    exact h.trans_eq (by dsimp [D,A]; ring)
  have hpoint (t : ℝ) : 2*D*(‖f t‖*‖T t‖) ≤
      D^2*‖f t‖ + ‖f t‖*‖T t‖^2 := by
    have h := mul_nonneg (norm_nonneg (f t)) (sq_nonneg (D-‖T t‖))
    nlinarith only [h]
  have hyoung := intervalIntegral.integral_mono (μ := volume)
    (by norm_num : (0 : ℝ) ≤ 1) (hwT.const_mul (2*D))
    (((hw 0 1).const_mul (D^2)).add hwT2) hpoint
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hw 0 1).const_mul (D^2)) hwT2,
    intervalIntegral.integral_const_mul] at hyoung
  have h2 := mul_le_mul_of_nonneg_left hfirst (by positivity : 0 ≤ 2*D)
  have hfinal : D * A ≤ D * (D * (∫ t in (0 : ℝ)..1, ‖f t‖)) := by
    nlinarith only [h2, hyoung, hweighted]
  exact (mul_le_mul_iff_right₀ hD).mp hfinal

theorem wave_norm (n : ℕ) (t : ℝ) : ‖GoldbachMovingWindows.wave n t‖ = 1 := by
  rw [GoldbachMovingWindows.wave_eq, Complex.norm_exp]
  simp

theorem wave_add (m n : ℕ) (t : ℝ) :
    GoldbachMovingWindows.wave (m+n) t =
      GoldbachMovingWindows.wave m t * GoldbachMovingWindows.wave n t := by
  unfold GoldbachMovingWindows.wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem conj_wave (n : ℕ) (t : ℝ) :
    (starRingEnd ℂ) (GoldbachMovingWindows.wave n t) =
      Complex.exp (((2*Real.pi*(-(n:ℝ)*t):ℝ):ℂ)*Complex.I) := by
  rw [GoldbachMovingWindows.wave_eq, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

def maskedCoeff (W : Set ℝ) (P : ℝ → ℂ) (n : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..1, W.indicator
    (fun u => P u * (starRingEnd ℂ) (GoldbachMovingWindows.wave n u)) t

def shiftedMask (W : Set ℝ) (P : ℝ → ℂ) (y : ℕ) (t : ℝ) : ℂ :=
  W.indicator P t * (starRingEnd ℂ) (GoldbachMovingWindows.wave y t)

theorem shiftedMask_norm (W : Set ℝ) (P : ℝ → ℂ) (y : ℕ) (t : ℝ) :
    ‖shiftedMask W P y t‖ = W.indicator (fun u => ‖P u‖) t := by
  simp only [shiftedMask, norm_mul, Complex.norm_conj, wave_norm, mul_one]
  by_cases ht : t ∈ W <;> simp [ht]

theorem coeff_shiftedMask (W : Set ℝ) (P : ℝ → ℂ) (y k : ℕ) :
    coeff (shiftedMask W P y) k = maskedCoeff W P (y+k) := by
  unfold coeff maskedCoeff
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht : t ∈ W
  · simp only [shiftedMask, Set.indicator_of_mem ht, wave_add, map_mul]
    ring
  · simp [shiftedMask, ht]

theorem shiftedMask_integrable (W : Set ℝ) (hW : MeasurableSet W)
    (P : ℝ → ℂ) (hP : Continuous P) (y : ℕ) (a b : ℝ) :
    IntervalIntegrable (shiftedMask W P y) volume a b := by
  have hi := hP.intervalIntegrable (μ := volume) a b
  have hm : IntervalIntegrable (W.indicator P) volume a b :=
    ⟨hi.1.indicator hW, hi.2.indicator hW⟩
  apply hm.mul_continuousOn
  apply Continuous.continuousOn
  unfold GoldbachMovingWindows.wave
  fun_prop

/-- A frequency window of length N is controlled by minor-arc energy on mesh
cells of length 1/N. The carrier phase y does not affect either norm. -/
theorem masked_window_bessel (N y : ℕ) (hN : 0 < N) (W : Set ℝ)
    (hW : MeasurableSet W) (P : ℝ → ℂ) (hP : Continuous P) (E : ℝ) (hE : 0 < E)
    (hloc : ∀ j < N,
      (∫ t in ((j : ℝ)/N)..(((j : ℝ)+1)/N), W.indicator (fun u => ‖P u‖) t) ≤ E) :
    (∑ n ∈ Finset.Icc y (y+N), ‖maskedCoeff W P n‖ ^ 2) ≤
      (2 * (1+4*Real.pi) * (N : ℝ) * E) *
        (∫ t in (0 : ℝ)..1, W.indicator (fun u => ‖P u‖) t) := by
  have h := local_bessel hN (shiftedMask W P y)
    (shiftedMask_integrable W hW P hP y) E hE (by
      simpa only [shiftedMask_norm] using hloc)
  simp only [shiftedMask_norm, coeff_shiftedMask] at h
  have hsum : (∑ n ∈ Finset.Icc y (y+N), ‖maskedCoeff W P n‖ ^ 2) =
      ∑ k ∈ Finset.range (N+1), ‖maskedCoeff W P (y+k)‖ ^ 2 := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    rw [show y + N + 1 - y = N + 1 by omega]
  rw [hsum]
  exact h

theorem masked_square_window_bessel (N y : ℕ) (hN : 0 < N) (W : Set ℝ)
    (hW : MeasurableSet W) (S : ℝ → ℂ) (hS : Continuous S) (E : ℝ) (hE : 0 < E)
    (hloc : ∀ j < N,
      (∫ t in ((j : ℝ)/N)..(((j : ℝ)+1)/N), W.indicator (fun u => ‖S u‖ ^ 2) t) ≤ E) :
    (∑ n ∈ Finset.Icc y (y+N), ‖maskedCoeff W (fun t => (S t)^2) n‖ ^ 2) ≤
      (2 * (1+4*Real.pi) * (N : ℝ) * E) *
        (∫ t in (0 : ℝ)..1, W.indicator (fun u => ‖S u‖ ^ 2) t) := by
  let P : ℝ → ℂ := fun t => (S t)^2
  have hnorm : (fun u => ‖P u‖) = (fun u => ‖S u‖^2) := by
    funext u
    exact norm_pow (S u) 2
  have hlocal : ∀ j < N,
      (∫ t in ((j : ℝ)/N)..(((j : ℝ)+1)/N), W.indicator (fun u => ‖P u‖) t) ≤ E := by
    rw [hnorm]
    exact hloc
  have h := masked_window_bessel N y hN W hW P (hS.pow 2) E hE hlocal
  rw [hnorm] at h
  exact h

end LocalBessel

open MeasureTheory
open scoped Interval

/-- The negative-real square sum on an arbitrary subcollection of requested
outputs is controlled by the cell energy of the masked actual polynomial. -/
theorem signed_mask_cells (Y H : ℕ) (hH : 1 ≤ H) (hY : H ≤ Y)
    (W : Set ℝ) (hW : MeasurableSet W) (S : ℝ → ℂ) (hS : Continuous S) (E : ℝ) (hE : 0<E)
    (T : Finset ℕ) (hT : T ⊆ Icc (Y-H) Y)
    (cell : ∀ j < H, (∫ t in ((j:ℝ)/H)..(((j:ℝ)+1)/H), W.indicator (fun u => ‖S u‖^2) t) ≤ E) :
    (∑ m ∈ T, (max (-(LocalBessel.maskedCoeff W (fun t => (S t)^2) m).re) 0)^2) ≤
      (2*(1+4*Real.pi)*(H:ℝ)*E)*(∫ t in (0:ℝ)..1, W.indicator (fun u => ‖S u‖^2) t) := by
  let z := LocalBessel.maskedCoeff W (fun t => (S t)^2)
  have neg (m : ℕ) : max (-(z m).re) 0 ≤ ‖z m‖ :=
    max_le ((neg_le_abs _).trans (Complex.abs_re_le_norm _)) (norm_nonneg _)
  have reduced : (∑ m ∈ T, (max (-(z m).re) 0)^2) ≤ ∑ m ∈ Icc (Y-H) Y, ‖z m‖^2 :=
    (sum_le_sum (fun m _ => pow_le_pow_left₀ (le_max_right _ _) (neg m) 2)).trans
      (sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => sq_nonneg _))
  have bes := LocalBessel.masked_square_window_bessel H (Y-H) hH W hW S hS E hE cell
  rw [Nat.sub_add_cancel hY] at bes
  exact reduced.trans bes

/-- The unmasked period supplies the total energy, so only the local cell
factor has to carry a power saving. -/
theorem masked_period {W : Set ℝ} (hW : MeasurableSet W) (N : ℕ) (z : ℕ → ℂ) :
    (∫ t in (0:ℝ)..1, W.indicator (fun u => ‖Vcr.poly N z u‖^2) t) ≤
      ∑ k ∈ range N, ‖z k‖^2 := by
  have co : Continuous (Vcr.poly N z) := by
    unfold Vcr.poly V31.phase
    fun_prop
  have hi := (co.norm.pow 2).intervalIntegrable (μ:=volume) (0:ℝ) 1
  have hm : IntervalIntegrable (W.indicator (fun u => ‖Vcr.poly N z u‖^2)) volume 0 1 :=
    ⟨hi.1.indicator hW,hi.2.indicator hW⟩
  rw [← Vcr.V23f]
  apply intervalIntegral.integral_mono_on (by norm_num) hm hi
  intro t ht
  by_cases mem : t∈W <;> simp [mem,sq_nonneg]

open Finset Filter Complex GoldbachSignedPairs GoldbachWeightedMajorResidual
open scoped Classical
private theorem window_triangle (a b c : ℂ) : ‖a-c‖ ≤ ‖a-b‖+‖b-c‖ := by
  rw [show a-c = (a-b)+(b-c) by ring]
  exact norm_add_le _ _

section
variable [GoldbachMajorCutoff]
set_option maxHeartbeats 3500000 in
theorem signed_floor_with_local_exceptions {θ η L : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hSharp : FixedModulusClassBound θ) (hη : 0 < η) (hL : 0 ≤ L)
    (hSep : SeparatedSpectralCutoff η L)
    (hCapped : ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 0 < m → Even m →
      ‖shortSmoothCoefficient X m-cappedSmoothCoefficient X m L‖ ≤
        ((1-θ)/40)*(X:ℝ)*globalOrdinarySingularSeries m) :
    ∃ (B : ℕ → Finset ℕ) (D c : ℝ), 0 ≤ D ∧ 0 < c ∧
      (∀ᶠ X : ℕ in atTop, ∀ Y W : ℕ, 1≤W → W≤X →
        (((B X) ∩ Icc (Y-W) Y).card:ℝ) ≤ D*(W:ℝ)^(319/400:ℝ)) ∧
      (∀ᶠ X : ℕ in atTop, ∀ m ∈ GoldbachCenterWindows.centralWindow X, Even m →
        m ∉ B X → c*(X:ℝ) ≤ (shortSignedCoefficient X m).re) := by
  let ε := (1-θ)/40
  have hε : 0 < ε := div_pos (sub_pos.mpr hθ₁) (by norm_num)
  obtain ⟨K,H,hK,hH,hSupport⟩ := eventually_norm_capped_sub_supported_le hε L
  obtain ⟨A,hA,hFull⟩ := eventually_norm_supportedSmooth_sub_full_le hη hSep (H:=H) hK
  obtain ⟨T,hT,hCompact⟩ := eventually_norm_supportedFull_sub_compact_le hε L K H
  obtain ⟨M,hM⟩ := eventually_capped_mode_card_bounded L
  let D := (2:ℝ)^M*((H:ℝ)+1)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨s,hs,hSing⟩ := globalOrdinarySingularSeries_pos_uniform
  have hSharp' := eventually_compact_class_mass_bound (K:=K) hθ hSharp hH hL
    (zero_le_one.trans hT)
  let B (X : ℕ) := (range (4*X+1)).filter (fun m =>
    (X:ℝ)^(81/400:ℝ) < (classModulus (cappedGlobalModes X L) globalLevel H m:ℝ))
  refine ⟨B,D,((1-θ)/8)*s,hD,mul_pos (by linarith only [hθ₁]) hs,?_,?_⟩
  · filter_upwards [hM] with X hcard
    intro Y W hW hWX
    have hsub : B X ∩ Icc (Y-W) Y ⊆ (Icc (Y-W) Y).filter (fun m =>
        (X:ℝ)^(81/400:ℝ) < (classModulus (cappedGlobalModes X L) globalLevel H m:ℝ)) := by
      intro m hm
      exact mem_filter.mpr ⟨(mem_inter.mp hm).2,(mem_filter.mp (mem_inter.mp hm).1).2⟩
    exact (show (((B X ∩ Icc (Y-W) Y).card):ℝ) ≤ _ by exact_mod_cast card_le_card hsub).trans
      (mode_window (cappedGlobalModes X L) globalLevel hH hcard hW hWX)
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_norm_shortSigned_sub_smooth_le hε,
    hCapped,hSupport,hFull,hCompact,hSharp',
    eventually_const_mul_neg_power_le (div_pos hη (by norm_num : (0:ℝ)<16)) hε A,
    eventually_compactFullCoefficient_re_lower hK hH hL (zero_le_one.trans hT) hθ₁.le]
    with X hX hsmooth hcap hsupp hfull hcompact hsharp hSmall hP m hm he hB
  obtain ⟨hm₁,hm₂⟩ := GoldbachCenterWindows.mem_centralWindow.mp hm
  have hm0 : 0 < m := by omega
  have hmX : m ≤ 4*X := by omega
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0<X from hX)
  have hLeft : (5/2:ℝ)*(X:ℝ) ≤ (m:ℝ) := by
    have h' : (5:ℝ)*(X:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast hm₁
    linarith only [h']
  have hRight : (m:ℝ) ≤ (7/2:ℝ)*(X:ℝ) := by
    have h' : (2:ℝ)*(m:ℝ) ≤ 7*(X:ℝ) := by exact_mod_cast hm₂
    linarith only [h']
  let S := globalOrdinarySingularSeries m
  have hS : 0 ≤ S := (hs.trans (hSing m hm0 he)).le
  have hMod : (classModulus (cappedGlobalModes X L) globalLevel H m:ℝ) ≤
      (X:ℝ)^(81/400:ℝ) := by
    by_contra! h
    exact hB (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)
  have a₁ := hsmooth m hm0 he
  have a₂ := hcap m hm0 he
  have a₃ := hsupp m hm0 he
  have a₄ : ‖supportedSmoothCoefficient X m L K H-supportedFullCoefficient X m L K H‖ ≤
      ε*(X:ℝ)*S := (hfull m hm0 hmX he hLeft hRight).trans (by
    change A*(X:ℝ)*S*(X:ℝ)^(-(η/16)) ≤ ε*(X:ℝ)*S
    calc
      _ = (A*(X:ℝ)^(-(η/16)))*((X:ℝ)*S) := by ring
      _ ≤ ε*((X:ℝ)*S) := mul_le_mul_of_nonneg_right hSmall (mul_nonneg hx.le hS)
      _ = _ := by ring)
  have a₅ := hcompact m hm0 hLeft hRight
  have hErr : ‖shortSignedCoefficient X m-compactFullCoefficient X m L T K H‖ ≤
      5*ε*(X:ℝ)*S := by
    calc
      _ ≤ ‖shortSignedCoefficient X m-shortSmoothCoefficient X m‖+
        ‖shortSmoothCoefficient X m-cappedSmoothCoefficient X m L‖+
        ‖cappedSmoothCoefficient X m L-supportedSmoothCoefficient X m L K H‖+
        ‖supportedSmoothCoefficient X m L K H-supportedFullCoefficient X m L K H‖+
        ‖supportedFullCoefficient X m L K H-compactFullCoefficient X m L T K H‖ := by
          have h₁ := window_triangle (shortSignedCoefficient X m) (supportedFullCoefficient X m L K H)
            (compactFullCoefficient X m L T K H)
          have h₂ := window_triangle (shortSignedCoefficient X m) (supportedSmoothCoefficient X m L K H)
            (supportedFullCoefficient X m L K H)
          have h₃ := window_triangle (shortSignedCoefficient X m) (cappedSmoothCoefficient X m L)
            (supportedSmoothCoefficient X m L K H)
          have h₄ := window_triangle (shortSignedCoefficient X m) (shortSmoothCoefficient X m)
            (cappedSmoothCoefficient X m L)
          linarith only [h₁,h₂,h₃,h₄]
      _ ≤ _ := by linarith only [a₁,a₂,a₃,a₄,a₅,
        show (1-θ)/40*(X:ℝ)*S = ε*(X:ℝ)*S by rfl]
  have hRe : (compactFullCoefficient X m L T K H).re-5*ε*(X:ℝ)*S ≤ (shortSignedCoefficient X m).re := by
    have hh := (neg_le_neg (Complex.abs_re_le_norm
      (shortSignedCoefficient X m-compactFullCoefficient X m L T K H))).trans
      (neg_abs_le (shortSignedCoefficient X m-compactFullCoefficient X m L T K H).re)
    rw [Complex.sub_re] at hh
    linarith only [hErr,hh]
  have hFloor := hP m hm0 he hLeft hRight (hsharp m hm0 hMod)
  calc
    _ ≤ ((1-θ)/8)*(X:ℝ)*S := by
      have hs' := (hSing m hm0 he).le
      have hfac : 0 ≤ ((1-θ)/8)*(X:ℝ) :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr hθ₁.le) (by norm_num)) hx.le
      calc
        _ = ((1-θ)/8)*(X:ℝ)*s := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs' hfac
    _ ≤ _ := by
      have hr : ((1-θ)/8)*(X:ℝ)*S = (1-θ)*((X:ℝ)/4)*S-5*ε*(X:ℝ)*S := by
        dsimp only [ε]; ring
      linarith only [hFloor,hRe,hr]

end

open GoldbachWeightedException MeasureTheory
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open scoped Topology Interval

/- The baseline cutoff is the explicit floor construction in PR 4220. -/
private theorem nominal_bounds (X : ℕ) (hX : 2^200≤4*X) :
    let x := (((4*X:ℕ):ℝ))
    let y := x^(41/200:ℝ)
    x^(203/1000:ℝ)≤2*(⌊y⌋₊:ℝ) ∧ x^(1/5:ℝ)≤(⌊y⌋₊:ℝ) ∧ (⌊y⌋₊:ℝ)≤y := by
  intro x y
  have hXr : (2:ℝ)^200≤x := by
    change (2:ℝ)^200≤((4*X:ℕ):ℝ)
    exact_mod_cast hX
  have hx1 : 1≤x := (show (1:ℝ)≤(2:ℝ)^200 by norm_num).trans hXr
  have hx0 : 0<x := zero_lt_one.trans_le hx1
  have ha := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤(2:ℝ)^200) hXr
    (by norm_num : (0:ℝ)≤1/200)
  rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)] at ha
  norm_num at ha
  have hm : 2*x^(1/5:ℝ)≤y := calc
    _ ≤ x^(1/200:ℝ)*x^(1/5:ℝ) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = y := by rw [←Real.rpow_add hx0]; norm_num [y]
  have hy0 : 0≤y := Real.rpow_nonneg hx0.le _
  have h1 : 1≤x^(1/5:ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hfloor : y < (⌊y⌋₊:ℝ)+1 := Nat.lt_floor_add_one y
  have hpow : x^(203/1000:ℝ)≤y := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  refine ⟨hpow.trans ?_,?_,Nat.floor_le hy0⟩
  · linarith only [hfloor,hm,h1]
  · linarith only [hfloor,hm,h1]

private abbrev baselineCutoff : GoldbachMajorCutoff where
  value X := ⌊((4*X:ℕ):ℝ)^(41/200:ℝ)⌋₊
  lower X hX := (nominal_bounds X hX).1
  principalLower X hX := (nominal_bounds X hX).2.1
  upper X hX := (nominal_bounds X hX).2.2

theorem actual_major_location :
    ∃ (k : GoldbachMajorCutoff) (B : ℕ → Finset ℕ) (D c : ℝ), 0≤D ∧ 0<c ∧
      (∀ᶠ X : ℕ in atTop, ∀ Y H : ℕ, 1≤H → H≤X →
        (((B X) ∩ Icc (Y-H) Y).card:ℝ) ≤ D*(H:ℝ)^(319/400:ℝ)) ∧
      (∀ᶠ X : ℕ in atTop, ∀ m∈GoldbachCenterWindows.centralWindow X, Even m → m∉B X →
        c*X≤(@majorCoefficient k X m).re) := by
  letI : GoldbachMajorCutoff := baselineCutoff
  obtain ⟨θ,hθ,hθ₁,hSharp⟩ := fixedModulusClassBound_via_public_square
  have hε : 0 < (1-θ)/40 := div_pos (sub_pos.mpr hθ₁) (by norm_num)
  obtain ⟨L,hL,hLBound⟩ := exists_uniform_gap_cap hε
  obtain ⟨k,η,hη,hSep⟩ := exists_majorCutoff_separated L
  letI : GoldbachMajorCutoff := k
  have hCap := hLBound.mono (fun X h => h k)
  obtain ⟨B,D,c,hD,hc,hCount,hFloor⟩ :=
    signed_floor_with_local_exceptions hθ hθ₁ hSharp hη hL hSep hCap
  have hf : ∀ᶠ X : ℕ in atTop, ∀ m∈GoldbachCenterWindows.centralWindow X, Even m → m∉B X →
      c*X ≤ (signedModelCoefficient shortNearArcCorrection X m).re := by
    have eqSigned (x m : ℕ) : signedModelCoefficient shortNearArcCorrection x m =
        shortSignedCoefficient x m := rfl
    simpa only [eqSigned] using hFloor
  refine ⟨k,B,D,c/2,hD,by positivity,hCount,?_⟩
  filter_upwards [hf,signed_coefficient_error_le_eventually shortNearArcCorrection
      continuous_shortNearArcCorrection short_near_model_remainder_log_saving hc] with X hf he
  intro m hm hev hnot
  have hs := hf m hm hev hnot
  have hreal := (abs_le.mp (Complex.abs_re_le_norm
      (majorCoefficient X m - signedModelCoefficient shortNearArcCorrection X m))).1
  simp only [Complex.sub_re] at hreal
  linarith only [hs,he m,hreal]

theorem prime_coefficients_cancel (k : GoldbachMajorCutoff) (x m : ℕ) (hm : bad m) :
    @majorCoefficient k x m + @minorCoefficient k x m = 0 := by
  letI : GoldbachMajorCutoff := k
  have pairs (i j : ℕ) (he : i+j=m) : primeWeight x i*primeWeight x j=0 := by
    by_cases hi : i.Prime
    · have hj : ¬ j.Prime := fun hj => hm.2 ⟨i,j,hi,hj,he⟩
      simp [primeWeight,GoldbachMovingWindows.primeLog,hj]
    · simp [primeWeight,GoldbachMovingWindows.primeLog,hi]
  have hz : (∫ t in (0:ℝ)..1, integrand x m t) = 0 :=
    WindowBessel.ExceptionalCoefficients.zero_from_pairs (primeWeight x) m (4*x) pairs
  have meas : MeasurableSet (GoldbachNarrowMajor.arcs (4*x) (cutoff x)) :=
    GoldbachEstermann.measurable_block_arcs (cutoff x) (4*x)
  have cont : Continuous (integrand x m) := by
    unfold integrand primeSeries GoldbachPolynomialMinor205.series GoldbachPolynomialMinor205.wave
    fun_prop
  rw [major_eq_indicator]
  exact (WindowBessel.ExceptionalCoefficients.indicator_integral_split meas
    (cont.intervalIntegrable 0 1)).trans hz

theorem shift_input : ShiftBound := Conjectures.Goldbach.BinaryShiftExceptionUnion

/-- The remaining analytic input, expressed on the actual minor arcs for the
same polynomial cutoff that gives the major-arc floor. -/
def LocalMinorBudget (a : ℝ) (k : GoldbachMajorCutoff) (B : ℕ → Finset ℕ) : Prop :=
  ∃ η U : ℝ, 0<η ∧ 0≤U ∧ ∃ T : ℕ, ∀ x Y H : ℕ, T≤x → 1≤H → H≤x →
    (x:ℝ)^a ≤ H → (∀ m∈Icc (Y-H) Y, 5*x≤2*m ∧ 2*m≤7*x) →
    ∑ m ∈ (Icc (Y-H) Y).filter (fun m => bad m ∧ m∉B x), (max (-(@minorCoefficient k x m).re) 0)^2 ≤
      U*(x:ℝ)^2*(H:ℝ)^(1-η)


/-- A sufficient bound on each genuine width-1/H minor-arc cell. -/
def LocalCellBudget (a : ℝ) (k : GoldbachMajorCutoff) : Prop :=
  ∃ η U : ℝ, 0 < η ∧ 0 < U ∧ ∃ T : ℕ, ∀ x H : ℕ, T ≤ x → 1 ≤ H → H ≤ x →
    (x:ℝ)^a ≤ H → ∀ j < H,
     (∫ t in ((j:ℝ)/H)..(((j:ℝ)+1)/H),
       (GoldbachNarrowMajor.arcs (4*x) (@cutoff k x))ᶜ.indicator
         (fun u => ‖primeSeries x u‖^2) t) ≤ U*x/((H:ℝ)^η*Real.log (4*(x:ℝ)))

open GoldbachSmoothWindow GoldbachMovingWindows in
theorem actual_weight_energy (x : ℕ) :
    (∑ n ∈ range (4*x+1), (primeWeight x n)^2) ≤
      Real.log 4 * ((4*x:ℕ):ℝ) * Real.log ((4*x:ℕ):ℝ) := by
  letI : GoldbachMajorCutoff := baselineCutoff
  refine (sum_le_sum (g:=fun n => (primeLog n)^2) (fun n _ => ?_)).trans (primeLog_energy (4*x))
  obtain ⟨hl,hu⟩ := weight_range ((n:ℝ)/(x:ℝ))
  rw [primeWeight,mul_pow]
  have hw : (scaledWeight (x:ℝ) (n:ℝ))^2 ≤ 1 := by
    simpa only [scaledWeight,one_pow] using pow_le_pow_left₀ hl hu 2
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (sq_nonneg (primeLog n))

theorem minor_budget_of_cells (a : ℝ) (k : GoldbachMajorCutoff) (B : ℕ → Finset ℕ)
    (cells : LocalCellBudget a k) : LocalMinorBudget a k B := by
  letI : GoldbachMajorCutoff := k
  obtain ⟨η,U,hη,hU,T,env⟩ := cells
  refine ⟨η,8*(1+4*Real.pi)*U*Real.log 4,hη,by positivity,max T 1,?_⟩
  intro x Y H hx hH hHX hscale cent
  have xp : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
  have hp : (0:ℝ)<H := by exact_mod_cast hH
  have lg : 0 < Real.log (4*(x:ℝ)) := Real.log_pos (by
    have o : 1≤(x:ℝ) := by exact_mod_cast (show 1≤x by omega)
    linarith)
  have hy : H≤Y := by
    have cy := (cent Y (mem_Icc.mpr ⟨Nat.sub_le _ _,le_rfl⟩)).1
    omega
  let W := (GoldbachNarrowMajor.arcs (4*x) (cutoff x))ᶜ
  have hW : MeasurableSet W := (GoldbachEstermann.measurable_block_arcs (cutoff x) (4*x)).compl
  have co : Continuous (primeSeries x) := by
    unfold primeSeries GoldbachPolynomialMinor205.series GoldbachPolynomialMinor205.wave
    fun_prop
  have eq (m : ℕ) : minorCoefficient x m =
      LocalBessel.maskedCoeff W (fun t => (primeSeries x t)^2) m := by
    unfold minorCoefficient LocalBessel.maskedCoeff integrand
    simp_rw [LocalBessel.conj_wave]
    rfl
  let E := U*x/((H:ℝ)^η*Real.log (4*(x:ℝ)))
  have ep : 0 < E := by dsimp [E]; positivity
  let S := (Icc (Y-H) Y).filter (fun m => bad m ∧ m∉B x)
  have bes := signed_mask_cells Y H hH hy W hW (primeSeries x) co E ep S
    (filter_subset ..) (env x H (by omega) hH hHX hscale)
  have per := masked_period hW (4*x+1) (fun n => (primeWeight x n : ℂ))
  change (∫ t in (0:ℝ)..1, W.indicator (fun u => ‖primeSeries x u‖^2) t) ≤ _ at per
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs] at per
  have whole := per.trans (actual_weight_energy x)
  simp only [Nat.cast_mul,Nat.cast_ofNat] at whole
  simp_rw [eq]
  refine bes.trans ((mul_le_mul_of_nonneg_left whole (by positivity)).trans_eq ?_)
  dsimp [E]
  rw [Real.rpow_sub hp,Real.rpow_one]
  field_simp [ne_of_gt lg,ne_of_gt (Real.rpow_pos_of_pos hp η)]
  <;> ring

theorem finish_of_minor_budget
    (budget : ∀ ε : ℝ, 0<ε → LocalMinorBudget (7/120+ε)
      actual_major_location.choose actual_major_location.choose_spec.choose) :
    ∀ ε : ℝ, 0<ε → ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X →
      (X:ℝ)^((7:ℝ)/120+ε) ≤ (H:ℝ) → (((Finset.Icc (X-H) X).filter (fun n : ℕ =>
        Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n))).card:ℝ) ≤ C*(H:ℝ)^(1-δ) := by
  intro ε he
  let k := actual_major_location.choose
  let B := actual_major_location.choose_spec.choose
  obtain ⟨D,c,hD,hc,cnt,fl⟩ := actual_major_location.choose_spec.choose_spec
  obtain ⟨η,U,hη,hU,T,eng⟩ := budget ε he
  obtain ⟨T₁,hc₁⟩ := Filter.eventually_atTop.mp cnt
  obtain ⟨T₂,hf₂⟩ := Filter.eventually_atTop.mp fl
  suffices central : CentralEstimate ((7:ℝ)/120+ε) by
    obtain ⟨d₀,C,hd,hd',hC,T₀,h⟩ := endpoint_reduction shift_input ((7:ℝ)/120+ε) (by positivity) central
    refine ⟨d₀,C,hd,hd',hC,T₀,?_⟩
    intro X H hx hHX hscale
    have same : ((Icc (X-H) X).filter (fun n : ℕ =>
        Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n))) = window X H := by
      ext n
      simp only [window,bad,mem_filter]
    rw [same]
    exact h X H hx hHX hscale
  apply central_from_moment _ B (@majorCoefficient k) (@minorCoefficient k) c D U η
    hc hD hU hη (max T (max T₁ T₂))
  · intro x Y H hx hH hHX
    rw [inter_comm]
    exact hc₁ x (by omega) Y H hH hHX
  · intro x m hx hlo hhi hb hn
    exact hf₂ x (by omega) m (GoldbachCenterWindows.mem_centralWindow.mpr ⟨hlo,hhi⟩) hb.1 hn
  · exact prime_coefficients_cancel k
  · intro x Y H hx hH hHX hscale cent
    exact eng x Y H (by omega) hH hHX hscale cent
theorem finish_low
    (budget : ∀ ε : ℝ, 0<ε → LocalMinorBudget (1/20+ε)
      actual_major_location.choose actual_major_location.choose_spec.choose) :
    ∀ ε : ℝ, 0<ε → ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X →
      (X:ℝ)^((1/20:ℝ)+ε) ≤ (H:ℝ) → (((Finset.Icc (X-H) X).filter (fun n : ℕ =>
        Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n))).card:ℝ) ≤ C*(H:ℝ)^(1-δ) := by
  intro ε he
  let k := actual_major_location.choose
  let B := actual_major_location.choose_spec.choose
  obtain ⟨D,c,hD,hc,cnt,fl⟩ := actual_major_location.choose_spec.choose_spec
  obtain ⟨η,U,hη,hU,T,eng⟩ := budget ε he
  obtain ⟨T₁,hc₁⟩ := Filter.eventually_atTop.mp cnt
  obtain ⟨T₂,hf₂⟩ := Filter.eventually_atTop.mp fl
  suffices central : CentralEstimate ((1/20:ℝ)+ε) by
    obtain ⟨d₀,C,hd,hd',hC,T₀,h⟩ := endpoint_reduction shift_input ((1/20:ℝ)+ε) (by positivity) central
    refine ⟨d₀,C,hd,hd',hC,T₀,?_⟩
    intro X H hx hHX hscale
    have same : ((Icc (X-H) X).filter (fun n : ℕ =>
        Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n))) = window X H := by
      ext n
      simp only [window,bad,mem_filter]
    rw [same]
    exact h X H hx hHX hscale
  apply central_from_moment _ B (@majorCoefficient k) (@minorCoefficient k) c D U η
    hc hD hU hη (max T (max T₁ T₂))
  · intro x Y H hx hH hHX
    rw [inter_comm]
    exact hc₁ x (by omega) Y H hH hHX
  · intro x m hx hlo hhi hb hn
    exact hf₂ x (by omega) m (GoldbachCenterWindows.mem_centralWindow.mpr ⟨hlo,hhi⟩) hb.1 hn
  · exact prime_coefficients_cancel k
  · intro x Y H hx hH hHX hscale cent
    exact eng x Y H (by omega) hH hHX hscale cent

/-- Final sufficient condition on the actual, spectrally separated cutoff. -/
theorem finish_of_local_cells
    (cells : ∀ ε : ℝ, 0<ε → LocalCellBudget (7/120+ε) actual_major_location.choose) :
    ∀ ε : ℝ, 0<ε → ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X →
      (X:ℝ)^((7:ℝ)/120+ε) ≤ (H:ℝ) → (((Finset.Icc (X-H) X).filter (fun n : ℕ =>
        Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n))).card:ℝ) ≤ C*(H:ℝ)^(1-δ) :=
  finish_of_minor_budget (fun ε hε => minor_budget_of_cells _ _ _ (cells ε hε))

/-- A scalar weight on a finite interval is controlled by its variation;
the sums over initial intervals retain their complex phases. -/
theorem prefix_variation_bound (n : ℕ) (f : ℕ → ℝ) (z : ℕ → ℂ)
    (U : ℝ) (_hU : 0≤U) (pre : ∀ j≤n, ‖∑ i ∈ range j, z i‖≤U) :
    ‖∑ i ∈ range n, (f i:ℂ)*z i‖ ≤
      (|f (n-1)|+∑ i ∈ range (n-1), |f (i+1)-f i|)*U := by
  have parts := sum_range_by_parts (fun i => (f i:ℂ)) z n
  simp only [smul_eq_mul,←Complex.ofReal_sub] at parts
  rw [parts]
  apply (norm_sub_le _ _).trans
  rw [add_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply add_le_add (mul_le_mul_of_nonneg_left (pre _ le_rfl) (abs_nonneg _))
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (pre _ (by have := mem_range.mp hi; omega)) (abs_nonneg _)

open MeasureTheory

private def powerTail (r x : ℝ) := (Set.Ioi r).indicator (fun t : ℝ => t^(-2:ℝ)) x

private theorem powerTail_info {r : ℝ} (hr : 0<r) :
    Integrable (powerTail r) ∧ (∫ t, powerTail r t)=1/r := by
  constructor
  · exact (integrableOn_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) hr).integrable_indicator measurableSet_Ioi
  · simp only [powerTail,integral_indicator measurableSet_Ioi,integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hr]
    norm_num [Real.rpow_neg_one,one_div]

private theorem powerTail_nonneg (r x : ℝ) (_hr : 0<r) : 0≤powerTail r x := by
  by_cases hx : r<x
  · simp [powerTail,Set.indicator_of_mem (show x∈Set.Ioi r from hx),sq_nonneg]
  · simp [powerTail,Set.indicator_of_notMem (show x∉Set.Ioi r from hx)]

private theorem powerTail_pair {r x : ℝ} (hr : 0<r) (hx : r < |x|) :
    powerTail r x+powerTail r (-x)=1/|x|^2 := by
  rcases le_or_gt 0 x with pos|neg
  · rw [abs_of_nonneg pos] at hx ⊢
    have hn : -x∉Set.Ioi r := show ¬ r < -x by linarith
    simp [powerTail,Set.indicator_of_mem (show x∈Set.Ioi r from hx),Set.indicator_of_notMem hn,
      one_div]
  · rw [abs_of_neg neg] at hx ⊢
    have hn : x∉Set.Ioi r := show ¬ r < x by linarith
    simp [powerTail,Set.indicator_of_mem (show -x∈Set.Ioi r from hx),Set.indicator_of_notMem hn,
      one_div]

/-- On any subset of the actual minor mask, a kernel bounded by the reciprocal
distance to this rational has a uniform, two-sided squared-mass bound. -/
theorem small_arc_kernel_mass {N P q a : ℕ} (hq : 1≤q) (hqP : q≤P) (ha : a≤q)
    (cop : a.Coprime q) (hn : 0<N) (J : Set ℝ) (F : ℝ→ℂ) {C : ℝ} (_hC : 0≤C)
    (decay : ∀ t∈J, t∉GoldbachNarrowMajor.arcs N P →
      ‖F t‖≤C/|t-(a:ℝ)/q|) :
    (∫ t, (J∩(GoldbachNarrowMajor.arcs N P)ᶜ).indicator (fun y => ‖F y‖^2) t)
       ≤ 2*C^2*((q:ℝ)*N)/P := by
  classical
  let r := (P:ℝ)/((q:ℝ)*N)
  let c := (a:ℝ)/q
  have hp : 0<(P:ℝ) := by exact_mod_cast (show 0<P by omega)
  have hqr : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have hnr : 0<(N:ℝ) := by exact_mod_cast hn
  have hr : 0<r := by dsimp [r]; positivity
  obtain ⟨it,int⟩ := powerTail_info hr
  let G (v : ℝ) := powerTail r v+powerTail r (-v)
  have gi : Integrable G := it.add it.comp_neg
  have ge : (∫ v, G v)=2/r := by
    simp only [G,integral_add it it.comp_neg,integral_neg_eq_self,int]; ring
  have gn (v : ℝ) : 0≤G v := add_nonneg (powerTail_nonneg _ _ hr) (powerTail_nonneg _ _ hr)
  have big := (gi.comp_sub_right c).const_mul (C^2)
  apply (integral_mono_of_nonneg (g:=fun t => C^2*G (t-c)) (Filter.Eventually.of_forall ?_) big
    (Filter.Eventually.of_forall ?_)).trans
  · rw [integral_const_mul,integral_sub_right_eq_self,ge]
    dsimp [r]
    apply le_of_eq
    field_simp
  · intro t
    simp only [Pi.zero_apply,Set.indicator_apply]
    split <;> positivity
  · intro t
    by_cases ht : t∈J∩(GoldbachNarrowMajor.arcs N P)ᶜ
    · rw [Set.indicator_of_mem ht]
      have out : r < |t-c| := lt_of_not_ge (fun H => ht.2 ⟨q,a,hq,hqP,ha,cop,H⟩)
      dsimp only [G]
      rw [powerTail_pair hr out]
      exact (pow_le_pow_left₀ (norm_nonneg _) (decay t ht.1 ht.2) 2).trans_eq (by dsimp [c]; ring)
    · rw [Set.indicator_of_notMem ht]
      exact mul_nonneg (sq_nonneg _) (gn _)

end
end GoldbachWindowPower


namespace WindowGrhSpectral
open Finset MeasureTheory
open scoped Classical
noncomputable section
/-- A unit-window multiplicity bound controls the Poisson row at every scale up to one. -/
theorem poisson_packing {ι : Type*} (S : Finset ι) (γ w : ι → ℝ)
    (hw : ∀ j ∈ S, 0 ≤ w j) {M : ℝ} (hM : 0 ≤ M)
    (localMass : ∀ c : ℝ, ∑ j ∈ S.filter (fun j => |γ j-c| ≤ 1), w j ≤ M)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (t : ℝ) :
    ∑ j ∈ S, w j * (4 / (4 + (a*(t-γ j))^2)) ≤ 32*M/a := by
  classical
  let b (j : ι) := ⌊|γ j-t|⌋₊
  let K := S.sup b + 1
  let f (k : ℕ) : ℝ := 1/(1+a*k)
  have dec (k : ℕ) : 0 ≤ f k - f (k+1) := by
    apply sub_nonneg.mpr
    dsimp [f]
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith
  have telesc (n : ℕ) : ∑ k ∈ range n, (f k-f (k+1)) = f 0-f n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih]; ring
  have inside {j : ι} {k : ℕ} (hj : b j = k) :
      (k : ℝ) ≤ |γ j-t| ∧ |γ j-t| < k+1 := by
    subst k
    exact ⟨Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _⟩
  have layer (k : ℕ) :
      ∑ j ∈ S.filter (fun j => b j = k), w j ≤ 2*M := by
    let L := S.filter (fun j => |γ j-(t-k)| ≤ 1)
    let R := S.filter (fun j => |γ j-(t+k)| ≤ 1)
    have sub : S.filter (fun j => b j = k) ⊆ L ∪ R := by
      intro j hj
      obtain ⟨hj,hb⟩ := mem_filter.mp hj
      obtain ⟨lo,hi⟩ := inside hb
      by_cases dir : 0 ≤ γ j-t
      · rw [abs_of_nonneg dir] at lo hi
        exact mem_union_right _ (mem_filter.mpr ⟨hj,abs_le.mpr ⟨by linarith,by linarith⟩⟩)
      · rw [abs_of_neg (lt_of_not_ge dir)] at lo hi
        exact mem_union_left _ (mem_filter.mpr ⟨hj,abs_le.mpr ⟨by linarith,by linarith⟩⟩)
    have un (j) (hj : j ∈ L ∪ R) : j ∈ S := by
      rcases mem_union.mp hj with h|h <;> exact (mem_filter.mp h).1
    calc
      _ ≤ ∑ j ∈ L ∪ R, w j := sum_le_sum_of_subset_of_nonneg sub (fun j hj _ => hw _ (un j hj))
      _ ≤ (∑ j ∈ L, w j) + ∑ j ∈ R, w j := by
        have h0 : 0 ≤ ∑ j ∈ L ∩ R, w j := sum_nonneg (fun j hj => hw _ (mem_filter.mp ((mem_inter.mp hj).1)).1)
        have he : (∑ j ∈ L ∪ R, w j) + (∑ j ∈ L ∩ R, w j) = (∑ j ∈ L, w j) + ∑ j ∈ R, w j := sum_union_inter
        linarith only [he,h0]
      _ ≤ 2*M := by linarith only [localMass (t-k),localMass (t+k)]
  have point {j : ι} {k : ℕ} (hb : b j=k) :
      4/(4+(a*(t-γ j))^2) ≤ 16/a*(f k-f (k+1)) := by
    obtain ⟨lo,_⟩ := inside hb
    let v := a*|γ j-t|
    have hv : 0 ≤ v := mul_nonneg ha.le (abs_nonneg _)
    have hsq : (a*(t-γ j))^2 = v^2 := by
      dsimp [v]; rw [mul_pow,mul_pow,sq_abs]; ring
    have u : a*k ≤ v := mul_le_mul_of_nonneg_left lo ha.le
    have ku : 0 ≤ a*k := by positivity
    have h₁ : 0 < 1+a*k := by positivity
    have h₂ : 0 < 1+a*((k:ℝ)+1) := by positivity
    have hprod : (1+a*k)*(1+a*((k:ℝ)+1)) ≤ (1+v)*(2+v) := by
      apply mul_le_mul (by linarith) (by nlinarith only [u,ha1]) h₂.le (by linarith)
    rw [hsq]
    have eq : 16/a*(f k-f (k+1))=16/((1+a*k)*(1+a*((k:ℝ)+1))) := by
      dsimp [f]
      push_cast
      field_simp [ha.ne', h₁.ne', h₂.ne'] <;> ring
    rw [eq,div_le_div_iff₀ (by positivity) (mul_pos h₁ h₂)]
    nlinarith only [hprod,sq_nonneg (v-1)]
  have hm : ∀ j ∈ S, b j ∈ range K := fun j hj => mem_range.mpr (Nat.lt_succ_of_le (le_sup hj))
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ k ∈ range K, (2*M)*(16/a*(f k-f (k+1))) := by
      apply sum_le_sum
      intro k _
      calc
        _ ≤ ∑ j ∈ S.filter (fun j => b j=k), w j*(16/a*(f k-f (k+1))) := by
          apply sum_le_sum
          intro j hj
          exact mul_le_mul_of_nonneg_left (point (mem_filter.mp hj).2) (hw _ (mem_filter.mp hj).1)
        _ = (∑ j ∈ S.filter (fun j => b j=k), w j)*(16/a*(f k-f (k+1))) := (sum_mul ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (layer k) (mul_nonneg (by positivity) (dec k))
    _ = (2*M*(16/a))*(f 0-f K) := by simp_rw [← mul_assoc]; rw [← mul_sum,telesc]
    _ ≤ 32*M/a := by
      have hp : 0 ≤ f K := by dsimp [f]; positivity
      have hle : f 0-f K ≤ 1 := by simpa [f] using hp
      calc _ ≤ (2*M*(16/a))*1 := mul_le_mul_of_nonneg_left hle (by positivity)
           _ = _ := by ring

open GoldbachShortInterval GoldbachDensityProgression
/-- The increment multiplier decays at high ordinate and remains bounded at the central zero. -/
theorem increment_weight_kernel {δ : ℝ} (hp : 0<δ) (h1 : δ≤1) {ρ : ℂ}
    (hρ : ρ.re=1/2) :
    ‖zeroIncrementWeight δ ρ‖^2 ≤ 4*δ^2*(4/(4+(δ*(0-ρ.im))^2)) := by
  have hδ := zeroIncrementWeight_norm_le_delta hp.le hρ
  have hr : ρ ≠ 0 := by intro h; simp [h] at hρ
  have hn : ‖(((1+δ:ℝ):ℂ)^ρ)-1‖ ≤ 3 := by
    have h := norm_sub_le (((1+δ:ℝ):ℂ)^ρ) (1:ℂ)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0<1+δ),hρ,← Real.sqrt_eq_rpow,norm_one] at h
    linarith [Real.sq_sqrt (by linarith : 0≤1+δ),sq_nonneg (Real.sqrt (1+δ)-2)]
  have hγ : ‖zeroIncrementWeight δ ρ‖*|ρ.im| ≤ 3 := calc
    _ ≤ ‖zeroIncrementWeight δ ρ‖*‖ρ‖ := by gcongr; exact Complex.abs_im_le_norm _
    _ = ‖(((1+δ:ℝ):ℂ)^ρ)-1‖ := by rw [zeroIncrementWeight,norm_div,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hr)]
    _ ≤ _ := hn
  have hA := pow_le_pow_left₀ (norm_nonneg _) hδ 2
  have hB := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (abs_nonneg _)) hγ 2
  rw [mul_pow,sq_abs] at hB
  rw [mul_div_assoc',le_div_iff₀ (by positivity)]
  nlinarith only [hA,mul_le_mul_of_nonneg_left hB (sq_nonneg δ),sq_nonneg δ]

noncomputable def zeroCopies {q : ℕ} (χ : DirichletCharacter ℂ q) [NeZero q]
    (S : Finset ℂ) : Finset ((_:ℂ) × ℕ) :=
  S.sigma (fun ρ => range (analyticOrderNatAt χ.LFunction ρ))

theorem sum_zeroCopies {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (S : Finset ℂ)
    {A : Type*} [AddCommMonoid A] (f : ℂ → A) :
    (∑ i ∈ zeroCopies χ S, f i.1) = ∑ ρ ∈ S, analyticOrderNatAt χ.LFunction ρ • f ρ := by
  simp [zeroCopies,Finset.sum_sigma]

/-- Multiplicity is retained at each zero, including a possible central zero. -/
theorem copies_unit_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    (grh : ∀ z : ℂ, 0<z.re → z.re<1 → χ.LFunction z=0 → z.re=1/2)
    (S : Finset ℂ) {T : ℝ} (hT : 0≤T)
    (hS : ∀ ρ ∈ S, 0<ρ.re ∧ ρ.re<1 ∧ χ.LFunction ρ=0 ∧ |ρ.im|≤T) (t : ℝ) :
    (∑ i ∈ (zeroCopies χ S).filter (fun i => |i.1.im-t|≤1), (1:ℝ)) ≤
      (10/Real.log (23/22))*Real.log ((q:ℝ)*(3+T)) := by
  let B := S.filter (fun ρ => |ρ.im-t|≤1)
  have same : (zeroCopies χ S).filter (fun i => |i.1.im-t|≤1) = zeroCopies χ B := by
    ext i
    simp only [zeroCopies,Finset.mem_sigma,Finset.mem_filter,B]
    tauto
  rw [same,sum_zeroCopies χ B (fun _ => (1:ℝ))]
  simp only [nsmul_eq_mul,mul_one]
  have M0 : 0 ≤ (10/Real.log (23/22))*Real.log ((q:ℝ)*(3+T)) := by
    apply mul_nonneg (by positivity)
    apply Real.log_nonneg
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast q.pos_of_neZero) (by linarith)
  rcases B.eq_empty_or_nonempty with hb | ⟨z,hz⟩
  · simpa [hb] using M0
  have c := primitive_character_window_count χ hp t B grh (fun ρ hρ => by
    obtain ⟨inS,dist⟩ := mem_filter.mp hρ
    obtain ⟨a,b,c,_⟩ := hS _ inS
    exact ⟨a,b,c,dist⟩)
  apply c.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hq : (0:ℝ)<q := Nat.cast_pos.mpr q.pos_of_neZero
  apply Real.log_le_log (by positivity)
  apply mul_le_mul_of_nonneg_left _ hq.le
  obtain ⟨ins,dist⟩ := mem_filter.mp hz
  have hdist : |t| ≤ |t-z.im|+|z.im| := by simpa using abs_add_le (t-z.im) z.im
  rw [abs_sub_comm] at dist
  linarith [(hS _ ins).2.2.2]

/-- Finite-truncation Selberg energy for any primitive Dirichlet character.
This concerns the actual zeros with their analytic multiplicities. -/
theorem primitive_increment_energy {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    (grh : ∀ z : ℂ, 0<z.re → z.re<1 → χ.LFunction z=0 → z.re=1/2)
    (S : Finset ℂ) {x δ T : ℝ} (hx : 1≤x) (hδ : 0<δ) (hδ1 : δ≤1) (hT : 0≤T)
    (hS : ∀ ρ ∈ S, 0<ρ.re ∧ ρ.re<1 ∧ χ.LFunction ρ=0 ∧ |ρ.im|≤T) :
    (∫ y : ℝ in 1..x, ‖∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℂ) *
      (zeroIncrementWeight δ ρ * (y:ℂ)^ρ)‖^2) ≤
      4096*x^2*δ*((10/Real.log (23/22))*Real.log ((q:ℝ)*(3+T)))^2 := by
  let U := zeroCopies χ S
  let M := (10/Real.log (23/22))*Real.log ((q:ℝ)*(3+T))
  let γ (i : (_:ℂ) × ℕ) := i.1.im
  let a (i : (_:ℂ) × ℕ) := zeroIncrementWeight δ i.1
  have line (i) (hi : i∈U) : i.1.re = 1/2 := by
    obtain ⟨h₁,h₂,h₃,_⟩ := hS _ (mem_sigma.mp hi).1
    exact grh _ h₁ h₂ h₃
  have hM : 0 ≤ M := by
    dsimp [M]
    apply mul_nonneg (by positivity)
    exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by exact_mod_cast q.pos_of_neZero) (by linarith))
  have dens (c : ℝ) := copies_unit_bound χ hp grh S hT hS c
  have pack {d : ℝ} (hd : 0<d) (hd1 : d≤1) (t : ℝ) :
      ∑ i ∈ U, 4/(4+(d*(t-γ i))^2) ≤ 32*M/d := by
    simpa only [one_mul] using poisson_packing U γ (fun _ => (1:ℝ)) (fun _ _ => zero_le_one)
      hM dens hd hd1 t
  have row (i : (_:ℂ) × ℕ) : ∑ j ∈ U, 4/(4+(γ i-γ j)^2) ≤ 32*M := by
    simpa only [one_mul,div_one] using pack (d:=1) zero_lt_one le_rfl (γ i)
  have co : ∑ i ∈ U, ‖a i‖^2 ≤ 4*δ^2*(32*M/δ) := calc
    _ ≤ ∑ i ∈ U, 4*δ^2*(4/(4+(δ*(0-γ i))^2)) :=
      sum_le_sum (fun i hi => increment_weight_kernel hδ hδ1 (line i hi))
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (pack hδ hδ1 0) (by positivity)
  have hP := critical_line_physical_energy_le U a (fun i => i.1) line hx
  have conv (y : ℝ) : ∑ i ∈ U, a i*(y:ℂ)^i.1 =
        ∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℂ)*(zeroIncrementWeight δ ρ*(y:ℂ)^ρ) := by
    simpa only [U,a,nsmul_eq_mul] using sum_zeroCopies χ S (fun z => zeroIncrementWeight δ z*(y:ℂ)^z)
  simp_rw [conv] at hP
  apply hP.trans
  calc
    _ ≤ x^2*(∑ i ∈ U, ‖a i‖^2*(32*M)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg x)
      exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (row i) (sq_nonneg _))
    _ = x^2*((∑ i ∈ U, ‖a i‖^2)*(32*M)) := by rw [sum_mul]
    _ ≤ x^2*((4*δ^2*(32*M/δ))*(32*M)) := by gcongr
    _ = _ := by dsimp only [M]; field_simp [hδ.ne']; ring

end
end WindowGrhSpectral

/-! Uses the accepted GmSmoothedExplicitFormula of the Goldbach project with its exact triangular cutoff. -/
namespace WindowGrhSpectral
open Finset MeasureTheory GoldbachShortInterval GoldbachDensityProgression
open scoped Classical
noncomputable section
theorem primitive_tapered_energy {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    (grh : ∀ z : ℂ, 0<z.re → z.re<1 → χ.LFunction z=0 → z.re=1/2)
    (S : Finset ℂ) (v : ℂ → ℂ) {B : ℝ} (hB : 0≤B) (hv : ∀ z∈S, ‖v z‖ ≤ B)
    {x δ T : ℝ} (hx : 1≤x) (hδ : 0<δ) (hδ1 : δ≤1) (hT : 0≤T)
    (hS : ∀ ρ ∈ S, 0<ρ.re ∧ ρ.re<1 ∧ χ.LFunction ρ=0 ∧ |ρ.im|≤T) :
    (∫ y : ℝ in 1..x, ‖∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℂ) *
      (v ρ * zeroIncrementWeight δ ρ * (y:ℂ)^ρ)‖^2) ≤
      4096*B^2*x^2*δ*((10/Real.log (23/22))*Real.log ((q:ℝ)*(3+T)))^2 := by
  let U := zeroCopies χ S
  let M := (10/Real.log (23/22))*Real.log ((q:ℝ)*(3+T))
  let γ (i : (_:ℂ) × ℕ) := i.1.im
  let a (i : (_:ℂ) × ℕ) := v i.1 * zeroIncrementWeight δ i.1
  have line (i) (hi : i∈U) : i.1.re = 1/2 := by
    obtain ⟨h₁,h₂,h₃,_⟩ := hS _ (mem_sigma.mp hi).1
    exact grh _ h₁ h₂ h₃
  have hM : 0 ≤ M := by
    dsimp [M]
    apply mul_nonneg (by positivity)
    exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by exact_mod_cast q.pos_of_neZero) (by linarith))
  have dens (c : ℝ) := copies_unit_bound χ hp grh S hT hS c
  have pack {d : ℝ} (hd : 0<d) (hd1 : d≤1) (t : ℝ) :
      ∑ i ∈ U, 4/(4+(d*(t-γ i))^2) ≤ 32*M/d := by
    simpa only [one_mul] using poisson_packing U γ (fun _ => (1:ℝ)) (fun _ _ => zero_le_one)
      hM dens hd hd1 t
  have row (i : (_:ℂ) × ℕ) : ∑ j ∈ U, 4/(4+(γ i-γ j)^2) ≤ 32*M := by
    simpa only [one_mul,div_one] using pack (d:=1) zero_lt_one le_rfl (γ i)
  have co : ∑ i ∈ U, ‖a i‖^2 ≤ (B^2*(4*δ^2))*(32*M/δ) := calc
    _ ≤ ∑ i ∈ U, (B^2*(4*δ^2))*(4/(4+(δ*(0-γ i))^2)) := by
      apply sum_le_sum
      intro i hi
      dsimp only [a]
      rw [norm_mul,mul_pow,mul_assoc]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hv _ (mem_sigma.mp hi).1) 2)
        (increment_weight_kernel hδ hδ1 (line i hi)) (sq_nonneg _) (sq_nonneg _)
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (pack hδ hδ1 0) (by positivity)
  have hP := critical_line_physical_energy_le U a (fun i => i.1) line hx
  have conv (y : ℝ) : ∑ i ∈ U, a i*(y:ℂ)^i.1 =
        ∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℂ)*(v ρ*zeroIncrementWeight δ ρ*(y:ℂ)^ρ) := by
    simpa only [U,a,nsmul_eq_mul] using sum_zeroCopies χ S (fun z => v z*zeroIncrementWeight δ z*(y:ℂ)^z)
  simp_rw [conv] at hP
  apply hP.trans
  calc
    _ ≤ x^2*(∑ i ∈ U, ‖a i‖^2*(32*M)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg x)
      exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (row i) (sq_nonneg _))
    _ = x^2*((∑ i ∈ U, ‖a i‖^2)*(32*M)) := by rw [sum_mul]
    _ ≤ x^2*(((B^2*(4*δ^2))*(32*M/δ))*(32*M)) := by gcongr
    _ = _ := by dsimp only [M]; field_simp [hδ.ne']; ring

noncomputable def cutoff (η u : ℝ) : ℝ :=
  if u ≤ -η then 1 else if u ≤ 0 then 1-(u+η)^2/(2*η^2)
  else if u<η then (η-u)^2/(2*η^2) else 0

noncomputable def taperedPsi {q : ℕ} (χ : DirichletCharacter ℂ q) (η y : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊Real.exp η*y⌋₊,
    ((ArithmeticFunction.vonMangoldt n * cutoff η (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod q)

noncomputable def multiplier (η : ℝ) (s : ℂ) : ℂ :=
  ((Complex.exp (((η/2:ℝ):ℂ)*s)-Complex.exp (((-(η/2):ℝ):ℂ)*s))/((η:ℂ)*s))^2

noncomputable def truncation (q : ℕ) (η T y : ℝ) : ℝ :=
  32*Real.sqrt y*Real.exp (η/2)*(Real.log ((q:ℝ)*T)+6)/(η^2*T^2) +
  16*(Real.log ((q:ℝ)*y/η)+4)^2

theorem multiplier_bound {η : ℝ} (he : 0<η) {z : ℂ} (hz : z.re=1/2) :
    ‖multiplier η z‖ ≤ Real.exp (η/2) := by
  have nz : z ≠ 0 := by rintro rfl; norm_num at hz
  obtain ⟨eqn,bound⟩ := Conjectures.Goldbach.GmSmoothingKernelMellin η z he nz
  unfold multiplier
  rw [← eqn]
  have h := bound.trans (min_le_left ..)
  simpa only [hz,abs_of_pos (by norm_num : (0:ℝ)<1/2),mul_one_div] using h

theorem truncation_mono {q : ℕ} (hq : 2≤q) {η T y Y : ℝ} (he : 0<η) (he1 : η≤1/2)
    (hT : 2≤T) (hy : 2≤y) (h : y≤Y) : truncation q η T y ≤ truncation q η T Y := by
  have qr : (2:ℝ)≤q := by exact_mod_cast hq
  have q0 : (0:ℝ)<q := by linarith
  have l1 : 0≤Real.log ((q:ℝ)*T) := Real.log_nonneg (by nlinarith [mul_nonneg (by linarith : 0≤(q:ℝ)-2) (by linarith : 0≤T-2)])
  have ly : 0≤Real.log ((q:ℝ)*y/η) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ he).mpr
    nlinarith [mul_nonneg (by linarith : 0≤(q:ℝ)-2) (by linarith : 0≤y-2)]
  unfold truncation
  gcongr
  all_goals first | positivity | linarith | apply Real.log_le_log (by positivity); gcongr

theorem tapered_character_increment
    (grh : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        1/2<s.re → (χ≠1 ∨ s≠1) → χ.LFunction s≠0)
    (line : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hq : 2≤q)
    {η T δ x : ℝ} (he : 0<η) (he1 : η≤1/2) (hT : 2≤T) (hd : 0<δ) (hd1 : δ≤1) (hx : 2≤x) :
    ∃ S : Finset ℂ,
      (∀ ρ, ρ∈S ↔ 0<ρ.re ∧ ρ.re<1 ∧ |ρ.im|≤T ∧ χ.LFunction ρ=0) ∧
      (∀ y ∈ Set.Icc 2 x,
        ‖(taperedPsi χ η ((1+δ)*y)-taperedPsi χ η y) +
          ∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℂ) *
            (multiplier η ρ * zeroIncrementWeight δ ρ * (y:ℂ)^ρ)‖ ≤ 2*truncation q η T (2*x)) ∧
      (∫ y : ℝ in 1..x, ‖∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℂ) *
          (multiplier η ρ * zeroIncrementWeight δ ρ * (y:ℂ)^ρ)‖^2) ≤
        4096*(Real.exp (η/2))^2*x^2*δ*((10/Real.log (23/22))*Real.log ((q:ℝ)*(3+T)))^2 := by
  classical
  let P (S : Finset ℂ) (y : ℝ) := ∑ ρ ∈ S,
    (analyticOrderNatAt χ.LFunction ρ : ℂ)*(y:ℂ)^ρ*multiplier η ρ/ρ
  have form (y : ℝ) (y2 : 2≤y) : ∃ Z : Finset ℂ,
      (∀ ρ, ρ∈Z ↔ 0<ρ.re ∧ ρ.re<1 ∧ |ρ.im|≤T ∧ χ.LFunction ρ=0) ∧
      ‖taperedPsi χ η y+P Z y‖ ≤ truncation q η T y :=
    Conjectures.Goldbach.GmSmoothedExplicitFormula grh q χ hq hp y η T y2 he he1 hT
  obtain ⟨S,memS,_⟩ := form 2 le_rfl
  have regular (y : ℝ) (y2 : 2≤y) : ‖taperedPsi χ η y+P S y‖ ≤ truncation q η T y := by
    obtain ⟨Z,mZ,bound⟩ := form y y2
    rwa [show Z=S from Finset.ext (fun ρ => (mZ ρ).trans (memS ρ).symm)] at bound
  have sr (ρ) (hρ : ρ∈S) : ρ.re=1/2 := by
    obtain ⟨a,b,_,c⟩ := (memS ρ).mp hρ
    exact line q χ ρ a b c
  refine ⟨S,memS,?_,?_⟩
  · intro y hy
    have y0 : 0<y := by linarith [hy.1]
    have dy0 : 0≤δ*y := mul_nonneg hd.le y0.le
    have dy2 : 2≤(1+δ)*y := by linarith only [hy.1,dy0]
    have dyX : (1+δ)*y≤2*x := (mul_le_mul_of_nonneg_right (by linarith : 1+δ≤2) y0.le).trans (by linarith [hy.2])
    have hpow (ρ : ℂ) : ((((1+δ)*y:ℝ):ℂ)^ρ) = (((1+δ:ℝ):ℂ)^ρ)*((y:ℂ)^ρ) := by
      simpa only [Complex.ofReal_mul] using Complex.mul_cpow_ofReal_nonneg (by linarith : 0≤1+δ) y0.le ρ
    have hpairs : (P S ((1+δ)*y)-P S y) = ∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ:ℂ) *
        (multiplier η ρ * zeroIncrementWeight δ ρ * (y:ℂ)^ρ) := by
      dsimp only [P]; rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro ρ _
      rw [hpow,zeroIncrementWeight]; ring
    rw [←hpairs,show taperedPsi χ η ((1+δ)*y)-taperedPsi χ η y + (P S ((1+δ)*y)-P S y) =
        (taperedPsi χ η ((1+δ)*y)+P S ((1+δ)*y))-(taperedPsi χ η y+P S y) by abel]
    apply (norm_sub_le ..).trans
    linarith only [regular _ dy2,regular _ hy.1,truncation_mono hq he he1 hT dy2 dyX,
      truncation_mono hq he he1 hT hy.1 (by linarith [hy.2] : y≤2*x)]
  · apply primitive_tapered_energy χ hp (line q χ) S (multiplier η) (Real.exp_pos _).le
      (fun z hz => multiplier_bound he (sr z hz)) (by linarith) hd hd1 (by linarith)
    intro ρ hr
    obtain ⟨a,b,c,d⟩ := (memS ρ).mp hr
    exact ⟨a,b,d,c⟩

open ArithmeticFunction
noncomputable def sharpPsi {q : ℕ} (χ : DirichletCharacter ℂ q) (y : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊y⌋₊, (vonMangoldt n:ℂ)*χ (n:ZMod q)

theorem cutoff_between {η : ℝ} (hp : 0<η) (u : ℝ) :
    0 ≤ cutoff η u ∧ cutoff η u ≤ 1 := by
  unfold cutoff
  split_ifs with h₁ h₂ h₃
  · norm_num
  · push Not at h₁
    have hA := pow_le_pow_left₀ (by linarith : 0≤u+η) (by linarith : u+η≤η) 2
    have hp2 : 0<2*η^2 := by positivity
    constructor
    · apply sub_nonneg.mpr
      apply (div_le_iff₀ hp2).mpr
      nlinarith
    · exact sub_le_self _ (by positivity)
  · push Not at h₂
    constructor
    · positivity
    · apply (div_le_iff₀ (by positivity : 0 < 2*η^2)).mpr
      have hA := pow_le_pow_left₀ (by linarith : 0≤η-u) (by linarith : η-u≤η) 2
      nlinarith
  · norm_num

/-- If the taper transition is shorter than one integer, its cost is one log. -/
theorem taper_to_sharp {q : ℕ} (χ : DirichletCharacter ℂ q) {η y : ℝ}
    (he : 0<η) (hy : 2≤y) (thin : Real.exp η*y - Real.exp (-η)*y < 1) :
    ‖sharpPsi χ y - taperedPsi χ η y‖ ≤ Real.log (Real.exp η*y) := by
  classical
  let A := Icc 1 ⌊Real.exp η*y⌋₊
  let w (n : ℕ) : ℝ := if (n:ℝ)≤y then 1 else 0
  let f (n : ℕ) : ℂ := ((vonMangoldt n * (w n-cutoff η (Real.log ((n:ℝ)/y))):ℝ):ℂ)*χ (n:ZMod q)
  have y0 : 0<y := by linarith
  have e1 : 1≤Real.exp η := Real.one_le_exp he.le
  have ye : y≤Real.exp η*y := le_mul_of_one_le_left y0.le e1
  have base : sharpPsi χ y = ∑ n ∈ A, ((vonMangoldt n*w n:ℝ):ℂ)*χ (n:ZMod q) := by
    dsimp [sharpPsi,w]
    symm
    calc
      _ = ∑ n ∈ A.filter (fun n : ℕ => (n:ℝ)≤y), (vonMangoldt n:ℂ)*χ (n:ZMod q) := by
        rw [sum_filter]
        apply sum_congr rfl
        intro n _
        split_ifs <;> simp_all
      _ = _ := by
        congr 1
        ext n
        simp only [A,mem_filter,mem_Icc]
        have hfloor := Nat.floor_mono ye
        rw [←Nat.le_floor_iff y0.le]
        omega
  have err : sharpPsi χ y - taperedPsi χ η y = ∑ n ∈ A, f n := by
    rw [base]; unfold taperedPsi
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    dsimp [f]; push_cast; ring
  let B := A.filter (fun n : ℕ => Real.exp (-η)*y < n)
  have outside (n : ℕ) (hn : n∈A) (hb : n∉B) : f n=0 := by
    have n0 : 0<(n:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hn).1
    have lo : (n:ℝ)≤Real.exp (-η)*y := by
      by_contra! h
      exact hb (mem_filter.mpr ⟨hn,h⟩)
    have nY : (n:ℝ)≤y := lo.trans (mul_le_of_le_one_left y0.le (Real.exp_le_one_iff.mpr (by linarith)))
    have lg : Real.log ((n:ℝ)/y) ≤ -η := (Real.log_le_iff_le_exp (div_pos n0 y0)).mpr ((div_le_iff₀ y0).mpr lo)
    simp [f,w,cutoff,lg,nY]
  have unique {a b : ℕ} (ha : a∈B) (hb : b∈B) : a=b := by
    suffices ∀ a∈B, ∀ b∈B, a≤b from le_antisymm (this a ha b hb) (this b hb a ha)
    intro a ha b hb
    obtain ⟨ha,alo⟩ := mem_filter.mp ha
    obtain ⟨hb,blo⟩ := mem_filter.mp hb
    have aup := (Nat.le_floor_iff (by positivity : 0≤Real.exp η*y)).mp (mem_Icc.mp ha).2
    have bhe : (a:ℝ)<(b:ℝ)+1 := by linarith only [aup,blo,thin]
    exact Nat.le_of_lt_succ (by exact_mod_cast bhe)
  have logpos : 0≤Real.log (Real.exp η*y) := Real.log_nonneg (by linarith)
  rw [err,←sum_subset (s₁:=B) (s₂:=A) (filter_subset ..) (fun n ha hb => outside n ha hb)]
  rcases B.eq_empty_or_nonempty with hb | ⟨k,hk⟩
  · simpa [hb] using logpos
  have bs : B={k} := by
    ext n
    simp only [mem_singleton]
    exact ⟨fun h => unique h hk, fun h => h ▸ hk⟩
  rw [bs,sum_singleton]
  have χle : ‖χ (k:ZMod q)‖≤1 := χ.norm_le_one _
  obtain ⟨g0,g1⟩ := cutoff_between he (Real.log ((k:ℝ)/y))
  have dif : |w k-cutoff η (Real.log ((k:ℝ)/y))|≤1 := by
    dsimp [w]; split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith
  have kup := (Nat.le_floor_iff (by positivity : 0≤Real.exp η*y)).mp (mem_Icc.mp (mem_filter.mp hk).1).2
  have kp : (0:ℝ)<k := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hk).1).1
  calc
    ‖f k‖ = vonMangoldt k * (|w k-cutoff η (Real.log ((k:ℝ)/y))| * ‖χ (k:ZMod q)‖) := by
      dsimp [f]; rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (vonMangoldt_nonneg (n:=k)),mul_assoc]
    _ ≤ vonMangoldt k*1 := mul_le_mul_of_nonneg_left
      (by simpa using mul_le_mul dif χle (norm_nonneg _) zero_le_one) (vonMangoldt_nonneg (n:=k))
    _ ≤ _ := by rw [mul_one]; exact vonMangoldt_le_log.trans (Real.log_le_log kp kup)

/-- With polynomial-scale tapering, both endpoints have a transition shorter than one integer. -/
theorem taper_width {η x y : ℝ} (he : 0<η) (he1 : η≤1/2) (hy : 0≤y)
    (hyx : y≤2*x) (small : 6*η*x < 1) :
    Real.exp η*y - Real.exp (-η)*y < 1 := by
  have hu : Real.exp η ≤ 1+2*η := by
    apply (Real.exp_bound_div_one_sub_of_interval he.le (by linarith)).trans
    apply (div_le_iff₀ (by linarith : 0<1-η)).2
    nlinarith only [mul_nonneg he.le (by linarith : 0≤1-2*η)]
  have hdiff : Real.exp η-Real.exp (-η) ≤ 3*η := by linarith only [hu,Real.one_sub_le_exp_neg η]
  rw [← sub_mul]
  exact ((mul_le_mul_of_nonneg_right hdiff hy).trans
    ((mul_le_mul_of_nonneg_left hyx (by positivity : 0≤3*η)).trans_eq (by ring))).trans_lt small

theorem sharpPsi_measurable {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Measurable (sharpPsi χ) := by
  let f (k : ℕ) := ∑ n ∈ Icc 1 k, (vonMangoldt n:ℂ)*χ (n:ZMod q)
  exact (measurable_of_countable f).comp measurable_id.nat_floor

/-- An L² comparison with a finite explicit-formula polynomial and a uniform remainder. -/
theorem compare_moment (F P : ℝ → ℂ) (hF : Measurable F) (hP : Continuous P) {x U B : ℝ} (hx : 2≤x)
    (pt : ∀ y ∈ Set.Icc 2 x, ‖F y + P y‖ ≤ U)
    (energy : (∫ y : ℝ in 1..x, ‖P y‖^2) ≤ B) :
    (∫ y : ℝ in 2..x, ‖F y‖^2) ≤ 2*B + 2*(x-2)*U^2 := by
  have p2 : Continuous (fun y => ‖P y‖^2) := hP.norm.pow 2
  have bound (y) (hy : y ∈ Set.Icc 2 x) : ‖F y‖^2 ≤ 2*‖P y‖^2+2*U^2 := by
    have h0 : ‖F y‖ ≤ ‖F y+P y‖+‖P y‖ := by simpa using norm_sub_le (F y + P y) (P y)
    have hle : ‖F y‖ ≤ U+‖P y‖ := by linarith only [h0,pt y hy]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hle 2,sq_nonneg (‖P y‖-U)]
  have pI : IntervalIntegrable (fun y => 2*‖P y‖^2) volume 2 x := (p2.const_mul 2).intervalIntegrable 2 x
  have cI : IntervalIntegrable (fun _ : ℝ => 2*U^2) volume 2 x := intervalIntegrable_const
  have gI := pI.add cI
  have fI : IntervalIntegrable (fun y => ‖F y‖^2) volume 2 x := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).2
    apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).1 gI).mono' (hF.norm.pow_const 2).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact bound y ⟨hy.1.le,hy.2⟩
  have enlarge : (∫ y in 2..x, ‖P y‖^2) ≤ ∫ y in 1..x, ‖P y‖^2 := intervalIntegral.integral_mono_interval
    (by norm_num) hx le_rfl (Filter.Eventually.of_forall fun y => sq_nonneg ‖P y‖) (p2.intervalIntegrable 1 x)
  calc
    _ ≤ ∫ y in 2..x, (2*‖P y‖^2+2*U^2) := intervalIntegral.integral_mono_on hx fI gI bound
    _ = 2*(∫ y in 2..x, ‖P y‖^2)+ (x-2)*(2*U^2) := by
      rw [intervalIntegral.integral_add pI cI,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const,smul_eq_mul]
    _ ≤ _ := by linarith only [energy,enlarge]

/-- A genuine sharp, rather than tapered, Dirichlet-character Selberg integral. -/
theorem primitive_sharp_moment
    (grh : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        1/2<s.re → (χ≠1 ∨ s≠1) → χ.LFunction s≠0)
    (line : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hq : 2≤q)
    {η T δ x : ℝ} (he : 0<η) (he1 : η≤1/2) (hT : 2≤T) (hd : 0<δ) (hd1 : δ≤1) (hx : 2≤x)
    (small : 6*η*x < 1) :
    (∫ y : ℝ in 2..x, ‖sharpPsi χ ((1+δ)*y)-sharpPsi χ y‖^2) ≤
      8192*(Real.exp (η/2))^2*x^2*δ*((10/Real.log (23/22))*Real.log ((q:ℝ)*(3+T)))^2 +
        2*(x-2)*(2*truncation q η T (2*x)+2*Real.log (Real.exp η*(2*x)))^2 := by
  obtain ⟨S,hS,bias,energy⟩ := tapered_character_increment grh line χ hp hq he he1 hT hd hd1 hx
  let P (y : ℝ) := ∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ:ℂ)*
      (multiplier η ρ*zeroIncrementWeight δ ρ*(y:ℂ)^ρ)
  have pC : Continuous P := by
    apply continuous_finsetSum
    intro ρ hρ
    obtain ⟨a,b,_,c⟩ := (hS ρ).mp hρ
    exact continuous_const.mul (continuous_const.mul (Complex.continuous_ofReal_cpow_const (by
      rw [line q χ ρ a b c]; norm_num)))
  have sharp (y : ℝ) (y2 : 2≤y) (yX : y≤2*x) :
      ‖sharpPsi χ y-taperedPsi χ η y‖ ≤ Real.log (Real.exp η*(2*x)) := by
    apply (taper_to_sharp χ he y2 (taper_width he he1 (by linarith) yX small)).trans
    apply Real.log_le_log (mul_pos (Real.exp_pos _) (by linarith))
    exact mul_le_mul_of_nonneg_left yX (Real.exp_pos _).le
  have pt (y : ℝ) (hy : y∈Set.Icc 2 x) :
      ‖(sharpPsi χ ((1+δ)*y)-sharpPsi χ y)+P y‖ ≤ 2*truncation q η T (2*x)+2*Real.log (Real.exp η*(2*x)) := by
    let z := (1+δ)*y
    have y0 : 0≤y := by linarith [hy.1]
    have z2 : 2≤z := by dsimp [z]; nlinarith only [hy.1,mul_nonneg hd.le y0]
    have zx : z≤2*x := (mul_le_mul_of_nonneg_right (by linarith : 1+δ≤2) y0).trans (by linarith [hy.2])
    let A := sharpPsi χ z-taperedPsi χ η z
    let B := (taperedPsi χ η z-taperedPsi χ η y)+P y
    let C := sharpPsi χ y-taperedPsi χ η y
    have eq : (sharpPsi χ z-sharpPsi χ y)+P y = A+B-C := by dsimp [A,B,C]; abel
    change ‖(sharpPsi χ z-sharpPsi χ y)+P y‖ ≤ _
    rw [eq]
    have a : ‖A‖ ≤ _ := sharp z z2 zx
    have b : ‖B‖ ≤ _ := bias y hy
    have c : ‖C‖ ≤ _ := sharp y hy.1 (by linarith [hy.2])
    linarith only [norm_sub_le (A+B) C,norm_add_le A B,a,b,c]
  have h := compare_moment (fun y => sharpPsi χ ((1+δ)*y)-sharpPsi χ y) P
    (((sharpPsi_measurable χ).comp (measurable_const.mul measurable_id)).sub (sharpPsi_measurable χ)) pC hx pt energy
  exact h.trans_eq (by ring)

end
end WindowGrhSpectral

/-! The Poisson-row summation and limiting argument here are adapted from the
accepted RhShortIntervalLarge module. The width and the physical cutoff are
independent here; the remainder of the limiting explicit formula stays explicit. -/
namespace WindowGrhPrincipal
open GoldbachShortInterval Finset MeasureTheory Set Filter Chebyshev Complex
open scoped Topology Interval Classical
noncomputable section
private theorem integral_le_of_ae_limit_majorant {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f l : α → ℝ) (g : ℕ → α → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : Integrable f μ) (hf₀ : ∀ᵐ y ∂μ, 0 ≤ f y)
    (hg : ∀ n, Integrable (g n) μ) (hg₀ : ∀ n, ∀ᵐ y ∂μ, 0 ≤ g n y)
    (hbound : ∀ n, ∫ y, g n y ∂μ ≤ B)
    (hlim : ∀ᵐ y ∂μ, Tendsto (fun n => g n y) atTop (𝓝 (l y)) ∧ f y ≤ l y) :
    ∫ y, f y ∂μ ≤ B := by
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  rw [ofReal_integral_eq_lintegral_ofReal hf hf₀]
  calc
    _ ≤ ∫⁻ y, liminf (fun n => ENNReal.ofReal (g n y)) atTop ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hlim] with y hy
      rw [(ENNReal.tendsto_ofReal hy.1).liminf_eq]
      exact ENNReal.ofReal_le_ofReal hy.2
    _ ≤ liminf (fun n => ∫⁻ y, ENNReal.ofReal (g n y) ∂μ) atTop :=
      lintegral_liminf_le' fun n => ENNReal.continuous_ofReal.aemeasurable.comp_aemeasurable
        (hg n).aemeasurable
    _ ≤ _ := by
      apply liminf_le_of_frequently_le'
      apply Frequently.of_forall
      intro n
      rw [← ofReal_integral_eq_lintegral_ofReal (hg n) (hg₀ n)]
      exact ENNReal.ofReal_le_ofReal (hbound n)

private theorem increment_spectral_sum {ι : Type*} (S : Finset ι) (γ : ι → ℝ) {δ : ℝ}
    (hd : 0 < δ) (hu : δ ≤ 1/10000000000000)
    (hrow : ∀ U : ℝ, 10^13 ≤ U → ∀ t : ℝ, |t| ≤ U →
      ∑ i ∈ S, zeroPoissonKernel (t-γ i) ≤ Real.log U) :
    (∑ i ∈ S, (zeroIncrementMajorant δ (γ i))^2 * ∑ j ∈ S, zeroPoissonKernel (γ i-γ j)) ≤
      2.22*δ*(Real.log (2.0001/δ))^2 := by
  let T := 2.0001/δ
  let w := fun i => ∑ j ∈ S, zeroPoissonKernel (γ i - γ j)
  let P := fun k : ℕ => ((2:ℝ)^(k+1)*T/3) * (Real.log ((2:ℝ)^(k+1)*T))^2
  have hT : 0 < T := by dsimp [T]; positivity
  have hT₂ : 2*10^13 ≤ T := (le_div_iff₀ hd).2 (by linarith)
  have hP (k : ℕ) : (∑ i ∈ S.filter (fun i => |γ i| ≤ (2:ℝ)^(k+1)*T), w i) ≤ P k := by
    apply poisson_weighted_count_from_rows S γ hrow
    exact hT₂.trans (le_mul_of_one_le_left hT.le (one_le_pow₀ (by norm_num)))
  have hser : Summable (fun k : ℕ => (1/4 : ℝ)^k*P k) := by
    have eqn : (fun k : ℕ => (1/4 : ℝ)^k*P k) = layerMajorant T := by
      funext k
      simp only [P,layerMajorant,mul_assoc]
    rw [eqn]
    exact layerMajorant_summable hT (spectral_log_lower hd hu)
  apply (spectral_increment_majorant_le_cumulative S γ w hd hT
    (by dsimp [T]; field_simp) (fun i _ => sum_nonneg fun j _ => zeroPoissonKernel_nonneg _) P hP hser).trans
  simpa only [P,layerMajorant,mul_assoc,T] using spectral_layer_total hd hu



theorem zeta_variable_energy (hRH : RiemannHypothesis) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0)
    {x η δ : ℝ} (hx : 1 ≤ x) (hd : 0<δ) (hu : δ≤1/10000000000000) (hη : 0<η) (hη' : η ≤ 1/1000) :
    (∫ y : ℝ in 1..x, ‖smoothedZeroPolynomial S δ η y‖^2) ≤
      2.23 * δ * (Real.log (2.0001/δ))^2 * x^2 := by
  let C := zetaZeroCopies S
  let a (i : (_:ℂ) × ℕ) := zeroIncrementWeight δ i.1 * perronSmoothingFactor η i.1
  let w (i : (_:ℂ) × ℕ) := ∑ j ∈ C, zeroPoissonKernel (i.1.im-j.1.im)
  let A (i : (_:ℂ) × ℕ) := zeroIncrementMajorant δ i.1.im
  have hr (ρ : ℂ) (hρ : ρ ∈ S) : ρ.re = 1/2 := by
    obtain ⟨hpos,h1,hz⟩ := hS ρ hρ
    apply hRH ρ hz
    · rintro ⟨n,hn⟩
      have he := congrArg Complex.re hn
      norm_num [Complex.mul_re] at he
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    · intro h; simp [h] at h1
  have hrC (i) (hi : i∈C) : i.1.re=1/2 := hr i.1 (Finset.mem_sigma.mp hi).1
  have heq (y : ℝ) : smoothedZeroPolynomial S δ η y = ∑ i ∈ C, a i * (y:ℂ)^i.1 := by
    change _ = ∑ i ∈ zetaZeroCopies S, (fun ρ => zeroIncrementWeight δ ρ * perronSmoothingFactor η ρ * (y:ℂ)^ρ) i.1
    rw [sum_zetaZeroCopies S (fun ρ => zeroIncrementWeight δ ρ * perronSmoothingFactor η ρ * (y:ℂ)^ρ)]
    simp only [nsmul_eq_mul,smoothedZeroPolynomial]
  change 0 < δ at hd
  have hφ := critical_line_physical_energy_le C a (fun i => i.1) hrC (by linarith : 1≤x)
  simp_rw [← heq] at hφ
  have hW (i) : 0 ≤ w i := sum_nonneg fun j _ => zeroPoissonKernel_nonneg _
  have ha (i) (hi : i∈C) : ‖a i‖^2 ≤ 1.001^2 * A i^2 := by
    have h1 := zeroIncrementWeight_norm_le hd.le (by norm_num at hu ⊢; exact hu) (hrC i hi)
    have h2 := critical_smoothingFactor_norm hη hη' (hrC i hi)
    have hm := mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    change ‖zeroIncrementWeight δ i.1 * perronSmoothingFactor η i.1‖^2 ≤ _
    rw [norm_mul, ← mul_pow, mul_comm (1.001:ℝ)]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hm 2
  have hs := increment_spectral_sum C (fun i => i.1.im) hd hu
    (fun _ hU _ ht => riemannZeta_copies_poisson_row hRH S hS hU ht)
  change (∑ i ∈ C, A i^2*w i) ≤ _ at hs
  have hb : (∑ i ∈ C, ‖a i‖^2*w i) ≤ 1.001^2*(2.22*δ*(Real.log (2.0001/δ))^2) := calc
    _ ≤ ∑ i ∈ C, 1.001^2 * (A i^2*w i) := sum_le_sum fun i hi => by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (ha i hi) (hW i)
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  change _ ≤ x^2*(∑ i ∈ C, ‖a i‖^2*w i) at hφ
  apply hφ.trans ((mul_le_mul_of_nonneg_left hb (sq_nonneg x)).trans ?_)
  nlinarith only [mul_nonneg (mul_nonneg hd.le (sq_nonneg (Real.log (2.0001/δ)))) (sq_nonneg x)]



theorem psi_moment_transfer {x d : ℝ} (hd : 0<d) (hx : 1100000000000000000 ≤ x)
    (P : ℕ → ℝ → ℂ) (L : ℝ → ℂ) (hcont : ∀ n, Continuous (P n))
    (hpoly : ∀ n, (∫ y : ℝ in 1..x, ‖P n y‖^2) ≤
      2.23 * d * (Real.log (2.0001/d))^2 * x^2)
    (hlocal : ∀ᵐ y ∂volume.restrict (Icc (x/100) x),
      Tendsto (fun n => P n y) atTop (𝓝 (L y)) ∧
      ‖((psi ((1+d)*y)-psi y-d*y : ℝ) : ℂ) + L y‖ ≤ 0.5*(Real.log x)^2) :
    (∫ y : ℝ in x/100..x, (psi ((1+d)*y)-psi y-d*y)^2) ≤
      2.35*d*(Real.log (2.0001/d))^2*x^2 + 6*x*(Real.log x)^4 := by
  let e := 0.5*(Real.log x)^2
  let t := x/100
  let m := volume.restrict (Ioc t x)
  let E (y : ℝ) := psi ((1+d)*y)-psi y-d*y
  let G (n : ℕ) (y : ℝ) := 1.05*‖P n y‖^2+21*e^2
  let major (y : ℝ) := 1.05*‖L y‖^2+21*e^2
  let A := d*(Real.log (2.0001/d))^2*x^2
  have hx₀ : 0 ≤ x := by linarith
  have ht₁ : 1 ≤ t := by dsimp [t]; linarith
  have htx : t ≤ x := by dsimp [t]; linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hI (n : ℕ) : Continuous (G n) := by dsimp [G]; fun_prop (disch := exact hcont _)
  have hdom (n : ℕ) : (∫ y : ℝ in t..x, ‖P n y‖^2) ≤ 2.23*A := by
    apply (intervalIntegral.integral_mono_interval ht₁ htx le_rfl
      (Eventually.of_forall fun _ => sq_nonneg _) ((hcont n).norm.pow 2 |>.intervalIntegrable 1 x)).trans
    simpa only [A,mul_assoc] using hpoly n
  have hpen : 21*e^2*x ≤ 6*x*(Real.log x)^4 := by
    dsimp only [e]
    nlinarith only [mul_nonneg hx₀ (pow_nonneg (sq_nonneg (Real.log x)) 2)]
  have hbound (n : ℕ) : ∫ y, G n y ∂m ≤ 2.35*A+6*x*(Real.log x)^4 := by
    change (∫ y in Ioc t x, G n y) ≤ _
    rw [← intervalIntegral.integral_of_le htx]
    have hi : IntervalIntegrable (fun y : ℝ => 1.05*‖P n y‖^2) volume t x :=
      (((hcont n).norm.pow 2).const_mul (1.05:ℝ)).intervalIntegrable t x
    have hc : IntervalIntegrable (fun _ : ℝ => 21*e^2) volume t x := intervalIntegrable_const
    dsimp only [G]
    rw [intervalIntegral.integral_add hi hc,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    have ht₀ : 0 ≤ t := by linarith
    nlinarith only [hdom n,hpen,mul_nonneg (sq_nonneg e) ht₀,hA]
  have hlim : ∀ᵐ y ∂m, Tendsto (fun n => G n y) atTop (𝓝 (major y)) ∧ E y ^ 2 ≤ major y := by
    rw [← restrict_Ioc_eq_restrict_Icc] at hlocal
    filter_upwards [hlocal] with y hy
    refine ⟨((hy.1.norm.pow 2).const_mul (1.05:ℝ)).add_const _,?_⟩
    have htri : |E y| ≤ ‖L y‖+e := calc
      |E y| = ‖((E y : ℝ) : ℂ)‖ := by simp
      _ = ‖(((E y : ℝ) : ℂ) + L y) - L y‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖((E y : ℝ) : ℂ) + L y‖+‖L y‖ := norm_sub_le _ _
      _ ≤ _ := by linarith [show ‖((E y : ℝ) : ℂ)+L y‖ ≤ e from hy.2]
    have hs := pow_le_pow_left₀ (abs_nonneg _) htri 2
    rw [sq_abs] at hs
    dsimp only [major]
    nlinarith only [hs,sq_nonneg (‖L y‖-20*e)]
  have hFatou := integral_le_of_ae_limit_majorant (fun y => E y^2) major G
    (B := 2.35*A+6*x*(Real.log x)^4) (by positivity) (psi_increment_sq_intervalIntegrable d t x).1
    (Eventually.of_forall fun _ => sq_nonneg _) (fun n => ((hI n).intervalIntegrable t x).1)
    (fun _ => Eventually.of_forall fun _ => by dsimp [G]; positivity) hbound hlim
  change (∫ y in t..x, E y^2) ≤ _
  rw [intervalIntegral.integral_of_le htx]
  apply hFatou.trans_eq
  dsimp only [A]
  ring



theorem principal_sharp_moment (hRH : RiemannHypothesis) {x δ : ℝ}
    (hx : 1100000000000000000≤x) (hd : 0<δ) (hu : δ≤1/10000000000000) :
    (∫ y : ℝ in x/100..x, (Chebyshev.psi ((1+δ)*y)-Chebyshev.psi y-δ*y)^2) ≤
      2.35*δ*(Real.log (2.0001/δ))^2*x^2+6*x*(Real.log x)^4 := by
  obtain ⟨u,v,hul,hvl,hu₀,hv,hsafe,hH⟩ := exists_smoothed_contour_heights hRH
  let S := fun n => smoothedZeroCut (u n) (v n)
  let η := 1/(4*x)
  have hx₀ : 0 < x := by linarith
  have hη : 0 < η := by dsimp [η]; positivity
  have hη' : η ≤ 1/1000 := by
    dsimp [η]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hδ : 0 ≤ δ := hd.le
  have hlocal := smoothedZeroPolynomial_ae_input hRH hx hδ (by linarith)
    hul hvl hu₀ hv hsafe zeta_logDeriv_left_bound
    (fun y hy => (hH hη hδ (show 1 ≤ y by linarith [hy.1])).1)
    (fun y hy => (hH hη hδ (show 1 ≤ y by linarith [hy.1])).2)
  apply psi_moment_transfer hd hx
    (fun n => smoothedZeroPolynomial (S n) δ η) (smoothedZeroLimit η δ)
  · exact fun n => smoothedZeroPolynomial_continuous (S n) δ η
      (fun _ hz => (mem_smoothedZeroCut.mp hz).1)
  · intro n
    apply zeta_variable_energy hRH (S n) _ (by linarith) hd hu hη hη'
    intro ρ hρ
    obtain ⟨hr,_,_,hz⟩ := mem_smoothedZeroCut.mp hρ
    exact ⟨by linarith,by linarith,hz⟩
  · exact hlocal

end
end WindowGrhPrincipal

namespace WindowGrhFixed
open MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
/-- An exact averaging device converts relative-window variance to fixed-length variance.
The extra integration removes the dependence of the relative width on the window start. -/
theorem fixed_from_relative (F : ℝ → ℂ) (hm : Measurable F) {K X h B : ℝ}
    (hK : ∀ y, ‖F y‖ ≤ K) (hX : 0<X) (hh : 0<h) (hsmall : h≤X) (hB : 0≤B)
    (rel : ∀ d ∈ Icc (h/(4*X)) (3*h/X),
      (∫ y : ℝ in X..3*X, ‖F ((1+d)*y)-F y‖^2) ≤ B) :
    (∫ y : ℝ in X..2*X, ‖F (y+h)-F y‖^2) ≤ 36*B := by
  let D (y d : ℝ) := ‖F ((1+d)*y)-F y‖^2
  let A (y s : ℝ) := ‖F (y+s)-F y‖^2
  let l := h/(4*X)
  let u := 3*h/X
  have lu : l≤u := by dsimp [l,u]; field_simp; linarith
  have dm : Measurable (Function.uncurry D) :=
    ((hm.comp ((measurable_const.add measurable_snd).mul measurable_fst)).sub (hm.comp measurable_fst)).norm.pow_const 2
  have am : Measurable (Function.uncurry A) :=
    ((hm.comp (measurable_fst.add measurable_snd)).sub (hm.comp measurable_fst)).norm.pow_const 2
  have simple (a b : ℝ) : ‖F a-F b‖^2 ≤ (2*K)^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    linarith only [norm_sub_le (F a) (F b),hK a,hK b]
  have intD (y c e : ℝ) : IntervalIntegrable (D y) volume c e := by
    apply IntervalIntegrable.mono_fun' (g:=fun _ : ℝ => (2*K)^2) intervalIntegrable_const
    · exact (dm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · exact Eventually.of_forall (fun t => by change ‖‖F ((1+t)*y)-F y‖^2‖ ≤ _; rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact simple ((1+t)*y) y)
  have intA (y c e : ℝ) : IntervalIntegrable (A y) volume c e := by
    apply IntervalIntegrable.mono_fun' (g:=fun _ : ℝ => (2*K)^2) intervalIntegrable_const
    · exact (am.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · exact Eventually.of_forall (fun t => by change ‖‖F (y+t)-F y‖^2‖ ≤ _; rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact simple (y+t) y)
  have scaled (y a b : ℝ) (yp : 0<y) :
      (∫ s in a..b, A y s) = y*(∫ d in a/y..b/y, D y d) := by
    rw [← smul_eq_mul,← intervalIntegral.integral_comp_div (D y) yp.ne']
    apply intervalIntegral.integral_congr
    intro s _
    simp only [A,D,show (1+s/y)*y=y+s by field_simp]
  let J (y : ℝ) := ∫ d in l..u, D y d
  have row (y a b : ℝ) (yp : 0<y) (y3 : y≤3*X) (ab : a≤b) (al : l≤a/y) (bu : b/y≤u) :
      (∫ s in a..b, A y s) ≤ 3*X*J y := by
    rw [scaled y a b yp]
    have en : (∫ d in a/y..b/y, D y d) ≤ J y := intervalIntegral.integral_mono_interval al
      (div_le_div_of_nonneg_right ab yp.le) bu (Eventually.of_forall fun d => sq_nonneg _) (intD y l u)
    have posJ : 0≤J y := intervalIntegral.integral_nonneg lu (fun _ _ => sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left en yp.le).trans (mul_le_mul_of_nonneg_right y3 posJ)
  have point (y : ℝ) (hy : y∈Icc X (2*X)) :
      h*A y h ≤ 6*X*(J y+J (y+h)) := by
    have yp := hX.trans_le hy.1
    have zp : 0<y+h := add_pos yp hh
    have y3 : y≤3*X := by linarith [hy.2]
    have z3 : y+h≤3*X := by linarith [hy.2]
    have one (y s : ℝ) : A y h ≤ 2*(A y s + A (y+h) (s-h)) := by
      have eq : F (y+h)-F y = (F (y+s)-F y)-(F (y+h+(s-h))-F (y+h)) := by
        rw [show y+h+(s-h)=y+s by ring]; abel
      have hn : ‖F (y+h)-F y‖ ≤ ‖F (y+s)-F y‖+‖F (y+h+(s-h))-F (y+h)‖ := by
        calc _ = ‖(F (y+s)-F y)-(F (y+h+(s-h))-F (y+h))‖ := congrArg norm eq
             _ ≤ _ := norm_sub_le ..
      dsimp only [A]; nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hn 2,
        sq_nonneg (‖F (y+s)-F y‖-‖F (y+h+(s-h))-F (y+h)‖)]
    have ia := intA y (2*h) (3*h)
    have ib : IntervalIntegrable (fun s => A (y+h) (s-h)) volume (2*h) (3*h) := by
      simpa only [sub_eq_add_neg,neg_neg,add_assoc,neg_add_cancel,add_zero] using
        (intA (y+h) (2*h+(-h)) (3*h+(-h))).comp_add_right (-h)
    have hb := intervalIntegral.integral_mono_on (by linarith : 2*h≤3*h)
      (intervalIntegrable_const (a:=2*h) (b:=3*h) (c:=A y h) (μ:=volume))
      ((ia.add ib).const_mul 2) (fun s _ => one y s)
    have i2 : (∫ s in 2*h..3*h, A (y+h) (s-h)) = ∫ s in h..2*h, A (y+h) s := by
      simp only [sub_eq_add_neg, intervalIntegral.integral_comp_add_right,
        show 2*h+-h=h by ring,show 3*h+-h=2*h by ring]
    change (∫ _s : ℝ in 2*h..3*h, A y h) ≤ ∫ s : ℝ in 2*h..3*h, 2*(A y s + A (y+h) (s-h)) at hb
    rw [intervalIntegral.integral_const,smul_eq_mul,show 3*h-2*h=h by ring,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ia ib,i2] at hb
    have low (v : ℝ) (vp : 0<v) (v3 : v≤3*X) : l≤h/v := by
      dsimp [l]; apply div_le_div_of_nonneg_left hh.le vp; linarith
    have hi (v : ℝ) (vX : X≤v) : 3*h/v≤u := div_le_div_of_nonneg_left (by positivity) hX vX
    have bound1 := row y (2*h) (3*h) yp y3 (by linarith) ((low y yp y3).trans (by gcongr; linarith)) (hi y hy.1)
    have bound2 := row (y+h) h (2*h) zp z3 (by linarith) (low _ zp z3)
      ((show 2*h/(y+h)≤3*h/(y+h) by gcongr; linarith).trans (hi _ (by linarith [hy.1])))
    linarith only [hb,bound1,bound2]
  have dBound (s e : ℝ) : IntegrableOn (Function.uncurry D) (uIoc s e ×ˢ uIoc l u) := by
    have meas : volume (uIoc s e ×ˢ uIoc l u) ≠ ⊤ := by
      apply ne_of_lt
      exact (measure_mono (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)).trans_lt
        (isCompact_uIcc.prod isCompact_uIcc).measure_lt_top
    apply (integrableOn_const (C:=(2*K)^2) meas).mono' dm.aestronglyMeasurable
    exact Eventually.of_forall (fun p => by
      change ‖‖F ((1+p.2)*p.1)-F p.1‖^2‖ ≤ (2*K)^2
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact simple _ _)
  have jpos (y : ℝ) : 0 ≤ J y := intervalIntegral.integral_nonneg lu (fun _ _ => sq_nonneg _)
  have jupper (y : ℝ) : J y ≤ (u-l)*(2*K)^2 := by
    have h := intervalIntegral.integral_mono_on lu (intD y l u)
      (intervalIntegrable_const (a:=l) (b:=u) (c:=(2*K)^2) (μ:=volume)) (fun d _ => simple ((1+d)*y) y)
    simpa only [J,D, intervalIntegral.integral_const,smul_eq_mul] using h
  have jM : Measurable J := by
    have eq : J = fun y => ∫ d in Ioc l u, D y d := by
      funext y
      exact intervalIntegral.integral_of_le lu
    rw [eq]
    exact dm.stronglyMeasurable.integral_prod_right' |>.measurable
  have intJ (a b : ℝ) : IntervalIntegrable J volume a b := by
    apply IntervalIntegrable.mono_fun' (g:=fun _ => (u-l)*(2*K)^2) intervalIntegrable_const jM.aestronglyMeasurable
    exact Eventually.of_forall (fun y => by change ‖J y‖ ≤ _; rw [Real.norm_eq_abs,abs_of_nonneg (jpos _)]; exact jupper y)
  have full : (∫ y in X..3*X, J y) ≤ (u-l)*B := by
    change (∫ y in X..3*X, ∫ d in l..u, D y d) ≤ _
    rw [intervalIntegral_intervalIntegral_swap (dBound X (3*X))]
    have ifu : IntervalIntegrable (fun d => ∫ y in X..3*X, D y d) volume l u := by
      apply intervalIntegrable_iff.2
      rw [uIoc_of_le lu]
      have x3 : X≤3*X := by linarith
      have ded : Integrable (Function.uncurry D)
          ((volume.restrict (Ioc X (3*X))).prod (volume.restrict (Ioc l u))) := by
        rw [Measure.prod_restrict,← Measure.volume_eq_prod]
        simpa only [uIoc_of_le x3,uIoc_of_le lu,IntegrableOn] using dBound X (3*X)
      simp_rw [intervalIntegral.integral_of_le x3]
      exact ded.integral_prod_right
    have h := intervalIntegral.integral_mono_on lu ifu
      (intervalIntegrable_const (a:=l) (b:=u) (c:=B) (μ:=volume)) rel
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using h
  have ix : X≤2*X := by linarith
  have js : (∫ y in X..2*X, J y) ≤ (u-l)*B :=
    (intervalIntegral.integral_mono_interval le_rfl ix (by linarith : 2*X≤3*X)
      (Eventually.of_forall jpos) (intJ X (3*X))).trans full
  have jt : (∫ y in X..2*X, J (y+h)) ≤ (u-l)*B := by
    rw [intervalIntegral.integral_comp_add_right]
    exact (intervalIntegral.integral_mono_interval (by linarith : X≤X+h)
      (by linarith) (by linarith : 2*X+h≤3*X) (Eventually.of_forall jpos) (intJ X (3*X))).trans full
  have iA : IntervalIntegrable (fun y => A y h) volume X (2*X) :=
    IntervalIntegrable.mono_fun' (g:=fun _ => (2*K)^2) intervalIntegrable_const
      (am.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable (Eventually.of_forall fun y => by
        change ‖‖F (y+h)-F y‖^2‖ ≤ _
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact simple _ _)
  have ij := intJ X (2*X)
  have jtI : IntervalIntegrable (fun y => J (y+h)) volume X (2*X) := by
    simpa only [add_sub_cancel_right] using (intJ (X+h) (2*X+h)).comp_add_right h
  have finalbound := intervalIntegral.integral_mono_on ix (iA.const_mul h) ((ij.add jtI).const_mul (6*X)) point
  change (∫ y in X..2*X, h*A y h) ≤ ∫ y in X..2*X, 6*X*(J y + J (y+h)) at finalbound
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_add ij jtI] at finalbound
  have wid : u-l ≤ 3*h/X := by dsimp [u,l]; exact sub_le_self _ (by positivity)
  have lim := mul_le_mul_of_nonneg_right wid hB
  have h12 : 0≤6*X := by positivity
  have both := mul_le_mul_of_nonneg_left (add_le_add js jt) h12
  have last := mul_le_mul_of_nonneg_left lim (by positivity : 0≤12*X)
  change (∫ y in X..2*X, A y h) ≤ _
  apply le_of_mul_le_mul_left (a:=h)
  · have val : 12*X*(3*h/X*B)=h*(36*B) := by field_simp; ring
    linarith only [finalbound,both,last,val]
  · exact hh

end
end WindowGrhFixed

namespace WindowGrhBound
open MeasureTheory Finset WindowGrhSpectral
open scoped Classical Interval
noncomputable section
def logScale (x : ℝ) := Real.log (16*x)+4
def spectralConst : ℝ := 20000000+1000000*(10/Real.log (23/22))^2

/-- A uniform sharp mean square with no truncation or smoothing parameter left to select. -/
theorem nonprincipal_uniform
    (grh : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        1/2<s.re → (χ≠1 ∨ s≠1) → χ.LFunction s≠0)
    (line : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hq : 2≤q)
    {x δ : ℝ} (hx : 2≤x) (qx : (q:ℝ)≤x) (hd : 0<δ) (hd1 : δ≤1) :
    (∫ y : ℝ in 2..x, ‖sharpPsi χ ((1+δ)*y)-sharpPsi χ y‖^2) ≤
      spectralConst*(δ*x^2+x)*(logScale x)^4 := by
  let Z := 16*x
  let η := 1/Z
  let T := Z^2
  let L := logScale x
  let M := 10/Real.log (23/22)
  have z32 : 32≤Z := by dsimp [Z]; linarith
  have zp : 0<Z := by linarith
  have x0 : 0<x := by linarith
  have qr : (2:ℝ)≤q := by exact_mod_cast hq
  have q0 : (0:ℝ)<q := by linarith
  have qz : (q:ℝ)≤Z := by dsimp [Z]; linarith
  have xz : 2*x≤Z := by dsimp [Z]; linarith
  have T0 : 2≤T := by dsimp [T]; nlinarith [sq_nonneg (Z-2)]
  have ep : 0<η := one_div_pos.mpr zp
  have eh : η≤1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have eS : 6*η*x<1 := by dsimp [η,Z]; field_simp; linarith
  have L4 : 4≤L := by
    change 4≤Real.log Z+4
    linarith only [Real.log_nonneg (by linarith : 1≤Z)]
  have logZ : Real.log Z≤L := by change Real.log Z≤Real.log Z+4; linarith
  have logq {a : ℝ} {k : ℕ} (a0 : 0<a) (ak : a≤Z^k) : Real.log a≤k*L := by
    apply (Real.log_le_log a0 ak).trans
    rw [Real.log_pow]; gcongr
  have zsq : Z≤Z^2 := by nlinarith only [mul_nonneg zp.le (by linarith : 0≤Z-1)]
  have zz : 3+T≤Z^3 := by dsimp [T]; nlinarith [mul_nonneg (by linarith : 0≤Z-2) (sq_nonneg Z)]
  have h1 : Real.log ((q:ℝ)*(3+T)) ≤ 4*L := by
    have v := logq (k:=4) (a:=(q:ℝ)*(3+T)) (by positivity) ((mul_le_mul qz zz (by linarith) zp.le).trans_eq (by ring))
    simpa using v
  have h2 : Real.log ((q:ℝ)*T)≤3*L := by
    have res := logq (k:=3) (a:=(q:ℝ)*T) (by positivity) ((mul_le_mul_of_nonneg_right qz (sq_nonneg Z)).trans_eq (by ring))
    simpa using res
  have h3 : Real.log ((q:ℝ)*(2*x)/η)≤3*L := by
    have hmul := mul_le_mul qz xz (by linarith) zp.le
    have res := logq (k:=3) (a:=(q:ℝ)*(2*x)/η) (by positivity) (by
      dsimp [η]; simp only [one_div,div_inv_eq_mul]; exact (mul_le_mul_of_nonneg_right hmul zp.le).trans_eq (by ring))
    simpa using res
  have hE : Real.exp (η/2)≤2 := by
    apply (Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans
    apply (div_le_iff₀ (by linarith : 0<1-η/2)).mpr
    linarith
  have lg0 : 0≤Real.log ((q:ℝ)*T) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
  have lg3 : 0≤Real.log ((q:ℝ)*(2*x)/η) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ ep).2
    nlinarith only [mul_nonneg (by linarith : 0≤(q:ℝ)-1) x0.le,eh,hx]
  have lg1 : 0≤Real.log ((q:ℝ)*(3+T)) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
  have sqY : Real.sqrt (2*x) ≤ Z^2 := by
    exact ((Real.sqrt_le_self_iff.mpr (Or.inr (by linarith : 1≤2*x))).trans xz).trans zsq
  have tbound : truncation q η T (2*x) ≤ 1000*L^2 := by
    have denom : η^2*T^2=Z^2 := by dsimp [η,T]; field_simp <;> ring
    have hh : 32*Real.sqrt (2*x)*Real.exp (η/2)*(Real.log ((q:ℝ)*T)+6)/(η^2*T^2) ≤ 64*(3*L+6) := by
      rw [denom]; apply (div_le_iff₀ (sq_pos_of_pos zp)).mpr
      calc _ ≤ 32*Z^2*2*(3*L+6) := by gcongr
           _ = _ := by ring
    have hs := pow_le_pow_left₀ (by linarith : 0≤Real.log ((q:ℝ)*(2*x)/η)+4)
      (show Real.log ((q:ℝ)*(2*x)/η)+4≤3*L+4 by linarith) 2
    unfold truncation
    nlinarith only [hh,hs,sq_nonneg (L-2),L4,mul_nonneg (by linarith : 0≤L) (by linarith : 0≤L-4)]
  have hlog : Real.log (Real.exp η*(2*x))≤2*L := by
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp]
    have := (Real.log_le_log (by positivity : 0<2*x) xz).trans logZ
    linarith
  have tp : 0≤truncation q η T (2*x) := by unfold truncation; positivity
  have lo : 0≤Real.log (Real.exp η*(2*x)) := Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le (Real.one_le_exp ep.le) (by linarith))
  have powB := pow_le_pow_left₀ (by positivity : 0≤2*truncation q η T (2*x)+2*Real.log (Real.exp η*(2*x)))
    (show 2*truncation q η T (2*x)+2*Real.log (Real.exp η*(2*x)) ≤ 3000*L^2 by
      nlinarith only [tbound,hlog,sq_nonneg (L-2),L4]) 2
  have e2 := pow_le_pow_left₀ (Real.exp_pos (η/2)).le hE 2
  have m0 : 0≤M := by dsimp [M]; positivity
  have ml := pow_le_pow_left₀ (mul_nonneg m0 lg1) (mul_le_mul_of_nonneg_left h1 m0) 2
  have hm := primitive_sharp_moment grh line χ hp hq ep eh T0 hd hd1 hx eS
  apply hm.trans
  change 8192*Real.exp (η/2)^2*x^2*δ*(M*Real.log ((q:ℝ)*(3+T)))^2+_ ≤ _
  have lx : L^2 ≤ L^4 := by
    have h := one_le_pow₀ (by linarith : 1≤L) (n:=2)
    nlinarith only [mul_nonneg (sq_nonneg L) (sub_nonneg.mpr h)]
  calc
    _ ≤ 8192*2^2*x^2*δ*(M*(4*L))^2 + 2*x*(3000*L^2)^2 := by gcongr <;> linarith
    _ = 524288*M^2*(δ*x^2)*L^2 + 18000000*x*L^4 := by ring
    _ ≤ 524288*M^2*(δ*x^2)*L^4 + 18000000*x*L^4 := by gcongr
    _ ≤ _ := by
      change _ ≤ (20000000+1000000*M^2)*(δ*x^2+x)*L^4
      nlinarith only [mul_nonneg (sq_nonneg M) (mul_nonneg hd.le (mul_nonneg (sq_nonneg x) (pow_nonneg (by linarith : 0≤L) 4))),
        mul_nonneg (sq_nonneg M) (mul_nonneg x0.le (pow_nonneg (by linarith : 0≤L) 4)),
        mul_nonneg hd.le (mul_nonneg (sq_nonneg x) (pow_nonneg (by linarith : 0≤L) 4)),mul_nonneg x0.le (pow_nonneg (by linarith : 0≤L) 4)]

end
end WindowGrhBound

namespace WindowGrhClasses
open MeasureTheory Finset ArithmeticFunction WindowGrhSpectral WindowGrhBound
open scoped Classical Interval
noncomputable section
def centered {q : ℕ} (χ : DirichletCharacter ℂ q) (y : ℝ) : ℂ :=
  sharpPsi χ y - if χ=1 then (y:ℂ) else 0
theorem sharp_range {q : ℕ} (χ : DirichletCharacter ℂ q) (y : ℝ) :
    sharpPsi χ y = ∑ n ∈ range (⌊y⌋₊+1), χ (n:ZMod q)*(vonMangoldt n:ℂ) := by
  rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
  simp only [ArithmeticFunction.map_zero, Complex.ofReal_zero, mul_zero, zero_add]
  have eq : Icc 1 ⌊y⌋₊ = Ioc 0 ⌊y⌋₊ := by ext n; simp only [mem_Ioc,mem_Icc]; omega
  simp only [sharpPsi,eq,mul_comm]
theorem principal_one (χ : DirichletCharacter ℂ 1) (y : ℝ) :
    centered χ y = ((Chebyshev.psi y-y:ℝ):ℂ) := by
  have one : χ=1 := Subsingleton.elim _ _
  have vals (n : ℕ) : χ (n : ZMod 1) = 1 := by
    rw [show (n:ZMod 1)=1 from Subsingleton.elim _ _, map_one]
  rw [centered,if_pos one,sharp_range,Chebyshev.psi_eq_sum_Icc,Nat.range_succ_eq_Icc_zero]
  simp [vals]
theorem raise_error {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {y : ℝ} (hy : 1≤y) :
    ‖centered χ y-centered χ.primitiveCharacter y‖ ≤ Real.log q/Real.log 2*Real.log y := by
  have hq : 0<q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hf : 0<⌊y⌋₊ := (Nat.one_le_floor_iff _).mpr hy
  have a := GoldbachDensityProgression.changeLevel_twisted_sum_sub_le χ.conductor_dvd_level hq
    χ.primitiveCharacter ⌊y⌋₊ hf
  rw [χ.changeLevel_primitiveCharacter, ← sharp_range χ y, ← sharp_range χ.primitiveCharacter y] at a
  have hone : χ=1 ↔ χ.primitiveCharacter=1 := by
    simpa only [χ.changeLevel_primitiveCharacter] using
      (DirichletCharacter.changeLevel_eq_one_iff (χ:=χ.primitiveCharacter) χ.conductor_dvd_level)
  have e : centered χ y-centered χ.primitiveCharacter y = sharpPsi χ y-sharpPsi χ.primitiveCharacter y := by
    simp only [centered,hone]; abel
  rw [e]
  exact a.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by exact_mod_cast hf) (Nat.floor_le (by linarith)))
    (div_nonneg (Real.log_nonneg (by exact_mod_cast hq)) (Real.log_nonneg (by norm_num))))
theorem centered_measurable {q : ℕ} (χ : DirichletCharacter ℂ q) : Measurable (centered χ) := by
  unfold centered
  split <;> first | exact (sharpPsi_measurable χ).sub Complex.continuous_ofReal.measurable | exact (sharpPsi_measurable χ).sub measurable_const

theorem centered_bound {q : ℕ} (χ : DirichletCharacter ℂ q) {y R : ℝ} (hy : |y|≤R) :
    ‖centered χ y‖ ≤ Chebyshev.psi R+R := by
  have H : ‖sharpPsi χ y‖ ≤ Chebyshev.psi y := by
    rw [sharp_range,Chebyshev.psi_eq_sum_Icc,Nat.range_succ_eq_Icc_zero]
    refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
    rw [norm_mul,Complex.norm_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)
  have M : ‖(if χ=1 then (y:ℂ) else 0)‖≤R := by
    split <;> simp_all [Complex.norm_real,Real.norm_eq_abs, (abs_nonneg y).trans hy]
  exact (norm_sub_le _ _).trans (add_le_add (H.trans (Chebyshev.psi_mono ((le_abs_self y).trans hy))) M)

def inc {q : ℕ} (χ : DirichletCharacter ℂ q) (d y : ℝ) : ℂ := centered χ ((1+d)*y)-centered χ y
theorem inc_measurable {q : ℕ} (χ : DirichletCharacter ℂ q) (d : ℝ) :
    Measurable (inc χ d) :=
  ((centered_measurable χ).comp (measurable_const.mul measurable_id)).sub (centered_measurable χ)

theorem inc_integrable {q : ℕ} (χ : DirichletCharacter ℂ q) (d a b : ℝ) :
    IntervalIntegrable (fun y => ‖inc χ d y‖^2) volume a b := by
  let T := (|a|+|b|)*(1+|1+d|)
  let C := Chebyshev.psi T+T
  have hm := ((inc_measurable χ d).norm.pow_const 2).aestronglyMeasurable (μ:=volume.restrict (Set.uIoc a b))
  apply intervalIntegrable_iff.mpr
  apply (integrableOn_const (show volume (Set.uIoc a b)≠⊤ from measure_Ioc_lt_top.ne) (C:= (2*C)^2)).mono' hm
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
  have yr : |y|≤|a|+|b| := by
    rcases Set.mem_uIoc.mp hy with h|h <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self a,le_abs_self b,neg_abs_le a,neg_abs_le b]
  have t₁ : |y|≤T := by dsimp [T]; nlinarith [mul_nonneg (add_nonneg (abs_nonneg a) (abs_nonneg b)) (abs_nonneg (1+d))]
  have t₂ : |(1+d)*y|≤T := by
    rw [abs_mul]; dsimp [T]; nlinarith [mul_le_mul_of_nonneg_left yr (abs_nonneg (1+d)),abs_nonneg a,abs_nonneg b]
  have H : ‖inc χ d y‖ ≤ 2*C :=
    (norm_sub_le _ _).trans (by dsimp [C]; linarith only [centered_bound χ t₁,centered_bound χ t₂])
  change ‖(‖inc χ d y‖^2:ℝ)‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) H 2
theorem level_one_uniform (rh : RiemannHypothesis) (χ : DirichletCharacter ℂ 1)
    {x d : ℝ} (hx : 1100000000000000000≤x) (hd : 0<d)
    (dlo : 1/(4*x)≤d) (du : d≤1/10000000000000) :
    (∫ y : ℝ in x/100..x, ‖inc χ d y‖^2) ≤ spectralConst*(d*x^2+x)*(logScale x)^4 := by
  have ep (y : ℝ) : ‖inc χ d y‖^2 = (Chebyshev.psi ((1+d)*y)-Chebyshev.psi y-d*y)^2 := by
    unfold inc
    rw [principal_one,principal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    congr 1; ring
  simp_rw [ep]
  refine (WindowGrhPrincipal.principal_sharp_moment rh hx hd du).trans ?_
  have xp : 0<x := by linarith
  have lx : 0≤Real.log x := Real.log_nonneg (by linarith)
  have l16 : Real.log x ≤ Real.log (16*x) := Real.log_le_log xp (by linarith)
  have ll : 1≤logScale x := by dsimp [logScale]; linarith
  have lu : Real.log x≤logScale x := by dsimp [logScale]; linarith
  have dmin : 1 ≤ 4*x*d := by
    convert (div_le_iff₀ (show 0<4*x by positivity)).mp dlo using 1 <;> ring
  have lb : 0≤Real.log (2.0001/d) := Real.log_nonneg ((le_div_iff₀ hd).mpr (by linarith))
  have lb' : Real.log (2.0001/d)≤logScale x := by
    apply (Real.log_le_log (by positivity : 0<2.0001/d) ((div_le_iff₀ hd).mpr (by linarith only [dmin] : (2.0001:ℝ)≤16*x*d))).trans
    dsimp [logScale]; linarith
  have s2 := pow_le_pow_left₀ lb lb' 2
  have s4 := pow_le_pow_left₀ lx lu 4
  have s24 : (logScale x)^2 ≤ (logScale x)^4 := pow_le_pow_right₀ ll (by norm_num : 2≤4)
  have C : 6 ≤ spectralConst := by unfold spectralConst; nlinarith [sq_nonneg (10/Real.log (23/22))]
  have u := mul_le_mul_of_nonneg_left (s2.trans s24) (show 0≤2.35*d*x^2 by positivity)
  have v := mul_le_mul_of_nonneg_left s4 (show 0≤6*x by positivity)
  have c := mul_le_mul_of_nonneg_right C (show 0≤(d*x^2+x)*(logScale x)^4 by positivity)
  nlinarith only [u,v,c,mul_nonneg (by positivity : 0≤d*x^2) (by positivity : 0≤(logScale x)^4)]
theorem primitive_uniform (rh : RiemannHypothesis)
    (grh : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        1/2<s.re → (χ≠1 ∨ s≠1) → χ.LFunction s≠0)
    (line : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    {x d : ℝ} (hx : 1100000000000000000≤x) (qx : (q:ℝ)≤x) (hd : 0<d)
    (dlo : 1/(4*x)≤d) (du : d≤1/10000000000000) :
    (∫ y : ℝ in x/100..x, ‖inc χ d y‖^2) ≤ spectralConst*(d*x^2+x)*(logScale x)^4 := by
  by_cases eq : q=1
  · subst q; exact level_one_uniform rh χ hx hd dlo du
  have hq : 2≤q := by have := NeZero.ne q; omega
  have hn : χ≠1 := by
    intro e
    have h := DirichletCharacter.eq_one_iff_conductor_eq_one.mp e
    change χ.conductor=q at hp
    omega
  have E := nonprincipal_uniform grh line χ hp hq (by linarith : 2≤x) qx hd (by linarith)
  have Ep (y : ℝ) : inc χ d y=sharpPsi χ ((1+d)*y)-sharpPsi χ y := by simp [inc,centered,hn]
  simp_rw [← Ep] at E
  exact (intervalIntegral.integral_mono_interval (by linarith : 2≤x/100) (by linarith : x/100≤x)
    le_rfl (Filter.Eventually.of_forall fun y => sq_nonneg ‖inc χ d y‖) (inc_integrable χ d 2 x)).trans E
def classConst : ℝ := 2*spectralConst + 8*(1/Real.log 2)^2

/-- Relative short-interval variance for every character of every allowed level,
including the correction for omitted prime powers at an induced level. -/
theorem character_uniform (rh : RiemannHypothesis)
    (grh : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        1/2<s.re → (χ≠1 ∨ s≠1) → χ.LFunction s≠0)
    (line : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x d : ℝ} (hx : 1100000000000000000≤x) (qx : (q:ℝ)≤x) (hd : 0<d)
    (dlo : 1/(4*x)≤d) (du : d≤1/10000000000000) :
    (∫ y : ℝ in x/100..x, ‖inc χ d y‖^2) ≤ classConst*(d*x^2+x)*(logScale x)^4 := by
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have qpos : 0<q := Nat.pos_of_ne_zero (NeZero.ne q)
  have qone : 1≤(q:ℝ) := by exact_mod_cast qpos
  have xp : 0<x := by linarith
  have hq : (χ.conductor:ℝ)≤(q:ℝ) := by exact_mod_cast Nat.le_of_dvd qpos χ.conductor_dvd_level
  have E := primitive_uniform rh grh line χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hx (hq.trans qx) hd dlo du
  let U := (1/Real.log 2)*(logScale x)^2
  have c2 : 0≤1/Real.log 2 := by positivity
  have l : 0≤logScale x := by dsimp [logScale]; linarith [Real.log_nonneg (show 1≤16*x by linarith)]
  have u0 : 0≤U := mul_nonneg c2 (sq_nonneg _)
  have lg (z : ℝ) (hz : 1≤z) (zu : z≤2*x) : Real.log z≤logScale x := by
    have t := Real.log_le_log (by linarith : 0<z) (show z≤16*x by linarith)
    dsimp [logScale]; linarith
  have point (z : ℝ) (hz : 1≤z) (zu : z≤2*x) : ‖centered χ z-centered χ.primitiveCharacter z‖≤U := by
    apply (raise_error χ hz).trans
    have h := mul_le_mul (lg _ qone (by linarith)) (lg z hz zu) (Real.log_nonneg hz) l
    dsimp [U]
    calc
      _ = (1/Real.log 2)*(Real.log q*Real.log z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa [pow_two] using h) c2
  let p := χ.primitiveCharacter
  have bound (y) (hy : y ∈ Set.Icc (x/100) x) : ‖inc χ d y‖^2≤2*‖inc p d y‖^2+8*U^2 := by
    let z := (1+d)*y
    have ypos : 1≤y := by linarith [hy.1]
    have a := point y ypos (by linarith [hy.2])
    have b := point z (by dsimp [z]; nlinarith) (by dsimp [z]; nlinarith [hy.2,mul_le_mul_of_nonneg_right (show d≤1 by linarith) (by linarith : 0≤y)])
    have eq : inc χ d y = (centered χ z-centered p z)+inc p d y-(centered χ y-centered p y) := by unfold inc; dsimp [z]; abel
    have t : ‖inc χ d y‖≤‖inc p d y‖+2*U := by
      rw [eq]; calc
        _ ≤ ‖centered χ z-centered p z+inc p d y‖+‖centered χ y-centered p y‖ := norm_sub_le _ _
        _ ≤ _ := by linarith only [norm_add_le (centered χ z-centered p z) (inc p d y),a,b]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) t 2,sq_nonneg (‖inc p d y‖-2*U)]
  have i := (inc_integrable p d (x/100) x).const_mul 2
  have j : IntervalIntegrable (fun _ : ℝ => 8*U^2) volume (x/100) x := intervalIntegrable_const
  calc
    _ ≤ ∫ y in x/100..x, (2*‖inc p d y‖^2+8*U^2) :=
      intervalIntegral.integral_mono_on (by linarith) (inc_integrable χ d _ _) (i.add j) bound
    _ = 2*(∫ y in x/100..x, ‖inc p d y‖^2)+(x-x/100)*(8*U^2) := by
      rw [intervalIntegral.integral_add i j,intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]
    _ ≤ _ := by
      change (∫ y in x/100..x, ‖inc p d y‖^2)≤_ at E
      dsimp [U,classConst]
      nlinarith only [E,mul_nonneg ((mul_nonneg hd.le (sq_nonneg x))) (mul_nonneg (sq_nonneg (1/Real.log 2)) (by positivity : 0≤(logScale x)^4)),
        mul_nonneg xp.le (mul_nonneg (sq_nonneg (1/Real.log 2)) (by positivity : 0≤(logScale x)^4))]

end
end WindowGrhClasses

namespace WindowGrhArithmetic
open Finset MeasureTheory WindowGrhClasses WindowGrhBound
open scoped Classical Interval
noncomputable section
def fixedInc {q : ℕ} (χ : DirichletCharacter ℂ q) (h y : ℝ) := centered χ (y+h)-centered χ y
theorem fixed_variance (rh : RiemannHypothesis)
    (grh : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        1/2<s.re → (χ≠1 ∨ s≠1) → χ.LFunction s≠0)
    (line : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X h : ℝ} (hx : 1100000000000000000≤X) (qx : (q:ℝ)≤3*X)
    (hh : 1≤h) (hs : 3*h/X≤1/10000000000000) :
    (∫ y : ℝ in X..2*X, ‖fixedInc χ h y‖^2) ≤ 1080*classConst*X*h*(logScale (3*X))^4 := by
  have xp : 0<X := by linarith
  have hp : 0<h := by linarith
  have hs' := (div_le_iff₀ xp).mp hs
  let R := 10*X
  let F := (Set.Icc (-R) R).indicator (centered χ)
  have fm : Measurable F := (centered_measurable χ).indicator measurableSet_Icc
  have eq (z : ℝ) (hz : |z|≤R) : F z=centered χ z := Set.indicator_of_mem (abs_le.mp hz) _
  have bd (z : ℝ) : ‖F z‖≤Chebyshev.psi R+R := by
    by_cases hz : |z|≤R
    · rw [eq z hz]; exact centered_bound χ hz
    · have zz : z∉Set.Icc (-R) R := fun h => hz (abs_le.mpr h)
      simp only [F,Set.indicator_of_notMem zz,norm_zero]
      dsimp [R]; linarith [Chebyshev.psi_nonneg (10*X)]
  have c : 0≤classConst := by unfold classConst spectralConst; positivity
  have l : 0≤(logScale (3*X))^4 := by positivity
  let B := 30*classConst*X*h*(logScale (3*X))^4
  have rel (d : ℝ) (hd : d ∈ Set.Icc (h/(4*X)) (3*h/X)) :
      (∫ y : ℝ in X..3*X, ‖F ((1+d)*y)-F y‖^2) ≤ B := by
    have dpos : 0<d := (div_pos hp (by positivity)).trans_le hd.1
    have du := hd.2.trans hs
    have minD : 1/(4*(3*X))≤d := by
      apply le_trans _ hd.1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hh xp.le]
    have E := character_uniform rh grh line χ (by linarith : 1100000000000000000≤3*X) qx dpos minD du
    have mon := intervalIntegral.integral_mono_interval (by linarith : 3*X/100≤X)
      (by linarith : X≤3*X) le_rfl (Filter.Eventually.of_forall fun y => sq_nonneg ‖inc χ d y‖)
      (inc_integrable χ d (3*X/100) (3*X))
    have deq : (∫ y : ℝ in X..3*X, ‖F ((1+d)*y)-F y‖^2) = ∫ y in X..3*X, ‖inc χ d y‖^2 := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [Set.uIcc_of_le (by linarith)] at hy
      have yy := hy.1
      have yu := hy.2
      have ub : (1+d)*y≤R := by dsimp [R]; nlinarith [mul_le_mul_of_nonneg_right (show d≤1 by linarith) (show 0≤y by linarith)]
      change ‖F ((1+d)*y)-F y‖^2 = ‖inc χ d y‖^2
      rw [eq y (by rw [abs_of_pos (by linarith)]; dsimp [R]; linarith),
        eq ((1+d)*y) (by rw [abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]; exact ub)]
      rfl
    rw [deq]
    apply (mon.trans E).trans
    have dx := (le_div_iff₀ xp).mp hd.2
    have hprod : d*(3*X)^2+3*X≤30*X*h := by
      nlinarith [mul_le_mul_of_nonneg_right dx xp.le,mul_le_mul_of_nonneg_right hh xp.le]
    dsimp [B]
    convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod c) l using 1 <;> ring
  have M := WindowGrhFixed.fixed_from_relative F fm bd xp hp (by linarith) (show 0≤B by dsimp [B]; positivity) rel
  have feq : (∫ y : ℝ in X..2*X, ‖fixedInc χ h y‖^2) = ∫ y in X..2*X, ‖F (y+h)-F y‖^2 := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le (by linarith)] at hy
    have yy := hy.1
    have yu := hy.2
    change ‖fixedInc χ h y‖^2 = ‖F (y+h)-F y‖^2
    rw [eq y (by rw [abs_of_pos (by linarith)]; dsimp [R]; linarith),
      eq (y+h) (by rw [abs_of_pos (by linarith)]; dsimp [R]; linarith)]
    rfl
  rw [feq]
  apply M.trans_eq
  dsimp [B]; ring
open WindowGrhSpectral in
theorem integer_inc_cell {q : ℕ} (χ : DirichletCharacter ℂ q) (h n : ℕ)
    {y : ℝ} (hy : y ∈ Set.Ico (n:ℝ) (n+1)) : fixedInc χ h y=fixedInc χ h n := by
  have hf := Nat.floor_eq_on_Ico n y hy
  have pos : 0≤y := (Nat.cast_nonneg n).trans hy.1
  have f2 : ⌊y+(h:ℝ)⌋₊ = n+h := by rw [Nat.floor_add_natCast pos,hf]
  have f3 : ⌊(n:ℝ)+(h:ℝ)⌋₊=n+h := by rw [← Nat.cast_add,Nat.floor_natCast]
  unfold fixedInc centered sharpPsi
  rw [hf,f2,f3,Nat.floor_natCast]
  by_cases e : χ=1 <;> simp only [e,if_true,if_false,Complex.ofReal_add] <;> abel

theorem integral_integer_cells {q : ℕ} (χ : DirichletCharacter ℂ q) (h m n : ℕ) (mn : m≤n) :
    (∑ k ∈ Ico m n, ‖fixedInc χ h k‖^2) = ∫ y in (m:ℝ)..n, ‖fixedInc χ h y‖^2 := by
  let f := fun y : ℝ => ‖fixedInc χ h y‖^2
  have ordered (k : ℕ) : (k:ℝ)≤(↑(k+1):ℝ) := by exact_mod_cast Nat.le_succ k
  have eq (k : ℕ) : (Set.Ioo (k:ℝ) (↑(k+1):ℝ)).EqOn f (fun _ => f k) := by
    intro y hy
    have mem : y∈Set.Ico (k:ℝ) (k+1) := by exact ⟨hy.1.le,by simpa using hy.2⟩
    dsimp only [f]; rw [integer_inc_cell χ h k mem]
  have I (k : ℕ) : IntervalIntegrable f volume (k:ℝ) (↑(k+1):ℝ) := by
    apply (intervalIntegrable_congr_uIoo (f:=f) (g:=fun _ => f k) ?_).mpr intervalIntegrable_const
    rw [Set.uIoo_of_le (ordered k)]
    exact eq k
  have cell (k : ℕ) : f k = ∫ y in (k:ℝ)..(↑(k+1):ℝ), f y := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (ordered k) (eq k),intervalIntegral.integral_const]
    simp
  change (∑ k ∈ Ico m n, f k) = _
  rw [sum_congr rfl (fun k (_ : k∈Ico m n) => cell k)]
  exact intervalIntegral.sum_integral_adjacent_intervals_Ico (a:=fun k : ℕ => (k:ℝ)) mn (fun k _ => I k)

theorem discrete_variance (rh : RiemannHypothesis)
    (grh : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        1/2<s.re → (χ≠1 ∨ s≠1) → χ.LFunction s≠0)
    (line : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X h : ℕ} (hx : 1100000000000000000≤X) (qx : q≤3*X) (hh : 1≤h)
    (hs : 3*(h:ℝ)/X≤1/10000000000000) :
    (∑ y ∈ Ico X (2*X), ‖fixedInc χ h y‖^2) ≤ 1080*classConst*X*h*(logScale (3*X))^4 := by
  rw [integral_integer_cells χ h X (2*X) (by omega)]
  push_cast
  exact fixed_variance rh grh line χ (by exact_mod_cast hx) (by exact_mod_cast qx) (by exact_mod_cast hh) hs

end
end WindowGrhArithmetic

namespace WindowGrhRational
open MeasureTheory Finset ArithmeticFunction WindowGrhSpectral WindowGrhClasses WindowGrhArithmetic
open GoldbachTwistedMellin GoldbachGRHWindow
open scoped Classical Interval ComplexConjugate
noncomputable section
theorem additive_weight_mass {q : ℕ} [NeZero q] (a : ZMod q) :
    (∑ χ : DirichletCharacter ℂ q, ‖additiveWeight a χ‖^2)=1 ∧
    (∑ χ : DirichletCharacter ℂ q, ‖additiveWeight a χ‖) ≤ Real.sqrt (q.totient:ℝ) := by
  classical
  let w (χ : DirichletCharacter ℂ q) := additiveWeight a χ
  let g (s : ZMod q) := (ZMod.stdAddChar (a*s):ℂ)
  let φ := (q.totient:ℂ)
  have ne : φ ≠ 0 := by dsimp [φ];exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have dual (χ : DirichletCharacter ℂ q) : conj (w χ)*φ =
      ∑ u : (ZMod q)ˣ, conj (g (u:ZMod q))*χ (u:ZMod q) := by
    dsimp only [w,φ];rw [additiveWeight,map_div₀,Complex.conj_conj, map_natCast,div_mul_cancel₀ _ ne]
    symm
    apply Fintype.sum_of_injective Units.val Units.val_injective
    · intro r hu
      have z := MulChar.map_nonunit χ (fun ⟨u,ue⟩ => hu ⟨u,ue⟩)
      simp only [z,mul_zero]
    · intro u;rfl
  have re (u : (ZMod q)ˣ) : (∑ χ : DirichletCharacter ℂ q,w χ*χ (u:ZMod q))=g (u:ZMod q) := by
    simpa only [w,g,if_pos u.isUnit] using additiveWeight_inversion a (u:ZMod q)
  have each (u : (ZMod q)ˣ) : conj (g (u:ZMod q))*g u=1 := by
    rw [Complex.conj_mul'];simp [g,ZMod.stdAddChar_apply]
  have e : (∑ χ : DirichletCharacter ℂ q,conj (w χ)*w χ)*φ=φ := by
    rw [sum_mul]
    calc
      _ = ∑ χ : DirichletCharacter ℂ q, (∑ u : (ZMod q)ˣ,conj (g (u:ZMod q))*χ (u:ZMod q))*w χ :=
        sum_congr rfl (fun χ _ => by rw [←dual];ring)
      _ = ∑ u : (ZMod q)ˣ,conj (g (u:ZMod q))*(∑ χ : DirichletCharacter ℂ q,w χ*χ (u:ZMod q)) := by
        simp only [sum_mul,mul_sum];rw [sum_comm];exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by ring))
      _ = φ := by simp only [re,each,sum_const,card_univ,nsmul_eq_mul,mul_one,φ,ZMod.card_units_eq_totient]
  have mass : (∑ χ : DirichletCharacter ℂ q,‖w χ‖^2)=1 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum,Complex.ofReal_pow,←Complex.conj_mul',Complex.ofReal_one]
    exact mul_right_cancel₀ ne (e.trans (one_mul _).symm)
  refine ⟨mass,?_⟩
  apply (Real.le_sqrt_of_sq_le ?_)
  have cs := sq_sum_le_card_mul_sum_sq (s:=(univ:Finset (DirichletCharacter ℂ q))) (f:=fun χ => ‖w χ‖)
  rw [mass,mul_one,card_univ,←Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] at cs
  exact cs

def unitTerm {q : ℕ} [NeZero q] (a : ZMod q) (n : ℕ) : ℂ :=
  if IsUnit (n:ZMod q) then (vonMangoldt n:ℂ)*ZMod.stdAddChar (a*(n:ZMod q)) else 0

theorem rational_error {q : ℕ} [NeZero q] (a : ZMod q) (y h : ℕ) :
    (∑ n ∈ Ioc y (y+h), unitTerm a n) - (h:ℂ)*additiveModel q a =
      ∑ χ : DirichletCharacter ℂ q, additiveWeight a χ*fixedInc χ h y := by
  let S := Ioc y (y+h)
  have raw (χ : DirichletCharacter ℂ q) :
      fixedInc χ h y = (∑ n ∈ S, χ (n:ZMod q)*(vonMangoldt n:ℂ)) - if χ=1 then (h:ℂ) else 0 := by
    have split : range (y+h+1) = range (y+1) ∪ S := by
      ext n; dsimp [S]; simp only [mem_range,mem_union,mem_Ioc]; omega
    have dis : Disjoint (range (y+1)) S := by
      apply disjoint_left.mpr; intro n hn ht; dsimp [S] at ht
      have := mem_range.mp hn; have := (mem_Ioc.mp ht).1; omega
    rw [fixedInc,centered,centered,sharp_range,sharp_range,←Nat.cast_add,Nat.floor_natCast,Nat.floor_natCast,split,sum_union dis]
    by_cases e : χ=1 <;> simp only [if_pos,if_neg,e,↓reduceIte,Complex.ofReal_natCast,Complex.ofReal_add,Nat.cast_add] <;> abel
  have unit (n : ℕ) : unitTerm a n =
      ∑ χ : DirichletCharacter ℂ q, additiveWeight a χ*(χ (n:ZMod q)*(vonMangoldt n:ℂ)) := by
    simp_rw [←mul_assoc,←sum_mul,additiveWeight_inversion]
    unfold unitTerm; split <;> simp [mul_comm]
  simp_rw [raw,mul_sub]
  rw [sum_sub_distrib]
  congr 1
  · simp_rw [unit]; rw [sum_comm]; simp only [S,mul_sum]
  · simp [mul_ite,additiveWeight_one,mul_comm]
theorem rational_variance (rh : RiemannHypothesis)
    (grh : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        1/2<s.re → (χ≠1 ∨ s≠1) → χ.LFunction s≠0)
    (line : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2)
    {q : ℕ} [NeZero q] (a : ZMod q)
    {X h : ℕ} (hx : 1100000000000000000≤X) (qx : q≤3*X) (hh : 1≤h)
    (hs : 3*(h:ℝ)/X≤1/10000000000000) :
    (∑ y ∈ Ico X (2*X), ‖(∑ n ∈ Ioc y (y+h), unitTerm a n) - (h:ℂ)*additiveModel q a‖^2)
       ≤ (q.totient:ℝ)*(1080*WindowGrhClasses.classConst*X*h*(WindowGrhBound.logScale (3*X))^4) := by
  have point (y : ℕ) : ‖∑ χ : DirichletCharacter ℂ q, additiveWeight a χ*fixedInc χ h y‖^2 ≤ ∑ χ : DirichletCharacter ℂ q, ‖fixedInc χ h y‖^2 := by
    have n := norm_sum_le (univ : Finset (DirichletCharacter ℂ q)) (fun χ => additiveWeight a χ*fixedInc χ h y)
    simp only [norm_mul] at n
    have cs := sum_mul_sq_le_sq_mul_sq univ (fun χ : DirichletCharacter ℂ q => ‖additiveWeight a χ‖) (fun χ => ‖fixedInc χ h y‖)
    rw [(additive_weight_mass a).1,one_mul] at cs
    exact (pow_le_pow_left₀ (norm_nonneg _) n 2).trans cs
  simp_rw [rational_error]
  apply (sum_le_sum fun y _ => point y).trans
  rw [sum_comm]
  refine (sum_le_sum fun χ _ => discrete_variance rh grh line χ hx qx hh hs).trans_eq ?_
  simp only [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]

end
end WindowGrhRational

namespace WindowGrhArc
open Finset ArithmeticFunction MeasureTheory WindowGrhRational GoldbachSmoothWindow GoldbachTwistedMellin
open scoped Classical Interval
noncomputable section

/-- The compact support sits a full short window inside the dyadic slab.
Consequently Gallagher's moving sum has exactly the dyadic full rows. -/
theorem interior_energy (X h : ℕ) (b : ℕ → ℂ) (hsmall : h≤X)
    (supp : ∀ n, n≤X+h ∨ 2*X≤n → b n=0) :
    (∑ m∈range (4*X+1+h), ‖Vcr.moving (4*X+1) h b m‖^2) =
      ∑ y∈Ico X (2*X), ‖∑ n∈Ioc y (y+h), b n‖^2 := by
  let S := (Ico X (2*X)).image (fun y => y+h)
  have sub : S ⊆ range (4*X+1+h) := by
    intro m hm
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hm
    have := (mem_Ico.mp hy).2
    exact mem_range.mpr (by omega)
  have z (m : ℕ) (hm : m ∉ S) : Vcr.moving (4*X+1) h b m=0 := by
    rw [Vcr.V21l]; apply sum_eq_zero
    intro n hn
    obtain ⟨_,nl,nu⟩ := mem_filter.mp hn
    apply supp
    by_contra! out
    apply hm
    apply mem_image.mpr ⟨m-h,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
  rw [←sum_subset sub (by intro m _ hm; simp [z m hm])]
  unfold S
  rw [sum_image (by intro i _ j _ e; dsimp at e; omega)]
  apply sum_congr rfl
  intro y hy
  rw [Vcr.V21l]
  have e : (range (4*X+1)).filter (fun n => y+h+1-h≤n ∧ n≤y+h) = Ioc y (y+h) := by
    ext n; simp only [mem_filter,mem_range,mem_Ioc]; have t := (mem_Ico.mp hy).2; omega
  rw [e]

/-- Freezing the smooth weight at the left endpoint costs a first difference
in the taper, including both endpoint norms. -/
theorem weight_freeze {X h : ℕ} (hx : 0<X) (hh : h≤X) (w : ℕ → ℝ) (A : ℕ → ℂ)
    {V L B : ℝ} (hV : 0≤V) (hL : 0≤L)
    (small : ∀ y, |w y|≤1)
    (lip : ∀ y n, y<n → n≤y+h → |w n-w y|≤V*(h:ℝ)/X)
    (bound : ∀ n, n≤3*X → ‖A n‖≤L)
    (eng : (∑ y∈Ico X (2*X), ‖∑ n∈Ioc y (y+h), A n‖^2) ≤ B) :
    (∑ y∈Ico X (2*X), ‖∑ n∈Ioc y (y+h), (w n:ℂ)*A n‖^2) ≤
      2*B+2*(X:ℝ)*(V*L*(h:ℝ)^2/X)^2 := by
  let E := V*L*(h:ℝ)^2/X
  have e0 : 0≤E := by dsimp [E]; positivity
  have point (y : ℕ) (hy : y∈Ico X (2*X)) :
      ‖∑ n∈Ioc y (y+h), (w n:ℂ)*A n‖^2 ≤ 2*‖∑ n∈Ioc y (y+h), A n‖^2+2*E^2 := by
    let I := Ioc y (y+h)
    let S := ∑ n∈I, A n
    let D := ∑ n∈I, ((w n:ℂ)-(w y:ℂ))*A n
    have pert : ‖D‖≤E := by
      refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => (V*(h:ℝ)/X)*L) (fun n (hn : n∈I) => ?_)).trans_eq ?_)
      · obtain ⟨yl,yu⟩ := mem_Ioc.mp hn
        rw [norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_mul (lip y n yl yu) (bound n (by have := (mem_Ico.mp hy).2; omega)) (norm_nonneg _) (by positivity)
      · simp only [I,sum_const,Nat.card_Ioc,Nat.add_sub_cancel_left, nsmul_eq_mul]
        dsimp [E]; ring
    have eq : (∑ n∈I, (w n:ℂ)*A n)=(w y:ℂ)*S+D := by
      simp only [S,D,mul_sum,←sum_add_distrib]
      exact sum_congr rfl fun n _ => by ring
    have lead : ‖(w y:ℂ)*S‖≤‖S‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (small y)
    have nr : ‖(w y:ℂ)*S+D‖≤‖S‖+E := (norm_add_le _ _).trans (add_le_add lead pert)
    change ‖∑ n∈I, (w n:ℂ)*A n‖^2 ≤ 2*‖S‖^2+2*E^2
    rw [eq]; nlinarith only [pow_le_pow_left₀ (norm_nonneg _) nr 2,sq_nonneg (‖S‖-E)]
  apply (sum_le_sum point).trans
  rw [sum_add_distrib, ←mul_sum]
  simp only [sum_const,Nat.card_Ico,show 2*X-X=X by omega,nsmul_eq_mul]
  dsimp only [E]
  linarith only [eng]

theorem model_le_one {q : ℕ} [NeZero q] (a : ZMod q) : ‖GoldbachGRHWindow.additiveModel q a‖≤1 := by
  have m := (additive_weight_mass a).1
  have sub := single_le_sum (f:=fun χ : DirichletCharacter ℂ q => ‖additiveWeight a χ‖^2)
    (fun χ _ => sq_nonneg _) (mem_univ (1 : DirichletCharacter ℂ q))
  rw [m,additiveWeight_one] at sub
  nlinarith only [sub,sq_nonneg (‖GoldbachGRHWindow.additiveModel q a‖-1)]

def residual {q : ℕ} [NeZero q] (a : ZMod q) (n : ℕ) := unitTerm a n-GoldbachGRHWindow.additiveModel q a
def weightedResidual {q : ℕ} [NeZero q] (a : ZMod q) (X n : ℕ) : ℂ :=
  (scaledWeight X n:ℂ)*residual a n

theorem residual_bound {q : ℕ} [NeZero q] (a : ZMod q) {n X : ℕ} (xp : 0<X) (hn : n≤3*X) :
    ‖residual a n‖≤Real.log (3*X)+1 := by
  apply (norm_sub_le _ _).trans
  apply add_le_add _ (model_le_one a)
  unfold unitTerm
  split
  · rw [norm_mul,Complex.norm_of_nonneg vonMangoldt_nonneg]
    have normphase : ‖(ZMod.stdAddChar (a*(n:ZMod q)) : ℂ)‖=1 := Circle.norm_coe _
    rw [normphase,mul_one]
    rcases Nat.eq_zero_or_pos n with h|h
    · simp [h,Real.log_nonneg (show 1≤3*(X:ℝ) by exact_mod_cast (by omega : 1≤3*X))]
    exact (vonMangoldt_le_log (n:=n)).trans (Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hn))
  · rw [norm_zero]; exact Real.log_nonneg (by exact_mod_cast (by omega : 1≤3*X))

theorem taper_lip [GoldbachMajorCutoff] :
    ∃ V : ℝ, 0≤V ∧ ∀ (X h y n : ℕ), 0<X → y<n → n≤y+h →
       |scaledWeight X n-scaledWeight X y| ≤ V*(h:ℝ)/X := by
  obtain ⟨V,hv,der⟩ := weight_derivative_bound 1
  refine ⟨V,hv,?_⟩
  intro X h y n xp yn nh
  have lip (a b : ℝ) : |weight b-weight a| ≤ V*|b-a| := by
    simpa only [Real.norm_eq_abs] using
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun t _ => (weight_smooth (n:=1)).differentiable (by norm_num) t)
        (fun t _ => by simpa only [iteratedDeriv_one] using der t) (Set.mem_univ a) (Set.mem_univ b)
  apply (lip _ _).trans
  rw [←sub_div,abs_div,abs_of_pos (by exact_mod_cast xp : 0<(X:ℝ)), abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast yn.le))]
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg X)
  apply mul_le_mul_of_nonneg_left _ hv
  have : (n:ℝ)≤(y:ℝ)+h := by exact_mod_cast nh
  linarith

theorem gallagher_rational [GoldbachMajorCutoff] (rh : RiemannHypothesis)
    (grh : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        1/2<s.re → (χ≠1 ∨ s≠1) → χ.LFunction s≠0)
    (line : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2)
    {q : ℕ} [NeZero q] (a : ZMod q) {X h : ℕ} (hx : 1100000000000000000≤X)
    (qx : q≤3*X) (hh : 1≤h) (hs : 3*(h:ℝ)/X≤1/10000000000000)
    {r V : ℝ} (hr : 0≤r) (width : 6*(h:ℝ)*r≤1) (vpos : 0≤V)
    (lip : ∀ y n : ℕ, y<n → n≤y+h → |scaledWeight X n-scaledWeight X y| ≤ V*(h:ℝ)/X) :
    (h:ℝ)^2/4*(∫ t in (-r)..r, ‖Vcr.poly (4*X+1) (weightedResidual a X) t‖^2) ≤
      2*(q.totient:ℝ)*(1080*WindowGrhClasses.classConst*X*h*(WindowGrhBound.logScale (3*X))^4)+
      2*(X:ℝ)*(V*(Real.log (3*X)+1)*(h:ℝ)^2/X)^2 := by
  have xp : 0<X := by omega
  have xr : 0<(X:ℝ) := by exact_mod_cast xp
  have t := (div_le_iff₀ xr).mp hs
  have hs16 : 16*(h:ℝ)≤X := by linarith
  have hX : h≤X := by exact_mod_cast (show (h:ℝ)≤X by linarith)
  have supp (n : ℕ) (o : n≤X+h ∨ 2*X≤n) : weightedResidual a X n=0 := by
    have w : scaledWeight X n=0 := by
      apply weight_zero
      rcases o with o|o
      · left; apply (div_le_iff₀ xr).mpr
        have : (n:ℝ)≤(X:ℝ)+h := by exact_mod_cast o
        linarith
      · right; apply (le_div_iff₀ xr).mpr
        have : 2*(X:ℝ)≤n := by exact_mod_cast o
        linarith
    simp [weightedResidual,w]
  have g := Vcr.V1zo (4*X+1) h (weightedResidual a X) r hh hr width
  rw [interior_energy X h _ hX supp] at g
  have eng := rational_variance rh grh line a hx qx hh hs
  have eq (y : ℕ) : (∑ n∈Ioc y (y+h), residual a n) =
      (∑ n∈Ioc y (y+h), unitTerm a n)-(h:ℂ)*GoldbachGRHWindow.additiveModel q a := by
    simp [residual,sum_sub_distrib,nsmul_eq_mul]
  simp_rw [←eq] at eng
  have lpos : 0≤Real.log (3*(X:ℝ))+1 := by linarith [Real.log_nonneg (show 1≤3*(X:ℝ) by exact_mod_cast (by omega : 1≤3*X))]
  have f := weight_freeze xp hX (fun n => scaledWeight X n) (residual a) vpos lpos
    (fun y => by unfold scaledWeight; rw [abs_of_nonneg (weight_range _).1]; exact (weight_range _).2)
    lip (fun _ => residual_bound a xp) eng
  exact g.trans (f.trans_eq (by ring))

end
end WindowGrhArc

namespace WindowGrhMask
open Finset ArithmeticFunction MeasureTheory WindowGrhArc WindowGrhRational GoldbachSmoothWindow GoldbachWindowPower
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open scoped Classical Interval
noncomputable section

theorem geom_prefix (K : ℕ) (u : ℝ) (un : 0 < |u|) (half : |u|≤1/2) :
    ‖∑ j∈range K,V31.phase ((j:ℝ)*u)‖≤(1/2)/|u| := by
  let z := V31.phase u
  have harg : |Real.pi*u| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left half Real.pi_pos.le
  have sinbd := Real.mul_abs_le_abs_sin harg
  rw [abs_mul,abs_of_pos Real.pi_pos] at sinbd
  have eq : 2/Real.pi*(Real.pi*|u|)=2*|u| := by field_simp
  rw [eq] at sinbd
  have chord : 4*|u|≤‖z-1‖ := by
    change 4*|u|≤‖Complex.exp _-1‖
    rw [show (((2*Real.pi*u:ℝ):ℂ)*Complex.I)=Complex.I*((2*Real.pi*u:ℝ):ℂ) by ring,
      Complex.norm_exp_I_mul_ofReal_sub_one,show (2*Real.pi*u)/2=Real.pi*u by ring,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have powterm (j : ℕ) : V31.phase ((j:ℝ)*u)=z^j := by
    unfold z V31.phase
    rw [←Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have unit : ‖z‖=1 := Complex.norm_exp_ofReal_mul_I _
  have prod : ‖∑ j∈range K,z^j‖*‖z-1‖≤2 := by
    rw [←norm_mul,geom_sum_mul]
    exact (norm_sub_le ..).trans_eq (by rw [norm_pow,unit,one_pow,norm_one]; norm_num)
  simp only [powterm]
  apply (le_div_iff₀ un).mpr
  linarith only [(mul_le_mul_of_nonneg_left chord (norm_nonneg (∑ j∈range K,z^j))).trans prod]


def model (X : ℕ) (t : ℝ) := Vcr.poly (4*X+1) (fun n : ℕ => (scaledWeight X n:ℂ)) t
theorem principal_mask [GoldbachMajorCutoff] {X P q a : ℕ} (xp : 0<X) (qp : 1≤q) (qP : q≤P) (aq : a≤q)
    (cop : a.Coprime q) {J : Set ℝ} (jm : MeasurableSet J)
    (near : ∀ t∈J, |t-(a:ℝ)/q|≤1/2) {V : ℝ} (hv : 0≤V)
    (step : ∀ j : ℕ, |scaledWeight X (↑(j+1):ℝ)-scaledWeight X j|≤V/X) :
    (∫ t in J∩(GoldbachNarrowMajor.arcs (4*X) P)ᶜ, ‖model X (t-(a:ℝ)/q)‖^2) ≤
      2*(1+4*V)^2*((q:ℝ)*(4*X))/P := by
  let w := fun j : ℕ => scaledWeight X j
  have tv : |w (4*X)| + ∑ j∈range (4*X), |w (j+1)-w j| ≤ 1+4*V := by
    have wr := weight_range (((4*X:ℕ):ℝ)/X)
    have aw : |w (4*X)|≤1 := by change |weight _|≤1; rw [abs_of_nonneg wr.1]; exact wr.2
    apply add_le_add aw
    calc _ ≤ ∑ _j∈range (4*X), V/X := sum_le_sum fun j _ => step j
         _ = _ := by simp; field_simp [show (X:ℝ)≠0 by exact_mod_cast xp.ne']
  have dec (t : ℝ) (ht : t∈J) (out : t∉GoldbachNarrowMajor.arcs (4*X) P) :
      ‖model X (t-(a:ℝ)/q)‖≤(1+4*V)/|t-(a:ℝ)/q| := by
    let u := t-(a:ℝ)/q
    have un : 0 < |u| := lt_of_le_of_lt (by positivity : 0≤(P:ℝ)/((q:ℝ)*((4*X:ℕ):ℝ)))
      (lt_of_not_ge (fun H => out ⟨q,a,qp,qP,aq,cop,H⟩))
    have pre (j : ℕ) (_ : j≤4*X+1) : ‖∑ k∈range j, V31.phase ((k:ℝ)*u)‖≤1/|u| :=
      (geom_prefix j u un (near t ht)).trans (div_le_div_of_nonneg_right (by norm_num) un.le)
    have b := prefix_variation_bound (4*X+1) w (fun k => V31.phase ((k:ℝ)*u)) (1/|u|) (by positivity) pre
    change ‖∑ k∈range (4*X+1),(w k:ℂ)*V31.phase ((k:ℝ)*u)‖ ≤ (1+4*V)/|u|
    apply b.trans
    simp only [Nat.add_sub_cancel_right]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_right tv (show 0≤1/|u| by positivity)
  have m := small_arc_kernel_mass qp qP aq cop (show 0<4*X by omega) J (fun t => model X (t-(a:ℝ)/q))
    (by linarith : 0≤1+4*V) dec
  have ms : MeasurableSet (J∩(GoldbachNarrowMajor.arcs (4*X) P)ᶜ) := jm.inter (GoldbachEstermann.measurable_block_arcs P (4*X)).compl
  rw [integral_indicator ms] at m
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using m
def localWeight (q X n : ℕ) : ℝ := if IsUnit (n:ZMod q) then scaledWeight X n else 0
def ppCorrection (q X : ℕ) (t : ℝ) := Vcr.poly (4*X+1) (fun n =>
    ((localWeight q X n*(GoldbachMovingWindows.primeLog n-vonMangoldt n):ℝ):ℂ)) t

theorem correction_energy [GoldbachMajorCutoff] {X q : ℕ} (xp : 0<X) :
    (∫ t in Set.Icc (0:ℝ) 1, ‖ppCorrection q X t‖^2) ≤
      2*Real.sqrt (4*(X:ℝ))*(Real.log (4*(X:ℝ)))^2 := by
  have b := prime_power_energy (4*X) (by omega) (localWeight q X) (fun n => by
    unfold localWeight; split
    · unfold scaledWeight; rw [abs_of_nonneg (weight_range _).1]; exact (weight_range _).2
    · simp)
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  unfold ppCorrection
  rw [Vcr.V23f]
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp only [Nat.cast_mul,Nat.cast_ofNat] at b
  convert b using 1
  apply sum_congr rfl; intro n _
  dsimp [GoldbachMovingWindows.primeLog]; ring

theorem polynomial_split [GoldbachMajorCutoff] {X q : ℕ} [NeZero q] (xp : 0<X) (qX : q≤X) (a : ℕ) (t : ℝ) :
    GoldbachWeightedException.primeSeries X t =
      Vcr.poly (4*X+1) (weightedResidual (a:ZMod q) X) (t-(a:ℝ)/q)+
      GoldbachGRHWindow.additiveModel q (a:ZMod q)*model X (t-(a:ℝ)/q) + ppCorrection q X t := by
  let u := t-(a:ℝ)/q
  have twist (n : ℕ) : (ZMod.stdAddChar ((a:ZMod q)*(n:ZMod q)):ℂ)*V31.phase ((n:ℝ)*u)=V31.phase ((n:ℝ)*t) := by
    rw [GoldbachGRHWindow.stdAddChar_nat_pair]
    change V31.phase ((a:ℝ)*n/q)*V31.phase ((n:ℝ)*u)=_
    rw [←V31.V13v]; congr 1; dsimp [u]; ring
  change (∑ n∈range (4*X+1), ((scaledWeight X n*GoldbachMovingWindows.primeLog n:ℝ):ℂ)*V31.phase ((n:ℝ)*t)) = _
  unfold Vcr.poly model ppCorrection
  simp only [Vcr.poly,mul_sum,←sum_add_distrib]
  apply sum_congr rfl; intro n _
  by_cases hu : IsUnit (n:ZMod q)
  · have h := twist n
    change _ = weightedResidual (a:ZMod q) X n*V31.phase ((n:ℝ)*u)+
      GoldbachGRHWindow.additiveModel q (a:ZMod q)*((scaledWeight X n:ℂ)*V31.phase ((n:ℝ)*u))+
      _*V31.phase ((n:ℝ)*t)
    dsimp only [weightedResidual,WindowGrhArc.residual,unitTerm,localWeight]
    simp only [if_pos hu,Complex.ofReal_mul,Complex.ofReal_sub]
    rw [←h]; ring
  · have van : scaledWeight X n*GoldbachMovingWindows.primeLog n=0 := by
      by_cases hn : n≤X
      · have v : scaledWeight X n=0 := by
          apply weight_zero (Or.inl ?_)
          apply (div_le_iff₀ (by exact_mod_cast xp : 0<(X:ℝ))).mpr
          have : (n:ℝ)≤X := by exact_mod_cast hn
          linarith [Nat.cast_nonneg (α:=ℝ) X]
        rw [v,zero_mul]
      · have np : ¬n.Prime := fun prime => hu ((ZMod.isUnit_iff_coprime n q).mpr
          (prime.coprime_iff_not_dvd.mpr (fun dv => (not_le_of_gt ((qX.trans_lt (lt_of_not_ge hn)))) (Nat.le_of_dvd (NeZero.pos q) dv))))
        simp [GoldbachMovingWindows.primeLog,np]
    simp only [van,Complex.ofReal_zero,zero_mul,weightedResidual,WindowGrhArc.residual,unitTerm,localWeight,if_neg hu,
      zero_sub,Complex.ofReal_mul,Complex.ofReal_sub]
    ring
theorem three_norm (z m g v : ℂ) (h : ‖m‖≤1) :
    ‖z+m*g+v‖^2≤4*‖z‖^2+4*‖g‖^2+4*‖v‖^2 := by
  have hm : ‖m*g‖≤‖g‖ := by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) h
  have hb : ‖z+m*g+v‖≤‖z‖+‖g‖+‖v‖ := by linarith only [norm_add_le (z+m*g) v,norm_add_le z (m*g),hm]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hb 2,sq_nonneg (‖z‖-‖g‖),
    sq_nonneg (‖z‖+‖g‖-‖v‖),sq_nonneg ‖v‖]

theorem masked_cell [GoldbachMajorCutoff] {X P q a : ℕ} [NeZero q] (xp : 0<X) (qX : q≤X)
    (qP : q≤P) (aq : a≤q) (cop : a.Coprime q) {l b r V B : ℝ}
    (lb : l≤b) (l0 : 0≤l) (b1 : b≤1) (hr : 0≤r) (half : r≤1/2)
    (left : (a:ℝ)/q-r≤l) (right : b≤(a:ℝ)/q+r)
    (hv : 0≤V) (step : ∀ j : ℕ, |scaledWeight X (↑(j+1):ℝ)-scaledWeight X j|≤V/X)
    (eng : (∫ t in (-r)..r, ‖Vcr.poly (4*X+1) (weightedResidual (a:ZMod q) X) t‖^2)≤B) :
    (∫ t in l..b, (GoldbachNarrowMajor.arcs (4*X) P)ᶜ.indicator
      (fun u => ‖GoldbachWeightedException.primeSeries X u‖^2) t) ≤
        4*B+8*(1+4*V)^2*((q:ℝ)*(4*X))/P+8*Real.sqrt (4*(X:ℝ))*(Real.log (4*(X:ℝ)))^2 := by
  let c := (a:ℝ)/q
  let M := Set.Icc l b ∩ (GoldbachNarrowMajor.arcs (4*X) P)ᶜ
  let Z := Vcr.poly (4*X+1) (weightedResidual (a:ZMod q) X)
  let f := fun t : ℝ => ‖Z (t-c)‖^2
  let g := fun t : ℝ => ‖model X (t-c)‖^2
  let v := fun t : ℝ => ‖ppCorrection q X t‖^2
  let S := GoldbachWeightedException.primeSeries X
  have am : MeasurableSet (GoldbachNarrowMajor.arcs (4*X) P)ᶜ := (GoldbachEstermann.measurable_block_arcs P (4*X)).compl
  have ms : MeasurableSet M := measurableSet_Icc.inter am
  have zc : Continuous Z := by unfold Z Vcr.poly V31.phase; fun_prop
  have fc : Continuous f := (zc.comp (continuous_id.sub continuous_const)).norm.pow 2
  have gc : Continuous g := by unfold g model Vcr.poly V31.phase; fun_prop
  have vc : Continuous v := by unfold v ppCorrection Vcr.poly V31.phase; fun_prop
  have sc : Continuous S := GoldbachPrincipalSeries.finiteModel_continuous _ _
  have inte {F : ℝ→ℝ} (C : Continuous F) : IntegrableOn F M := C.integrableOn_Icc.mono_set Set.inter_subset_left
  have mono {F : ℝ→ℝ} (C : Continuous F) (pos : ∀ t, 0≤F t) {u w : ℝ} (sub : M ⊆ Set.Icc u w) :
      (∫ t in M,F t) ≤ ∫ t in Set.Icc u w,F t :=
    setIntegral_mono_set C.integrableOn_Icc (Filter.Eventually.of_forall pos) (Filter.Eventually.of_forall sub)
  have fE : (∫ t in M, f t)≤B := by
    apply (mono fc (fun _ => sq_nonneg _) (u:=c-r) (w:=c+r) (fun t ht => ⟨left.trans ht.1.1,ht.1.2.trans right⟩)).trans
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : c-r≤c+r)]
    change (∫ t in c-r..c+r, (fun s => ‖Z s‖^2) (t-c))≤B
    rw [intervalIntegral.integral_comp_sub_right (fun s => ‖Z s‖^2),show c-r-c = -r by ring,show c+r-c=r by ring]
    exact eng
  have gE := principal_mask (a:=a) xp (NeZero.pos q) qP aq cop measurableSet_Icc
    (fun t (ht : t∈Set.Icc l b) => abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩) hv step
  have vE := (mono vc (fun _ => sq_nonneg _) (u:=0) (w:=1) (fun t ht => ⟨l0.trans ht.1.1,ht.1.2.trans b1⟩)).trans (correction_energy (q:=q) xp)
  have point (t : ℝ) : ‖S t‖^2≤4*f t+4*g t+4*v t := by
    have eq := polynomial_split xp qX a t
    change S t=Z (t-c)+GoldbachGRHWindow.additiveModel q (a:ZMod q)*model X (t-c)+ppCorrection q X t at eq
    change ‖S t‖^2≤4*‖Z (t-c)‖^2+4*‖model X (t-c)‖^2+4*‖ppCorrection q X t‖^2
    rw [eq]; exact three_norm _ _ _ _ (model_le_one _)
  have B0 := setIntegral_mono_on (inte (sc.norm.pow 2))
    (((inte fc).const_mul 4).add ((inte gc).const_mul 4) |>.add ((inte vc).const_mul 4)) ms (fun t _ => point t)
  simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply] at B0
  rw [integral_add (f:=fun t => 4*f t+4*g t) (g:=fun t => 4*v t) (((inte fc).const_mul 4).add ((inte gc).const_mul 4)) ((inte vc).const_mul 4),
    integral_add (f:=fun t => 4*f t) (g:=fun t => 4*g t) ((inte fc).const_mul 4) ((inte gc).const_mul 4), integral_const_mul,integral_const_mul,integral_const_mul] at B0
  change (∫ t in M, g t)≤_ at gE
  rw [intervalIntegral.integral_of_le lb,←integral_Icc_eq_integral_Ioc,integral_indicator am,Measure.restrict_restrict am,Set.inter_comm]
  change (∫ t in M, ‖S t‖^2)≤_
  apply B0.trans ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left fE (by norm_num : (0:ℝ)≤4))
    (mul_le_mul_of_nonneg_left gE (by norm_num : (0:ℝ)≤4)))
    (mul_le_mul_of_nonneg_left vE (by norm_num : (0:ℝ)≤4))).trans_eq ?_)
  ring

end
end WindowGrhMask

namespace WindowGrhScale
open Finset Filter MeasureTheory
open scoped Classical Interval
noncomputable section

/-- One reduced rational covers the whole frequency cell at Gallagher radius
2/(qB), including the cells adjacent to the endpoints 0 and 1. -/
theorem one_center {B H j : ℕ} (Bpos : 0<B) (sq : B^2≤H) (jh : j<H) :
    ∃ a q : ℕ, 0<q ∧ q≤B ∧ a≤q ∧ a.Coprime q ∧
      (a:ℝ)/q-2/((q:ℝ)*B)≤(j:ℝ)/H ∧
      ((j:ℝ)+1)/H≤(a:ℝ)/q+2/((q:ℝ)*B) := by
  let t := (j:ℝ)/H
  have hp : 0<(H:ℝ) := by exact_mod_cast (show 0<H by omega)
  have bp : 0<(B:ℝ) := by exact_mod_cast Bpos
  have ti : t ∈ Set.Icc (0:ℝ) 1 := ⟨by dsimp [t]; positivity, (div_le_one hp).mpr (by exact_mod_cast jh.le)⟩
  obtain ⟨z,close,den⟩ := Real.exists_rat_abs_sub_le_and_den_le t Bpos
  have dp : 0<(z.den:ℝ) := by exact_mod_cast z.pos
  have di : |t*z.den-z.num|<1 := by
    rw [Rat.cast_def] at close
    have mul := mul_le_mul_of_nonneg_right close dp.le
    rw [←abs_of_pos dp,←abs_mul,abs_of_pos dp,sub_mul,div_mul_cancel₀ _ dp.ne'] at mul
    exact mul.trans_lt (by rw [div_mul_eq_mul_div,one_mul,div_lt_one (by positivity)];nlinarith only [mul_pos bp dp])
  obtain ⟨lo,hi⟩ := abs_lt.mp di
  have lower : 0≤t*z.den := mul_nonneg ti.1 dp.le
  have upper : t*z.den≤z.den := by simpa using mul_le_mul_of_nonneg_right ti.2 dp.le
  have lz : (-1:ℤ)<z.num := by exact_mod_cast (show (-1:ℝ)<z.num by linarith)
  have uz : z.num<(z.den:ℤ)+1 := by exact_mod_cast (show (z.num:ℝ)<z.den+1 by linarith)
  have ab : (z.num.natAbs:ℤ)=z.num := by rw [Int.natCast_natAbs,abs_of_nonneg (by omega)]
  have ad : z.num.natAbs≤z.den := by exact_mod_cast (show (z.num.natAbs:ℤ)≤z.den by omega)
  have real_eq : (z:ℝ)=(z.num.natAbs:ℝ)/z.den := by
    have az : (z.num.natAbs:ℝ)=(z.num:ℝ) := by simpa only [Int.cast_natCast] using congrArg (fun m:ℤ => (m:ℝ)) ab
    rw [Rat.cast_def,az]
  have small := close.trans (div_le_div_of_nonneg_left zero_le_one (by positivity : 0<(z.den:ℝ)*B)
    (by nlinarith only [dp.le] : (z.den:ℝ)*B≤(B+1)*z.den))
  rw [real_eq] at small
  have qh : (z.den:ℝ)*B≤(H:ℝ) := by exact_mod_cast ((Nat.mul_le_mul_right B den).trans (by simpa [pow_two] using sq))
  have inv := one_div_le_one_div_of_le (mul_pos dp bp) qh
  obtain ⟨lo,hi⟩ := abs_le.mp small
  refine ⟨z.num.natAbs,z.den,z.pos,den,ad,z.reduced,?_,?_⟩
  · change (z.num.natAbs:ℝ)/z.den-2/((z.den:ℝ)*B)≤t
    have e : 2/((z.den:ℝ)*B)=2*(1/((z.den:ℝ)*B)) := by ring
    rw [e]; linarith only [lo,div_pos zero_lt_one (mul_pos dp bp)]
  · rw [add_div]; change t+1/H≤_
    rw [show 2/((z.den:ℝ)*B)=2*(1/((z.den:ℝ)*B)) by ring]; linarith only [hi,inv]
def height (H : ℕ) := ⌊(H:ℝ)^(1/16:ℝ)⌋₊
theorem height_control {X H P : ℕ} (xl : (32:ℝ)^320 ≤ X) (hX : H≤X) (low : (X:ℝ)^(1/20:ℝ)≤H)
    (Plo : (X:ℝ)^(1/5:ℝ)≤P) :
    32≤height H ∧ (H:ℝ)^(1/16:ℝ)≤2*height H ∧ (height H)^2≤H ∧ (height H)^2≤P ∧ (height H)^4≤X := by
  have x1 : 1≤(X:ℝ) := (one_le_pow₀ (by norm_num : (1:ℝ)≤32) : (1:ℝ)≤32^(320:ℕ)).trans xl
  have h1 : 1≤(H:ℝ) := (Real.one_le_rpow x1 (by norm_num : (0:ℝ)≤1/20)).trans low
  have x0 := (zero_le_one.trans x1 : 0≤(X:ℝ))
  have h0 := (zero_le_one.trans h1 : 0≤(H:ℝ))
  have hXr : (H:ℝ)≤X := by exact_mod_cast hX
  let t := (H:ℝ)^(1/16:ℝ)
  have b0 : 0≤t := Real.rpow_nonneg h0 _
  have xh : (X:ℝ)^(1/320:ℝ)≤t := by
    have b := Real.rpow_le_rpow (Real.rpow_nonneg x0 _) low (by norm_num : (0:ℝ)≤1/16)
    rwa [← Real.rpow_mul x0,show (1/20:ℝ)*(1/16)=1/320 by norm_num] at b
  have b32 : 32≤t := by
    apply le_trans _ xh
    have z := Real.rpow_le_rpow (by positivity : (0:ℝ)≤32^(320:ℕ)) xl (by norm_num : (0:ℝ)≤1/320)
    rw [← Real.rpow_natCast (32:ℝ) 320,←Real.rpow_mul (by norm_num),show ((320:ℕ):ℝ)*(1/320)=1 by norm_num,Real.rpow_one] at z
    exact z
  have bnat : 32≤height H := (Nat.le_floor_iff b0).mpr b32
  have bu : (height H:ℝ)≤t := Nat.floor_le b0
  have bl : t < (height H:ℝ)+1 := Nat.lt_floor_add_one t
  have Hexp (k : ℕ) : t^k = (H:ℝ)^((1/16:ℝ)*k) := by
    dsimp [t]; rw [← Real.rpow_mul_natCast h0]
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg (height H) : (0:ℝ)≤height H) bu 2
  have qu := pow_le_pow_left₀ (Nat.cast_nonneg (height H) : (0:ℝ)≤height H) bu 4
  rw [Hexp] at sq qu
  have b32r : (32:ℝ)≤height H := by exact_mod_cast bnat
  refine ⟨bnat,show t≤2*(height H:ℝ) by linarith only [bl,b32r],?_,?_,?_⟩
  · exact_mod_cast sq.trans ((Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1/16:ℝ)*(2:ℕ)≤1)).trans_eq (Real.rpow_one _))
  · have u := Real.rpow_le_rpow h0 hXr (by norm_num : (0:ℝ)≤(1/16)*(2:ℕ))
    exact_mod_cast sq.trans (u.trans ((Real.rpow_le_rpow_of_exponent_le x1 (by norm_num : (1/16:ℝ)*(2:ℕ)≤1/5)).trans Plo))
  · exact_mod_cast qu.trans (((Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1/16:ℝ)*(4:ℕ)≤1)).trans_eq (Real.rpow_one _)).trans hXr)
/-- The chosen Gallagher length pays for the denominator in the character
expansion and still lies below the square-root and small-width thresholds. -/
theorem parameters {X B q : ℕ} (xl : 10^30≤X) (b32 : 32≤B) (qp : 0<q) (qb : q≤B) (b4 : B^4≤X) :
    ∃ h : ℕ, 1≤h ∧ q*B≤32*h ∧ h^2≤X ∧ 3*(h:ℝ)/X≤1/10000000000000 ∧
      6*(h:ℝ)*(2/((q:ℝ)*B))≤1 := by
  let h := q*(B/16)
  have m : 16*(B/16)≤B := by omega
  have m' : B≤32*(B/16) := by omega
  have hl : 0<h := Nat.mul_pos qp (by omega)
  have qu : q*B≤32*h := by simpa [h,Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using Nat.mul_le_mul_left q m'
  have ql : 16*h≤q*B := by simpa [h,Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using Nat.mul_le_mul_left q m
  have q2 : q*B≤B^2 := by simpa only [sq] using Nat.mul_le_mul_right B qb
  have h2 : h^2≤X := (Nat.pow_le_pow_left (show h≤B^2 by omega) 2).trans (by simpa only [←pow_mul] using b4)
  have xr : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have Hlarge : 10^(30:ℕ)≤(X:ℝ) := by exact_mod_cast xl
  have hs : 3*(h:ℝ)*10000000000000≤X := by
    have quad : (h:ℝ)^2≤X := by exact_mod_cast h2
    rcases le_or_gt (h:ℝ) 30000000000000 with a|a
    · linarith
    · nlinarith [mul_le_mul_of_nonneg_left a.le (Nat.cast_nonneg (α:=ℝ) h)]
  refine ⟨h,hl,qu,h2,(div_le_iff₀ xr).mpr (by linarith),?_⟩
  have den : 0<(q:ℝ)*B := mul_pos (by exact_mod_cast qp) (by exact_mod_cast (show 0<B by omega))
  rw [←mul_div_assoc,div_le_one den]
  have v : 16*(h:ℝ)≤(q:ℝ)*B := by exact_mod_cast ql
  linarith [Nat.cast_nonneg (α:=ℝ) h]
/-- Normalize Gallagher's row with the denominator still visible. -/
theorem row_budget {X B q h L J V C E : ℝ} (xp : 0<X) (bp : 0<B) (hp : 0<h)
    (vp : 0≤V) (cp : 0≤C) (l1 : 1≤L) (j0 : 0≤J) (jl : J≤L)
    (pay : q*B≤32*h) (sq : h^2≤X) (bx : B≤X)
    (raw : h^2/4*E ≤ 2*q*(1080*C*X*h*L^4)+2*X*(V*J*h^2/X)^2) :
    E ≤ (276480*C+8*V^2)*(X/B)*L^4 := by
  have qh : q/h≤32/B := (div_le_div_iff₀ hp bp).mpr pay
  have l4 : 0≤L^4 := by positivity
  have j4 : J^2≤L^4 := (pow_le_pow_left₀ j0 jl 2).trans (pow_le_pow_right₀ l1 (by norm_num : 2≤4))
  have xb : 1≤X/B := (one_le_div bp).mpr bx
  have A : 8640*C*X*L^4*(q/h)≤8640*C*X*L^4*(32/B) :=
    mul_le_mul_of_nonneg_left qh (by positivity)
  have D : 8*V^2*J^2*(h^2/X)≤8*V^2*L^4*(X/B) := by
    apply mul_le_mul _ ((div_le_one xp).mpr sq |>.trans xb) (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left j4 (by positivity)
  have U : E ≤ (2*q*(1080*C*X*h*L^4)+2*X*(V*J*h^2/X)^2)/(h^2/4) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [raw])
  apply U.trans
  calc _ = 8640*C*X*L^4*(q/h)+8*V^2*J^2*(h^2/X) := by field_simp; ring
       _ ≤ _ := add_le_add A D
       _ = _ := by ring

theorem local_budget {X B q P L J V D E : ℝ} (xp : 0<X) (bp : 0<B) (pp : 0<P)
    (l1 : 1≤L) (j0 : 0≤J) (jl : J≤L) (b2 : B^2≤X) (qb : q*B≤P)
    (raw : E ≤ 4*(D*(X/B)*L^4)+8*(1+4*V)^2*(q*(4*X))/P+8*Real.sqrt (4*X)*J^2) :
    E ≤ (4*D+32*(1+4*V)^2+16)*(X/B)*L^4 := by
  have j4 := (pow_le_pow_left₀ j0 jl 2).trans (pow_le_pow_right₀ l1 (by norm_num : 2≤4))
  have r := Real.sq_sqrt xp.le
  have bR : B≤Real.sqrt X := (Real.le_sqrt (by positivity) xp.le).mpr b2
  have rb : Real.sqrt X≤X/B := (le_div_iff₀ bp).mpr (by nlinarith [mul_le_mul_of_nonneg_left bR (Real.sqrt_nonneg X)])
  have qP : q/P≤1/B := (div_le_div_iff₀ pp bp).mpr (by linarith only [qb])
  have a : 8*(1+4*V)^2*(q*(4*X))/P ≤ 32*(1+4*V)^2*(X/B)*L^4 := by
    calc _ = (32*(1+4*V)^2*X)*(q/P) := by ring
         _ ≤ (32*(1+4*V)^2*X)*(1/B) := mul_le_mul_of_nonneg_left qP (by positivity)
         _ = 32*(1+4*V)^2*(X/B)*1 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_pow₀ l1) (by positivity)
  have z : Real.sqrt (4*X)=2*Real.sqrt X := by rw [Real.sqrt_mul (by norm_num)]; norm_num
  have v : 8*Real.sqrt (4*X)*J^2≤16*(X/B)*L^4 := by
    rw [z]; calc _ = 16*Real.sqrt X*J^2 := by ring
                 _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left rb (by norm_num)) j4 (sq_nonneg _) (by positivity)
  apply raw.trans ((add_le_add (add_le_add le_rfl a) v).trans_eq ?_); ring
theorem absorb {X H B D E : ℝ} (x1 : 1≤X) (h1 : 1≤H) (bp : 0<B) (dp : 0≤D)
    (low : X^(1/20:ℝ)≤H) (height : H^(1/16:ℝ)≤2*B)
    (eng : E≤D*(X/B)*(WindowGrhBound.logScale (3*X))^4) :
    E≤(2*D*10000^5)*X/(H^(1/32:ℝ)*Real.log (4*X)) := by
  let L := WindowGrhBound.logScale (3*X)
  have xp : 0<X := zero_lt_one.trans_le x1
  have hp : 0<H := zero_lt_one.trans_le h1
  have logp : 0<Real.log (4*X) := Real.log_pos (by linarith)
  have l4 : Real.log (4*X)≤L := by
    have t := Real.log_le_log (by positivity : 0<4*X) (show 4*X≤16*(3*X) by linarith)
    dsimp [L,WindowGrhBound.logScale]; linarith
  have lp := logp.trans_le l4
  let z := X^(1/3200:ℝ)
  have z1 : 1≤z := Real.one_le_rpow x1 (by norm_num)
  have lz : L≤10000*z := by
    have logx := Real.log_le_rpow_div xp.le (by norm_num : (0:ℝ)<1/3200)
    change Real.log X≤z/(1/3200) at logx
    dsimp [L,WindowGrhBound.logScale]
    rw [show 16*(3*X)=48*X by ring,Real.log_mul (by norm_num) xp.ne']
    linarith only [z1,logx,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<48)]
  have power : z^5≤H^(1/32:ℝ) := by
    have s := Real.rpow_le_rpow (Real.rpow_nonneg xp.le _) low (by norm_num : (0:ℝ)≤1/32)
    dsimp [z]; rw [←Real.rpow_mul_natCast xp.le]; rw [←Real.rpow_mul xp.le] at s
    convert s using 1 <;> norm_num
  have logs : L^4*Real.log (4*X)≤10000^5*H^(1/32:ℝ) := by
    calc _ ≤ L^4*L := mul_le_mul_of_nonneg_left l4 (by positivity)
         _ = L^5 := by ring
         _ ≤ (10000*z)^5 := pow_le_pow_left₀ lp.le lz 5
         _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left power (by norm_num)
  have t0 : 0<H^(1/32:ℝ) := Real.rpow_pos_of_pos hp _
  have sq : H^(1/32:ℝ)*H^(1/32:ℝ)=H^(1/16:ℝ) := by rw [← Real.rpow_add hp]; norm_num
  have fin : L^4*(H^(1/32:ℝ)*Real.log (4*X))≤(2*10000^5)*B := by
    calc _ = (L^4*Real.log (4*X))*H^(1/32:ℝ) := by ring
         _ ≤ (10000^5*H^(1/32:ℝ))*H^(1/32:ℝ) := mul_le_mul_of_nonneg_right logs t0.le
         _ = 10000^5*H^(1/16:ℝ) := by rw [mul_assoc,sq]
         _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left height (by norm_num : 0≤(10000:ℝ)^5)]
  apply (le_div_iff₀ (mul_pos t0 logp)).mpr
  apply (mul_le_mul_of_nonneg_right eng (mul_nonneg t0.le logp.le)).trans
  change D*(X/B)*L^4*(H^(1/32:ℝ)*Real.log (4*X)) ≤ _
  calc _ = (D*(X/B))*(L^4*(H^(1/32:ℝ)*Real.log (4*X))) := by ring
       _ ≤ (D*(X/B))*((2*10000^5)*B) := mul_le_mul_of_nonneg_left fin (by positivity)
       _ = _ := by field_simp <;> ring

end
end WindowGrhScale

namespace WindowGrhFinish
open Finset MeasureTheory WindowGrhScale WindowGrhArc WindowGrhMask WindowGrhBound WindowGrhClasses
open GoldbachWindowPower GoldbachWeightedException GoldbachSmoothWindow
open scoped Classical Interval
noncomputable section

theorem all_cells_low (rh : RiemannHypothesis)
    (grh : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        1/2<s.re → (χ≠1 ∨ s≠1) → χ.LFunction s≠0)
    (line : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2)
    (k : GoldbachMajorCutoff) (ε : ℝ) (ep : 0<ε) : LocalCellBudget (1/20+ε) k := by
  letI : GoldbachMajorCutoff := k
  obtain ⟨V,vp,lip⟩ := taper_lip
  let U := 276480*classConst+8*V^2
  let D := 4*U+32*(1+4*V)^2+16
  have cp : 0≤classConst := by unfold classConst spectralConst; positivity
  have up : 0≤U := by dsimp [U]; positivity
  have dp : 0<D := by dsimp [D]; positivity
  refine ⟨1/32,2*D*10000^5,by norm_num,by positivity,32^320,?_⟩
  intro X H xl Hpos hX scale j jh
  have Xhuge : 10^(30:ℕ)≤X := (by decide : (10:ℕ)^30≤32^320).trans xl
  have Xbig : 1100000000000000000≤X := by omega
  have xp : 0<X := by omega
  have xr : 0<(X:ℝ) := by exact_mod_cast xp
  have x1 : 1≤(X:ℝ) := by exact_mod_cast xp
  have h1 : 1≤(H:ℝ) := by exact_mod_cast Hpos
  have hp := (zero_lt_one.trans_le h1 : 0<(H:ℝ))
  have low : (X:ℝ)^(1/20:ℝ)≤H := (Real.rpow_le_rpow_of_exponent_le x1 (by linarith : (1/20:ℝ)≤1/20+ε)).trans scale
  let P := @cutoff k X
  have cap : (X:ℝ)^(1/5:ℝ)≤P := by
    have hb : (2:ℕ)^200≤32^320 := by decide
    have h := k.principalLower X (show 2^200≤4*X by omega)
    exact (Real.rpow_le_rpow xr.le (by exact_mod_cast (show X≤4*X by omega)) (by norm_num)).trans h
  let B := height H
  obtain ⟨b32,bl,bH,bP,bX⟩ := height_control (X:=X) (P:=P) (by exact_mod_cast xl) hX low cap
  change 32≤B at b32
  change B^2≤H at bH
  change B^2≤P at bP
  change B^4≤X at bX
  obtain ⟨a,q,qp,qB,aq,cop,left,right⟩ := one_center (show 0<B by omega) bH jh
  letI : NeZero q := ⟨qp.ne'⟩
  obtain ⟨h,hh,pay,sq,short,width⟩ := parameters Xhuge b32 qp qB bX
  let r := 2/((q:ℝ)*B)
  have bpos : 0<(B:ℝ) := by exact_mod_cast (show 0<B by omega)
  have qpos : 0<(q:ℝ) := by exact_mod_cast qp
  have hpos : 0<(h:ℝ) := by exact_mod_cast hh
  have B2 : B≤B^2 := by exact Nat.le_self_pow (by decide) B
  have bxx := B2.trans (bH.trans hX)
  have qX := qB.trans bxx
  have qP := qB.trans (B2.trans bP)
  have Ppos : 0<(P:ℝ) := by exact_mod_cast qp.trans_le qP
  have rhalf : r≤1/2 := by
    dsimp [r]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have bn : (32:ℝ)≤B := by exact_mod_cast b32
    have qn : (1:ℝ)≤q := by exact_mod_cast qp
    nlinarith only [mul_le_mul_of_nonneg_right qn bpos.le,bn]
  let L := logScale (3*X)
  have Jbound (u : ℝ) (u1 : 1≤u) (ub : u≤4*(X:ℝ)) : Real.log u+1≤L := by
    have t := Real.log_le_log (zero_lt_one.trans_le u1) (show u≤16*(3*(X:ℝ)) by linarith)
    dsimp [L,logScale]; linarith
  have lp : 1≤L := by have z := Jbound 1 le_rfl (by linarith); simpa using z
  have l3 := Jbound (3*(X:ℝ)) (by linarith) (by linarith)
  have l4 := Jbound (4*(X:ℝ)) (by linarith) le_rfl
  let E := ∫ t in (-r)..r, ‖Vcr.poly (4*X+1) (weightedResidual (a:ZMod q) X) t‖^2
  have g := gallagher_rational rh grh line (a:ZMod q) Xbig (by omega : q≤3*X) hh short
    (show 0≤r by dsimp [r]; positivity) width vp (lip X h · · xp)
  have g' : (h:ℝ)^2/4*E ≤ 2*(q:ℝ)*(1080*classConst*X*h*L^4)+
       2*(X:ℝ)*(V*(Real.log (3*(X:ℝ))+1)*(h:ℝ)^2/X)^2 := by
    apply g.trans (add_le_add _ le_rfl)
    have tq : (q.totient:ℝ)≤q := by exact_mod_cast Nat.totient_le q
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left tq (by norm_num)) (by positivity)
  have er := row_budget xr bpos hpos vp cp lp
    (show 0≤Real.log (3*(X:ℝ))+1 by linarith [Real.log_nonneg (show 1≤3*(X:ℝ) by linarith)]) l3
    (by exact_mod_cast pay) (by exact_mod_cast sq) (by exact_mod_cast bxx) g'
  change E≤U*((X:ℝ)/B)*L^4 at er
  have step (i : ℕ) : |scaledWeight X (↑(i+1):ℝ)-scaledWeight X i|≤V/X := by
    simpa only [Nat.cast_one,mul_one] using lip X 1 i (i+1) xp (Nat.lt_succ_self i) le_rfl
  have t := masked_cell xp qX qP aq cop (l:=(j:ℝ)/H) (b:=((j:ℝ)+1)/H)
    (div_le_div_of_nonneg_right (by linarith) hp.le) (by positivity) ((div_le_one hp).mpr (by exact_mod_cast jh))
    (show 0≤r by dsimp [r]; positivity) rhalf left right vp step er
  have qB' : q*B≤P := (Nat.mul_le_mul_right B qB).trans (by simpa only [pow_two] using bP)
  have raw := local_budget xr bpos Ppos lp (Real.log_nonneg (by linarith : 1≤4*(X:ℝ))) (by linarith only [l4] : Real.log (4*(X:ℝ))≤L)
    (by exact_mod_cast (bH.trans hX)) (by exact_mod_cast qB') t
  exact absorb x1 h1 bpos dp.le low bl raw

theorem conditional_low (rh : RiemannHypothesis)
    (grh : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        1/2<s.re → (χ≠1 ∨ s≠1) → χ.LFunction s≠0)
    (line : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2)
    : ∀ ε : ℝ, 0<ε → ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X →
      (X:ℝ)^((1/20:ℝ)+ε) ≤ (H:ℝ) → (((Finset.Icc (X-H) X).filter (fun n : ℕ =>
        Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n))).card:ℝ) ≤ C*(H:ℝ)^(1-δ) :=
  finish_low (fun ε hε => minor_budget_of_cells _ _ _ (all_cells_low rh grh line actual_major_location.choose ε hε))

end
end WindowGrhFinish

namespace Conjectures.Cuts.Task7040f8f9bc8b4842b0bc0c5b_aux

open Finset Filter

open scoped Topology

open Classical in
noncomputable def exc (X H : ℕ) : Finset ℕ :=
  (Finset.Icc (X - H) X).filter
    (fun n => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)

lemma ncard_exc (X H : ℕ) :
    {x12 : ℕ | x12 ∈ (↑(Finset.Icc (X - H) X) : Set ℕ) ∧ Even x12 ∧
        ¬ ∃ (x13 : ℕ) (x14 : ℕ), Nat.Prime x13 ∧ Nat.Prime x14 ∧ x13 + x14 = x12}.ncard =
      (exc X H).card := by
  have h : {x12 : ℕ | x12 ∈ (↑(Finset.Icc (X - H) X) : Set ℕ) ∧ Even x12 ∧
        ¬ ∃ (x13 : ℕ) (x14 : ℕ), Nat.Prime x13 ∧ Nat.Prime x14 ∧ x13 + x14 = x12} =
      (↑(exc X H) : Set ℕ) := by
    ext x
    simp [exc]
  rw [h, Set.ncard_coe_finset]

lemma card_exc_mono {X H H' : ℕ} (h : H ≤ H') : (exc X H).card ≤ (exc X H').card := by
  apply Finset.card_le_card
  intro n hn
  simp only [exc, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩

/-- The task statement, verbatim. -/
def Cut : Prop :=
  ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ),
    ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((1 / 18 : ℝ) + x1) ≤ (↑x7 : ℝ) →
      (↑x7 : ℝ) ^ (2 : ℕ) ≤ (↑x6 : ℝ) →
      (↑{x12 : ℕ | x12 ∈ (↑(Finset.Icc (x6 - x7) x6) : Set ℕ) ∧ Even x12 ∧
          ¬∃ (x13 : ℕ) (x14 : ℕ), Nat.Prime x13 ∧ Nat.Prime x14 ∧ x13 + x14 = x12}.ncard : ℝ) ≤
        x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3

lemma eventually_one_add_log_pow_le_rpow (c : ℝ) (hc : 0 < c) (A : ℕ) :
    ∀ᶠ x : ℝ in atTop, (1 + Real.log x) ^ A ≤ x ^ c := by
  have hb := (isLittleO_log_rpow_rpow_atTop (A : ℝ) (half_pos hc)).bound
    (by norm_num : (0 : ℝ) < 1)
  have h2 : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ^ A ≤ x ^ (c / 2) :=
    (tendsto_rpow_atTop (half_pos hc)).eventually_ge_atTop ((2 : ℝ) ^ A)
  filter_upwards [hb, h2, eventually_ge_atTop (Real.exp 1 : ℝ)] with x hx hx2 hxe
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hlog1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hxe
    simpa using this
  have hlog0 : 0 ≤ Real.log x := by linarith
  have hnorm : (Real.log x) ^ (A : ℝ) ≤ x ^ (c / 2) := by
    have h1 : ‖(Real.log x) ^ (A : ℝ)‖ ≤ 1 * ‖x ^ (c / 2)‖ := hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog0 _), Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (le_of_lt hxpos) _), one_mul] at h1
    exact h1
  have hstep : (1 + Real.log x) ^ A ≤ (2 : ℝ) ^ A * (Real.log x) ^ A := by
    have hle : 1 + Real.log x ≤ 2 * Real.log x := by linarith
    calc (1 + Real.log x) ^ A ≤ (2 * Real.log x) ^ A := pow_le_pow_left₀ (by linarith) hle A
      _ = (2 : ℝ) ^ A * (Real.log x) ^ A := mul_pow _ _ A
  have hrpow : (Real.log x) ^ A = (Real.log x) ^ (A : ℝ) := (Real.rpow_natCast _ _).symm
  calc (1 + Real.log x) ^ A ≤ (2 : ℝ) ^ A * (Real.log x) ^ A := hstep
    _ = (2 : ℝ) ^ A * (Real.log x) ^ (A : ℝ) := by rw [hrpow]
    _ ≤ x ^ (c / 2) * x ^ (c / 2) :=
        mul_le_mul hx2 hnorm (Real.rpow_nonneg hlog0 _) (Real.rpow_nonneg (le_of_lt hxpos) _)
    _ = x ^ c := by
        rw [← Real.rpow_add hxpos]
        congr 1
        ring

lemma eventually_add_one_le_rpow_self {θ : ℝ} (hθ : θ < 1) :
    ∀ᶠ x : ℝ in atTop, x ^ θ + 1 ≤ x := by
  have h1 : ∀ᶠ x : ℝ in atTop, x ^ (-(1 - θ)) < 1 / 2 :=
    (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 1 - θ)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [h1, eventually_ge_atTop (2 : ℝ)] with x hx hx2
  have hxpos : 0 < x := by linarith
  have hmul : x ^ (-(1 - θ)) * x = x ^ θ := by
    have h : -(1 - θ) = θ - 1 := by ring
    rw [h, Real.rpow_sub hxpos, Real.rpow_one]
    field_simp
  have hxθ : x ^ θ < x / 2 := by
    have := mul_lt_mul_of_pos_right hx hxpos
    rw [hmul] at this
    linarith
  linarith

lemma eventually_nat_ceil_rpow_le {θ : ℝ} (hθ : θ < 1) :
    ∀ᶠ x : ℝ in atTop, (⌈x ^ θ⌉₊ : ℝ) ≤ x := by
  filter_upwards [eventually_add_one_le_rpow_self hθ, eventually_ge_atTop (0 : ℝ)] with x hx hx0
  have hceil : (⌈x ^ θ⌉₊ : ℝ) ≤ x ^ θ + 1 := by
    have h1 : ⌈x ^ θ⌉₊ ≤ ⌊x ^ θ⌋₊ + 1 := Nat.ceil_le_floor_add_one (x ^ θ)
    have h2 : ((⌊x ^ θ⌋₊ : ℕ) : ℝ) ≤ x ^ θ := Nat.floor_le (Real.rpow_nonneg hx0 _)
    have h3 : ((⌈x ^ θ⌉₊ : ℕ) : ℝ) ≤ ((⌊x ^ θ⌋₊ : ℕ) : ℝ) + 1 := by exact_mod_cast h1
    linarith
  linarith

/-- A power saving at the `1/20` threshold (the cell estimate of the accepted module re-run at
`a = 1/20 + eps`). -/
def PowExcLow : Prop :=
  ∀ ε' : ℝ, 0 < ε' → ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ T : ℕ,
    ∀ X H : ℕ, T ≤ X → H ≤ X → (X : ℝ) ^ ((1 / 20 : ℝ) + ε') ≤ (H : ℝ) →
      ((exc X H).card : ℝ) ≤ C * (H : ℝ) ^ (1 - δ)

open Classical in
lemma exc_eq_filter (X H : ℕ) :
    exc X H = (Finset.Icc (X - H) X).filter
      (fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) := by
  ext n
  simp [exc]

lemma powExcLow : PowExcLow := by
  intro ε' hε'
  obtain ⟨δ, C, hδ, hδ1, hC, T, hB⟩ :=
    WindowGrhFinish.conditional_low riemannHypothesis LFunction_ne_zero_of_half_lt_re
      LFunction_eq_zero_re ε' hε'
  refine ⟨δ, C, hδ, hδ1, hC, T, ?_⟩
  intro X H hT hHX hscale
  have h := hB X H hT hHX hscale
  rwa [← exc_eq_filter] at h

theorem cut_of_powExcLow (hP : PowExcLow) : Cut := by
  intro ε hε A
  set ε₀ : ℝ := min ε (1 / 4)
  have hε₀ : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀le : ε₀ ≤ ε := min_le_left _ _
  have hε₀4 : ε₀ ≤ 1 / 4 := min_le_right _ _
  set ε' : ℝ := ε₀ / 2
  have hε' : 0 < ε' := by positivity
  have hε'le : ε' ≤ 1 / 8 := by dsimp [ε']; linarith
  obtain ⟨δ, C, hδ, hδ1, hC, T, hB⟩ := hP ε' hε'
  have hθ : (1 / 20 : ℝ) + ε' < 1 := by linarith
  have hθ0 : (0 : ℝ) < 1 / 20 + ε' := by linarith
  have h1δ : (0 : ℝ) < 1 - δ := by linarith
  have hexp : (1 / 20 + ε') * (1 - δ) ≤ 1 / 20 + ε' := by
    have h1 : (1 - δ) ≤ 1 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hθ0)
    linarith
  have hexp2 : (1 / 20 + ε') < 1 / 18 + ε₀ := by
    dsimp [ε']
    linarith
  set γ : ℝ := 1 / 18 + ε₀ - (1 / 20 + ε') * (1 - δ)
  have hγ : 0 < γ := by dsimp [γ]; linarith
  -- eventual bounds
  have hEv1 := eventually_one_add_log_pow_le_rpow (δ * (1 / 20 + ε'))
    (mul_pos (by linarith) hθ0) A
  have hEv2 := eventually_one_add_log_pow_le_rpow γ hγ A
  have hEv3 := eventually_nat_ceil_rpow_le hθ
  have hEv4 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ x := eventually_ge_atTop 1
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hEv1.and (hEv2.and (hEv3.and hEv4)))
  refine ⟨max C (C * (2 : ℝ) ^ (1 - δ)), by positivity, max (max T 2) ⌈M⌉₊, ?_⟩
  intro x6 x7 hx6 hx76 hlo _hsq
  have hT6 : T ≤ x6 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx6
  have h26 : 2 ≤ x6 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx6
  have hM6 : ⌈M⌉₊ ≤ x6 := le_trans (le_max_right _ _) hx6
  have hXr : (1 : ℝ) ≤ (x6 : ℝ) := by exact_mod_cast (le_trans (by decide) h26)
  have hX0 : (0 : ℝ) < (x6 : ℝ) := by linarith
  have hX2 : (2 : ℝ) ≤ (x6 : ℝ) := by exact_mod_cast h26
  have hM' : M ≤ (x6 : ℝ) := le_trans (Nat.le_ceil M) (by exact_mod_cast hM6)
  obtain ⟨h1, h2, h3, h4⟩ := hM (x6 : ℝ) hM'
  have hden : (0 : ℝ) < (1 + Real.log (x6 : ℝ)) ^ A := by positivity
  have hH0 : (0 : ℝ) < (x7 : ℝ) := by
    have : (1 : ℝ) ≤ (x6 : ℝ) ^ ((1 / 18 : ℝ) + ε) := Real.one_le_rpow hXr (by linarith)
    linarith
  have hH1 : (1 : ℝ) ≤ (x7 : ℝ) := by
    have : (1 : ℝ) ≤ (x6 : ℝ) ^ ((1 / 18 : ℝ) + ε) := Real.one_le_rpow hXr (by linarith)
    linarith
  -- the exponent 1/18 + ε₀ is at most 1/18 + ε
  have hlo₀ : (x6 : ℝ) ^ ((1 / 18 : ℝ) + ε₀) ≤ (x7 : ℝ) := by
    have : (x6 : ℝ) ^ ((1 / 18 : ℝ) + ε₀) ≤ (x6 : ℝ) ^ ((1 / 18 : ℝ) + ε) :=
      Real.rpow_le_rpow_of_exponent_le hXr (by linarith : (1 / 18 : ℝ) + ε₀ ≤ 1 / 18 + ε)
    linarith
  rw [ncard_exc]
  by_cases hcase : (x6 : ℝ) ^ ((1 / 20 : ℝ) + ε') ≤ (x7 : ℝ)
  · -- direct application
    have hB' := hB x6 x7 hT6 hx76 hcase
    have hHneg : (x7 : ℝ) ^ (-δ) ≤ (x6 : ℝ) ^ (-(δ * (1 / 20 + ε'))) := by
      have hstep : ((x6 : ℝ) ^ ((1 / 20 : ℝ) + ε')) ^ δ ≤ (x7 : ℝ) ^ δ :=
        Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hX0) _) hcase (by linarith)
      have hinv' : ((x7 : ℝ) ^ δ)⁻¹ ≤ (((x6 : ℝ) ^ ((1 / 20 : ℝ) + ε')) ^ δ)⁻¹ :=
        inv_anti₀ (by positivity) hstep
      have hL : (x7 : ℝ) ^ (-δ) = ((x7 : ℝ) ^ δ)⁻¹ := Real.rpow_neg (le_of_lt hH0) δ
      have hR : (x6 : ℝ) ^ (-(δ * (1 / 20 + ε'))) =
          (((x6 : ℝ) ^ ((1 / 20 : ℝ) + ε')) ^ δ)⁻¹ := by
        rw [Real.rpow_neg (le_of_lt hX0) (δ * (1 / 20 + ε'))]
        have hmul : (x6 : ℝ) ^ (δ * (1 / 20 + ε')) =
            ((x6 : ℝ) ^ ((1 / 20 : ℝ) + ε')) ^ δ := by
          have hcomm : δ * (1 / 20 + ε') = (1 / 20 + ε') * δ := by ring
          rw [hcomm, Real.rpow_mul (le_of_lt hX0)]
        rw [hmul]
      linarith
    have hinv : (x6 : ℝ) ^ (-(δ * (1 / 20 + ε'))) ≤ ((1 + Real.log (x6 : ℝ)) ^ A)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hX0) (δ * (1 / 20 + ε'))]
      exact inv_anti₀ hden h1
    have hsplit : (x7 : ℝ) ^ (1 - δ) = (x7 : ℝ) * (x7 : ℝ) ^ (-δ) := by
      have hs : (x7 : ℝ) ^ (1 - δ) = (x7 : ℝ) ^ (1 : ℝ) * (x7 : ℝ) ^ (-δ) := by
        rw [← Real.rpow_add hH0]
        congr 1
      rwa [Real.rpow_one] at hs
    have hfinal : ((exc x6 x7).card : ℝ) ≤ C * (x7 : ℝ) / (1 + Real.log (x6 : ℝ)) ^ A := by
      calc ((exc x6 x7).card : ℝ) ≤ C * (x7 : ℝ) ^ (1 - δ) := hB'
        _ = C * ((x7 : ℝ) * (x7 : ℝ) ^ (-δ)) := by rw [hsplit]
        _ ≤ C * ((x7 : ℝ) * ((1 + Real.log (x6 : ℝ)) ^ A)⁻¹) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hC)
            exact mul_le_mul_of_nonneg_left (le_trans hHneg hinv) (le_of_lt hH0)
        _ = C * (x7 : ℝ) / (1 + Real.log (x6 : ℝ)) ^ A := by
            rw [div_eq_mul_inv]; ring
    have hK : C ≤ max C (C * (2 : ℝ) ^ (1 - δ)) := le_max_left _ _
    calc ((exc x6 x7).card : ℝ) ≤ C * (x7 : ℝ) / (1 + Real.log (x6 : ℝ)) ^ A := hfinal
      _ ≤ max C (C * (2 : ℝ) ^ (1 - δ)) * (x7 : ℝ) / (1 + Real.log (x6 : ℝ)) ^ A := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hden)
          exact mul_le_mul_of_nonneg_right hK (le_of_lt hH0)
  · -- cover by the window of length ⌈X^(1/20+ε')⌉
    have hlt : (x7 : ℝ) < (x6 : ℝ) ^ ((1 / 20 : ℝ) + ε') := lt_of_not_ge hcase
    set H' : ℕ := ⌈(x6 : ℝ) ^ ((1 / 20 : ℝ) + ε')⌉₊
    have hH'ge : (x6 : ℝ) ^ ((1 / 20 : ℝ) + ε') ≤ (H' : ℝ) := Nat.le_ceil _
    have hH'le : (H' : ℝ) ≤ (x6 : ℝ) := h3
    have hHH' : x7 ≤ H' := by
      have : (x7 : ℝ) < (H' : ℝ) := lt_of_lt_of_le hlt hH'ge
      exact_mod_cast le_of_lt this
    have hH'nat : H' ≤ x6 := by exact_mod_cast hH'le
    have hB' := hB x6 H' hT6 hH'nat hH'ge
    have hmono : (exc x6 x7).card ≤ (exc x6 H').card := card_exc_mono hHH'
    have hH'1 : (1 : ℝ) ≤ (H' : ℝ) := le_trans (Real.one_le_rpow hXr (le_of_lt hθ0)) hH'ge
    have hH'2 : (H' : ℝ) ≤ 2 * (x6 : ℝ) ^ ((1 / 20 : ℝ) + ε') := by
      have : (H' : ℝ) ≤ (x6 : ℝ) ^ ((1 / 20 : ℝ) + ε') + 1 := by
        have h1 : H' ≤ ⌊(x6 : ℝ) ^ ((1 / 20 : ℝ) + ε')⌋₊ + 1 :=
          Nat.ceil_le_floor_add_one ((x6 : ℝ) ^ ((1 / 20 : ℝ) + ε'))
        have h2 : ((⌊(x6 : ℝ) ^ ((1 / 20 : ℝ) + ε')⌋₊ : ℕ) : ℝ) ≤
            (x6 : ℝ) ^ ((1 / 20 : ℝ) + ε') :=
          Nat.floor_le (Real.rpow_nonneg (le_of_lt hX0) _)
        have h3' : ((H' : ℕ) : ℝ) ≤
            ((⌊(x6 : ℝ) ^ ((1 / 20 : ℝ) + ε')⌋₊ : ℕ) : ℝ) + 1 := by exact_mod_cast h1
        linarith
      have : (1 : ℝ) ≤ (x6 : ℝ) ^ ((1 / 20 : ℝ) + ε') := Real.one_le_rpow hXr (le_of_lt hθ0)
      linarith
    have hrpow : (H' : ℝ) ^ (1 - δ) ≤ (2 : ℝ) ^ (1 - δ) *
        (x6 : ℝ) ^ ((1 / 20 + ε') * (1 - δ)) := by
      calc (H' : ℝ) ^ (1 - δ) ≤ (2 * (x6 : ℝ) ^ ((1 / 20 : ℝ) + ε')) ^ (1 - δ) :=
          Real.rpow_le_rpow (by linarith : (0 : ℝ) ≤ (H' : ℝ)) hH'2 h1δ.le
        _ = (2 : ℝ) ^ (1 - δ) * ((x6 : ℝ) ^ ((1 / 20 : ℝ) + ε')) ^ (1 - δ) :=
          Real.mul_rpow (by norm_num) (Real.rpow_nonneg (le_of_lt hX0) _)
        _ = (2 : ℝ) ^ (1 - δ) * (x6 : ℝ) ^ ((1 / 20 + ε') * (1 - δ)) := by
          rw [Real.rpow_mul (le_of_lt hX0)]
    have hγeq : (1 / 20 + ε') * (1 - δ) = 1 / 18 + ε₀ - γ := by dsimp [γ]; ring
    have hsplit2 : (x6 : ℝ) ^ ((1 / 20 + ε') * (1 - δ)) =
        (x6 : ℝ) ^ ((1 / 18 : ℝ) + ε₀) * (x6 : ℝ) ^ (-γ) := by
      rw [hγeq, Real.rpow_sub hX0, div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hX0) γ]
    have hinv2 : (x6 : ℝ) ^ (-γ) ≤ ((1 + Real.log (x6 : ℝ)) ^ A)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hX0) γ]
      exact inv_anti₀ hden h2
    have hfinal : ((exc x6 x7).card : ℝ) ≤
        C * (2 : ℝ) ^ (1 - δ) * (x7 : ℝ) / (1 + Real.log (x6 : ℝ)) ^ A := by
      have h1' : ((exc x6 x7).card : ℝ) ≤ C * (2 : ℝ) ^ (1 - δ) *
          ((x6 : ℝ) ^ ((1 / 18 : ℝ) + ε₀) * (x6 : ℝ) ^ (-γ)) := by
        calc ((exc x6 x7).card : ℝ) ≤ ((exc x6 H').card : ℝ) := by exact_mod_cast hmono
          _ ≤ C * (H' : ℝ) ^ (1 - δ) := hB'
          _ ≤ C * ((2 : ℝ) ^ (1 - δ) *
              (x6 : ℝ) ^ ((1 / 20 + ε') * (1 - δ))) :=
            mul_le_mul_of_nonneg_left hrpow (le_of_lt hC)
          _ = C * ((2 : ℝ) ^ (1 - δ) *
              ((x6 : ℝ) ^ ((1 / 18 : ℝ) + ε₀) * (x6 : ℝ) ^ (-γ))) := by rw [hsplit2]
          _ = C * (2 : ℝ) ^ (1 - δ) *
              ((x6 : ℝ) ^ ((1 / 18 : ℝ) + ε₀) * (x6 : ℝ) ^ (-γ)) := by ring
      have h2' : (x6 : ℝ) ^ ((1 / 18 : ℝ) + ε₀) * (x6 : ℝ) ^ (-γ) ≤
          (x7 : ℝ) * ((1 + Real.log (x6 : ℝ)) ^ A)⁻¹ := by
        calc (x6 : ℝ) ^ ((1 / 18 : ℝ) + ε₀) * (x6 : ℝ) ^ (-γ)
            ≤ (x7 : ℝ) * (x6 : ℝ) ^ (-γ) :=
              mul_le_mul_of_nonneg_right hlo₀ (Real.rpow_nonneg (le_of_lt hX0) _)
          _ ≤ (x7 : ℝ) * ((1 + Real.log (x6 : ℝ)) ^ A)⁻¹ :=
              mul_le_mul_of_nonneg_left hinv2 (le_of_lt hH0)
      calc ((exc x6 x7).card : ℝ)
          ≤ C * (2 : ℝ) ^ (1 - δ) *
            ((x6 : ℝ) ^ ((1 / 18 : ℝ) + ε₀) * (x6 : ℝ) ^ (-γ)) := h1'
        _ ≤ C * (2 : ℝ) ^ (1 - δ) * ((x7 : ℝ) * ((1 + Real.log (x6 : ℝ)) ^ A)⁻¹) :=
            mul_le_mul_of_nonneg_left h2' (by positivity)
        _ = C * (2 : ℝ) ^ (1 - δ) * (x7 : ℝ) / (1 + Real.log (x6 : ℝ)) ^ A := by
            rw [div_eq_mul_inv]; ring
    have hK : C * (2 : ℝ) ^ (1 - δ) ≤ max C (C * (2 : ℝ) ^ (1 - δ)) := le_max_right _ _
    calc ((exc x6 x7).card : ℝ) ≤ C * (2 : ℝ) ^ (1 - δ) * (x7 : ℝ) /
          (1 + Real.log (x6 : ℝ)) ^ A := hfinal
      _ ≤ max C (C * (2 : ℝ) ^ (1 - δ)) * (x7 : ℝ) / (1 + Real.log (x6 : ℝ)) ^ A := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hden)
          exact mul_le_mul_of_nonneg_right hK (le_of_lt hH0)


end Conjectures.Cuts.Task7040f8f9bc8b4842b0bc0c5b_aux

theorem Conjectures.Cuts.Task7040f8f9bc8b4842b0bc0c5b :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((1 / 18 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x7 : ℝ) ^ (2 : ℕ) ≤ (↑x6 : ℝ) → (↑{x12 : ℕ | x12 ∈ (↑(Finset.Icc (x6 - x7) x6) : Set ℕ) ∧ Even x12 ∧ ¬∃ (x13 : ℕ) (x14 : ℕ), Nat.Prime x13 ∧ Nat.Prime x14 ∧ x13 + x14 = x12}.ncard : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3 :=
  Conjectures.Cuts.Task7040f8f9bc8b4842b0bc0c5b_aux.cut_of_powExcLow
    Conjectures.Cuts.Task7040f8f9bc8b4842b0bc0c5b_aux.powExcLow
