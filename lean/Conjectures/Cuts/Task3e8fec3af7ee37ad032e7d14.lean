import Mathlib
import Main
import Conjectures.Goldbach.ArcMajorFloor
import Conjectures.Goldbach.EstermannAlmostAllPolylog
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.GrhWindowsMajorPhase
import Conjectures.Goldbach.RhShortIntervalLarge

/- Apache-2.0.
For a row with fixed leading digits, use prime intervals of lengths H and
2H-1 with the first prime at most 2H. The unweighted convolution has H
representations on the row. Major arcs approximate both prime sums for the
good rows. The short prime sum suffices on the other arcs. The digital
moment bounds the exceptional suffixes. Thickening bad row starts makes
the character variance applicable even to a thin set of leading digits.
The local commit message records the verified source modules used here. -/

section
/- Use the complex topology and domain supplied by the locked Mathlib. -/
local instance unbalancedComplexRing : IsTopologicalRing ℂ :=
  NonUnitalSeminormedRing.toIsTopologicalRing
local instance unbalancedComplexAddition : ContinuousAdd ℂ :=
  IsTopologicalAddGroup.toContinuousAdd
local instance unbalancedComplexPolish : PolishSpace ℂ where
  toSecondCountableTopology := secondCountable_of_proper
  toIsCompletelyMetrizableSpace := MetricSpace.toIsCompletelyMetrizableSpace
local instance unbalancedComplexDomain : IsDomain ℂ := Field.isDomain

section
namespace GoldbachDigitRows
open Finset
open scoped Classical BigOperators

noncomputable def box (b k : ℕ) (D : Finset ℕ) : Finset ℕ :=
  (range (b ^ k)).filter (fun n => ∀ i < k, (n / b ^ i) % b ∈ D)

def suffixLength (k : ℕ) := k / 2 - 2

def rowWidth (b k : ℕ) := b ^ suffixLength k

noncomputable def row (S : Finset ℕ) (H a : ℕ) :=
  S.filter (fun n => n / H = a)

private theorem low_digit {b i j : ℕ} (hi : i < j) (n : ℕ) :
    n % b ^ j / b ^ i % b = n / b ^ i % b := by
  have hp : b ^ j = b ^ i * b ^ (j-i) := by
    rw [← pow_add, Nat.add_sub_of_le hi.le]
  rw [hp, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self b (by omega : j-i ≠ 0))]

theorem split_mem {b k j n : ℕ} {D : Finset ℕ} (hb : 0 < b) (hj : j ≤ k) :
    n ∈ box b k D ↔ n % b ^ j ∈ box b j D ∧ n / b ^ j ∈ box b (k-j) D := by
  have hp : b ^ k = b ^ j * b ^ (k-j) := by rw [← pow_add, Nat.add_sub_of_le hj]
  simp only [box, mem_filter, mem_range]
  constructor
  · rintro ⟨hn, hd⟩
    refine ⟨⟨Nat.mod_lt _ (pow_pos hb _),fun i hi => ?_⟩,⟨?_,fun i hi => ?_⟩⟩
    · rw [low_digit hi]
      exact hd i (by omega)
    · rw [Nat.div_lt_iff_lt_mul (pow_pos hb _), Nat.mul_comm, ← hp]
      exact hn
    · rw [Nat.div_div_eq_div_mul, ← pow_add]
      exact hd (j+i) (by omega)
  · rintro ⟨⟨_,hlo⟩, ⟨hhi, hhid⟩⟩
    refine ⟨?_,fun i hi => ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (pow_pos hb _),Nat.mul_comm,← hp] at hhi
      exact hhi
    · by_cases h : i < j
      · rw [← low_digit h]
        exact hlo i h
      · have := hhid (i-j) (by omega)
        rwa [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le (by omega : j ≤ i)] at this

theorem card_box {b k : ℕ} {D : Finset ℕ} (hb : 0 < b) (hD : D ⊆ range b) :
    (box b k D).card = D.card ^ k := by
  have hone : box b 1 D = D := by
    ext n
    constructor
    · intro hn
      obtain ⟨hl,h⟩ := mem_filter.mp hn
      have hx : n < b := by simpa using mem_range.mp hl
      simpa [Nat.mod_eq_of_lt hx] using h 0 (by decide)
    · intro hn
      have hx := mem_range.mp (hD hn)
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (by simpa),fun i hi => ?_⟩
      have : i = 0 := by omega
      simpa [this,Nat.mod_eq_of_lt hx] using hn
  induction k with
  | zero =>
    have : box b 0 D = {0} := by ext; simp [box]
    simp [this]
  | succ k ih =>
    have bij : (box b (k+1) D).card = ((box b k D) ×ˢ D).card := by
      apply le_antisymm
      · apply card_le_card_of_injOn (fun n : ℕ => (n % b ^ k, n / b ^ k))
        · intro n hn
          obtain ⟨hr,hq⟩ := (split_mem hb (Nat.le_succ k)).mp hn
          exact mem_product.mpr ⟨hr, by simpa [hone] using hq⟩
        · intro n _ m _ h
          have hr := congrArg Prod.fst h
          have hq := congrArg Prod.snd h
          dsimp at hr hq
          rw [← Nat.mod_add_div n (b ^ k),hr,hq,Nat.mod_add_div]
      · apply card_le_card_of_injOn (fun p : ℕ × ℕ => p.1 + p.2 * b ^ k)
        · rintro ⟨n,d⟩ hp
          obtain ⟨hn,hd⟩ := mem_product.mp hp
          have hl := mem_range.mp (mem_filter.mp hn).1
          apply (split_mem hb (Nat.le_succ k)).mpr
          simpa [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hl,
            Nat.add_mul_div_right _ _ (pow_pos hb k),Nat.div_eq_of_lt hl,hone] using And.intro hn hd
        · rintro ⟨n,d⟩ h₁ ⟨m,e⟩ h₂ heq
          have hn := mem_range.mp (mem_filter.mp (mem_product.mp h₁).1).1
          have hm := mem_range.mp (mem_filter.mp (mem_product.mp h₂).1).1
          apply Prod.ext
          · have h := congrArg (· % b ^ k) heq
            simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm] using h
          · have h := congrArg (· / b ^ k) heq
            simpa [Nat.add_mul_div_right _ _ (pow_pos hb k),Nat.div_eq_of_lt hn,Nat.div_eq_of_lt hm] using h
    rw [bij,card_product,ih,pow_succ]

theorem row_trivial {b k j : ℕ} {D S : Finset ℕ} (hb : 0 < b) (hD : D ⊆ range b)
    (hj : j ≤ k) (hs : S ⊆ box b k D) (a : ℕ) :
    (row S (b ^ j) a).card ≤ D.card ^ j := by
  rw [← card_box hb hD]
  apply card_le_card_of_injOn (fun n => n % b ^ j)
  · intro n hn
    exact ((split_mem hb hj).mp (hs (mem_filter.mp hn).1)).1
  · intro n hn m hm hr
    have hnq := (mem_filter.mp hn).2
    have hmq := (mem_filter.mp hm).2
    dsimp at hr hnq hmq
    rw [← Nat.mod_add_div n (b ^ j), hr, hnq, ← hmq, Nat.mod_add_div]

theorem count_rows {b k j : ℕ} {D S : Finset ℕ} (hb : 0 < b) (hD : D ⊆ range b)
    (hj : j ≤ k) (hs : S ⊆ box b k D) (B : Finset ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hrow : ∀ a ∈ box b (k-j) D, a ∉ B → ((row S (b ^ j) a).card : ℝ) ≤ A) :
    (S.card : ℝ) ≤ (D.card : ℝ) ^ (k-j) * A + B.card * (D.card : ℝ) ^ j := by
  let T := box b (k-j) D
  have hmap : (S : Set ℕ).MapsTo (fun n => n / b ^ j) T :=
    fun n hn => ((split_mem hb hj).mp (hs hn)).2
  have hcount : S.card = ∑ a ∈ T, (row S (b ^ j) a).card := card_eq_sum_card_fiberwise hmap
  have hr (a : ℕ) (ha : a ∈ T) :
      ((row S (b ^ j) a).card : ℝ) ≤ A + (if a ∈ B then (D.card : ℝ) ^ j else 0) := by
    split_ifs with h
    · have hv : ((row S (b ^ j) a).card : ℝ) ≤ (D.card : ℝ) ^ j := by exact_mod_cast row_trivial hb hD hj hs a
      linarith
    · simpa using hrow a ha h
  rw [hcount, Nat.cast_sum]
  calc
    _ ≤ ∑ a ∈ T, (A + (if a ∈ B then (D.card : ℝ) ^ j else 0)) := sum_le_sum hr
    _ = (T.card : ℝ) * A + ((T.filter (· ∈ B)).card : ℝ) * (D.card : ℝ) ^ j := by
      rw [sum_add_distrib, ← sum_filter]
      simp
    _ ≤ _ := by
      have hsub : T.filter (· ∈ B) ⊆ B := fun n hn => (mem_filter.mp hn).2
      have hcard : ((T.filter (· ∈ B)).card : ℝ) ≤ B.card := by exact_mod_cast card_le_card hsub
      rw [show T.card = D.card ^ (k-j) from card_box hb hD, Nat.cast_pow]
      gcongr

noncomputable def badPrefixExponent (b d : ℕ) : ℝ := Real.log d / (4 * Real.log b)

theorem badPrefixExponent_pos {b d : ℕ} (hb : 2 ≤ b) (hd : 2 ≤ d) :
    0 < badPrefixExponent b d := by
  have hbr : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hdr : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  exact div_pos (Real.log_pos hdr) (mul_pos (by norm_num) (Real.log_pos hbr))

theorem scale_conversion {b d : ℕ} (hb : 2 ≤ b) (hd : 2 ≤ d) (k : ℕ) :
    ((b : ℝ) ^ k) ^ badPrefixExponent b d = (d : ℝ) ^ ((k : ℝ) / 4) := by
  have hbr : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hdr : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  rw [← Real.rpow_natCast_mul (by positivity),Real.rpow_def_of_pos (by positivity),
      Real.rpow_def_of_pos (by positivity)]
  congr 1
  unfold badPrefixExponent
  field_simp [(Real.log_pos hbr).ne']

theorem row_exponents {d k : ℕ} (hd : 2 ≤ d) (hk : 10 ≤ k)
    {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) :
    (d : ℝ) ^ (k - suffixLength k) * ((d : ℝ) ^ suffixLength k) ^ (1-γ)
      ≤ ((d : ℝ) ^ k) ^ (1-γ/4) ∧
    (d : ℝ) ^ ((k : ℝ)/4) * (d : ℝ) ^ suffixLength k
      ≤ ((d : ℝ) ^ k) ^ (1-γ/4) := by
  let j := suffixLength k
  have hjₗ : k ≤ 4*j := by dsimp [j,suffixLength]; omega
  have hjᵤ : 2*j ≤ k := by dsimp [j,suffixLength]; omega
  have hj : j ≤ k := by omega
  have hₗ : (k : ℝ) ≤ 4*(j : ℝ) := by exact_mod_cast hjₗ
  have hᵤ : 2*(j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjᵤ
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hdp : (0 : ℝ) < d := by linarith
  change (d : ℝ) ^ (k-j) * ((d : ℝ) ^ j) ^ (1-γ) ≤ _ ∧
    (d : ℝ) ^ ((k : ℝ)/4) * (d : ℝ) ^ j ≤ _
  rw [← Real.rpow_natCast_mul hdp.le, ← Real.rpow_natCast_mul hdp.le,
    ← Real.rpow_natCast _ (k-j), ← Real.rpow_add hdp, Nat.cast_sub hj,
    ← Real.rpow_natCast _ j, ← Real.rpow_add hdp]
  constructor
  · apply Real.rpow_le_rpow_of_exponent_le hd1
    nlinarith [mul_nonneg (sub_nonneg.mpr hₗ) hγ.le]
  · apply Real.rpow_le_rpow_of_exponent_le hd1
    nlinarith [mul_nonneg (show (0:ℝ) ≤ k by positivity) (sub_nonneg.mpr hγ₁)]

theorem bound_from_rows {b k : ℕ} {D S B : Finset ℕ} (hb : 2 ≤ b) (hD : D ⊆ range b)
    (hd : 2 ≤ D.card) (hk : 10 ≤ k) (hs : S ⊆ box b k D)
    {γ C K : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hrow : ∀ a ∈ box b (k-suffixLength k) D, a ∉ B →
      ((row S (rowWidth b k) a).card : ℝ) ≤ C * ((D.card : ℝ) ^ suffixLength k) ^ (1-γ))
    (hbad : (B.card : ℝ) ≤ K * ((b : ℝ) ^ k) ^ badPrefixExponent b D.card) :
    (S.card : ℝ) ≤ (C+K) * ((D.card : ℝ) ^ k) ^ (1-γ/4) := by
  have hj : suffixLength k ≤ k := by unfold suffixLength; omega
  have h := count_rows (by omega : 0 < b) hD hj hs B (by positivity) hrow
  rw [scale_conversion hb hd] at hbad
  obtain ⟨hg,hb'⟩ := row_exponents hd hk hγ hγ₁
  calc
    (S.card : ℝ) ≤ _ := h
    _ ≤ (D.card : ℝ) ^ (k-suffixLength k) * (C * ((D.card : ℝ) ^ suffixLength k) ^ (1-γ))
        + (K * (D.card : ℝ) ^ ((k : ℝ)/4)) * (D.card : ℝ) ^ suffixLength k := by gcongr
    _ = C * ((D.card : ℝ) ^ (k-suffixLength k) * ((D.card : ℝ) ^ suffixLength k) ^ (1-γ))
        + K * ((D.card : ℝ) ^ ((k : ℝ)/4) * (D.card : ℝ) ^ suffixLength k) := by ring
    _ ≤ _ := by rw [add_mul]; gcongr

theorem intrinsic_from_eventual_rows {b : ℕ} {D : Finset ℕ}
    (hb : 2 ≤ b) (hD : D ⊆ range b) (hd : 2 ≤ D.card)
    (U S : ℕ → Finset ℕ) (hS : ∀ k, S k ⊆ U k) (hU : ∀ k, U k ⊆ box b k D)
    (hgeom : ∀ k, (U k).card ≤ 1 ∨ D.card ^ k ≤ D.card * (U k).card)
    {γ C K : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (k₀ : ℕ) (hrows : ∀ k ≥ k₀, ∃ B : Finset ℕ,
      (∀ a ∈ box b (k-suffixLength k) D, a ∉ B →
      ((row (S k) (rowWidth b k) a).card : ℝ) ≤ C * ((D.card : ℝ) ^ suffixLength k) ^ (1-γ)) ∧
      (B.card : ℝ) ≤ K * ((b : ℝ) ^ k) ^ badPrefixExponent b D.card) :
    ∃ M : ℝ, 0 < M ∧ ∀ k, ((S k).card : ℝ) ≤
      M * (1 + ((U k).card : ℝ)) ^ (1-γ/4) := by
  let k₁ := max 10 k₀
  let M : ℝ := (D.card : ℝ) ^ k₁ + 1 + (C + K) * D.card
  have hd₁ : (1 : ℝ) ≤ D.card := by exact_mod_cast (show 1 ≤ D.card by omega)
  have hc₀ : 0 ≤ (C+K) * (D.card : ℝ) := by positivity
  have hc₁ : 0 ≤ (D.card : ℝ) ^ k₁ := by positivity
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hpow : 0 ≤ 1-γ/4 := by linarith
  refine ⟨M, by linarith, fun k => ?_⟩
  have hU₀ : (0:ℝ) ≤ (U k).card := Nat.cast_nonneg _
  have hbase : 1 ≤ (1 + ((U k).card : ℝ)) ^ (1-γ/4) := Real.one_le_rpow (by linarith) hpow
  have hMle : M ≤ M * (1 + ((U k).card : ℝ)) ^ (1-γ/4) :=
    le_mul_of_one_le_right (by linarith) hbase
  have hsbox := (hS k).trans (hU k)
  by_cases hk : k₁ ≤ k
  · rcases hgeom k with hone | hlarge
    · have hs : ((S k).card : ℝ) ≤ 1 := by exact_mod_cast (card_le_card (hS k)).trans hone
      exact hs.trans (hM.trans hMle)
    · obtain ⟨B, hrow, hbad⟩ := hrows k ((le_max_right _ _).trans hk)
      have hbound := bound_from_rows hb hD hd ((le_max_left _ _).trans hk) hsbox hγ hγ₁ hC hK hrow hbad
      have hcomp : (D.card : ℝ) ^ k ≤ D.card * ((U k).card : ℝ) := by exact_mod_cast hlarge
      have harg : (D.card : ℝ) ^ k ≤ D.card * (1 + ((U k).card : ℝ)) := by nlinarith
      have hscale : (D.card : ℝ) ^ (1-γ/4) ≤ D.card := Real.rpow_le_self_of_one_le hd₁ (by linarith)
      calc
        _ ≤ _ := hbound
        _ ≤ (C+K) * ((D.card : ℝ) * (1+((U k).card : ℝ))) ^ (1-γ/4) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) harg hpow) (by positivity)
        _ = (C+K) * (D.card : ℝ) ^ (1-γ/4) * (1+((U k).card : ℝ)) ^ (1-γ/4) := by
          rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]
        _ ≤ M * (1+((U k).card : ℝ)) ^ (1-γ/4) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply (mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ C+K)).trans
          dsimp [M]
          linarith
  · have hcard : (S k).card ≤ D.card ^ k := (card_le_card hsbox).trans_eq (card_box (by omega) hD)
    have hmono : D.card ^ k ≤ D.card ^ k₁ := Nat.pow_le_pow_right (by omega) (by omega)
    have hc : ((S k).card : ℝ) ≤ (D.card : ℝ) ^ k₁ := by exact_mod_cast hcard.trans hmono
    apply hc.trans (le_trans _ hMle)
    dsimp [M]
    linarith

noncomputable def upperBox (b k : ℕ) (D : Finset ℕ) : Finset ℕ :=
  (Ico (b ^ k / 2) (b ^ k)).filter (fun n => ∀ i < k, n / b ^ i % b ∈ D)

theorem upperBox_sub {b k : ℕ} {D : Finset ℕ} : upperBox b k D ⊆ box b k D := by
  intro n hn
  obtain ⟨hI,hd⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp hI).2,hd⟩

theorem upperBox_geometry {b : ℕ} {D : Finset ℕ} (hb : 2 ≤ b) (hD : D ⊆ range b)
    (k : ℕ) : (upperBox b k D).card ≤ 1 ∨ D.card ^ k ≤ D.card * (upperBox b k D).card := by
  have hb₀ : 0 < b := by omega
  have hone : box b 1 D = D := by
    ext n
    constructor
    · intro hn
      obtain ⟨hl,h⟩ := mem_filter.mp hn
      have hx : n < b := by simpa using mem_range.mp hl
      simpa [Nat.mod_eq_of_lt hx] using h 0 (by decide)
    · intro hn
      have hx := mem_range.mp (hD hn)
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (by simpa),fun i hi => ?_⟩
      have : i = 0 := by omega
      simpa [this,Nat.mod_eq_of_lt hx] using hn
  by_cases hbig : ∃ d ∈ D, b ≤ 2*d
  · obtain ⟨d,hd,hbig⟩ := hbig
    cases k with
    | zero =>
      left
      have : upperBox b 0 D = {0} := by ext n; simp [upperBox]
      simp [this]
    | succ k =>
      right
      have hcard : (box b k D).card ≤ (upperBox b (k+1) D).card := by
        apply card_le_card_of_injOn (fun n => n + d*b^k)
        · intro n hn
          have hlt := mem_range.mp (mem_filter.mp hn).1
          have hmem : n+d*b^k ∈ box b (k+1) D := by
            apply (split_mem hb₀ (Nat.le_succ k)).mpr
            simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt,
              Nat.add_mul_div_right _ _ (pow_pos hb₀ k), Nat.div_eq_of_lt hlt, hone] using And.intro hn hd
          obtain ⟨hr,hgo⟩ := mem_filter.mp hmem
          have hbound := Nat.mul_le_mul_right (b^k) hbig
          change n+d*b^k ∈ upperBox b (k+1) D
          apply mem_filter.mpr
          refine ⟨mem_Ico.mpr ⟨?_, mem_range.mp hr⟩,hgo⟩
          have he : b^(k+1) ≤ 2*(d*b^k) := by rw [pow_succ]; nlinarith
          omega
        · intro n _ m _ h
          exact Nat.add_right_cancel h
      rw [card_box hb₀ hD] at hcard
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ hcard
  · left
    have small : ∀ (t n : ℕ), n ∈ box b t D → 2*n < b^t := by
      intro t
      induction t with
      | zero =>
        intro n hn
        have h := mem_range.mp (mem_filter.mp hn).1
        simp only [pow_zero] at *
        omega
      | succ t ih =>
        intro n hn
        obtain ⟨hr,hq⟩ := (split_mem hb₀ (Nat.le_succ t)).mp hn
        have hl := ih _ hr
        have hmem : n/b^t ∈ D := by simpa [hone] using hq
        have hd : 2*(n/b^t) < b := by
          by_contra! he
          exact hbig ⟨_,hmem,he⟩
        have hm := Nat.mul_le_mul_right (b^t) (show 2*(n/b^t)+1 ≤ b by omega)
        have hs := Nat.mod_add_div n (b^t)
        rw [pow_succ]
        nlinarith
    suffices upperBox b k D ⊆ {b^k/2} by simpa using card_le_card this
    intro n hn
    have hbot := (mem_Ico.mp (mem_filter.mp hn).1).1
    have htop := small k n (upperBox_sub hn)
    exact mem_singleton.mpr (by omega)

noncomputable def upperExceptions (b k : ℕ) (D : Finset ℕ) : Finset ℕ :=
  (upperBox b k D).filter (fun n => Even n ∧ ¬∃ p ∈ range (n+1),
    Nat.Prime p ∧ Nat.Prime (n-p) ∧ p^2 ≤ n)

theorem frozen_from_rows
    (hrows : ∀ b : ℕ, 2 ≤ b → ∀ D ⊆ range b, 2 ≤ D.card →
      ∃ (γ C K : ℝ) (k₀ : ℕ), 0 < γ ∧ γ ≤ 1 ∧ 0 ≤ C ∧ 0 ≤ K ∧
      ∀ k ≥ k₀, ∃ B : Finset ℕ,
        (∀ a ∈ box b (k-suffixLength k) D, a ∉ B →
        ((row (upperExceptions b k D) (rowWidth b k) a).card : ℝ) ≤
          C * ((D.card : ℝ)^suffixLength k)^(1-γ)) ∧
        (B.card : ℝ) ≤ K * ((b : ℝ)^k)^badPrefixExponent b D.card) :
    ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → ∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ x6 < (1 : ℝ) ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), ↑{x9 ∈ {x9 ∈ Finset.Ico (x1 ^ x8 / (2 : ℕ)) (x1 ^ x8) | ∀ x10 < x8, x9 / x1 ^ x10 % x1 ∈ x3} | Even x9 ∧ ¬∃ x10 ∈ Finset.range (x9 + (1 : ℕ)), Nat.Prime x10 ∧ Nat.Prime (x9 - x10) ∧ x10 ^ (2 : ℕ) ≤ x9}.card ≤ x7 * ((1 : ℝ) + ↑{x9 ∈ Finset.Ico (x1 ^ x8 / (2 : ℕ)) (x1 ^ x8) | ∀ x10 < x8, x9 / x1 ^ x10 % x1 ∈ x3}.card) ^ ((1 : ℝ) - x6) := by
  intro b hb D hD hd
  obtain ⟨γ,C,K,k₀,hγ,hγ₁,hC,hK,hrows'⟩ := hrows b hb D hD hd
  obtain ⟨M,hM,hbound⟩ := intrinsic_from_eventual_rows hb hD hd
    (fun k => upperBox b k D) (fun k => upperExceptions b k D)
    (fun _ => filter_subset _ _) (fun _ => upperBox_sub) (upperBox_geometry hb hD)
    hγ hγ₁ hC hK k₀ hrows'
  refine ⟨γ/4,M,by positivity,by linarith,hM,fun k => ?_⟩
  specialize hbound k
  unfold upperExceptions upperBox at hbound
  convert! hbound using 1 <;> congr!

end GoldbachDigitRows
end

section
/- Apache-2.0. Digital word decomposition, signed moments and the row test
are from the verified DigitalCentralRepresentations module. The analytic
argument there treats central pairs; the row test applies to other windows. -/
namespace UnbalancedDigital
noncomputable section
open scoped Classical

noncomputable def digitBox (b : ℕ) (D : Finset ℕ) (k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (b^k)).filter (fun n : ℕ => ∀ i < k, (n / b^i) % b ∈ D)

theorem mem_digitBox {b k n : ℕ} {D : Finset ℕ} :
    n ∈ digitBox b D k ↔ n < b^k ∧ ∀ i < k, (n / b^i) % b ∈ D := by
  classical
  simp only [digitBox, Finset.mem_filter, Finset.mem_range]

theorem mem_digitBox_succ {b k n : ℕ} {D : Finset ℕ} (hb : 0 < b) :
    n ∈ digitBox b D (k+1) ↔ n / b ∈ digitBox b D k ∧ n % b ∈ D := by
  rw [mem_digitBox, mem_digitBox, Nat.div_lt_iff_lt_mul hb, pow_succ]
  constructor
  · rintro ⟨hn,hd⟩
    refine ⟨⟨hn, fun i hi => ?_⟩, by simpa using hd 0 (by omega)⟩
    simpa only [Nat.div_div_eq_div_mul, pow_succ'] using hd (i+1) (by omega)
  · rintro ⟨⟨hn,hd⟩,h0⟩
    refine ⟨hn, fun i hi => ?_⟩
    cases i with
    | zero => simpa using h0
    | succ i => simpa only [pow_succ', Nat.div_div_eq_div_mul] using hd i (by omega)

theorem digitBox_card (b : ℕ) (D : Finset ℕ) (hb : 0 < b)
    (hD : D ⊆ Finset.range b) (k : ℕ) : (digitBox b D k).card = D.card^k := by
  classical
  induction k with
  | zero => simp [digitBox]
  | succ k ih =>
    let splitDigit := fun n : ℕ => (n/b, n % b)
    let joinDigit := fun z : ℕ × ℕ => z.2 + b*z.1
    have recover (z : ℕ × ℕ) (hd : z.2 ∈ D) : splitDigit (joinDigit z) = z := by
      have hlt := Finset.mem_range.mp (hD hd)
      apply Prod.ext
      · simp [splitDigit, joinDigit, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hlt]
      · simp [splitDigit, joinDigit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    calc
      _ = ((digitBox b D k) ×ˢ D).card := by
        apply Finset.card_nbij' splitDigit joinDigit
        · intro n hn
          exact Finset.mem_product.mpr ((mem_digitBox_succ hb).mp hn)
        · intro z hz
          have hr := recover z (Finset.mem_product.mp hz).2
          apply (mem_digitBox_succ hb).mpr
          exact Finset.mem_product.mp (show splitDigit (joinDigit z) ∈ (digitBox b D k) ×ˢ D by rwa [hr])
        · intro n _
          exact Nat.mod_add_div n b
        · intro z hz
          exact recover z (Finset.mem_product.mp hz).2
      _ = _ := by rw [Finset.card_product, ih, pow_succ]

theorem append_digit_block {b : ℕ} (D : Finset ℕ) (hb : 0 < b)
    (u h k s : ℕ) (hs : s < b^k) :
    u*b^k + s ∈ digitBox b D (k+h) ↔ s ∈ digitBox b D k ∧ u ∈ digitBox b D h := by
  induction k generalizing s with
  | zero =>
    have hzero : s = 0 := by simpa using hs
    simp [hzero, digitBox]
  | succ k ih =>
    have he : u*b^(k+1) + s = s + b*(u*b^k) := by rw [pow_succ]; ring
    have hdiv : (u*b^(k+1) + s)/b = u*b^k + s/b := by
      rw [he, Nat.add_mul_div_left _ _ hb, Nat.add_comm]
    have hmod : (u*b^(k+1) + s) % b = s % b := by simp [he, Nat.add_mul_mod_self_left]
    have hsmall : s/b < b^k := (Nat.div_lt_iff_lt_mul hb).mpr (by simpa only [pow_succ] using hs)
    rw [show k+1+h = (k+h)+1 by omega, mem_digitBox_succ hb, hdiv, hmod, ih _ hsmall,
      mem_digitBox_succ hb]
    tauto

theorem high_digits_mem {b j h n : ℕ} {D : Finset ℕ} (hb : 0 < b)
    (hn : n ∈ digitBox b D (j+h)) : n / b^j ∈ digitBox b D h := by
  obtain ⟨hsize, hd⟩ := mem_digitBox.mp hn
  refine mem_digitBox.mpr ⟨(Nat.div_lt_iff_lt_mul (pow_pos hb j)).mpr ?_, fun i hi => ?_⟩
  · simpa [pow_add, Nat.mul_comm] using hsize
  · simpa only [Nat.div_div_eq_div_mul, pow_add] using hd (j+i) (by omega)

theorem low_digits_mem {b i h n : ℕ} {D : Finset ℕ} (hb : 0 < b)
    (hn : n ∈ digitBox b D (i+h)) : n % b^i ∈ digitBox b D i := by
  have he : n / b^i * b^i + n % b^i = n := by rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  exact ((append_digit_block D hb (n/b^i) h i _ (Nat.mod_lt _ (pow_pos hb i))).mp (by rw [he]; exact hn)).1

theorem digit_block_sum (b j h : ℕ) (D : Finset ℕ) (hb : 0 < b) (F : ℕ → ℕ → ℕ) :
    ∑ n ∈ digitBox b D (j+h), F (n/b^j) (n % b^j) =
      ∑ a ∈ digitBox b D h, ∑ z ∈ digitBox b D j, F a z := by
  let L := b^j
  have hL : 0 < L := pow_pos hb _
  rw [← Finset.sum_product']
  apply Finset.sum_nbij' (fun n => (n/L,n % L)) (fun r : ℕ × ℕ => r.1*L+r.2)
  · intro n hn
    exact Finset.mem_product.mpr ⟨high_digits_mem hb hn,low_digits_mem hb hn⟩
  · rintro ⟨a,z⟩ hz
    obtain ⟨ha,hl⟩ := Finset.mem_product.mp hz
    exact (append_digit_block D hb a h j z (mem_digitBox.mp hl).1).mpr ⟨hl,ha⟩
  · intro n _; dsimp; rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  · rintro ⟨a,z⟩ hz
    have hlt : z < L := (mem_digitBox.mp (Finset.mem_product.mp hz).2).1
    apply Prod.ext
    · change (a*L+z)/L = a
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ hL,Nat.div_eq_of_lt hlt,zero_add]
    · change (a*L+z) % L = z
      simp [Nat.add_comm, Nat.mod_eq_of_lt hlt]
  · intro n _; rfl

theorem digit_filter_rows (b l h : ℕ) (D : Finset ℕ) (hb : 0 < b) (F : ℕ → Prop) :
    ((digitBox b D (l+h)).filter F).card =
      ∑ a ∈ digitBox b D h, ((digitBox b D l).filter fun z => F (a*b^l+z)).card := by
  classical
  simp_rw [Finset.card_filter]
  have hh (n : ℕ) : n/b^l*b^l+n % b^l = n := by rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  simpa only [hh] using digit_block_sum b l h D hb (fun a z => if F (a*b^l+z) then 1 else 0)

/-! ## Fourier orthogonality and collisions of digit words -/

noncomputable def phase (z : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * (z : ℂ) * (x : ℂ) * Complex.I)

theorem phase_add (z w : ℤ) (x : ℝ) :
    phase (z+w) x = phase z x * phase w x := by
  unfold phase
  push_cast
  rw [← Complex.exp_add]
  congr 1
  ring

theorem phase_neg (z : ℤ) (x : ℝ) :
    phase (-z) x = star (phase z x) := by
  unfold phase
  rw [Complex.star_def, ← Complex.exp_conj]
  have htwo : (starRingEnd ℂ) (2 : ℂ) = 2 := map_natCast (starRingEnd ℂ) 2
  simp [htwo]

theorem phase_prod {ι : Type*} (I : Finset ι) (a : ι → ℤ) (x : ℝ) :
    (∏ i ∈ I, phase (a i) x) = phase (∑ i ∈ I, a i) x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [phase]
  | insert i I hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, phase_add]

theorem continuous_phase (z : ℤ) : Continuous (phase z) := by
  unfold phase
  fun_prop

theorem phase_integral (z : ℤ) :
    (∫ x in (0 : ℝ)..1, phase z x) = if z = 0 then 1 else 0 := by
  by_cases hz : z = 0
  · subst z
    simp [phase]
  · let c : ℂ := 2 * Real.pi * (z : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      dsimp [c]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (Int.cast_ne_zero.mpr hz)) Complex.I_ne_zero
    have hc' : c = (z : ℂ) * (2 * Real.pi * Complex.I) := by dsimp [c]; ring
    simp only [phase, ite_eq_right hz, show ∀ x : ℝ,
      2 * (Real.pi : ℂ) * (z : ℂ) * (x : ℂ) * Complex.I = c * (x : ℂ) by
        intro x; dsimp [c]; ring]
    rw [integral_exp_mul_complex hc]
    simp [hc', Complex.exp_int_mul_two_pi_mul_I]

noncomputable def weightedFourier {ι : Type*} [Fintype ι]
    (a : ι → ℤ) (f : ι → ℝ) (x : ℝ) : ℂ :=
  ∑ i, (f i : ℂ) * phase (a i) x

theorem weightedFourier_pow {ι : Type*} [Fintype ι]
    (a : ι → ℤ) (f : ι → ℝ) (s : ℕ) (x : ℝ) :
    weightedFourier a f x ^ s = ∑ p : Fin s → ι,
      ((∏ j, f (p j) : ℝ) : ℂ) * phase (∑ j, a (p j)) x := by
  classical
  unfold weightedFourier
  rw [Fintype.sum_pow]
  simp only [Finset.prod_mul_distrib, phase_prod, Complex.ofReal_prod]

theorem weightedFourier_conj {ι : Type*} [Fintype ι]
    (a : ι → ℤ) (f : ι → ℝ) (x : ℝ) :
    star (weightedFourier a f x) = weightedFourier (fun i => -a i) f x := by
  unfold weightedFourier
  rw [star_sum]
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, phase_neg]

theorem weightedFourier_even_moment {ι : Type*} [Fintype ι]
    (a : ι → ℤ) (f : ι → ℝ) (s : ℕ) :
    (∫ x in (0 : ℝ)..1, ‖weightedFourier a f x‖^(2*s)) =
      ∑ p : Fin s → ι, ∑ q : Fin s → ι,
        if (∑ j, a (p j)) = (∑ j, a (q j)) then
          (∏ j, f (p j)) * (∏ j, f (q j)) else 0 := by
  classical
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, ← intervalIntegral.integral_ofReal]
  have hexpand (x : ℝ) :
      ((‖weightedFourier a f x‖^(2*s) : ℝ) : ℂ) =
        ∑ p : Fin s → ι, ∑ q : Fin s → ι,
          (((∏ j, f (p j)) * (∏ j, f (q j)) : ℝ) : ℂ) *
            phase ((∑ j, a (p j)) - (∑ j, a (q j))) x := by
    simp only [pow_mul, Complex.ofReal_pow]
    rw [← Complex.mul_conj', mul_pow, ← Complex.star_def, weightedFourier_conj,
      weightedFourier_pow, weightedFourier_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [Complex.ofReal_mul, sub_eq_add_neg, phase_add, Finset.sum_neg_distrib]
    ring
  simp_rw [hexpand]
  have hterm (p q : Fin s → ι) :
      Continuous (fun x => (((∏ j, f (p j)) * (∏ j, f (q j)) : ℝ) : ℂ) *
        phase ((∑ j, a (p j)) - (∑ j, a (q j))) x) :=
    continuous_const.mul (continuous_phase _)
  rw [intervalIntegral.integral_finsetSum (fun p _ =>
    (continuous_finsetSum _ (fun q _ => hterm p q)).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro p _
  rw [Complex.ofReal_sum, intervalIntegral.integral_finsetSum
    (fun q _ => (hterm p q).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro q _
  rw [intervalIntegral.integral_const_mul, phase_integral]
  by_cases h : (∑ j, a (p j)) = (∑ j, a (q j)) <;> simp [sub_eq_zero, h]

theorem signed_even_moment_le {ι : Type*} [Fintype ι]
    (a : ι → ℤ) (f : ι → ℝ) (hf : ∀ i, |f i| ≤ 1) (s : ℕ) :
    (∫ x in (0 : ℝ)..1, ‖weightedFourier a f x‖^(2*s)) ≤
    (∫ x in (0 : ℝ)..1, ‖weightedFourier a (fun _ => 1) x‖^(2*s)) := by
  rw [weightedFourier_even_moment, weightedFourier_even_moment]
  apply Finset.sum_le_sum
  intro p _
  apply Finset.sum_le_sum
  intro q _
  split_ifs
  · simp only [Finset.prod_const_one, mul_one]
    calc
      _ ≤ |(∏ j, f (p j)) * (∏ j, f (q j))| := le_abs_self _
      _ = (∏ j, |f (p j)|) * (∏ j, |f (q j)|) := by
        simp only [abs_mul, Finset.abs_prod]
      _ ≤ 1 * 1 := mul_le_mul
        (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hf (p i)))
        (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hf (q i)))
        (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) zero_le_one
      _ = 1 := one_mul 1
  · rfl

theorem digit_collision_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℤ)
    (b : ℕ) (D : Finset ℕ) (hb : 0 < b) (L : ℕ)
    (hL : ∀ r : ℤ, ((Fintype.piFinset (fun _ : ι => D)).filter
      (fun p => (∑ i, a i * (p i : ℤ)) % (b : ℤ) = r)).card ≤ L)
    (k : ℕ) (z : ℤ) :
    ((Fintype.piFinset (fun _ : ι => digitBox b D k)).filter
      (fun p => (∑ i, a i * (p i : ℤ)) = z)).card ≤ L^k := by
  classical
  let value (p : ι → ℕ) : ℤ := ∑ i, a i * (p i : ℤ)
  let tuples (k : ℕ) := Fintype.piFinset (fun _ : ι => digitBox b D k)
  change ((tuples k).filter (fun p => value p = z)).card ≤ L^k
  induction k generalizing z with
  | zero =>
    have hsub : (tuples 0).filter (fun p => value p = z) ⊆ {fun _ : ι => (0 : ℕ)} := by
      intro p hp
      apply Finset.mem_singleton.mpr
      funext i
      have hi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hp).1 i
      simpa [digitBox] using hi
    simpa using Finset.card_le_card hsub
  | succ k ih =>
    let low := (Fintype.piFinset (fun _ : ι => D)).filter
      (fun p => value p % (b : ℤ) = z % (b : ℤ))
    let high (lo : ι → ℕ) := (tuples k).filter
      (fun p => value p = (z - value lo) / (b : ℤ))
    let fiber (lo : ι → ℕ) := (high lo).image (fun hi => (lo, hi))
    have hsplit : ((tuples (k+1)).filter (fun p => value p = z)).card ≤
        (low.biUnion fiber).card := by
      apply Finset.card_le_card_of_injOn
        (fun p : ι → ℕ => ((fun i => p i % b), (fun i => p i / b)))
      · intro p hp
        obtain ⟨hp, hpz⟩ := Finset.mem_filter.mp hp
        let lo := fun i => p i % b
        let hi := fun i => p i / b
        have hd (i : ι) := (mem_digitBox_succ hb).mp (Fintype.mem_piFinset.mp hp i)
        have hv : value lo + (b : ℤ) * value hi = z := by
          rw [← hpz]
          dsimp [value]
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          have hdiv : ((lo i : ℕ) : ℤ) + (b : ℤ) * (hi i : ℤ) = p i := by
            exact_mod_cast Nat.mod_add_div (p i) b
          linear_combination a i * hdiv
        have hlow : lo ∈ low := by
          apply Finset.mem_filter.mpr
          refine ⟨Fintype.mem_piFinset.mpr (fun i => (hd i).2), ?_⟩
          simpa [Int.add_emod] using congrArg (fun x : ℤ => x % (b : ℤ)) hv
        have hhigh : hi ∈ high lo := by
          apply Finset.mem_filter.mpr
          refine ⟨Fintype.mem_piFinset.mpr (fun i => (hd i).1), ?_⟩
          rw [show z - value lo = (b : ℤ) * value hi by linarith only [hv]]
          rw [Int.mul_comm, Int.mul_ediv_cancel _ (by exact_mod_cast (Nat.ne_of_gt hb))]
        exact Finset.mem_biUnion.mpr ⟨lo, hlow, Finset.mem_image_of_mem _ hhigh⟩
      · intro p _ q _ hpq
        funext i
        calc
          p i = p i % b + b * (p i / b) := (Nat.mod_add_div (p i) b).symm
          _ = q i % b + b * (q i / b) := congrArg₂ (fun x y : ℕ => x + b*y)
            (congrFun (congrArg Prod.fst hpq) i) (congrFun (congrArg Prod.snd hpq) i)
          _ = q i := Nat.mod_add_div (q i) b
    calc
      _ ≤ (low.biUnion fiber).card := hsplit
      _ ≤ ∑ lo ∈ low, (fiber lo).card := Finset.card_biUnion_le
      _ ≤ ∑ _lo ∈ low, L^k := Finset.sum_le_sum (fun lo _ =>
        Finset.card_image_le.trans (ih _))
      _ = low.card * L^k := by simp
      _ ≤ L^(k+1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ (hL _)

theorem digital_signed_moment (b : ℕ) (D : Finset ℕ) (hb : 0 < b)
    (k s L : ℕ)
    (hL : ∀ r : ℤ, ((Fintype.piFinset (fun _ : Fin s ⊕ Fin s => D)).filter
      (fun p => ((∑ i : Fin s, (p (.inl i) : ℤ)) -
        (∑ i : Fin s, (p (.inr i) : ℤ))) % (b : ℤ) = r)).card ≤ L)
    (t : ℤ) (f : (digitBox b D k) → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    (∫ x in (0 : ℝ)..1,
      ‖weightedFourier (fun i : (digitBox b D k) => t + ((i : ℕ) : ℤ)) f x‖^(2*s)) ≤
      (L : ℝ)^k := by
  classical
  let S := digitBox b D k
  let a (i : S) : ℤ := t + ((i : ℕ) : ℤ)
  let sign : Fin s ⊕ Fin s → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)
  have hsign (p : Fin s ⊕ Fin s → ℕ) :
      (∑ i, sign i * (p i : ℤ)) =
        (∑ i : Fin s, (p (.inl i) : ℤ)) - (∑ i : Fin s, (p (.inr i) : ℤ)) := by
    rw [Fintype.sum_sum_type]
    simp [sign, ← Finset.sum_neg_distrib, sub_eq_add_neg]
  have hbound := digit_collision_bound sign b D hb L
    (fun r => by simpa only [hsign] using hL r) k 0
  let P := (Finset.univ : Finset ((Fin s → S) × (Fin s → S))).filter
    (fun p => (∑ j, a (p.1 j)) = (∑ j, a (p.2 j)))
  have hcard : P.card ≤ L^k := by
    refine (Finset.card_le_card_of_injOn
      (fun p : (Fin s → S) × (Fin s → S) => Sum.elim
        (fun i => (p.1 i : ℕ)) (fun i => (p.2 i : ℕ))) ?_ ?_).trans hbound
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      apply Finset.mem_filter.mpr
      refine ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩
      · rintro (i | i)
        · exact (p.1 i).property
        · exact (p.2 i).property
      · rw [hsign, sub_eq_zero]
        simpa [a, Finset.sum_add_distrib] using hp'
    · intro p _ q _ h
      apply Prod.ext
      · funext i
        exact Subtype.ext (congrFun h (.inl i))
      · funext i
        exact Subtype.ext (congrFun h (.inr i))
  apply (signed_even_moment_le a f hf s).trans
  rw [weightedFourier_even_moment]
  simp only [Finset.prod_const_one, mul_one]
  have hsum : (P.card : ℝ) =
      ∑ p : Fin s → S, ∑ q : Fin s → S,
        if (∑ j, a (p j)) = (∑ j, a (q j)) then (1 : ℝ) else 0 := by
    simp only [P, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Fintype.sum_prod_type _
  rw [← hsum, ← Nat.cast_pow]
  exact_mod_cast hcard

theorem normalized_digital_signed_moment (b : ℕ) (D : Finset ℕ)
    (hb : 0 < b) (hD : D ⊆ Finset.range b) (hd : 0 < D.card)
    (k s L : ℕ) (ε : ℝ)
    (hL : ∀ r : ℤ, ((Fintype.piFinset (fun _ : Fin s ⊕ Fin s => D)).filter
      (fun p => ((∑ i : Fin s, (p (.inl i) : ℤ)) -
        (∑ i : Fin s, (p (.inr i) : ℤ))) % (b : ℤ) = r)).card ≤ L)
    (hsize : (L : ℝ) ≤ (D.card : ℝ)^(2*s) * (b : ℝ)^(ε-1))
    (t : ℤ) (f : (digitBox b D k) → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    (∫ x in (0 : ℝ)..1,
      (‖weightedFourier (fun i : (digitBox b D k) => t + ((i : ℕ) : ℤ)) f x‖ /
        ((digitBox b D k).card : ℝ))^(2*s)) ≤ ((b : ℝ)^k)^(ε-1) := by
  have hM : 0 < ((digitBox b D k).card : ℝ) := by
    rw [digitBox_card b D hb hD, Nat.cast_pow]
    exact pow_pos (by exact_mod_cast hd) k
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  simp_rw [div_pow, div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const, ← div_eq_mul_inv,
    div_le_iff₀ (pow_pos hM _)]
  calc
    _ ≤ (L : ℝ)^k := digital_signed_moment b D hb k s L hL t f hf
    _ ≤ ((D.card : ℝ)^(2*s) * (b : ℝ)^(ε-1))^k :=
      pow_le_pow_left₀ (Nat.cast_nonneg L) hsize _
    _ = _ := by
      rw [digitBox_card b D hb hD, Nat.cast_pow, mul_pow,
        ← Real.rpow_mul_natCast hb'.le, ← Real.rpow_natCast_mul hb'.le, mul_comm (ε-1),
        pow_right_comm (D.card : ℝ), mul_comm]

theorem norm_phase_one (z : ℤ) (x : ℝ) : ‖phase z x‖ = 1 := by
  unfold phase
  rw [show 2*(Real.pi : ℂ)*z*x*Complex.I =
    (((2*Real.pi*(z : ℝ)*x : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-! ## Mixing modulo the base and uniform digital moments -/

theorem mul_digit_gcd_zero {b : ℕ} (r : ZMod b) (D : Finset ℕ)
    (hz : ∀ d ∈ D, r * (d : ZMod b) = 0) :
    r * (D.gcd id : ℕ) = 0 := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | insert d S hd ih =>
    have h₁ := hz d (Finset.mem_insert_self d S)
    have h₂ := ih (fun a ha => hz a (Finset.mem_insert_of_mem ha))
    have hbez := congrArg (fun z : ℤ => (z : ZMod b)) (Nat.gcd_eq_gcd_ab d (S.gcd id))
    push_cast at hbez
    rw [Finset.gcd_insert]
    change r * (d.gcd (S.gcd id) : ℕ) = 0
    rw [hbez, mul_add, ← mul_assoc, h₁, ← mul_assoc, h₂, zero_mul, zero_mul, add_zero]

noncomputable def digitCharMean {b : ℕ} [NeZero b] (D : Finset ℕ) (r : ZMod b) : ℂ :=
  ∑ d ∈ D, ((D.card : ℝ)⁻¹) • ZMod.stdAddChar (r * (d : ZMod b))

theorem digitCharMean_lt_one {b : ℕ} [NeZero b] (D : Finset ℕ)
    (hzero : 0 ∈ D) (hgcd : D.gcd id = 1) {r : ZMod b} (hr : r ≠ 0) :
    ‖digitCharMean D r‖ < 1 := by
  classical
  have hpos : 0 < (D.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨_, hzero⟩
  have hex : ∃ d ∈ D, r * (d : ZMod b) ≠ 0 := by
    by_contra! h
    apply hr
    simpa [hgcd] using mul_digit_gcd_zero r D h
  obtain ⟨d, hd, hrd⟩ := hex
  unfold digitCharMean
  apply norm_sum_lt_of_strictConvexSpace (i := d) (j := 0)
    (fun _ _ => (inv_nonneg.mpr hpos.le)) _ hd hzero
  · intro he
    apply hrd
    simpa using ZMod.injective_stdAddChar he
  · exact inv_ne_zero hpos.ne'
  · exact inv_ne_zero hpos.ne'
  · intro i hi
    simp [ZMod.stdAddChar_apply]
  · simp [nsmul_eq_mul, hpos.ne']

noncomputable def digitResidueCount {b : ℕ} [NeZero b] (D : Finset ℕ)
    (h : ℕ) (y : ZMod b) : ℕ :=
  (Finset.univ.filter (fun p : Fin h → D => ∑ i, ((p i : ℕ) : ZMod b) = y)).card

theorem digitChar_sum {b : ℕ} [NeZero b] {ι : Type*}
    (I : Finset ι) (a : ι → ZMod b) :
    ZMod.stdAddChar (∑ i ∈ I, a i) = ∏ i ∈ I, ZMod.stdAddChar (a i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih => simp [hi, ih, AddChar.map_add_eq_mul]

theorem digitResidueFourier {b : ℕ} [NeZero b] (D : Finset ℕ)
    (h : ℕ) (y : ZMod b) :
    (b : ℂ) * (digitResidueCount D h y : ℂ) =
      ∑ r : ZMod b, ZMod.stdAddChar (-(r*y)) *
        (∑ d : D, ZMod.stdAddChar (r*((d : ℕ) : ZMod b)))^h := by
  classical
  have orth (z : ZMod b) : (∑ r : ZMod b, ZMod.stdAddChar (r*z)) =
      if z = 0 then (b : ℂ) else 0 := by
    split_ifs with hz
    · simp [hz]
    · have hs : (∑ i : ZMod b, ZMod.stdAddChar (z*i)) = 0 :=
        AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar b hz)
      simpa only [mul_comm z] using hs
  simp_rw [Fintype.sum_pow, Finset.mul_sum, ← digitChar_sum,
    ← AddChar.map_add_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold digitResidueCount
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp_rw [show ∀ r : ZMod b, -(r*y) + r*(∑ i, ((p i : ℕ) : ZMod b)) =
    r*((∑ i, ((p i : ℕ) : ZMod b))-y) by intro r; ring, orth, sub_eq_zero]
  split <;> simp_all

theorem digitResidueFourier_normalized {b : ℕ} [NeZero b] (D : Finset ℕ)
    (h : ℕ) (y : ZMod b) :
    (b : ℂ) * (digitResidueCount D h y : ℂ) / (D.card : ℂ)^h =
      ∑ r : ZMod b, ZMod.stdAddChar (-(r*y)) * (digitCharMean D r)^h := by
  rw [digitResidueFourier, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_div_assoc, ← div_pow]
  congr 2
  unfold digitCharMean
  rw [← Finset.sum_attach D (fun d => ((D.card : ℝ)⁻¹) • ZMod.stdAddChar (r * (d : ZMod b))),
    Finset.attach_eq_univ, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d _
  rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_mul_inv, mul_comm]

open Filter Topology in
theorem digitResidue_uniform_limit {b : ℕ} [NeZero b] (D : Finset ℕ)
    (hzero : 0 ∈ D) (hgcd : D.gcd id = 1) (y : ZMod b) :
    Tendsto (fun h : ℕ => (b : ℝ) * (digitResidueCount D h y : ℝ) / (D.card : ℝ)^h)
      atTop (𝓝 1) := by
  classical
  have hd : 0 < (D.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨_, hzero⟩
  have hz : digitCharMean D (0 : ZMod b) = 1 := by
    simp [digitCharMean, Complex.real_smul, nsmul_eq_mul, Nat.ne_of_gt (by exact_mod_cast hd : 0 < D.card)]
  have term (r : ZMod b) : Tendsto
      (fun h : ℕ => ZMod.stdAddChar (-(r*y)) * (digitCharMean D r)^h)
      atTop (𝓝 (if r=0 then (1 : ℂ) else 0)) := by
    by_cases hr : r=0
    · simp [hr, hz]
    · simpa [hr] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (digitCharMean_lt_one D hzero hgcd hr)).const_mul (ZMod.stdAddChar (-(r*y)))
  have hc : Tendsto (fun h : ℕ => (b : ℂ) * (digitResidueCount D h y : ℂ) / (D.card : ℂ)^h)
      atTop (𝓝 1) := by
    simp_rw [digitResidueFourier_normalized]
    simpa using (tendsto_finsetSum Finset.univ fun r _ => term r)
  have hc' := Complex.continuous_re.continuousAt.tendsto.comp hc
  simpa [Function.comp_def, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    ← Complex.ofReal_pow, ← Complex.ofReal_div] using hc'

theorem signed_digit_count_le {b : ℕ} [NeZero b] (D : Finset ℕ)
    (hzero : 0 ∈ D) (h : ℕ) (r : ℤ) :
    ((Fintype.piFinset (fun _ : Fin h ⊕ Fin h => D)).filter
      (fun p => ((∑ i : Fin h, (p (.inl i) : ℤ)) -
        (∑ i : Fin h, (p (.inr i) : ℤ))) % (b : ℤ) = r)).card ≤
        ∑ q : Fin h → D, digitResidueCount D h ((r : ZMod b) + ∑ i, ((q i : ℕ) : ZMod b)) := by
  classical
  let clip (n : ℕ) : D := if hn : n ∈ D then ⟨n, hn⟩ else ⟨0, hzero⟩
  have hclip {n : ℕ} (hn : n ∈ D) : (clip n : ℕ) = n := by simp [clip, hn]
  let T := Finset.univ.filter (fun p : (Fin h → D) × (Fin h → D) =>
    (∑ i, ((p.2 i : ℕ) : ZMod b)) = (r : ZMod b) + ∑ i, ((p.1 i : ℕ) : ZMod b))
  have hcard : T.card = ∑ q : Fin h → D,
      digitResidueCount D h ((r : ZMod b) + ∑ i, ((q i : ℕ) : ZMod b)) := by
    simp only [T, digitResidueCount, Finset.card_filter]
    exact Fintype.sum_prod_type _
  rw [← hcard]
  apply Finset.card_le_card_of_injOn
    (fun p : Fin h ⊕ Fin h → ℕ => ((fun i => clip (p (.inr i))), (fun i => clip (p (.inl i)))))
  · intro p hp
    obtain ⟨hp, hpr⟩ := Finset.mem_filter.mp hp
    have hmem := Fintype.mem_piFinset.mp hp
    have he := congrArg (fun z : ℤ => (z : ZMod b)) hpr
    simp only [ZMod.intCast_mod, Int.cast_sub, Int.cast_sum, Int.cast_natCast] at he
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [hclip (hmem _)] using (sub_eq_iff_eq_add.mp he)
  · intro p hp q hq he
    have hp' := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hp).1
    have hq' := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hq).1
    funext i
    cases i with
    | inl j =>
      simpa only [hclip (hp' _), hclip (hq' _)] using
        congrArg Subtype.val (congrFun (congrArg Prod.snd he) j)
    | inr j =>
      simpa only [hclip (hp' _), hclip (hq' _)] using
        congrArg Subtype.val (congrFun (congrArg Prod.fst he) j)

-- One common moment order works for all residues. Once the negative summands
-- are fixed, the positive summands must hit a specified residue modulo b.
open Filter Topology in
theorem eventually_signed_digit_cap (b : ℕ) (hb : 2 ≤ b) (D : Finset ℕ)
    (hzero : 0 ∈ D) (hgcd : D.gcd id = 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, ∃ L : ℕ,
      (∀ r : ℤ, ((Fintype.piFinset (fun _ : Fin h ⊕ Fin h => D)).filter
        (fun p => ((∑ i : Fin h, (p (.inl i) : ℤ)) -
          (∑ i : Fin h, (p (.inr i) : ℤ))) % (b : ℤ) = r)).card ≤ L) ∧
      (L : ℝ) ≤ (D.card : ℝ)^(2*h) * (b : ℝ)^(ε-1) := by
  classical
  let _ : NeZero b := ⟨by omega⟩
  have hb₁ : 1 < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hb₀ : 0 < (b : ℝ) := by positivity
  have hd : 0 < (D.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨_,hzero⟩
  have he : ∀ᶠ h : ℕ in atTop, ∀ y : ZMod b,
      (b : ℝ) * (digitResidueCount D h y : ℝ) / (D.card : ℝ)^h < (b : ℝ)^ε :=
    eventually_all.mpr (fun y => (digitResidue_uniform_limit D hzero hgcd y).eventually_lt_const
      (Real.one_lt_rpow hb₁ hε))
  filter_upwards [he] with h hh
  let cap := (D.card : ℝ)^(2*h) * (b : ℝ)^(ε-1)
  refine ⟨⌊cap⌋₊, ?_, Nat.floor_le (by dsimp [cap]; positivity)⟩
  intro r
  apply Nat.le_floor
  have hbound (y : ZMod b) : (digitResidueCount D h y : ℝ) ≤
      (D.card : ℝ)^h * (b : ℝ)^(ε-1) := by
    rw [Real.rpow_sub_one hb₀.ne', ← mul_div_assoc, le_div_iff₀ hb₀, mul_comm _ (b : ℝ)]
    simpa [mul_comm] using (div_lt_iff₀ (pow_pos hd h)).mp (hh y) |>.le
  calc
    _ ≤ (((∑ q : Fin h → D,
        digitResidueCount D h ((r : ZMod b) + ∑ i, ((q i : ℕ) : ZMod b))) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (signed_digit_count_le (b := b) D hzero h r)
    _ ≤ ∑ _q : Fin h → D, (D.card : ℝ)^h * (b : ℝ)^(ε-1) := by
      push_cast
      exact Finset.sum_le_sum (fun _ _ => hbound _)
    _ = cap := by simp [cap, nsmul_eq_mul, two_mul, pow_add]; ring

-- Affine digit normalization takes place in the integers before reduction modulo b.
theorem exists_primitive_digit_alphabet (b : ℕ) (D : Finset ℕ)
    (hD : D ⊆ Finset.range b) (hs : 2 ≤ D.card) :
    ∃ (c g : ℕ) (A : Finset ℕ), 0 < g ∧ 0 ∈ A ∧ A.gcd id = 1 ∧
      A ⊆ Finset.range b ∧ A.card = D.card ∧
      A.image (fun a => c + g*a) = D := by
  classical
  have hne : D.Nonempty := Finset.card_pos.mp (by omega)
  let c := D.min' hne
  have hc : c ∈ D := D.min'_mem hne
  have hmin (d : ℕ) (hd : d ∈ D) : c ≤ d := D.min'_le d hd
  let diff := fun d : ℕ => d-c
  let g := D.gcd diff
  obtain ⟨z,hz,hzc⟩ := D.exists_mem_ne (by omega) c
  have hpos : diff z ≠ 0 := by dsimp [diff]; have := hmin z hz; omega
  have hg : 0 < g := Nat.pos_of_ne_zero fun he =>
    hpos ((Finset.gcd_eq_zero_iff.mp he) z hz)
  let norm := fun d : ℕ => diff d / g
  let A := D.image norm
  have recover (d : ℕ) (hd : d ∈ D) : c + g * norm d = d := by
    dsimp [norm]
    rw [Nat.mul_div_cancel' (Finset.gcd_dvd hd : g ∣ diff d)]
    dsimp [diff]
    have := hmin d hd
    omega
  refine ⟨c,g,A,hg,?_,?_,?_,?_,?_⟩
  · exact Finset.mem_image.mpr ⟨c,hc,by simp [norm,diff]⟩
  · change (D.image norm).gcd id = 1
    rw [Finset.gcd_image]
    exact Finset.gcd_div_eq_one hz hpos
  · intro a ha
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ha
    apply Finset.mem_range.mpr
    exact lt_of_le_of_lt ((Nat.div_le_self ..).trans (Nat.sub_le d c)) (Finset.mem_range.mp (hD hd))
  · apply Finset.card_image_of_injOn
    intro x hx y hy he
    rw [← recover x hx, ← recover y hy, he]
  · ext d
    constructor
    · intro hd
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
      simpa only [recover z hz] using hz
    · intro hd
      exact Finset.mem_image.mpr ⟨norm d,Finset.mem_image_of_mem _ hd,recover d hd⟩

def affineWordShift (b c : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => c + b * affineWordShift b c k

theorem affine_digit_box_mem (b c g : ℕ) (D A : Finset ℕ)
    (hb : 0 < b) (hD : D ⊆ Finset.range b)
    (hmap : ∀ a ∈ A, c+g*a ∈ D) (k n : ℕ) (hn : n ∈ digitBox b A k) :
    affineWordShift b c k + g*n ∈ digitBox b D k := by
  induction k generalizing n with
  | zero =>
    have hz : n = 0 := by simpa [digitBox] using hn
    simp [hz, affineWordShift, digitBox]
  | succ k ih =>
    obtain ⟨hh,hl⟩ := (mem_digitBox_succ hb).mp hn
    have hlo : c + g * Nat.mod n b ∈ D := hmap _ hl
    have hlt := Finset.mem_range.mp (hD hlo)
    have decomp : Nat.mod n b + b*(n/b) = n := Nat.mod_add_div n b
    have hv : affineWordShift b c (k+1) + g*n =
        (c+g*(Nat.mod n b)) + b*(affineWordShift b c k+g*(n/b)) := by
      calc
        _ = (c+b*affineWordShift b c k) + g*(Nat.mod n b+b*(n/b)) := by
          rw [decomp]; rfl
        _ = _ := by ring
    rw [hv, mem_digitBox_succ hb, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hlt,
      Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    exact ⟨ih _ hh,hlo⟩

theorem exists_affine_digit_box_equiv (b c g : ℕ) (D A : Finset ℕ)
    (hb : 0 < b) (hg : 0 < g) (hD : D ⊆ Finset.range b) (hA : A ⊆ Finset.range b)
    (hcard : A.card = D.card) (hmap : ∀ a ∈ A, c+g*a ∈ D) (k : ℕ) :
    ∃ e : (digitBox b A k) ≃ (digitBox b D k), ∀ a, (e a : ℕ) = affineWordShift b c k + g*(a : ℕ) := by
  let f : (digitBox b A k) → (digitBox b D k) := fun a =>
    ⟨_,affine_digit_box_mem b c g D A hb hD hmap k a a.property⟩
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,?_⟩),fun _ => rfl⟩
  · intro a z h
    have he : affineWordShift b c k + g*(a : ℕ) = affineWordShift b c k + g*(z : ℕ) :=
      congrArg Subtype.val h
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left hg (Nat.add_left_cancel he))
  · simp only [Fintype.card_coe, digitBox_card b A hb hA, digitBox_card b D hb hD, hcard]

theorem affine_weighted_even_moment {ι : Type*} [Fintype ι]
    (a : ι → ℤ) (f : ι → ℝ) (c g : ℤ) (hg : g ≠ 0) (s : ℕ) :
    (∫ x in (0 : ℝ)..1, ‖weightedFourier (fun i => c+g*a i) f x‖^(2*s)) =
      ∫ x in (0 : ℝ)..1, ‖weightedFourier a f x‖^(2*s) := by
  have cancel (k u v : ℤ) : k + g*u = k + g*v ↔ u = v := by
    constructor
    · intro he
      exact mul_left_cancel₀ hg (add_left_cancel he)
    · rintro rfl
      rfl
  simp only [weightedFourier_even_moment, Finset.sum_add_distrib, ← Finset.mul_sum, cancel]

-- A residue bound for the primitive alphabet controls moments of the original box.
theorem normalized_moment_of_affine_alphabet
    (b c g : ℕ) (D A : Finset ℕ) (hb : 0 < b) (hg : 0 < g)
    (hD : D ⊆ Finset.range b) (hA : A ⊆ Finset.range b)
    (hcard : A.card = D.card) (hd : 0 < D.card) (hmap : ∀ a ∈ A, c+g*a ∈ D)
    (k s L : ℕ) (ε : ℝ)
    (hL : ∀ r : ℤ, ((Fintype.piFinset (fun _ : Fin s ⊕ Fin s => A)).filter
      (fun p => ((∑ i : Fin s, (p (.inl i) : ℤ)) -
        (∑ i : Fin s, (p (.inr i) : ℤ))) % (b : ℤ) = r)).card ≤ L)
    (hsize : (L : ℝ) ≤ (D.card : ℝ)^(2*s) * (b : ℝ)^(ε-1))
    (t : ℤ) (f : (digitBox b D k) → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    (∫ x in (0 : ℝ)..1,
      (‖weightedFourier (fun i : (digitBox b D k) => t + ((i : ℕ) : ℤ)) f x‖ /
        ((digitBox b D k).card : ℝ))^(2*s)) ≤ ((b : ℝ)^k)^(ε-1) := by
  classical
  obtain ⟨e,he⟩ := exists_affine_digit_box_equiv b c g D A hb hg hD hA hcard hmap k
  let w := fun a : (digitBox b A k) => f (e a)
  let a := fun j : (digitBox b A k) => ((j : ℕ) : ℤ)
  let u : ℤ := t + affineWordShift b c k
  have hreindex (x : ℝ) : weightedFourier
      (fun i : (digitBox b D k) => t + ((i : ℕ) : ℤ)) f x =
      weightedFourier (fun j => u+(g : ℤ)*a j) w x := by
    unfold weightedFourier
    rw [← e.sum_comp (fun i : (digitBox b D k) =>
      (f i : ℂ) * phase (t + ((i : ℕ) : ℤ)) x)]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [a,w,u]
    rw [he]
    push_cast
    rw [add_assoc]
  have hm := normalized_digital_signed_moment b A hb hA (by omega) k s L ε hL
    (by simpa only [hcard] using hsize) 0 w (fun i => hf (e i))
  simp only [zero_add] at hm
  have hcards : (digitBox b D k).card = (digitBox b A k).card := by
    rw [digitBox_card b D hb hD, digitBox_card b A hb hA, hcard]
  simp_rw [hreindex, hcards]
  simp_rw [div_pow, div_eq_mul_inv] at hm ⊢
  rw [intervalIntegral.integral_mul_const] at hm ⊢
  rw [affine_weighted_even_moment a w u (g : ℤ) (by exact_mod_cast hg.ne') s]
  exact hm

-- Finiteness of the admissible alphabets lets the same order work for every D.
open Filter in
theorem exists_general_digit_moment (b : ℕ) (hb : 2 ≤ b) (ε : ℝ) (hε : 0 < ε) :
    ∃ h : ℕ, 0 < h ∧ ∀ D : Finset ℕ, D ⊆ Finset.range b → 2 ≤ D.card →
      ∀ (k : ℕ) (t : ℤ) (f : (digitBox b D k) → ℝ), (∀ i, |f i| ≤ 1) →
      (∫ x in (0 : ℝ)..1, (‖weightedFourier
        (fun i : (digitBox b D k) => t + ((i : ℕ) : ℤ)) f x‖ /
          ((digitBox b D k).card : ℝ))^(2*h)) ≤ ((b : ℝ)^k)^(ε-1) := by
  classical
  let P (D : Finset ℕ) (h : ℕ) := 2 ≤ D.card →
    ∀ (k : ℕ) (t : ℤ) (f : (digitBox b D k) → ℝ), (∀ i, |f i| ≤ 1) →
    (∫ x in (0 : ℝ)..1, (‖weightedFourier
      (fun i : (digitBox b D k) => t + ((i : ℕ) : ℤ)) f x‖ /
        ((digitBox b D k).card : ℝ))^(2*h)) ≤ ((b : ℝ)^k)^(ε-1)
  have hrow (D : Finset ℕ) (hD : D ⊆ Finset.range b) : ∀ᶠ h : ℕ in atTop, P D h := by
    by_cases hs : 2 ≤ D.card
    · obtain ⟨c,g,A,hg,hzero,hgcd,hA,hcard,himage⟩ := exists_primitive_digit_alphabet b D hD hs
      filter_upwards [eventually_signed_digit_cap b hb A hzero hgcd ε hε] with h hcap
      obtain ⟨L,hL,hsize⟩ := hcap
      intro _ k t f hf
      exact normalized_moment_of_affine_alphabet b c g D A (by omega) hg hD hA hcard (by omega)
        (fun a ha => himage ▸ Finset.mem_image_of_mem (fun a => c+g*a) ha) k h L ε hL
        (by simpa only [hcard] using hsize) t f hf
    · exact Eventually.of_forall (fun _ hcard => (hs hcard).elim)
  have hall : ∀ᶠ h : ℕ in atTop, ∀ D ∈ (Finset.range b).powerset, P D h :=
    (eventually_all_finset _).mpr fun D hD => hrow D (Finset.mem_powerset.mp hD)
  obtain ⟨h, hh, hpos⟩ := (hall.and (eventually_gt_atTop 0)).exists
  exact ⟨h,hpos,fun D hD => hh D (Finset.mem_powerset.mpr hD)⟩

noncomputable def windowWave (I : Finset ℕ) (w : ℕ → ℝ) (x : ℝ) : ℂ :=
  ∑ p ∈ I, (w p : ℂ) * phase (p : ℤ) x

theorem window_product_coefficient (J V : Finset ℕ) (u v : ℕ → ℝ) (n : ℕ) :
    (∫ x in (0 : ℝ)..1, windowWave J u x * windowWave V v x * phase (-(n : ℤ)) x) =
      ∑ p ∈ J, ∑ q ∈ V, if p+q=n then ((u p*v q : ℝ) : ℂ) else 0 := by
  classical
  let term (p q : ℕ) (x : ℝ) := ((u p*v q : ℝ) : ℂ) * phase ((p : ℤ)+q-n) x
  have expand (x : ℝ) :
      windowWave J u x * windowWave V v x * phase (-(n : ℤ)) x =
      ∑ p ∈ J, ∑ q ∈ V, term p q x := by
    unfold windowWave
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q hq
    simp only [term, sub_eq_add_neg, phase_add, Complex.ofReal_mul]
    ring
  have ct (p q : ℕ) : Continuous (term p q) :=
    continuous_const.mul (continuous_phase _)
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum
    (fun p _ => (continuous_finsetSum V (fun q _ => ct p q)).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro p hp
  rw [intervalIntegral.integral_finsetSum (fun q _ => (ct p q).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro q hq
  have eqn : ((p : ℤ)+q-n=0) ↔ p+q=n := by omega
  simp [term, intervalIntegral.integral_const_mul, phase_integral, eqn]

noncomputable def rowTest (t : ℕ) (E : Finset ℕ) (x : ℝ) : ℂ :=
  ∑ z ∈ E, phase (-(↑(t+z) : ℤ)) x

-- A common Fourier model can be tested on any set of actual exceptions.
-- No continuity of a sharp frequency cutoff is needed.
open MeasureTheory in
theorem row_test_bound (t : ℕ) (E : Finset ℕ) (G : ℝ → ℂ)
    (h : ℕ) (c T B : ℝ) (hT : 0 < T) (hB : 0 ≤ B)
    (hG : IntervalIntegrable G volume 0 1)
    (hcap : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖G x‖ ≤ B)
    (hcoeff : ∀ z ∈ E, c ≤ (∫ x in (0 : ℝ)..1,
      G x * phase (-(↑(t+z) : ℤ)) x).re) :
    c*E.card ≤ T*(∫ x in (0 : ℝ)..1, ‖G x‖) +
      (B/T^h)*(∫ x in (0 : ℝ)..1, ‖rowTest t E x‖^(h+1)) := by
  have hcont : Continuous (rowTest t E) := continuous_finsetSum E (fun z _ => continuous_phase _)
  have hpow : IntervalIntegrable (fun x => ‖rowTest t E x‖^(h+1)) volume 0 1 :=
    (hcont.norm.pow (h+1)).intervalIntegrable (μ := volume) 0 1
  have htotal : (∫ x in (0 : ℝ)..1, G x * rowTest t E x) =
      ∑ z ∈ E, ∫ x in (0 : ℝ)..1, G x * phase (-(↑(t+z) : ℤ)) x := by
    simp only [rowTest, Finset.mul_sum]
    apply intervalIntegral.integral_finsetSum
    intro z hz
    exact hG.mul_continuousOn (continuous_phase _).continuousOn
  calc
    c*E.card = ∑ _z ∈ E, c := by simp [mul_comm]
    _ ≤ ∑ z ∈ E, (∫ x in (0 : ℝ)..1, G x * phase (-(↑(t+z) : ℤ)) x).re :=
      Finset.sum_le_sum hcoeff
    _ ≤ ‖∫ x in (0 : ℝ)..1, G x * rowTest t E x‖ := by
      rw [htotal, ← Complex.re_sum]
      exact Complex.re_le_norm _
    _ ≤ ∫ x in (0 : ℝ)..1, T*‖G x‖ + (B/T^h)*‖rowTest t E x‖^(h+1) := by
      apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      · apply Filter.Eventually.of_forall
        intro x hx
        have hx' : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le,hx.2⟩
        rw [norm_mul]
        by_cases hk : ‖rowTest t E x‖ ≤ T
        · exact (mul_le_mul_of_nonneg_left hk (norm_nonneg _)).trans
            (by rw [mul_comm ‖G x‖ T]; exact le_add_of_nonneg_right (by positivity))
        · have ht : T^h ≤ ‖rowTest t E x‖^h :=
            pow_le_pow_left₀ hT.le (le_of_not_ge hk) h
          have hk' : ‖rowTest t E x‖ ≤ ‖rowTest t E x‖^(h+1)/T^h := by
            rw [le_div_iff₀ (pow_pos hT _), pow_succ, mul_comm ‖rowTest t E x‖]
            exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
          calc
            _ ≤ B*(‖rowTest t E x‖^(h+1)/T^h) :=
              mul_le_mul (hcap x hx') hk' (norm_nonneg _) hB
            _ = (B/T^h)*‖rowTest t E x‖^(h+1) := by ring
            _ ≤ _ := le_add_of_nonneg_left (by positivity)
      · exact (hG.norm.const_mul _).add (hpow.const_mul _)
    _ = _ := by
      rw [intervalIntegral.integral_add (hG.norm.const_mul T) (hpow.const_mul (B/T^h)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

theorem exists_row_test_moment (b : ℕ) (hb : 2 ≤ b) (ε : ℝ) (hε : 0 < ε) :
    ∃ h : ℕ, 0 < h ∧ ∀ D : Finset ℕ, D ⊆ Finset.range b → 2 ≤ D.card →
      ∀ (l t : ℕ) (E : Finset ℕ), E ⊆ digitBox b D l →
        (∫ x in (0 : ℝ)..1, ‖rowTest t E x‖^(2*h)) ≤
          ((digitBox b D l).card : ℝ)^(2*h) * ((b : ℝ)^l)^(ε-1) := by
  classical
  obtain ⟨h,hh,hm⟩ := exists_general_digit_moment b hb ε hε
  refine ⟨h,hh,?_⟩
  intro D hD hs l t E hE
  let S := digitBox b D l
  let a := fun i : S => (t : ℤ) + ((i : ℕ) : ℤ)
  let f := fun i : S => if (i : ℕ) ∈ E then (1 : ℝ) else 0
  have hf (i : S) : |f i| ≤ 1 := by by_cases hi : (i : ℕ) ∈ E <;> simp [f,hi]
  have hfilter : S.filter (fun j => j ∈ E) = E := by
    ext j
    exact ⟨fun hmem => (Finset.mem_filter.mp hmem).2, fun hj => Finset.mem_filter.mpr ⟨hE hj,hj⟩⟩
  have hpos (x : ℝ) : weightedFourier a f x = ∑ z ∈ E, phase ((t : ℤ) + z) x := by
    calc
      _ = ∑ i : S, if (i : ℕ) ∈ E then phase ((t : ℤ)+(i : ℕ)) x else 0 := by
        unfold weightedFourier
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : (i : ℕ) ∈ E <;> simp [f,a,hi]
      _ = ∑ z ∈ S, if z ∈ E then phase ((t : ℤ)+z) x else 0 :=
        Finset.sum_attach S (fun z => if z ∈ E then phase ((t : ℤ)+z) x else 0)
      _ = _ := by rw [← Finset.sum_filter, hfilter]
  have hnorm (x : ℝ) : ‖rowTest t E x‖ = ‖weightedFourier a f x‖ := by
    rw [hpos]
    simp only [rowTest, Nat.cast_add, phase_neg, ← star_sum, norm_star]
  have hcard : 0 < (S.card : ℝ) := by
    dsimp [S]
    rw [digitBox_card b D (by omega) hD, Nat.cast_pow]
    exact pow_pos (by exact_mod_cast (show 0 < D.card by omega)) l
  have hbound := hm D hD hs l (t : ℤ) f hf
  change (∫ x in (0 : ℝ)..1, (‖weightedFourier a f x‖ / (S.card : ℝ))^(2*h)) ≤ _ at hbound
  simp_rw [div_pow, div_eq_mul_inv] at hbound
  rw [intervalIntegral.integral_mul_const, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hcard _)] at hbound
  simp_rw [hnorm]
  rw [mul_comm (((b : ℝ)^l)^(ε-1))] at hbound
  exact hbound

-- Choose T = M / α² in the row estimate and absorb the small- and
-- large-amplitude terms into the same counting scale M / α.
theorem row_count_of_scaled_tests
    (h : ℕ) (hh : 0 < h) (E M α c L B U : ℝ)
    (hM : 0 < M) (hα : 0 < α) (hc : 0 < c)
    (hrow : c * E ≤ (M/α^2) * L + B / (M/α^2)^(2*h-1) * (M^(2*h)*U))
    (hlow : L ≤ c * α) (hhigh : B*U ≤ c / α^(4*h-1)) :
    E ≤ 2*M/α := by
  let n := 2*h-1
  have he₁ : 2*h = n+1 := by dsimp [n]; omega
  have he₂ : 4*h-1 = 2*n+1 := by dsimp [n]; omega
  have hsmall : (M/α^2)*L ≤ c*(M/α) := calc
    _ ≤ (M/α^2)*(c*α) := mul_le_mul_of_nonneg_left hlow (by positivity)
    _ = _ := by field_simp
  have hrewrite : B/(M/α^2)^n*(M^(n+1)*U) = M*(α^2)^n*(B*U) := by
    rw [div_pow, pow_succ]
    field_simp
    ring
  have hlarge : B/(M/α^2)^(2*h-1)*(M^(2*h)*U) ≤ c*(M/α) := calc
    _ = M*(α^2)^n*(B*U) := by
      change B/(M/α^2)^n*(M^(2*h)*U) = _
      rw [he₁, hrewrite]
    _ ≤ M*(α^2)^n*(c/α^(4*h-1)) := mul_le_mul_of_nonneg_left hhigh (by positivity)
    _ = _ := by
      rw [he₂, pow_succ α (2*n), pow_mul α 2 n]
      field_simp
  apply (le_of_mul_le_mul_left (a := c) · hc)
  calc
    _ ≤ _ := hrow
    _ ≤ c*(M/α) + c*(M/α) := add_le_add hsmall hlarge
    _ = c*(2*M/α) := by ring

end
end UnbalancedDigital
end

section
namespace UnbalancedGrid
open Finset GoldbachDigitRows
open scoped Classical

def centers (X H : ℕ) : Finset ℕ :=
  (range (X+1)).filter (fun s => X/3 ≤ s ∧ H ∣ s)

theorem scale (b k : ℕ) (hb : 2 ≤ b) (hk : 4 ≤ k) :
    let H := rowWidth b k
    16*H^2 ≤ b^k ∧ b^k ≤ b^5*H^2 := by
  intro H
  have hsq : H^2 = b^(2*suffixLength k) := by
    change (b^suffixLength k)^2 = _
    rw [← pow_mul, Nat.mul_comm]
  have hlo : 4+2*suffixLength k ≤ k := by unfold suffixLength; omega
  have hhi : k ≤ 5+2*suffixLength k := by unfold suffixLength; omega
  have hb4 : 16 ≤ b^4 := by exact (show (2:ℕ)^4 ≤ b^4 from Nat.pow_le_pow_left hb _)
  constructor
  · calc
      _ ≤ b^4 * H^2 := Nat.mul_le_mul_right _ hb4
      _ = b^(4+2*suffixLength k) := by rw [pow_add,hsq]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hlo
  · rw [hsq, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) hhi

theorem centers_separated (X H L : ℕ) (hLH : L ≤ H) :
    ∀ a ∈ centers X H, ∀ b ∈ centers X H, a < b → a+L ≤ b := by
  intro a ha b hb hab
  obtain ⟨i,hi⟩ := (mem_filter.mp ha).2.2
  obtain ⟨j,hj⟩ := (mem_filter.mp hb).2.2
  rw [hi,hj] at hab ⊢
  have hij := Nat.lt_of_mul_lt_mul_left hab
  have h := Nat.mul_le_mul_left H (show i+1 ≤ j by omega)
  rw [Nat.mul_succ] at h
  omega

theorem centers_support (X H L : ℕ) (hL : L ≤ H) (hX : 12*H+12 ≤ X) :
    ∀ a ∈ centers X H, X/3 ≤ a ∧ a+L ≤ 4*(X/3) := by
  intro a ha
  obtain ⟨h,hx,_⟩ := mem_filter.mp ha
  have := mem_range.mp h
  omega

theorem member_geometry {b k a n : ℕ} {D : Finset ℕ}
    (hb : 2 ≤ b) (hk : 4 ≤ k)
    (hn : n ∈ row (upperExceptions b k D) (rowWidth b k) a) :
    let X := b^k
    let H := rowWidth b k
    let t := a*H
    (2*H)^2 ≤ t ∧ t < X ∧ 2 ≤ a ∧ (a-2)*H ∈ centers X H := by
  intro X H t
  obtain ⟨hE,ha⟩ := mem_filter.mp hn
  have hi := mem_Ico.mp (mem_filter.mp (mem_filter.mp hE).1).1
  have hq : n/H = a := ha
  have hp : 0 < H := pow_pos (by omega : 0<b) _
  have hr := Nat.mod_lt n hp
  have he := Nat.mod_add_div n H
  rw [hq,Nat.mul_comm H a] at he
  have he' : n % H + t = n := he
  have hX : 16*H^2 ≤ X := (scale b k hb hk).1
  change X/2 ≤ n ∧ n < X at hi
  have h16 : 16*H ≤ X := by nlinarith [Nat.le_mul_self H]
  have hfit : (2*H)^2 ≤ t := by nlinarith [Nat.div_add_mod X 2, Nat.mod_lt X (by decide : 0<2)]
  have ha' : 2 ≤ a := by
    by_contra! h
    have hv : t ≤ H := by dsimp [t]; simpa using Nat.mul_le_mul_right H (show a ≤ 1 by omega)
    nlinarith
  have ht : (a-2)*H + 2*H = t := by rw [← Nat.add_mul, Nat.sub_add_cancel ha']
  have hthird : X/3 ≤ (a-2)*H := by
    by_cases hh : H=1
    · omega
    · have hh₂ : 2 ≤ H := by omega
      have hu : 2*H ≤ H^2 := by simpa [pow_two] using Nat.mul_le_mul_right H hh₂
      omega
  refine ⟨hfit,by omega,ha',mem_filter.mpr ⟨mem_range.mpr (by omega),hthird,?_⟩⟩
  exact dvd_mul_left _ _

theorem row_le_offsets {b k a : ℕ} {D : Finset ℕ} (hb : 2 ≤ b) :
    let j := suffixLength k
    let H := rowWidth b k
    let S := upperExceptions b k D
    (row S H a).card ≤ ((UnbalancedDigital.digitBox b D j).filter fun z =>
      Even (a*H+z) ∧ ¬ ∃ p ∈ range (a*H+z+1), p.Prime ∧ (a*H+z-p).Prime ∧ p^2 ≤ a*H+z).card := by
  intro j H S
  apply card_le_card_of_injOn (fun n => n % H)
  · intro n hn
    obtain ⟨hs,hq⟩ := mem_filter.mp hn
    obtain ⟨hu,he,hbad⟩ := mem_filter.mp hs
    have hbox := upperBox_sub hu
    have hj : j ≤ k := by dsimp [j,suffixLength]; omega
    have hd := ((split_mem (by omega : 0<b) hj).mp hbox).1
    have hrec := Nat.mod_add_div n H
    change n/H=a at hq
    rw [hq,Nat.mul_comm H a,Nat.add_comm] at hrec
    exact mem_filter.mpr ⟨hd,by simpa only [hrec] using And.intro he hbad⟩
  · intro n hn m hm hmod
    have hnq : n/H=a := (mem_filter.mp hn).2
    have hmq : m/H=a := (mem_filter.mp hm).2
    change n % H = m % H at hmod
    rw [← Nat.mod_add_div n H,hmod,hnq,← hmq,Nat.mod_add_div]

theorem bad_prefix_image {X H : ℕ} (hH : 0<H) (E : Finset ℕ) :
    ∃ B : Finset ℕ, B.card ≤ E.card ∧ ∀ a : ℕ, 2≤a →
      (a-2)*H ∈ centers X H → a ∉ B → (a-2)*H ∉ E := by
  refine ⟨E.image (fun s => s/H+2), card_image_le, ?_⟩
  intro a ha _ hB he
  apply hB
  have h := mem_image_of_mem (fun s => s/H+2) he
  simpa only [Nat.mul_div_cancel _ hH, Nat.sub_add_cancel ha] using h

end UnbalancedGrid
end

section
namespace UnbalancedFinishGeometry
open Finset

theorem center_room {H X : ℕ} (hH : 0 < H) (hsq : 16*H^2 ≤ X)
    (hlarge : 1100000000000000000 ≤ X/3) :
    12*H+12 ≤ X := by
  by_cases h : H = 1
  · omega
  have h2 : 2 ≤ H := by omega
  have hpow : 2*H ≤ H^2 := by simpa only [pow_two] using Nat.mul_le_mul_right H h2
  omega

theorem center_bounds {x s M : ℕ} (hlarge : 1100000000000000000 ≤ x)
    (hs : x ≤ s ∧ s+M ≤ 4*x) : 1 ≤ s ∧ s ≤ 4*x := by
  omega

theorem center_shift {a H : ℕ} (ha : 2 ≤ a) :
    (a-2)*H+2*H = a*H := by
  rw [← Nat.add_mul, Nat.sub_add_cancel ha]

theorem window_eq {s H t : ℕ} (hH : 0 < H) (hts : s+2*H=t) :
    Ioc s (s+(2*H-1)) = Icc (t+1-2*H) (t+H-1-H) := by
  subst t
  ext n
  simp only [mem_Ioc, mem_Icc]
  omega

theorem cutoff_room {H P T : ℕ} (h : 24*P^2*T ≤ H) : 12*P^2*T ≤ H := by
  exact (Nat.mul_le_mul_right T (Nat.mul_le_mul_right (P^2) (by decide : 12 ≤ 24))).trans h

end UnbalancedFinishGeometry
end

section
/- Apache-2.0. The rational cutoff model, singular-series floor, tail
and integral estimates are adapted from DigitalCentralRepresentations.
Here the two intervals have opposite translations, giving one small prime.
The reciprocal-totient estimate is due to muxkin, PR 1708, as in
ShortProgressionsMeanTheta. -/
namespace UnbalancedDigital
noncomputable section
open scoped Classical

namespace ShortAP
open Finset
noncomputable section

private theorem inv_totient_le_pairs (q : ℕ) (hq : 0 < q) :
    1 / (q.totient : ℝ) ≤ ∑ ab ∈ q.divisorsAntidiagonal, ((ab.1:ℝ)⁻¹ * (ab.2:ℝ)⁻¹) := by
  have hφ := Nat.totient_pos.mpr hq
  have hcount : q ≤ q.divisors.card * q.totient := by
    calc
      _ = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
      _ ≤ ∑ _ ∈ q.divisors, q.totient := sum_le_sum (fun d hd =>
        Nat.le_of_dvd hφ (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)))
      _ = _ := by simp
  calc
    _ ≤ (q.divisors.card : ℝ) / q := (div_le_div_iff₀ (by exact_mod_cast hφ) (by exact_mod_cast hq)).mpr
      (by rw [one_mul]; exact_mod_cast hcount)
    _ = ∑ _ ∈ q.divisorsAntidiagonal, (q:ℝ)⁻¹ := by
      rw [Nat.sum_divisorsAntidiagonal (fun _ _ => (q:ℝ)⁻¹)]; simp [div_eq_mul_inv]
    _ = _ := by
      apply sum_congr rfl
      intro ab hab
      rw [← (Nat.mem_divisorsAntidiagonal.mp hab).1, Nat.cast_mul, mul_inv]

/-- A finite reciprocal-totient bound with constant one. -/
theorem sum_inv_totient_le (Q : ℕ) :
    (∑ q ∈ Icc 1 Q, 1 / (q.totient : ℝ)) ≤ (1 + Real.log Q)^2 := by
  let S := Icc 1 Q
  let w := fun ab : ℕ × ℕ => (ab.1:ℝ)⁻¹ * (ab.2:ℝ)⁻¹
  have hf (q : ℕ) (hq : q ∈ S) :
      q.divisorsAntidiagonal = (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2=q) := by
    obtain ⟨hq0,hqQ⟩ := mem_Icc.mp hq
    ext ab
    constructor
    · intro hab
      have hf := Nat.fst_mem_divisors_of_mem_antidiagonal hab
      have hs := Nat.snd_mem_divisors_of_mem_antidiagonal hab
      have hm (a : ℕ) (ha : a ∈ q.divisors) : a ∈ S :=
        mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ha,(Nat.le_of_dvd hq0 (Nat.dvd_of_mem_divisors ha)).trans hqQ⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hm _ hf,hm _ hs⟩,(Nat.mem_divisorsAntidiagonal.mp hab).1⟩
    · intro hab
      exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hab).2,by omega⟩
  have hsum : (∑ i ∈ S, (i:ℝ)⁻¹) ≤ 1+Real.log Q := by
    simpa only [S,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log Q
  calc
    _ ≤ ∑ q ∈ S, ∑ ab ∈ q.divisorsAntidiagonal, w ab :=
      sum_le_sum (fun q hq => inv_totient_le_pairs q (mem_Icc.mp hq).1)
    _ = ∑ q ∈ S, ∑ ab ∈ (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2=q), w ab :=
      sum_congr rfl (fun q hq => by rw [hf q hq])
    _ = ∑ ab ∈ (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1*ab.2 ∈ S), w ab :=
      sum_fiberwise_eq_sum_filter _ _ _ _
    _ ≤ ∑ ab ∈ S ×ˢ S, w ab := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by dsimp [w]; positivity)
    _ = (∑ i ∈ S, (i:ℝ)⁻¹)^2 := by rw [sq,sum_product,sum_mul_sum]
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hsum 2
end
end ShortAP
def HasSmallPair (n : ℕ) : Prop :=
  ∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ p^2 ≤ n

theorem frozen_window_geometry (t H W z p : ℕ) (hz : z < H)
    (hW : 0 < W ∧ W ≤ t/2) (hp : p ∈ Finset.Icc W (2*W-1)) :
    t+z-p ∈ Finset.Icc (t+1-2*W) (t+H-1-W) := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hp
  rw [Finset.mem_Icc]
  omega

theorem frozen_prime_coefficient_zero (t H W z : ℕ) (hz : z < H)
    (hW : 0 < W ∧ W ≤ t/2) (hfit : (2*W)^2 ≤ t) (hbad : ¬ HasSmallPair (t+z)) :
    let J := (Finset.Icc W (2*W-1)).filter Nat.Prime
    let V := (Finset.Icc (t+1-2*W) (t+H-1-W)).filter Nat.Prime
    (∫ x in (0 : ℝ)..1, windowWave J (fun p => Real.log p) x *
      windowWave V (fun q => Real.log q) x * phase (-(↑(t+z) : ℤ)) x) = 0 := by
  intro J V
  rw [window_product_coefficient]
  apply Finset.sum_eq_zero
  intro p hp
  apply Finset.sum_eq_zero
  intro q hq
  apply ite_eq_right
  intro heq
  obtain ⟨hpI,hpp⟩ := Finset.mem_filter.mp hp

  have hqq := (Finset.mem_filter.mp hq).2
  have hpupper := (Finset.mem_Icc.mp hpI).2
  have hpfit : p^2 ≤ (2*W)^2 := Nat.pow_le_pow_left (by omega) 2
  have hnq : t+z-p = q := by omega
  exact hbad ⟨p,Finset.mem_range.mpr (by omega), hpp, by simpa only [hnq] using hqq, hpfit.trans (by omega)⟩

theorem frozen_interval_coefficient (t H W z : ℕ) (hz : z < H)
    (hW : 0 < W ∧ W ≤ t/2) :
    let J := Finset.Icc W (2*W-1)
    let V := Finset.Icc (t+1-2*W) (t+H-1-W)
    (∫ x in (0 : ℝ)..1, windowWave J (fun _ => 1) x *
      windowWave V (fun _ => 1) x * phase (-(↑(t+z) : ℤ)) x) = (W : ℂ) := by
  intro J V
  rw [window_product_coefficient]
  have oneTerm (p : ℕ) (hp : p ∈ J) :
      (∑ q ∈ V, if p+q=t+z then (((1 : ℝ)*1 : ℝ) : ℂ) else 0) = 1 := by
    have hq := frozen_window_geometry t H W z p hz hW hp
    have hpt := (Finset.mem_Icc.mp hp).2
    have he (q : ℕ) : (p+q=t+z) ↔ q=t+z-p := by omega
    simp [he, show t+z-p ∈ V from hq]
  simp_rw [Finset.sum_congr rfl oneTerm]
  have size : J.card = W := by
    dsimp [J]
    rw [Nat.card_Icc]
    omega
  simp [size]

noncomputable def frozenLogProduct (t H W : ℕ) (x : ℝ) : ℂ :=
  windowWave ((Finset.Icc W (2*W-1)).filter Nat.Prime) (fun p => Real.log p) x *
  windowWave ((Finset.Icc (t+1-2*W) (t+H-1-W)).filter Nat.Prime) (fun q => Real.log q) x

theorem continuous_frozenLogProduct (t H W : ℕ) : Continuous (frozenLogProduct t H W) := by
  have cw (I : Finset ℕ) (w : ℕ → ℝ) : Continuous (windowWave I w) :=
    continuous_finsetSum I (fun p _ => continuous_const.mul (continuous_phase _))
  exact (cw _ _).mul (cw _ _)

open MeasureTheory in
theorem frozen_defect_coefficient (t H W z : ℕ) (hz : z < H)
    (hW : 0 < W ∧ W ≤ t/2) (hfit : (2*W)^2 ≤ t) (hbad : ¬ HasSmallPair (t+z))
    (model : ℝ → ℂ) (hi : IntervalIntegrable model volume 0 1) :
    (∫ x in (0 : ℝ)..1, (model x-frozenLogProduct t H W x)*phase (-(↑(t+z) : ℤ)) x) =
    ∫ x in (0 : ℝ)..1, model x*phase (-(↑(t+z) : ℤ)) x := by
  let χ := phase (-(↑(t+z) : ℤ))
  have hχ : Continuous χ := continuous_phase _
  have hM : IntervalIntegrable (fun x => model x * χ x) volume 0 1 :=
    hi.mul_continuousOn hχ.continuousOn
  have hF : IntervalIntegrable (fun x => frozenLogProduct t H W x * χ x) volume 0 1 :=
    ((continuous_frozenLogProduct t H W).mul hχ).intervalIntegrable _ _
  have hp : (∫ x in (0 : ℝ)..1, frozenLogProduct t H W x * χ x) = 0 :=
    frozen_prime_coefficient_zero t H W z hz hW hfit hbad
  change (∫ x in (0 : ℝ)..1, (model x-frozenLogProduct t H W x)*χ x) = _
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub hM hF, hp, sub_zero]

-- Conditions on the model apply to all even offsets in the interval.

section
open Finset

theorem hard_ramanujan_floor {P n : ℕ} (hP : 0 < P) (hn : Even n) :
    (1:ℝ)/3 ≤ ∑ q ∈ Icc 1 P, (GoldbachMajorArc.coefficient q n).re := by
  classical
  let w (q : ℕ) : ℝ := if q ≤ P then 1 else 0
  have hnonneg (q : ℕ) : 0 ≤ w q := by dsimp [w]; split <;> norm_num
  have hmono (i j : ℕ) (_ : 0 < i) (hij : i ≤ j) : w j ≤ w i := by
    by_cases hj : j ≤ P
    · simp [w,hj,hij.trans hj]
    · simpa [w,hj] using hnonneg i
  have h := GoldbachMajorArc.arithmetic_floor (Q:=P) hn w hnonneg hmono
    (fun q hq => by simp [w,not_le.mpr hq])
  rw [show w 1 = 1 by exact ite_eq_left hP] at h
  apply h.trans_eq
  apply sum_congr rfl
  intro q hq
  simp [w,(mem_Icc.mp hq).2]

theorem hard_ramanujan_norm_le_one (n q : ℕ) (hq : 0 < q) :
    ‖GoldbachMajorArc.coefficient q n‖ ≤ 1 := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [GoldbachMajorArc.coefficient_one]
  | prime_pow p k hp hk =>
    cases k with
    | zero => simp [GoldbachMajorArc.coefficient_one]
    | succ k =>
      cases k with
      | zero =>
        change ‖GoldbachMajorArc.coefficient (p^1) n‖ ≤ 1
        rw [pow_one,GoldbachMajorArc.coefficient_prime hp,Complex.norm_real,Real.norm_eq_abs]
        have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
        have hden : 1 ≤ (p:ℝ)-1 := by linarith
        by_cases hdiv : p ∣ n
        · simp only [GoldbachMajorArc.localCoefficient,ite_eq_left hdiv,abs_of_nonneg (by positivity : 0 ≤ 1/((p:ℝ)-1))]
          exact (div_le_one (by positivity)).mpr hden
        · simp only [GoldbachMajorArc.localCoefficient,ite_eq_right hdiv,abs_neg,
            abs_of_nonneg (by positivity : 0 ≤ 1/((p:ℝ)-1)^2)]
          exact (div_le_one (by positivity)).mpr (one_le_pow₀ hden)
      | succ k => simp [GoldbachMajorArc.coefficient_higher_power hp k n]
  | coprime a b ha hb hc ia ib =>
    rw [GoldbachMajorArc.coefficient_mul (by omega) (by omega) hc, norm_mul]
    calc
      _ ≤ 1 * ‖GoldbachMajorArc.coefficient b n‖ := mul_le_mul_of_nonneg_right (ia (by omega)) (norm_nonneg _)
      _ ≤ 1 := by simpa using ib (by omega)

-- K q is the Fourier coefficient of the interval model on the q-th arc.
-- The complete interval convolution has the same value W for every q.
theorem hard_window_model_lower {P n : ℕ} (hP : 0 < P) (hn : Even n)
    (W T : ℝ) (hW : 0 ≤ W) (K : ℕ → ℂ)
    (htail : ∀ q ∈ Icc 1 P, ‖K q - (W : ℂ)‖ ≤ T)
    (hbudget : (P : ℝ) * T ≤ W/6) :
    W/6 ≤ (∑ q ∈ Icc 1 P, GoldbachMajorArc.coefficient q n * K q).re := by
  classical
  let c := fun q => GoldbachMajorArc.coefficient q n
  have hmain := mul_le_mul_of_nonneg_right (hard_ramanujan_floor hP hn) hW
  have hdiff : (∑ q ∈ Icc 1 P, c q * K q) =
      (∑ q ∈ Icc 1 P, c q * (W : ℂ)) +
      ∑ q ∈ Icc 1 P, c q * (K q - (W : ℂ)) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun q _ => by ring
  have herr : ‖∑ q ∈ Icc 1 P, c q * (K q - (W : ℂ))‖ ≤ (P : ℝ)*T := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _q ∈ Icc 1 P, T := by
        apply sum_le_sum
        intro q hq
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hard_ramanujan_norm_le_one n q (mem_Icc.mp hq).1)
          (norm_nonneg _)).trans (by simpa using htail q hq)
      _ = _ := by simp [Nat.card_Icc,nsmul_eq_mul]
  have hreal := (abs_le.mp (Complex.abs_re_le_norm (∑ q ∈ Icc 1 P, c q * (K q - (W:ℂ))))).1
  change W/6 ≤ (∑ q ∈ Icc 1 P, c q * K q).re
  rw [hdiff,Complex.add_re,Complex.re_sum]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,← sum_mul]
  dsimp [c] at *
  linarith

end

theorem window_wave_parseval (I : Finset ℕ) (w : ℕ → ℝ) :
    (∫ x in (0 : ℝ)..1, ‖windowWave I w x‖^2) = ∑ i ∈ I, (w i)^2 := by
  classical
  let a (i : I) : ℤ := (i : ℕ)
  let v (i : I) : ℝ := w i
  have hw (x : ℝ) : windowWave I w x = weightedFourier a v x := by
    unfold windowWave weightedFourier
    rw [← Finset.sum_attach I, Finset.attach_eq_univ]
  simp_rw [hw]
  have hm := weightedFourier_even_moment a v 1
  simp only [Nat.mul_one, Fin.sum_univ_one, Fin.prod_univ_one] at hm
  rw [hm, ← Finset.sum_attach I (fun i => (w i)^2), Finset.attach_eq_univ]
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) I)
  intro p
  have he (q : Fin 1 → I) : a (p 0) = a (q 0) ↔ p=q := by
    constructor
    · intro h
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      apply Subtype.ext
      change ((p 0 : ℕ) : ℤ) = ((q 0 : ℕ) : ℤ) at h
      exact Int.ofNat_inj.mp h
    · rintro rfl
      rfl
  simp [he, a, v, Equiv.funUnique, pow_two]

theorem window_product_integral_le (J V : Finset ℕ) (u v : ℕ → ℝ) :
    (∫ x in (0 : ℝ)..1, ‖windowWave J u x * windowWave V v x‖) ≤
      ((∑ i ∈ J, (u i)^2) + (∑ i ∈ V, (v i)^2)) / 2 := by
  have cw (I : Finset ℕ) (w : ℕ → ℝ) : Continuous (windowWave I w) :=
    continuous_finsetSum I (fun p _ => continuous_const.mul (continuous_phase _))
  have hf : Continuous (fun x => ‖windowWave J u x‖^2) := (cw J u).norm.pow 2
  have hg : Continuous (fun x => ‖windowWave V v x‖^2) := (cw V v).norm.pow 2
  calc
    _ ≤ ∫ x in (0 : ℝ)..1, (‖windowWave J u x‖^2 + ‖windowWave V v x‖^2)/2 := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (((cw J u).mul (cw V v)).norm.intervalIntegrable _ _)
        (((hf.add hg).div_const 2).intervalIntegrable _ _)
      intro x hx
      change ‖windowWave J u x * windowWave V v x‖ ≤ (‖windowWave J u x‖^2 + ‖windowWave V v x‖^2)/2
      rw [norm_mul]
      nlinarith [sq_nonneg (‖windowWave J u x‖ - ‖windowWave V v x‖)]
    _ = _ := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add
        (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
        window_wave_parseval, window_wave_parseval]

theorem frozen_log_product_integral_le (t H W : ℕ)
    (hW : 0<W) (hH : H ≤ W) (hend : W ≤ t/2) :
    (∫ x in (0 : ℝ)..1, ‖frozenLogProduct t H W x‖) ≤
      2*(W : ℝ)*Real.log (2*(t : ℝ))^2 := by
  let J := (Finset.Icc W (2*W-1)).filter Nat.Prime
  let V := (Finset.Icc (t+1-2*W) (t+H-1-W)).filter Nat.Prime
  have hJ : J.card ≤ 2*W := by
    apply (Finset.card_filter_le _ _).trans
    rw [Nat.card_Icc]
    omega
  have hV : V.card ≤ 2*W := by
    apply (Finset.card_filter_le _ _).trans
    rw [Nat.card_Icc]
    omega
  have hs (I : Finset ℕ) (hcard : I.card ≤ 2*W)
      (hp : ∀ p ∈ I, p.Prime ∧ p ≤ 2*t) :
      (∑ p ∈ I, (Real.log (p : ℝ))^2) ≤ 2*(W : ℝ)*Real.log (2*(t : ℝ))^2 := calc
    _ ≤ ∑ _p ∈ I, Real.log (2*(t : ℝ))^2 := by
      apply Finset.sum_le_sum
      intro p h
      have hpr := (hp p h).1
      apply pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hpr.one_le))
      exact Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast (hp p h).2)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
  have e₁ := hs J hJ (fun p hp => ⟨(Finset.mem_filter.mp hp).2, by
    have hu := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    omega⟩)
  have e₂ := hs V hV (fun p hp => ⟨(Finset.mem_filter.mp hp).2, by
    have hu := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    omega⟩)
  exact (window_product_integral_le J V _ _).trans (by linarith only [e₁,e₂])

section
open Finset

theorem interval_wave_off_center (l r : ℕ) (x : ℝ)
    (hx : 0 < |x|) (hhalf : |x| ≤ 1/2) :
    ‖windowWave (Finset.Icc l r) (fun _ => 1) x‖ ≤ 1 / (2*|x|) := by
  classical
  let z := phase 1 x
  have hz : ‖z‖ = 1 := norm_phase_one 1 x
  have hsin := Real.mul_abs_le_abs_sin (x := Real.pi*x) (by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hhalf)])
  have hphase : z = Complex.exp (Complex.I * ((2*Real.pi*x : ℝ) : ℂ)) := by
    dsimp [z,phase]
    push_cast
    congr 1
    ring
  have hnorm : 4*|x| ≤ ‖z-1‖ := by
    rw [hphase,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
      show 2*Real.pi*x/2 = Real.pi*x by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    rw [abs_mul,abs_of_pos Real.pi_pos,
      show (2 / Real.pi) * (Real.pi*|x|) = 2*|x| by field_simp] at hsin
    linarith
  have hpow (p : ℕ) : phase (p : ℤ) x = z^p := by
    dsimp [z,phase]
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  by_cases hle : l ≤ r
  · have hset : Finset.Icc l r = Finset.Ico l (r+1) := by
      ext j
      simp only [Finset.mem_Icc,Finset.mem_Ico]
      omega
    have hsum : windowWave (Finset.Icc l r) (fun _ => 1) x =
        ∑ p ∈ Finset.Ico l (r+1), z^p := by simp [windowWave,hset,hpow]
    rw [hsum, geom_sum_Ico (show z ≠ 1 by intro he; simp [he] at hnorm; linarith) (by omega),
      norm_div]
    have hn : ‖z^(r+1) - z^l‖ ≤ 2 := by simpa [norm_pow,hz,one_add_one_eq_two] using norm_sub_le (z^(r+1)) (z^l)
    apply (div_le_div_iff₀ (by linarith : 0 < ‖z-1‖) (by positivity : 0 < 2*|x|)).mpr
    linarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ 2*|x| by positivity)]
  · simp [windowWave,Finset.Icc_eq_empty_of_lt (by omega : r < l)]

theorem tail_coefficient_periodic (J V : Finset ℕ) (n : ℕ) :
    Function.Periodic (fun x => windowWave J (fun _ => 1) x *
      windowWave V (fun _ => 1) x * phase (-(n : ℤ)) x) 1 := by
  have hphase (j : ℤ) (x : ℝ) : phase j (x+1) = phase j x := by
    unfold phase
    push_cast
    rw [show 2*Real.pi*(j:ℂ)*((x:ℂ)+1)*Complex.I =
      2*Real.pi*(j:ℂ)*(x:ℂ)*Complex.I + (j:ℂ)*(2*Real.pi*Complex.I) by ring,
      Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  intro x
  simp only [windowWave,hphase]

open MeasureTheory in
theorem positive_half_tail (F : ℝ → ℂ) (hc : Continuous F) (a : ℝ)
    (ha : 0 < a) (hh : a ≤ 1/2)
    (hcap : ∀ x ∈ Set.Icc a (1/2:ℝ), ‖F x‖ ≤ x^(-2:ℤ)) :
    ‖∫ x in a..(1/2:ℝ), F x‖ ≤ 1/a := by
  have hn : (0:ℝ) ∉ Set.uIcc a (1/2) := by
    rw [Set.uIcc_of_le hh, Set.mem_Icc]
    exact fun h => ha.not_ge h.1
  have hu : ContinuousOn (fun x : ℝ => x^(-2:ℤ)) (Set.uIcc a (1/2)) :=
    (continuousOn_zpow₀ (-2:ℤ)).mono (fun x hx he => hn ((show x=0 from he) ▸ hx))
  apply (intervalIntegral.norm_integral_le_integral_norm hh).trans
  apply (intervalIntegral.integral_mono_on hh (hc.norm.intervalIntegrable _ _)
    (hu.intervalIntegrable) hcap).trans
  rw [integral_zpow (Or.inr ⟨by decide, hn⟩)]
  norm_num [one_div]
  linarith

open MeasureTheory in
theorem hard_interval_tail (l r u v n : ℕ) (a : ℝ) (ha : 0 < a) (hh : a ≤ 1/2) :
    let F := fun x => windowWave (Finset.Icc l r) (fun _ => 1) x *
      windowWave (Finset.Icc u v) (fun _ => 1) x * phase (-(n : ℤ)) x
    ‖(∫ x in (-a)..a, F x) - (∫ x in (0:ℝ)..1, F x)‖ ≤ 2/a := by
  intro F
  have wave (L R : ℕ) : Continuous (windowWave (Finset.Icc L R) (fun _ => 1)) :=
    continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_phase _)
  have hc : Continuous F := ((wave l r).mul (wave u v)).mul (continuous_phase _)
  have hperiod : (∫ x in (-(1/2):ℝ)..(1/2:ℝ), F x) = ∫ x in (0:ℝ)..1, F x := by
    have h := (tail_coefficient_periodic (Finset.Icc l r) (Finset.Icc u v) n).intervalIntegral_add_eq (-(1/2)) 0
    change (∫ x in (-(1/2):ℝ)..(-(1/2)+1:ℝ), F x) = ∫ x in (0:ℝ)..(0+1:ℝ), F x at h
    norm_num at h
    exact h
  have hboth (x : ℝ) (hx : 0 < |x|) (hx' : |x| ≤ 1/2) : ‖F x‖ ≤ (|x|)^(-2:ℤ) := by
    dsimp only [F]
    rw [norm_mul,norm_phase_one,mul_one,norm_mul]
    apply (mul_le_mul (interval_wave_off_center l r x hx hx') (interval_wave_off_center u v x hx hx')
      (norm_nonneg _) (by positivity)).trans
    rw [show (|x|)^(-2:ℤ) = (|x|^2)⁻¹ by simp]
    field_simp
    nlinarith [sq_pos_of_pos hx]
  have hp : ‖∫ x in a..(1/2:ℝ), F x‖ ≤ 1/a := positive_half_tail F hc a ha hh fun x hx => by
    have h := abs_of_pos (ha.trans_le hx.1)
    simpa only [h] using hboth x (by simpa only [h] using ha.trans_le hx.1) (by simpa only [h] using hx.2)
  have hm : ‖∫ x in (-(1/2):ℝ)..(-a), F x‖ ≤ 1/a := by
    rw [← intervalIntegral.integral_comp_neg]
    apply positive_half_tail (fun x => F (-x)) (hc.comp continuous_neg) a ha hh
    intro x hx
    have h : |-x| = x := by rw [abs_neg,abs_of_pos (ha.trans_le hx.1)]
    simpa only [h] using hboth (-x) (by simpa only [h] using ha.trans_le hx.1) (by simpa only [h] using hx.2)
  have hadd : (∫ x in (-(1/2):ℝ)..(-a), F x) + (∫ x in (-a)..a, F x) +
      (∫ x in a..(1/2:ℝ), F x) = ∫ x in (0:ℝ)..1, F x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),hperiod]
  rw [← hadd,show ∀ l m r : ℂ, m-(l+m+r) = -(l+r) by intros; ring,norm_neg]
  exact (norm_add_le _ _).trans ((add_le_add hm hp).trans_eq (by ring))

-- Evaluating a complete frozen interval convolution gives W on the entire row.
theorem frozen_window_arc_error (t H W z : ℕ) (hz : z < H) (hW : 0 < W ∧ W ≤ t/2)
    (a : ℝ) (ha : 0 < a) (hh : a ≤ 1/2) :
    let J := Finset.Icc W (2*W-1)
    let V := Finset.Icc (t+1-2*W) (t+H-1-W)
    ‖(∫ x in (-a)..a, windowWave J (fun _ => 1) x * windowWave V (fun _ => 1) x *
      phase (-(↑(t+z) : ℤ)) x) - (W : ℂ)‖ ≤ 2/a := by
  have h := hard_interval_tail W (2*W-1) (t+1-2*W) (t+H-1-W) (t+z) a ha hh
  simpa only [frozen_interval_coefficient t H W z hz hW] using h
theorem frozen_cutoff_main_lower (t H W z P Q₀ : ℕ) (hz : z < H)
    (hW : 0 < W ∧ W ≤ t/2) (hP : 0 < P) (hQ : 2 ≤ Q₀) (heven : Even (t+z))
    (hsize : 12 * P^2 * Q₀ ≤ W) :
    let J := Finset.Icc W (2*W-1)
    let V := Finset.Icc (t+1-2*W) (t+H-1-W)
    let a := fun q : ℕ => 1 / ((q:ℝ)*Q₀)
    let K := fun q : ℕ => ∫ x in (-a q)..(a q),
      windowWave J (fun _ => 1) x * windowWave V (fun _ => 1) x *
        phase (-(↑(t+z) : ℤ)) x
    (W : ℝ)/6 ≤ (∑ q ∈ Finset.Icc 1 P, GoldbachMajorArc.coefficient q (t+z)*K q).re := by
  intro J V a K
  apply hard_window_model_lower hP heven (W:ℝ) (2*(P:ℝ)*Q₀) (by positivity) K
  · intro q hq
    have hq₁ : 1 ≤ (q:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).1
    have hqP : (q:ℝ) ≤ P := by exact_mod_cast (Finset.mem_Icc.mp hq).2
    have hQ' : 2 ≤ (Q₀:ℝ) := by exact_mod_cast hQ
    have hprod : (2:ℝ) ≤ q*Q₀ := by nlinarith [mul_nonneg (sub_nonneg.mpr hq₁) (Nat.cast_nonneg Q₀ : (0:ℝ) ≤ Q₀)]
    have hapos : 0 < a q := by dsimp [a]; positivity
    have hahalf : a q ≤ 1/2 := by
      dsimp [a]
      exact one_div_le_one_div_of_le (by norm_num) hprod
    apply (frozen_window_arc_error t H W z hz hW (a q) hapos hahalf).trans
    dsimp [a]
    rw [div_div_eq_mul_div, div_one]
    nlinarith [mul_le_mul_of_nonneg_right hqP (Nat.cast_nonneg Q₀ : (0:ℝ) ≤ Q₀)]
  · have hsize' : 12*(P:ℝ)^2*Q₀ ≤ W := by exact_mod_cast hsize
    nlinarith
end

section
open MeasureTheory

def arcPacket (v : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (Set.Iic v).indicator f (toIocMod (show (0:ℝ)<1 by norm_num) (-v) x)

theorem arcPacket_periodic (v : ℝ) (f : ℝ → ℂ) : Function.Periodic (arcPacket v f) 1 := by
  intro x
  simp [arcPacket, toIocMod_add_right]

theorem arcPacket_interval (v : ℝ) (f : ℝ → ℂ) (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable (arcPacket v f) volume a b := by
  apply (arcPacket_periodic v f).intervalIntegrable (t := -v) one_ne_zero _ a b
  have hi := hf.intervalIntegrable (μ := volume) (-v) (-v+1)
  have hind : IntervalIntegrable ((Set.Iic v).indicator f) volume (-v) (-v+1) :=
    ⟨hi.1.indicator measurableSet_Iic, hi.2.indicator measurableSet_Iic⟩
  apply hind.congr
  intro x hx
  rw [Set.uIoc_of_le (by linarith)] at hx
  simp [arcPacket, (toIocMod_eq_self zero_lt_one).mpr hx]

theorem packet_phase_add (z : ℤ) (a x : ℝ) :
    phase z (a+x) = phase z a * phase z x := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem packet_phase_periodic (z : ℤ) : Function.Periodic (phase z) 1 := by
  intro x
  rw [packet_phase_add]
  have hz : phase z 1 = 1 := by
    unfold phase
    push_cast
    rw [show 2 * (Real.pi : ℂ) * (z:ℂ) * 1 * Complex.I =
      (z:ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I]
  rw [hz, mul_one]

theorem translated_arc_coefficient (v c : ℝ) (hv : 0≤v) (hwidth : v≤1/2)
    (f : ℝ → ℂ) (z : ℤ) :
    (∫ x in (0:ℝ)..1, arcPacket v f (x-c) * phase z x) =
      phase z c * ∫ x in -v..v, f x * phase z x := by
  let G := fun x => arcPacket v f x * phase z x
  have hp : Function.Periodic G 1 := (arcPacket_periodic _ _).mul (packet_phase_periodic _)
  have he (x : ℝ) : arcPacket v f (x-c) * phase z x = phase z c * G (x-c) := by
    dsimp [G]
    have h := packet_phase_add z c (x-c)
    rw [show c+(x-c)=x by ring] at h
    rw [h]
    ring
  have hperiod := hp.intervalIntegral_add_eq (-c) (-v)
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right]
  congr 1
  rw [zero_sub, show 1-c = -c+1 by ring, hperiod]
  calc
    _ = ∫ x in -v..-v+1, (Set.Iic v).indicator (fun x => f x * phase z x) x := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
      intro x hx
      have hmem : x ∈ Set.Ioc (-v) (-v+1) := ⟨hx.1,hx.2.le⟩
      simp only [G, arcPacket, (toIocMod_eq_self zero_lt_one).mpr hmem]
      by_cases h : x ∈ Set.Iic v <;> simp [Set.indicator, h]
    _ = _ := intervalIntegral.integral_indicator (show v ∈ Set.Icc (-v) (-v+1) by
      constructor <;> linarith)

def rationalArcPacket (v : ℕ → ℝ) (f : ℝ → ℂ) (q a : ℕ) (x : ℝ) : ℂ :=
  (GoldbachMajorArc.unitMean q a)^2 * arcPacket (v q) f (x-(a:ℝ)/q)

theorem rationalArcPacket_interval (v : ℕ → ℝ) (f : ℝ → ℂ) (hf : Continuous f) (q a : ℕ) :
    IntervalIntegrable (rationalArcPacket v f q a) volume 0 1 := by
  let c : ℝ := (a:ℝ)/q
  have ht := (arcPacket_interval (v q) f hf (0-c) (1-c)).comp_sub_right c
  change IntervalIntegrable (fun x : ℝ => (GoldbachMajorArc.unitMean q a)^2 * arcPacket (v q) f (x-c)) volume 0 1
  simpa only [sub_add_cancel] using ht.const_mul ((GoldbachMajorArc.unitMean q a)^2)

theorem rationalArcPacket_coefficient (v : ℕ → ℝ) (f : ℝ → ℂ) (q a n : ℕ)
    (hv : 0 ≤ v q) (hwidth : v q ≤ 1/2) :
    (∫ x in (0:ℝ)..1, rationalArcPacket v f q a x * phase (-(n:ℤ)) x) =
    ((GoldbachMajorArc.unitMean q a)^2 *
      GoldbachMajorArc.phase (-(n:ℝ)*((a:ℝ)/q))) *
      ∫ β in -(v q)..v q, f β * phase (-(n:ℤ)) β := by
  have hp : phase (-(n:ℤ)) ((a:ℝ)/q) = GoldbachMajorArc.phase (-(n:ℝ)*((a:ℝ)/q)) := by
    unfold phase GoldbachMajorArc.phase
    push_cast
    congr 1
    ring
  unfold rationalArcPacket
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul, translated_arc_coefficient _ _ hv hwidth, hp]

def hardArcPacketModel (P : ℕ) (v : ℕ → ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  ∑ q ∈ Finset.Icc 1 P, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
    rationalArcPacket v f q a

theorem hardArcPacketModel_interval (P : ℕ) (v : ℕ → ℝ) (f : ℝ → ℂ) (hf : Continuous f) :
    IntervalIntegrable (hardArcPacketModel P v f) volume 0 1 :=
  IntervalIntegrable.sum _ (fun q _ => IntervalIntegrable.sum _
    (fun a _ => rationalArcPacket_interval v f hf q a))

theorem hardArcPacketModel_coefficient (P n : ℕ) (v : ℕ → ℝ) (f : ℝ → ℂ)
    (hf : Continuous f) (hv : ∀ q ∈ Finset.Icc 1 P, 0 ≤ v q ∧ v q ≤ 1/2) :
    (∫ x in (0:ℝ)..1, hardArcPacketModel P v f x * phase (-(n:ℤ)) x) =
      ∑ q ∈ Finset.Icc 1 P, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ((GoldbachMajorArc.unitMean q a)^2 *
          GoldbachMajorArc.phase (-(n:ℝ)*((a:ℝ)/q))) *
          ∫ β in -(v q)..v q, f β * phase (-(n:ℤ)) β := by
  classical
  let z := -(n:ℤ)
  have hi (q a : ℕ) : IntervalIntegrable (fun x => rationalArcPacket v f q a x * phase z x)
      volume 0 1 := (rationalArcPacket_interval v f hf q a).mul_continuousOn
        (continuous_phase z).continuousOn
  simp only [hardArcPacketModel, Finset.sum_apply, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro q hq
    rw [intervalIntegral.integral_finsetSum (fun a _ => hi q a)]
    apply Finset.sum_congr rfl
    intro a _
    exact rationalArcPacket_coefficient v f q a n (hv q hq).1 (hv q hq).2
  · intro q _
    exact ⟨integrable_finsetSum _ (fun a _ => (hi q a).1),
      integrable_finsetSum _ (fun a _ => (hi q a).2)⟩
end

section
open Finset

theorem unit_ramanujan_norm_le {q : ℕ} (hq : 0 < q) :
    ‖GoldbachMajorArc.ram q 1‖ ≤ 1 := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [GoldbachMajorArc.ram_one]
  | prime_pow p j hp hj =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hpow (i : ℕ) : ¬p ^ (i + 1) ∣ 1 :=
      fun h => hp.not_dvd_one ((dvd_pow_self p (Nat.succ_ne_zero i)).trans h)
    rw [GoldbachMajorArc.ram_primePower p k 1 hp, ite_eq_right (hpow k)]
    cases k with
    | zero => simp
    | succ m => simp [hpow m]
  | coprime a b ha hb hc ia ib =>
    rw [GoldbachMajorArc.ram_mul (by omega) (by omega) hc, norm_mul]
    exact (mul_le_mul_of_nonneg_right (ia (by omega)) (norm_nonneg _)).trans
      (by simpa using ib (by omega))

theorem reduced_center_mean_norm_le {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) :
    ‖GoldbachMajorArc.unitMean q a‖ ≤ 1 / (q.totient : ℝ) := by
  rw [GoldbachMajorArc.unitMean_eq_ram ha, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (unit_ramanujan_norm_le hq) (Nat.cast_nonneg _)

theorem reduced_center_square_mass (P : ℕ) :
    (∑ q ∈ Icc 1 P, ∑ a ∈ (range q).filter (fun a => a.Coprime q),
      ‖GoldbachMajorArc.unitMean q a‖ ^ 2) ≤ (1 + Real.log P)^2 := by
  refine le_trans (sum_le_sum fun q hq => ?_) (ShortAP.sum_inv_totient_le P)
  have hpos := (mem_Icc.mp hq).1
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hpos
  have hcard : ((range q).filter fun a => a.Coprime q).card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    exact congrArg Finset.card (by ext a; simp [Nat.coprime_comm])
  calc
    _ ≤ ∑ _a ∈ (range q).filter (fun a => a.Coprime q), (1 / (q.totient : ℝ))^2 :=
      sum_le_sum fun a ha => pow_le_pow_left₀ (norm_nonneg _)
        (reduced_center_mean_norm_le hpos (mem_filter.mp ha).2) 2
    _ = _ := by simp only [sum_const, nsmul_eq_mul, hcard]; field_simp
end

section
open Finset MeasureTheory

theorem translated_arc_integral_norm (v c : ℝ) (hv : 0≤v) (hwidth : v≤1/2)
    (f : ℝ → ℂ) :
    (∫ x in (0:ℝ)..1, ‖arcPacket v f (x-c)‖) = ∫ β in -v..v, ‖f β‖ := by
  have h (x : ℝ) :
      arcPacket v (fun β => (‖f β‖ : ℂ)) x = (‖arcPacket v f x‖ : ℂ) := by
    unfold arcPacket
    by_cases hx : toIocMod (show (0:ℝ)<1 by norm_num) (-v) x ∈ Set.Iic v <;> simp [hx]
  apply Complex.ofReal_injective
  simpa only [phase, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
    one_mul, mul_one, h, intervalIntegral.integral_ofReal] using
    translated_arc_coefficient v c hv hwidth (fun β => (‖f β‖ : ℂ)) 0

theorem hard_arc_integral_norm_le (P : ℕ) (v : ℕ → ℝ) (f : ℝ → ℂ)
    (hf : Continuous f) (hv : ∀ q ∈ Finset.Icc 1 P, 0 ≤ v q ∧ v q ≤ 1/2) :
    (∫ x in (0:ℝ)..1, ‖hardArcPacketModel P v f x‖) ≤
      ∑ q ∈ Finset.Icc 1 P, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ‖GoldbachMajorArc.unitMean q a‖^2 * ∫ β in -(v q)..v q, ‖f β‖ := by
  classical
  let A q := (Finset.range q).filter (fun a => a.Coprime q)
  let m q a x := ‖rationalArcPacket v f q a x‖
  have hi (q a : ℕ) : IntervalIntegrable (m q a) volume 0 1 :=
    (rationalArcPacket_interval v f hf q a).norm
  have hs (q : ℕ) : IntervalIntegrable (fun x => ∑ a ∈ A q, m q a x) volume 0 1 :=
    ⟨integrable_finsetSum _ (fun a _ => (hi q a).1), integrable_finsetSum _ (fun a _ => (hi q a).2)⟩
  calc
    _ ≤ ∫ x in (0:ℝ)..1, ∑ q ∈ Finset.Icc 1 P, ∑ a ∈ A q, m q a x := by
      apply intervalIntegral.integral_mono_on zero_le_one (hardArcPacketModel_interval P v f hf).norm
        ⟨integrable_finsetSum _ (fun q _ => (hs q).1), integrable_finsetSum _ (fun q _ => (hs q).2)⟩
      intro x hx
      simp only [hardArcPacketModel, Finset.sum_apply]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun q _ => norm_sum_le _ _))
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum (fun q _ => hs q)]
      apply Finset.sum_congr rfl
      intro q hq
      rw [intervalIntegral.integral_finsetSum (fun a _ => hi q a)]
      apply Finset.sum_congr rfl
      intro a _
      simp only [m, rationalArcPacket, norm_mul, norm_pow, intervalIntegral.integral_const_mul,
        translated_arc_integral_norm _ _ (hv q hq).1 (hv q hq).2]

theorem hard_window_model_norm_le (P : ℕ) (v : ℕ → ℝ) (J V : Finset ℕ)
    (hv : ∀ q ∈ Finset.Icc 1 P, 0 ≤ v q ∧ v q ≤ 1/2)
    (S : ℝ) (hS : (∑ q ∈ Finset.Icc 1 P, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ‖GoldbachMajorArc.unitMean q a‖^2) ≤ S) :
    (∫ x in (0:ℝ)..1, ‖hardArcPacketModel P v
      (fun β => windowWave J (fun _ => 1) β * windowWave V (fun _ => 1) β) x‖) ≤
    S * (((J.card : ℝ) + V.card)/2) := by
  classical
  let F := fun β => windowWave J (fun _ => 1) β * windowWave V (fun _ => 1) β
  have cw (I : Finset ℕ) : Continuous (windowWave I (fun _ => 1)) :=
    continuous_finsetSum I (fun p _ => continuous_const.mul (continuous_phase _))
  have hf : Continuous F := (cw J).mul (cw V)
  have periodic_wave (I : Finset ℕ) : Function.Periodic (windowWave I (fun _ => 1)) 1 := by
    intro x
    apply Finset.sum_congr rfl
    intro p _
    rw [packet_phase_periodic (p:ℤ) x]
  have pf : Function.Periodic F 1 := (periodic_wave J).mul (periodic_wave V)
  have pn : Function.Periodic (fun x => ‖F x‖) 1 := fun x => congrArg norm (pf x)
  have he (q : ℕ) (hq : q ∈ Finset.Icc 1 P) :
      (∫ β in -(v q)..v q, ‖F β‖) ≤ ((J.card : ℝ) + V.card)/2 := calc
    _ ≤ ∫ β in (-(1/2):ℝ)..1/2, ‖F β‖ :=
        intervalIntegral.integral_mono_interval (neg_le_neg (hv q hq).2) (by linarith [(hv q hq).1])
          (hv q hq).2 (Filter.Eventually.of_forall fun _ => norm_nonneg _) (hf.norm.intervalIntegrable _ _)
    _ = ∫ β in (0:ℝ)..1, ‖F β‖ := by
      convert pn.intervalIntegral_add_eq (-(1/2)) 0 using 1 <;> norm_num
    _ ≤ _ := by simpa [F] using (window_product_integral_le J V (fun _ => 1) (fun _ => 1))
  apply (hard_arc_integral_norm_le P v F hf hv).trans
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 P, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ‖GoldbachMajorArc.unitMean q a‖^2 * (((J.card : ℝ) + V.card)/2) :=
      Finset.sum_le_sum (fun q hq => Finset.sum_le_sum
        (fun a _ => mul_le_mul_of_nonneg_left (he q hq) (sq_nonneg _)))
    _ ≤ _ := by
      simp_rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hS (by positivity)
theorem hard_window_model_norm_log (P : ℕ) (v : ℕ → ℝ) (J V : Finset ℕ)
    (hv : ∀ q ∈ Finset.Icc 1 P, 0 ≤ v q ∧ v q ≤ 1/2) :
    (∫ x in (0:ℝ)..1, ‖hardArcPacketModel P v
      (fun β => windowWave J (fun _ => 1) β * windowWave V (fun _ => 1) β) x‖) ≤
    (1 + Real.log P)^2 * (((J.card : ℝ) + V.card)/2) :=
  hard_window_model_norm_le P v J V hv _ (reduced_center_square_mass P)
end

section
open MeasureTheory

def frozenWindowKernel (t H W : ℕ) (u : ℝ) : ℂ :=
  windowWave (Finset.Icc W (2*W-1)) (fun _ => 1) u *
    windowWave (Finset.Icc (t+1-2*W) (t+H-1-W)) (fun _ => 1) u

theorem frozenWindowKernel_continuous (t H W : ℕ) : Continuous (frozenWindowKernel t H W) := by
  have cw (I : Finset ℕ) : Continuous (windowWave I (fun _ => 1)) :=
    continuous_finsetSum I (fun p _ => continuous_const.mul (continuous_phase _))
  exact (cw _).mul (cw _)

def frozenCutoffModel (t H W P Q₀ : ℕ) : ℝ → ℂ :=
  hardArcPacketModel P (fun q => 1 / ((q:ℝ)*Q₀)) (frozenWindowKernel t H W)

theorem frozen_cutoff_integrable (t H W P Q₀ : ℕ) :
    IntervalIntegrable (frozenCutoffModel t H W P Q₀) volume 0 1 :=
  hardArcPacketModel_interval _ _ _ (frozenWindowKernel_continuous ..)

theorem frozen_cutoff_coefficient_lower (t H W z P Q₀ : ℕ) (hz : z < H)
    (hW : 0 < W ∧ W ≤ t/2) (hP : 0 < P) (hQ : 2 ≤ Q₀) (heven : Even (t+z))
    (hsize : 12*P^2*Q₀ ≤ W) :
    (W:ℝ)/6 ≤ (∫ u in (0:ℝ)..1, frozenCutoffModel t H W P Q₀ u *
      phase (-(↑(t+z) : ℤ)) u).re := by
  unfold frozenCutoffModel
  rw [hardArcPacketModel_coefficient _ _ _ _ (frozenWindowKernel_continuous ..)]
  · simp_rw [← Finset.sum_mul, GoldbachMajorArc.sum_centers_eq_coefficient]
    exact frozen_cutoff_main_lower t H W z P Q₀ hz hW hP hQ heven hsize
  · intro q hq
    have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).1
    have hQ' : 2 ≤ (Q₀:ℝ) := by exact_mod_cast hQ
    have h2 : (2:ℝ) ≤ q*Q₀ := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hq') (Nat.cast_nonneg Q₀ : (0:ℝ) ≤ Q₀)]
    exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) h2⟩

theorem frozenWindowKernel_size (t H W : ℕ) (hW : 0 < W) (hH : H ≤ W) :
    (((Finset.Icc W (2*W-1)).card : ℝ) + (Finset.Icc (t+1-2*W) (t+H-1-W)).card)/2 ≤ 2*(W:ℝ) := by
  simp only [Nat.card_Icc]
  have hJ : 2*W-1+1-W ≤ 2*W := by omega
  have hV : t+H-1-W+1-(t+1-2*W) ≤ 2*W := by omega
  have j : ((2*W-1+1-W : ℕ):ℝ) ≤ 2*(W:ℝ) := by exact_mod_cast hJ
  have v : ((t+H-1-W+1-(t+1-2*W) : ℕ):ℝ) ≤ 2*(W:ℝ) := by exact_mod_cast hV
  linarith

theorem frozen_cutoff_bounds (t H W P Q₀ : ℕ)
    (hW : 0 < W) (hH : H ≤ W) (hWx : W ≤ t/2) (hP : 0 < P) (hQ : 2 ≤ Q₀)
    (hsize : 12*P^2*Q₀ ≤ W) :
    IntervalIntegrable (frozenCutoffModel t H W P Q₀) volume 0 1 ∧
    (∀ z < H, Even (t+z) → (W:ℝ)/6 ≤ (∫ u in (0:ℝ)..1,
      frozenCutoffModel t H W P Q₀ u * phase (-(↑(t+z) : ℤ)) u).re) ∧
    (∫ u in (0:ℝ)..1, ‖frozenCutoffModel t H W P Q₀ u-frozenLogProduct t H W u‖) ≤
      2*(W:ℝ)*((1+Real.log P)^2+Real.log (2*(t:ℝ))^2) := by
  have hm := frozen_cutoff_integrable t H W P Q₀
  refine ⟨hm, fun z hz he => frozen_cutoff_coefficient_lower t H W z P Q₀ hz ⟨hW,hWx⟩ hP hQ he hsize, ?_⟩
  let model := frozenCutoffModel t H W P Q₀
  let prime := frozenLogProduct t H W
  have hp : IntervalIntegrable prime volume 0 1 := (continuous_frozenLogProduct ..).intervalIntegrable _ _
  have hmodel : (∫ u in (0:ℝ)..1, ‖model u‖) ≤ (1+Real.log P)^2*(2*(W:ℝ)) := by
    apply (hard_window_model_norm_log P _ _ _ ?_).trans
    · exact mul_le_mul_of_nonneg_left (frozenWindowKernel_size t H W hW hH) (sq_nonneg _)
    · intro q hq
      have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).1
      have hQ' : 2 ≤ (Q₀:ℝ) := by exact_mod_cast hQ
      have h2 : (2:ℝ) ≤ q*Q₀ := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hq') (Nat.cast_nonneg Q₀ : (0:ℝ) ≤ Q₀)]
      exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) h2⟩
  have hprime := frozen_log_product_integral_le t H W hW hH (by omega)
  change (∫ u in (0:ℝ)..1, ‖model u-prime u‖) ≤ _
  calc
    _ ≤ ∫ u in (0:ℝ)..1, ‖model u‖+‖prime u‖ := by
      apply intervalIntegral.integral_mono_on (by norm_num) (hm.sub hp).norm (hm.norm.add hp.norm)
      exact fun u _ => norm_sub_le _ _
    _ = (∫ u in (0:ℝ)..1, ‖model u‖)+(∫ u in (0:ℝ)..1, ‖prime u‖) :=
      intervalIntegral.integral_add hm.norm hp.norm
    _ ≤ _ := by dsimp [prime] at *; linarith only [hmodel,hprime]
end

def cutoffWidth (T q : ℕ) : ℝ := 1 / ((q:ℝ)*T)

def inCutoffArc (T q a : ℕ) (u : ℝ) : Prop :=
  ∃ (k : ℤ) (β : ℝ), u = (a:ℝ)/q + k + β ∧ β ∈ Set.Ioc (-cutoffWidth T q) (cutoffWidth T q)

theorem cutoff_packet_at {T q a : ℕ} {u β : ℝ} (k : ℤ)
    (hu : u = (a:ℝ)/q + k + β) (hβ : β ∈ Set.Ioc (-cutoffWidth T q) (cutoffWidth T q))
    (hw : cutoffWidth T q ≤ 1/2) (f : ℝ → ℂ) :
    arcPacket (cutoffWidth T q) f (u - (a:ℝ)/q) = f β := by
  have hm : toIocMod (show (0:ℝ)<1 by norm_num) (-cutoffWidth T q) (u-(a:ℝ)/q) = β := by
    apply (toIocMod_eq_iff _).mpr
    refine ⟨⟨hβ.1, by linarith [hβ.2]⟩, k, ?_⟩
    simp [hu]
    ring
  unfold arcPacket
  rw [hm,Set.indicator_of_mem hβ.2]

theorem cutoff_packet_outside {T q a : ℕ} {u : ℝ} (h : ¬ inCutoffArc T q a u)
    (f : ℝ → ℂ) : arcPacket (cutoffWidth T q) f (u - (a:ℝ)/q) = 0 := by
  let d := u-(a:ℝ)/q
  let w := cutoffWidth T q
  let y := toIocMod (show (0:ℝ)<1 by norm_num) (-w) d
  have hy : ¬ y ≤ w := by
    intro hy
    have ⟨hy',k,hk⟩ := (toIocMod_eq_iff (show (0:ℝ)<1 by norm_num)).mp (rfl :
      toIocMod (show (0:ℝ)<1 by norm_num) (-w) d = y)
    apply h
    refine ⟨k, y, ?_, hy'.1, hy⟩
    simp [d] at hk
    linarith
  exact Set.indicator_of_notMem hy f

theorem cutoff_center_unique {P T q r a c : ℕ} {u : ℝ}
    (hT : 2*P < T) (hq : 0<q) (hqP : q≤P) (hr : 0<r) (hrP : r≤P)
    (ha : a<q) (hc : c<r) (hac : a.Coprime q) (hcc : c.Coprime r)
    (h₁ : inCutoffArc T q a u) (h₂ : inCutoffArc T r c u) : q=r ∧ a=c := by
  obtain ⟨i,x,hx,hxb⟩ := h₁
  obtain ⟨j,y,hy,hyb⟩ := h₂
  have qpos : 0<(q:ℝ) := by exact_mod_cast hq
  have rpos : 0<(r:ℝ) := by exact_mod_cast hr
  have Tpos : 0<(T:ℝ) := by exact_mod_cast (show 0<T by omega)
  have hsc : (r:ℝ)+q < T := by exact_mod_cast (show r+q<T by omega)
  let z : ℤ := (a:ℤ)*r - (c:ℤ)*q + (i-j)*q*r
  have zeq : (z:ℝ) = (y-x)*(q*r) := by
    have hxy : y-x = (a:ℝ)/q+i-((c:ℝ)/r+j) := by linarith
    rw [hxy]
    dsimp [z]
    push_cast
    field_simp
    ring
  have absx : |x| ≤ 1/((q:ℝ)*T) := abs_le.mpr ⟨hxb.1.le,hxb.2⟩
  have absy : |y| ≤ 1/((r:ℝ)*T) := abs_le.mpr ⟨hyb.1.le,hyb.2⟩
  have hz : |(z:ℝ)| < 1 := calc
    _ = |y-x| * ((q:ℝ)*r) := by rw [zeq,abs_mul,abs_of_pos (mul_pos qpos rpos)]
    _ ≤ (1/((r:ℝ)*T)+1/((q:ℝ)*T))*(q*r) :=
      mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add absy absx)) (by positivity)
    _ = ((r:ℝ)+q)/T := by field_simp; ring
    _ < 1 := (div_lt_one Tpos).mpr hsc
  have hz0 : z = 0 := by
    have zz : |z| < 1 := by exact_mod_cast hz
    obtain ⟨_,_⟩ := abs_lt.mp zz
    omega
  have hcenter : (a:ℝ)/q+i=(c:ℝ)/r+j := by
    rw [hz0, Int.cast_zero, eq_comm] at zeq
    have hxy := (mul_eq_zero.mp zeq).resolve_right (mul_pos qpos rpos).ne'
    linarith
  have af : (a:ℝ)/q < 1 := (div_lt_one qpos).mpr (by exact_mod_cast ha)
  have cf : (c:ℝ)/r < 1 := (div_lt_one rpos).mpr (by exact_mod_cast hc)
  have ij : i=j := by
    have h : |((i-j:ℤ):ℝ)| < 1 := by
      rw [Int.cast_sub,abs_lt]
      have an : 0 ≤ (a:ℝ)/q := by positivity
      have cn : 0 ≤ (c:ℝ)/r := by positivity
      constructor <;> linarith
    have hi : |i-j|<1 := by exact_mod_cast h
    obtain ⟨_,_⟩ := abs_lt.mp hi
    omega
  subst j
  have hfrac := add_right_cancel hcenter
  have hcross : a*r=c*q := by exact_mod_cast ((div_eq_div_iff qpos.ne' rpos.ne').mp hfrac)
  have qdr := hac.symm.dvd_of_dvd_mul_left (show q ∣ a*r by rw [hcross]; exact dvd_mul_left ..)
  have rdq := hcc.symm.dvd_of_dvd_mul_left (show r ∣ c*q by rw [← hcross]; exact dvd_mul_left ..)
  obtain rfl := Nat.dvd_antisymm qdr rdq
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right hq hcross⟩

theorem hard_cutoff_at {P T q a : ℕ} {u β : ℝ} (k : ℤ)
    (hT : 2*P<T) (hq : q ∈ Finset.Icc 1 P)
    (ha : a ∈ (Finset.range q).filter (fun a => a.Coprime q))
    (hu : u = (a:ℝ)/q + k + β) (hβ : β ∈ Set.Ioc (-cutoffWidth T q) (cutoffWidth T q))
    (hw : cutoffWidth T q ≤ 1/2) (f : ℝ → ℂ) :
    hardArcPacketModel P (cutoffWidth T) f u = (GoldbachMajorArc.unitMean q a)^2 * f β := by
  have hn (r : ℕ) (hr : r ∈ Finset.Icc 1 P) (c : ℕ)
      (hc : c ∈ (Finset.range r).filter (fun c => c.Coprime r))
      (hd : ¬ (q=r ∧ a=c)) : rationalArcPacket (cutoffWidth T) f r c u = 0 := by
    have hh : ¬ inCutoffArc T r c u := fun h => hd (cutoff_center_unique hT
      (Finset.mem_Icc.mp hq).1 (Finset.mem_Icc.mp hq).2
      (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2
      (Finset.mem_range.mp (Finset.mem_filter.mp ha).1) (Finset.mem_range.mp (Finset.mem_filter.mp hc).1)
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hc).2 ⟨k,β,hu,hβ⟩ h)
    simp only [rationalArcPacket,cutoff_packet_outside hh,mul_zero]
  simp only [hardArcPacketModel,Finset.sum_apply]
  rw [Finset.sum_eq_single_of_mem q hq (fun r hr h => Finset.sum_eq_zero
    (fun c hc => hn r hr c hc (fun he => h he.1.symm))),
    Finset.sum_eq_single_of_mem a ha (fun c hc h => hn q hq c hc (fun he => h he.2.symm))]
  simp only [rationalArcPacket,cutoff_packet_at k hu hβ hw]

theorem hard_cutoff_outside {P T : ℕ} {u : ℝ}
    (h : ∀ q ∈ Finset.Icc 1 P, ∀ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      ¬ inCutoffArc T q a u) (f : ℝ → ℂ) : hardArcPacketModel P (cutoffWidth T) f u = 0 := by
  simp only [hardArcPacketModel,Finset.sum_apply]
  exact Finset.sum_eq_zero (fun q hq => Finset.sum_eq_zero (fun a ha => by
    simp only [rationalArcPacket,cutoff_packet_outside (h q hq a ha),mul_zero]))

theorem cutoff_bounded_wave (I : Finset ℕ) (β : ℝ) :
    ‖windowWave I (fun _ => 1) β‖ ≤ (I.card:ℝ) := by
  unfold windowWave
  apply (norm_sum_le _ _).trans
  simp [norm_phase_one]

theorem cutoff_mean_le_one (q a : ℕ) (hq : 0<q) (ha : a.Coprime q) :
    ‖GoldbachMajorArc.unitMean q a‖ ≤ 1 := by
  apply (reduced_center_mean_norm_le hq ha).trans
  apply (div_le_one (by exact_mod_cast Nat.totient_pos.mpr hq)).mpr
  exact_mod_cast Nat.totient_pos.mpr hq

theorem cutoff_product_perturbation (A B F G : ℂ) (K E : ℝ)
    (hA : ‖A‖≤K) (hB : ‖B‖≤K) (hF : ‖F-A‖≤E) (hG : ‖G-B‖≤E) :
    ‖A*B-F*G‖ ≤ 2*K*E+E^2 := by
  have hE : 0 ≤ E := (norm_nonneg _).trans hF
  have hK : 0 ≤ K := (norm_nonneg _).trans hA
  have hg : ‖G‖ ≤ K+E := calc
    _ ≤ ‖G-B‖+‖B‖ := by simpa using norm_add_le (G-B) B
    _ ≤ _ := by linarith
  calc
    _ = ‖A*(B-G)+(A-F)*G‖ := by congr 1; ring
    _ ≤ ‖A‖*‖B-G‖+‖A-F‖*‖G‖ := by simpa only [norm_mul] using norm_add_le (A*(B-G)) ((A-F)*G)
    _ ≤ K*E+E*(K+E) := by
      rw [norm_sub_rev B G,norm_sub_rev A F]
      exact add_le_add (mul_le_mul hA hG (norm_nonneg _) hK)
        (mul_le_mul hF hg (norm_nonneg _) hE)
    _ = _ := by ring


end
end UnbalancedDigital
end

section
namespace UnbalancedDigital
noncomputable section
open scoped Classical
open MeasureTheory

def ArcApprox (I : Finset ℕ) (P T : ℕ) (E : ℝ) : Prop :=
  ∀ q ∈ Finset.Icc 1 P, ∀ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
    ∀ (k : ℤ) (β : ℝ), |β| ≤ cutoffWidth T q →
    ‖windowWave (I.filter Nat.Prime) (fun n => Real.log n) ((a:ℝ)/q+k+β) -
      GoldbachMajorArc.unitMean q a * windowWave I (fun _ => 1) β‖ ≤ E

def Outside (P T : ℕ) (u : ℝ) : Prop :=
  ∀ q ∈ Finset.Icc 1 P, ∀ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
    ¬ inCutoffArc T q a u

theorem log_wave_bound (I : Finset ℕ) (X : ℕ) (u : ℝ) (hX : 1 ≤ X)
    (hI : ∀ n ∈ I, n ≤ X) :
    ‖windowWave (I.filter Nat.Prime) (fun n => Real.log n) u‖ ≤ I.card * Real.log X := by
  unfold windowWave
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _n ∈ I.filter Nat.Prime, Real.log (X : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hn
      rw [norm_mul, norm_phase_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le))]
      exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hI n hi)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le I Nat.Prime)
        (Real.log_nonneg (by exact_mod_cast hX))

theorem product_error (t H P T : ℕ) (E B : ℝ)
    (ht : 2*H ≤ t) (hh : 0 < H) (hp : 0 < P) (hsep : 2*P<T)
    (hshort : ArcApprox (Finset.Icc H (2*H-1)) P T E)
    (hlong : ArcApprox (Finset.Icc (t+1-2*H) (t+H-1-H)) P T E)
    (hminor : ∀ u ∈ Set.Icc (0:ℝ) 1, Outside P T u →
      ‖windowWave ((Finset.Icc H (2*H-1)).filter Nat.Prime) (fun n => Real.log n) u‖ ≤ B)
    (hB : 0 ≤ B) :
    ∀ u ∈ Set.Icc (0:ℝ) 1, ‖frozenCutoffModel t H H P T u - frozenLogProduct t H H u‖ ≤
      max (4*(H:ℝ)*E+E^2) (B*(2*H*Real.log (2*(t:ℝ)))) := by
  intro u hu
  let J := Finset.Icc H (2*H-1)
  let V := Finset.Icc (t+1-2*H) (t+H-1-H)
  let D (I : Finset ℕ) (β : ℝ) := windowWave I (fun _ => 1) β
  let F (I : Finset ℕ) := windowWave (I.filter Nat.Prime) (fun p => Real.log p) u
  have hJ : (J.card : ℝ) ≤ 2*(H:ℝ) := by exact_mod_cast (show J.card ≤ 2*H by dsimp [J]; rw [Nat.card_Icc]; omega)
  have hV : (V.card : ℝ) ≤ 2*(H:ℝ) := by exact_mod_cast (show V.card ≤ 2*H by dsimp [V]; rw [Nat.card_Icc]; omega)
  by_cases hn : Outside P T u
  · apply le_trans _ (le_max_right _ _)
    have hzero : frozenCutoffModel t H H P T u = 0 := hard_cutoff_outside hn _
    rw [hzero, zero_sub, norm_neg]
    change ‖F J * F V‖ ≤ _
    have hlog := log_wave_bound V (2*t) u (by omega)
      (fun n h => by have hi := (Finset.mem_Icc.mp h).2; dsimp [V] at *; omega)
    push_cast at hlog
    rw [norm_mul]
    exact mul_le_mul (hminor u hu hn) (hlog.trans (mul_le_mul_of_nonneg_right hV
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*t by omega))))) (norm_nonneg _) hB
  · apply le_trans _ (le_max_left _ _)
    unfold Outside at hn
    push_neg at hn
    obtain ⟨q,hq,a,ha,k,β,hu',hβ⟩ := hn
    have hq0 := (Finset.mem_Icc.mp hq).1
    have hden : (2:ℝ) ≤ (q:ℝ)*T := by
      exact_mod_cast (show 2 ≤ q*T from (show 2 ≤ T by omega).trans (Nat.le_mul_of_pos_left T hq0))
    have hw : cutoffWidth T q ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hden
    let c := GoldbachMajorArc.unitMean q a
    have near (I : Finset ℕ) (hi : ArcApprox I P T E) : ‖F I - c*D I β‖ ≤ E := by
      dsimp only [F,D,c]; rw [hu']
      exact hi q hq a ha k β (abs_le.mpr ⟨hβ.1.le,hβ.2⟩)
    have main (I : Finset ℕ) (hi : (I.card:ℝ) ≤ 2*(H:ℝ)) : ‖c*D I β‖ ≤ 2*(H:ℝ) := by
      rw [norm_mul]
      apply (mul_le_mul_of_nonneg_right (cutoff_mean_le_one q a hq0 (Finset.mem_filter.mp ha).2)
        (norm_nonneg _)).trans
      simpa only [one_mul] using (cutoff_bounded_wave I β).trans hi
    have heval : frozenCutoffModel t H H P T u = (c*D J β)*(c*D V β) := by
      change hardArcPacketModel P (cutoffWidth T) (frozenWindowKernel t H H) u = _
      rw [hard_cutoff_at k hsep hq ha hu' hβ hw]
      change c^2*(D J β*D V β)=_
      ring
    rw [heval]
    exact (cutoff_product_perturbation _ _ (F J) (F V) _ _
      (main J hJ) (main V hV) (near J hshort) (near V hlong)).trans_eq (by ring)

end
end UnbalancedDigital
end

section
namespace UnbalancedDigital
noncomputable section
open MeasureTheory Filter
open scoped Classical

def badOffset (b : ℕ) (D : Finset ℕ) (j t : ℕ) :=
  (digitBox b D j).filter fun z => Even (t+z) ∧ ¬ HasSmallPair (t+z)

theorem count_row_budget (b : ℕ) (D : Finset ℕ) (j t P T h : ℕ)
    (hb : 2 ≤ b) (hD : D ⊆ Finset.range b) (hd : 2 ≤ D.card) (hh : 0<h)
    (ε α B : ℝ) (hα : 0<α) (hB : 0 ≤ B)
    (hmoment : ∀ E ⊆ digitBox b D j,
      (∫ x in (0:ℝ)..1, ‖rowTest t E x‖^(2*h)) ≤
      ((digitBox b D j).card : ℝ)^(2*h) * ((b:ℝ)^j)^(ε-1))
    (hfit : (2*b^j)^2 ≤ t) (hP : 0<P) (hT : 2≤T)
    (hsize : 12*P^2*T ≤ b^j)
    (hsup : ∀ u ∈ Set.Icc (0:ℝ) 1,
      ‖frozenCutoffModel t (b^j) (b^j) P T u - frozenLogProduct t (b^j) (b^j) u‖ ≤ B)
    (hlow : 2*((b:ℝ)^j)*((1+Real.log P)^2+Real.log (2*(t:ℝ))^2) ≤ ((b:ℝ)^j/6)*α)
    (hhigh : B*((b:ℝ)^j)^(ε-1) ≤ ((b:ℝ)^j/6)/α^(4*h-1)) :
    ((badOffset b D j t).card : ℝ) ≤ 2*((D.card:ℝ)^j)/α := by
  let H := b^j
  let E := badOffset b D j t
  let M := ((digitBox b D j).card : ℝ)
  let model := frozenCutoffModel t H H P T
  let G := fun x => model x - frozenLogProduct t H H x
  have hw : 0<H := pow_pos (by omega) _
  have hwt : H ≤ t/2 := by change (2*H)^2 ≤ t at hfit; nlinarith [Nat.div_add_mod t 2, Nat.mod_lt t (by decide : 0<2)]
  have hm := frozen_cutoff_bounds t H H P T hw le_rfl hwt hP hT hsize
  have hiG : IntervalIntegrable G volume 0 1 :=
    hm.1.sub ((continuous_frozenLogProduct ..).intervalIntegrable _ _)
  have hc : 0<(H:ℝ)/6 := by positivity
  have hcoeff (z : ℕ) (hz : z ∈ E) : (H:ℝ)/6 ≤
      (∫ x in (0:ℝ)..1, G x * phase (-(↑(t+z):ℤ)) x).re := by
    obtain ⟨hbox,he,hb'⟩ := Finset.mem_filter.mp hz
    have hz' : z<H := (mem_digitBox.mp hbox).1
    dsimp only [G,model]
    rw [frozen_defect_coefficient t H H z hz' ⟨hw,hwt⟩ hfit hb' _ hm.1]
    exact hm.2.1 z hz' he
  have mcard : M = (D.card:ℝ)^j := by simp [M,digitBox_card b D (by omega) hD]
  have hM : 0<M := mcard ▸ pow_pos (by exact_mod_cast (show 0<D.card by omega)) j
  have ht' : 0 < M/α^2 := by positivity
  have hrow := row_test_bound t E G (2*h-1) ((H:ℝ)/6) (M/α^2) B ht' hB hiG hsup hcoeff
  rw [show 2*h-1+1=2*h by omega] at hrow
  have hv := hrow.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (hmoment E (Finset.filter_subset _ _)) (by positivity)))
  have hL : (∫ x in (0:ℝ)..1, ‖G x‖) ≤ ((H:ℝ)/6)*α := by
    exact hm.2.2.trans (by simpa only [H,Nat.cast_pow] using hlow)
  have hc' := row_count_of_scaled_tests h hh E.card M α ((H:ℝ)/6) _ B _ hM hα hc hv hL
    (by simpa only [H,Nat.cast_pow] using hhigh)
  simpa only [mcard] using hc'

theorem exponent_budgets (h : ℕ) (hh : 0<h) (ρ : ℝ) (hρ : 0<ρ) (C : ℝ) (hC : 0<C) :
    let γ := ρ/(16*h)
    ∀ᶠ H : ℝ in atTop, ∀ B : ℝ, B ≤ C*H^(2-ρ) →
      B*H^(ρ/4-1) ≤ (H/6)/(H^γ)^(4*h-1) := by
  intro γ
  have hg : 0<γ := by dsimp [γ]; positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by linarith : 0<ρ/2)).eventually_ge_atTop (6*C)] with H hH habs
  intro B hB
  have hp := zero_lt_one.trans_le hH
  have hi : γ*((4*h-1:ℕ):ℝ) ≤ ρ/4 := by
    have hn : ((4*h-1:ℕ):ℝ) ≤ 4*(h:ℝ) := by exact_mod_cast Nat.sub_le (4*h) 1
    apply (mul_le_mul_of_nonneg_left hn hg.le).trans_eq
    dsimp [γ]
    field_simp
    ring
  apply (le_div_iff₀ (pow_pos (Real.rpow_pos_of_pos hp γ) _)).mpr
  rw [← Real.rpow_mul_natCast hp.le]
  calc
    _ ≤ (C*H^(2-ρ))*H^(ρ/4-1)*H^(ρ/4) := by
      apply mul_le_mul _ (Real.rpow_le_rpow_of_exponent_le hH hi) (Real.rpow_nonneg hp.le _) (by positivity)
      exact mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hp.le _)
    _ = C * H / H^(ρ/2) := by
      rw [mul_assoc C, mul_assoc C, ← Real.rpow_add hp, ←Real.rpow_add hp,
        show (2-ρ)+(ρ/4-1)+ρ/4 = 1-ρ/2 by ring, Real.rpow_sub hp, Real.rpow_one]
      ring
    _ ≤ _ := by
      apply (div_le_iff₀ (Real.rpow_pos_of_pos hp _)).mpr
      nlinarith [mul_le_mul_of_nonneg_left habs hp.le]

end
end UnbalancedDigital
end

section
namespace UnbalancedDigital
open Filter MeasureTheory
open scoped Classical
noncomputable section

/- Fixed powers of the logarithm are absorbed as in DigitalCentralRepresentations. -/
open Filter in
theorem digit_model_log_budget (K p δ : ℝ) (hK : 0 < K) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ (c L : ℝ), 0 ≤ c → L ≤ c*K*(Real.log X)^p → L ≤ c*X^δ := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop p hδ).bound (show 0<K⁻¹ by positivity)
  filter_upwards [hsmall,eventually_ge_atTop (1:ℝ)] with X h hX
  intro c L hc hL
  have hlog := Real.log_nonneg hX
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog _),
    abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hX) _)] at h
  have hmul := mul_le_mul_of_nonneg_left h hK.le
  rw [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul] at hmul
  exact hL.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmul hc)

theorem good_scales (κ γ R : ℝ) (hk : 0<κ) (hks : κ≤1/16000) (hg : 0<γ) :
    ∀ᶠ H : ℝ in atTop, ∀ (t P : ℕ), 1≤t → (t:ℝ)≤R*H^2 → 1≤P → (P:ℝ)≤H →
      (2*H)^(3/4:ℝ) ≤ H^(1-4*κ) ∧
      2*H*((1+Real.log P)^2+Real.log (2*(t:ℝ))^2) ≤ (H/6)*H^γ ∧
      max (4*H*H^(1-4*κ)+(H^(1-4*κ))^2)
          ((2*H^(1-κ/8))*(2*H*Real.log (2*(t:ℝ)))) ≤ 5*H^(2-κ/16) := by
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (2*R),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_rpow_atTop (by norm_num : 0<(1/4:ℝ))).eventually_ge_atTop 2,
    digit_model_log_budget 156 2 γ (by norm_num) hg,
    digit_model_log_budget 3 1 (κ/16) (by norm_num) (by positivity)] with H hH hr hlog hpow hlog2 hlog1
  intro t P ht ht' hP hP'
  have hp := zero_lt_one.trans_le hH
  have h2 : 2*H ≤ H^(5/4:ℝ) := by
    calc
      _ ≤ H^(1/4:ℝ)*H := mul_le_mul_of_nonneg_right hpow hp.le
      _ = _ := by rw [show (5/4:ℝ) = 1/4+1 by norm_num, Real.rpow_add hp, Real.rpow_one]
  have hsmall : (2*H)^(3/4:ℝ) ≤ H^(1-4*κ) := calc
    _ ≤ (H^(5/4:ℝ))^(3/4:ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    _ ≤ _ := by rw [←Real.rpow_mul hp.le]; apply Real.rpow_le_rpow_of_exponent_le hH; linarith
  have ht0 : (0:ℝ)<t := by exact_mod_cast (show 0<t by omega)
  have htH : 2*(t:ℝ) ≤ H^3 := by nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg H)]
  have hlT : Real.log (2*(t:ℝ)) ≤ 3*Real.log H := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity) htH
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hlT0 : 0 ≤ Real.log (2*(t:ℝ)) := Real.log_nonneg (by linarith)
  have hlP : Real.log P ≤ Real.log H := Real.log_le_log (by exact_mod_cast (show 0<P by omega)) hP'
  have hbudget2 : 156*(Real.log H)^2 ≤ H^γ := by
    simpa using hlog2 1 (156*(Real.log H)^2) (by norm_num) (by simp)
  have hbudget1 : 3*Real.log H ≤ H^(κ/16) := by
    simpa using hlog1 1 (3*Real.log H) (by norm_num) (by simp)
  have hsqP := pow_le_pow_left₀ (show 0≤1+Real.log (P:ℝ) by linarith [Real.log_natCast_nonneg P]) (show 1+Real.log (P:ℝ) ≤ 2*Real.log H by linarith) 2
  have hsqT := pow_le_pow_left₀ hlT0 hlT 2
  have hlo : 12*((1+Real.log (P:ℝ))^2+Real.log (2*(t:ℝ))^2) ≤ H^γ := by nlinarith
  have hE : H^(1-4*κ) ≤ H := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hH (show 1-4*κ ≤ 1 by linarith)
  have hE0 := Real.rpow_nonneg hp.le (1-4*κ)
  have hprod : H*H^(1-4*κ) ≤ H^(2-κ/16) := calc
    _ = H^(1+(1-4*κ)) := by rw [Real.rpow_add hp, Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hH (by linarith)
  refine ⟨hsmall,by nlinarith [mul_le_mul_of_nonneg_left hlo hp.le],max_le ?_ ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hE hE0]
  · have hlast := mul_le_mul_of_nonneg_left (hlT.trans hbudget1) (show 0 ≤ 4*H^(1-κ/8)*H by positivity)
    have heq : 4*H^(1-κ/8)*H*H^(κ/16) = 4*H^(2-κ/16) := by
      rw [show (2-κ/16)=(1-κ/8)+1+κ/16 by ring,Real.rpow_add hp,Real.rpow_add hp,Real.rpow_one]
      ring
    nlinarith [Real.rpow_nonneg hp.le (2-κ/16)]

end
end UnbalancedDigital

namespace UnbalancedDigital
open Filter MeasureTheory Finset
open scoped Classical
noncomputable section

theorem uniform_good_row (b : ℕ) (hb : 2≤b) (κ : ℝ) (hk : 0<κ) (hs : κ≤1/16000) :
    ∃ γ : ℝ, 0<γ ∧ γ≤1 ∧ ∀ᶠ H : ℕ in atTop,
    ∀ (D : Finset ℕ), D ⊆ range b → 2≤D.card → ∀ (j t P T : ℕ),
      H=b^j → (2*H)^2≤t → (t:ℝ)≤(b:ℝ)^5*(H:ℝ)^2 →
      0<P → P≤H → 2*P<T → 12*P^2*T≤H →
      ArcApprox (Icc H (2*H-1)) P T ((2*(H:ℝ))^(3/4:ℝ)) →
      ArcApprox (Icc (t+1-2*H) (t+H-1-H)) P T ((H:ℝ)^(1-4*κ)) →
      (∀ u ∈ Set.Icc (0:ℝ) 1, Outside P T u →
        ‖windowWave ((Icc H (2*H-1)).filter Nat.Prime) (fun n=>Real.log n) u‖ ≤
          2*(H:ℝ)^(1-κ/8)) →
      ((badOffset b D j t).card:ℝ) ≤ 2*((D.card:ℝ)^j)^(1-γ) := by
  let ρ := κ/16
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  obtain ⟨h,hh,hmom⟩ := exists_row_test_moment b hb (ρ/4) (by positivity)
  let γ := ρ/(16*h)
  have hγ : 0<γ := by dsimp [γ]; positivity
  have hγ₁ : γ≤1 := by
    have hhh : (1:ℝ) ≤ h := by exact_mod_cast hh
    apply (div_le_iff₀ (by positivity : (0:ℝ)<16*h)).mpr
    dsimp [ρ]; linarith
  refine ⟨γ,hγ,hγ₁,?_⟩
  have tend := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [tend.eventually (good_scales κ γ ((b:ℝ)^5) hk hs hγ),
    tend.eventually (exponent_budgets h hh ρ hρ 5 (by norm_num)),
    eventually_ge_atTop (1:ℕ)] with H hbase hhigh Hpos
  intro D hD hd j t P T hH hfit htK hP hPH hsep hsize hshort hlong hminor
  have ht : 1≤t := by nlinarith
  have htH : 2*H≤t := by nlinarith [Nat.le_mul_self (2*H)]
  obtain ⟨hsq, hl, hsup⟩ := hbase t P ht htK hP (by exact_mod_cast hPH)
  let E := (H:ℝ)^(1-4*κ)
  let B := max (4*(H:ℝ)*E+E^2) ((2*(H:ℝ)^(1-κ/8))*(2*H*Real.log (2*(t:ℝ))))
  have hB : 0≤B := le_trans (by dsimp [E]; positivity) (le_max_left _ _)
  have hn : ArcApprox (Icc H (2*H-1)) P T E :=
    fun q hq a ha k β hβ => (hshort q hq a ha k β hβ).trans hsq
  have hsup' := product_error t H P T E _ htH Hpos hP hsep hn hlong hminor (by positivity)
  have hHpos : 0<(H:ℝ) := by exact_mod_cast Hpos
  have hl' := hhigh B hsup
  have hcount : ((badOffset b D j t).card:ℝ) ≤ 2*((D.card:ℝ)^j)/(H:ℝ)^γ := by
    apply count_row_budget b D j t P T h hb hD hd hh (ρ/4) _ B
        (Real.rpow_pos_of_pos hHpos _) hB (hmom D hD hd j t)
    · simpa only [←hH] using hfit
    · exact hP
    · omega
    · simpa only [←hH] using hsize
    · simpa only [←hH] using hsup'
    · simpa only [hH,Nat.cast_pow] using hl
    · simpa only [hH,Nat.cast_pow,γ] using hl'
  have hM0 : 0<(D.card:ℝ)^j := pow_pos (by exact_mod_cast (show 0<D.card by omega)) j
  have hMle : (D.card:ℝ)^j ≤ (H:ℝ) := by
    have hcard : D.card ≤ b := by simpa using card_le_card hD
    rw [hH,Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hcard) _
  apply hcount.trans
  rw [Real.rpow_sub hM0,Real.rpow_one,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hM0.le (Real.rpow_pos_of_pos hM0 γ)
      (Real.rpow_le_rpow hM0.le hMle hγ.le)) (by norm_num)

end
end UnbalancedDigital
end

section
namespace ShortPrimeWave
open Finset Filter MeasureTheory
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open scoped BigOperators Topology
noncomputable section

def wave (z : ℝ) : ℂ := Complex.exp (((2*Real.pi*z : ℝ):ℂ)*Complex.I)
def primeLog (k : ℕ) : ℝ := if k.Prime then Real.log k else 0
def series (n : ℕ) (u : ℕ → ℝ) (t : ℝ) := ∑ k ∈ range (n+1), (u k : ℂ)*wave ((k : ℝ)*t)
def arcs (n P : ℕ) := {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ P ∧ a ≤ q ∧ a.Coprime q ∧
  |t-(a : ℝ)/q| ≤ (P : ℝ)/((q : ℝ)*n)}
def scale (n P : ℕ) : ℝ := (n:ℝ)/Real.sqrt P + (n:ℝ)^(4/5:ℝ)

def primeInterval (Y N : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ (Ioc Y N).filter Nat.Prime, (Real.log k : ℂ)*wave ((k:ℝ)*t)

def flatInterval (Y N : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Ioc Y N, wave ((k:ℝ)*t)

theorem primeInterval_eq {Y N : ℕ} (h : Y ≤ N) (t : ℝ) :
    primeInterval Y N t = series N primeLog t-series Y primeLog t := by
  unfold primeInterval
  rw [Finset.sum_filter, ← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sub _ (by omega)]
  unfold series
  have eqv (p : ℕ) : (if p.Prime then (Real.log p : ℂ)*wave ((p:ℝ)*t) else 0) =
      (primeLog p : ℂ)*wave ((p:ℝ)*t) := by by_cases hp : p.Prime <;> simp [primeLog,hp]
  simp_rw [eqv]

private theorem vaughan_denominator_terms {x q P T : ℝ} (hx : 0 < x) (hT : 0 < T)
    (hP : 0 < P) (hTsize : T ≤ Real.sqrt P) (hlow : P ≤ q) (hhigh : q ≤ x/P) :
    x / Real.sqrt q ≤ x/T ∧ Real.sqrt (x*q) ≤ x/T := by
  have hq := hP.trans_le hlow
  have hT2 : T^2 ≤ P := (Real.le_sqrt (by positivity) hP.le).mp hTsize
  constructor
  · exact div_le_div_of_nonneg_left hx.le hT (hTsize.trans (Real.sqrt_le_sqrt hlow))
  · apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    rw [div_pow, le_div_iff₀ (by positivity)]
    have hprod := (le_div_iff₀ hP).mp hhigh
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT2 hq.le) hx.le,
      mul_le_mul_of_nonneg_left hprod hx.le]

private theorem minor_approximant (Q n : ℕ) (t : ℝ) (hQ : 1 ≤ Q) (hQn : Q ≤ n)
    (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hminor : t ∉ {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
      |t - a/(q:ℝ)| ≤ (Q:ℝ)/(q*n)}) :
    ∃ q a : ℕ, Q < q ∧ q ≤ n / Q ∧ a ≤ q ∧ a.Coprime q ∧
      |t - a/(q:ℝ)| ≤ 1 / ((q:ℝ)*((n/Q : ℕ)+1 : ℝ)) := by
  let B := n / Q
  have hB : 0 < B := Nat.div_pos hQn hQ
  obtain ⟨s,hs,hd⟩ := Real.exists_rat_abs_sub_le_and_den_le t hB
  have hdpos : (0 : ℝ) < s.den := Nat.cast_pos.mpr s.pos
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hQB : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [Rat.cast_def, mul_comm ((B : ℝ) + 1) (s.den : ℝ)] at hs
  have hclose : |t * s.den - s.num| < 1 := by
    have h := (mul_le_mul_of_nonneg_right hs hdpos.le)
    rw [← abs_of_pos hdpos, ← abs_mul, abs_of_pos hdpos] at h
    rw [sub_mul, div_mul_cancel₀ _ hdpos.ne'] at h
    refine h.trans_lt ?_
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    nlinarith
  obtain ⟨hl,hu⟩ := abs_lt.mp hclose
  have ht0 : 0 ≤ t * s.den := mul_nonneg ht.1 hdpos.le
  have ht1 : t * s.den ≤ s.den := by simpa using mul_le_mul_of_nonneg_right ht.2 hdpos.le
  have hnlo : (-1 : ℤ) < s.num := by exact_mod_cast (show (-1 : ℝ) < s.num by linarith)
  have hnhi : s.num < (s.den : ℤ) + 1 := by exact_mod_cast (show (s.num : ℝ) < s.den + 1 by linarith)
  have hcast : (s.num.natAbs : ℤ) = s.num := by rw [Int.natCast_natAbs, abs_of_nonneg (by omega)]
  have hcast' : (s.num.natAbs : ℝ) = s.num := by
    calc (s.num.natAbs : ℝ) = ((s.num.natAbs : ℤ) : ℝ) := by simp
         _ = _ := congrArg (fun z : ℤ => (z : ℝ)) hcast
  have hle : s.num.natAbs ≤ s.den := by exact_mod_cast (show (s.num.natAbs : ℤ) ≤ s.den by omega)
  rw [← hcast'] at hs
  refine ⟨s.den, s.num.natAbs, ?_, hd, hle, s.reduced, hs⟩
  by_contra! hsmall
  apply hminor
  refine ⟨s.den, s.num.natAbs, s.pos, hsmall, hle, s.reduced, hs.trans ?_⟩
  have hbound : (n : ℝ) < Q * ((B : ℝ) + 1) := by exact_mod_cast Nat.lt_mul_div_succ n hQ
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hbound.le hdpos.le]

private theorem mangoldt_pointwise_bridge (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    let w := fun k : ℕ => if k.Prime then Real.log (k : ℝ) else 0
    let e := fun x : ℝ => Complex.exp (((2*Real.pi*x : ℝ):ℂ)*Complex.I)
    ‖∑ k ∈ Finset.range (n+1), ((ArithmeticFunction.vonMangoldt k - w k : ℝ):ℂ) * e ((k:ℝ)*t)‖ ≤
      2 * Real.sqrt n * Real.log n := by
  intro w e
  have hnon (k : ℕ) : 0 ≤ ArithmeticFunction.vonMangoldt k - w k := by
    by_cases hk : k.Prime <;> simp [w,hk,ArithmeticFunction.vonMangoldt_apply_prime]
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1), ‖((ArithmeticFunction.vonMangoldt k - w k : ℝ):ℂ) * e ((k:ℝ)*t)‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (n+1), (ArithmeticFunction.vonMangoldt k - w k) := by
      simp only [norm_mul,e,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hnon _)]
    _ = Chebyshev.psi n - Chebyshev.theta n := by
      rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
      simp [Chebyshev.psi,Chebyshev.theta,w,Finset.sum_filter,Finset.sum_sub_distrib]
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hn)

private theorem prime_mass (Y : ℕ) (t : ℝ) :
    ‖series Y primeLog t‖ ≤ 2*(Y : ℝ) := by
  have hnon (k : ℕ) : |primeLog k| = primeLog k := abs_of_nonneg (by
    by_cases hk : k.Prime <;> simp [primeLog,hk,Real.log_natCast_nonneg])
  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num1
    linarith [Real.log_two_lt_d9]
  calc
  _ ≤ ∑ k ∈ range (Y+1), ‖(primeLog k : ℂ)*wave ((k : ℝ)*t)‖ := norm_sum_le _ _
  _ = Chebyshev.theta Y := by
    simp only [wave, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, hnon]
    unfold primeLog
    rw [← Finset.sum_filter, Chebyshev.theta_eq_sum_primesLE_log]
    congr 1
  _ ≤ _ := (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg Y)).trans
    (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg Y))

private theorem prime_approx (Y q : ℕ) (t : ℝ) (hY : 1 ≤ Y)
    (h : ‖OAI.Problem337.Vaughan.weightedSum (Ioc 0 Y)
      (fun k => OAI.Problem337.VaughanBilinear.phase (t*k)) ArithmeticFunction.vonMangoldt‖ ≤
      16200*(Real.log Y)^4*OAI.Problem337.Vaughan.approximationEnvelope Y q) :
    ‖series Y primeLog t‖ ≤ 16200*(Real.log Y)^4*OAI.Problem337.Vaughan.approximationEnvelope Y q
      + 2*Real.sqrt Y*Real.log Y := by
  have heq : series Y ArithmeticFunction.vonMangoldt t =
      OAI.Problem337.Vaughan.weightedSum (Ioc 0 Y)
        (fun k => OAI.Problem337.VaughanBilinear.phase (t*k)) ArithmeticFunction.vonMangoldt := by
    dsimp [series,wave,OAI.Problem337.Vaughan.weightedSum,OAI.Problem337.VaughanBilinear.phase]
    rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le Y)]
    simp only [ArithmeticFunction.map_zero,Complex.ofReal_zero,zero_mul,zero_add,Real.fourierChar_apply]
    apply Finset.sum_congr rfl
    intro k _; rw [mul_comm t (k : ℝ)]
  have herr : ‖series Y ArithmeticFunction.vonMangoldt t-series Y primeLog t‖ ≤
      2*Real.sqrt Y*Real.log Y := by
    simpa only [series, wave, primeLog, ← sum_sub_distrib, ← sub_mul,
      ← Complex.ofReal_sub] using mangoldt_pointwise_bridge Y hY t
  have htr := norm_sub_le (series Y ArithmeticFunction.vonMangoldt t)
    (series Y ArithmeticFunction.vonMangoldt t-series Y primeLog t)
  rw [sub_sub_cancel] at htr
  exact htr.trans (add_le_add (heq ▸ h) herr)


/-- One reduced approximation controls all initial segment lengths, including those
shorter than its denominator. This permits the lower cutoff in Pintz's sum. -/
theorem prefix_bound : ∀ᶠ n : ℕ in atTop, ∀ P : ℕ, 1 ≤ P → P ≤ n →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ arcs n P → ∀ Y ≤ n,
    ‖series Y primeLog t‖ ≤ 50000*(Real.log n)^4*scale n P := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 OAI.Problem337.Vaughan.eventually_vonMangoldt_sum_log_bound
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop ((max N 1)^2),
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1] with n hn hL
  intro P hP hPn t ht' hminor Y hYn
  have hpr : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsr : 0 < Real.sqrt (P : ℝ) := Real.sqrt_pos.2 hpr
  have hs1 : 1 ≤ Real.sqrt (P : ℝ) := (Real.le_sqrt (by norm_num) hpr.le).2 (by exact_mod_cast hP)
  have hsP : Real.sqrt (P : ℝ) ≤ P := by
    nlinarith only [Real.sq_sqrt hpr.le, mul_nonneg (sub_nonneg.mpr hs1) hsr.le]
  have hns := Real.sqrt_le_sqrt (by exact_mod_cast hPn : (P : ℝ) ≤ n)
  have hroot : Real.sqrt (n : ℝ) ≤ (n : ℝ)/Real.sqrt P := by
    apply (le_div_iff₀ hsr).2
    exact (mul_le_mul_of_nonneg_left hns (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hnr.le)
  have hNn : (N : ℝ) ≤ Real.sqrt (n : ℝ) := by
    apply (Real.le_sqrt (Nat.cast_nonneg N) hnr.le).2
    exact_mod_cast (Nat.pow_le_pow_left (le_max_left N 1) 2).trans hn
  obtain ⟨q,a,hPq,hqB,_,hcop,happ⟩ := minor_approximant P n t hP hPn ht' hminor
  have hq : 0 < q := by omega
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hhigh : (q : ℝ) ≤ (n : ℝ)/P := (le_div_iff₀ hpr).2
    (by exact_mod_cast (Nat.le_div_iff_mul_le hP).1 hqB)
  have hcut : (n : ℝ)/Real.sqrt P ≤ scale n P := le_add_of_nonneg_right (Real.rpow_nonneg hnr.le _)
  have hB := div_le_div_of_nonneg_left hnr.le hsr hsP
  have hscale : 0 ≤ scale n P := by dsimp [scale]; positivity
  have hL' : 1 ≤ Real.log (n : ℝ) := hL
  have hl4 : 1 ≤ (Real.log n)^4 := one_le_pow₀ hL'
  by_cases hsmall : Y ≤ q ∨ Y ≤ N
  · have hY : (Y : ℝ) ≤ scale n P := hsmall.elim
      (fun h => (Nat.cast_le.mpr h).trans (hhigh.trans (hB.trans hcut)))
      (fun h => (Nat.cast_le.mpr h).trans (hNn.trans (hroot.trans hcut)))
    exact (prime_mass Y t).trans ((mul_le_mul_of_nonneg_left hY (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hl4]) hscale))
  push Not at hsmall
  have happrox : |t-(a:ℝ)/q| ≤ 1/(q:ℝ)^2 := by
    apply happ.trans
    apply one_div_le_one_div_of_le (by positivity)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ_of_le hqB) hqr.le
  have hval := hN Y hsmall.2.le t (a:ℤ) q hq hcop.isCoprime (by simpa using happrox) hsmall.1.le
  have hYp : 0 < Y := by omega
  have hYr : (0 : ℝ) < Y := Nat.cast_pos.mpr hYp
  have hYn' : (Y : ℝ) ≤ n := by exact_mod_cast hYn
  obtain ⟨hu,hv⟩ := vaughan_denominator_terms hnr hsr hpr le_rfl (by exact_mod_cast hPq.le) hhigh
  have hen : OAI.Problem337.Vaughan.approximationEnvelope Y q ≤ 2*scale n P := by
    dsimp [OAI.Problem337.Vaughan.approximationEnvelope,scale]
    have h₁ := (div_le_div_of_nonneg_right hYn' (Real.sqrt_nonneg _)).trans hu
    have h₂ := Real.rpow_le_rpow hYr.le hYn' (by norm_num : (0 : ℝ) ≤ 4/5)
    have h₃ := (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hYn' hqr.le)).trans hv
    linarith only [h₁,h₂,h₃,Real.rpow_nonneg hnr.le (4/5)]
  have hlY := Real.log_le_log hYr hYn'
  have hlog4 := pow_le_pow_left₀ (Real.log_natCast_nonneg Y) hlY 4
  have ham := mul_le_mul (mul_le_mul_of_nonneg_left hlog4 (by norm_num : (0:ℝ)≤16200))
    hen (OAI.Problem337.Vaughan.approximationEnvelope_nonneg _ _ hYr.le) (by positivity)
  have hlogpow : Real.log (n : ℝ) ≤ (Real.log n)^4 := by
    simpa using pow_le_pow_right₀ hL' (by decide : 1 ≤ 4)
  have hres := mul_le_mul (mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_sqrt hYn').trans (hroot.trans hcut)) (by norm_num : (0:ℝ)≤2))
    (hlY.trans hlogpow) (Real.log_natCast_nonneg Y) (by positivity)
  apply (prime_approx Y q t hYp hval).trans
  nlinarith only [add_le_add ham hres, mul_nonneg (pow_nonneg (Real.log_natCast_nonneg n) 4) hscale]


lemma minor_arc_sup_bound (θ₁ : ℝ) (hθ0 : 0 < θ₁) (hθ16 : 16 * θ₁ ≤ 1 / 1000) :
    ∃ N_min : ℕ, 1000 ≤ N_min ∧
      ∀ N : ℕ, N_min ≤ N →
        ∀ P : ℕ, 1 ≤ P → P ≤ N → (N : ℝ) ^ θ₁ / 2 ≤ (P : ℝ) →
          ∀ Y : ℕ, Y ≤ N →
            ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ arcs N P →
              ‖primeInterval Y N t‖ ≤ (N : ℝ) ^ (1 - θ₁ / 4) := by
  obtain ⟨N_xr, hN_xr⟩ := Filter.eventually_atTop.1 prefix_bound
  have h_log4 : Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ (-(θ₁ / 4)))
      Filter.atTop (𝓝 0) := by
    have h1 := ((isLittleO_log_rpow_rpow_atTop (4 : ℝ) (by positivity : 0 < θ₁ / 4)).tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    simp only [Function.comp_apply]
    rw [div_eq_mul_inv, ← Real.rpow_neg hN0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  obtain ⟨N_log, hN_log⟩ := Filter.eventually_atTop.1
    (h_log4.eventually_le_const (by positivity : 0 < (1 / 300000 : ℝ)))
  let N_min : ℕ := max (max N_xr N_log) 1000
  refine ⟨N_min, le_max_right _ _, ?_⟩
  intro N hN P hP1 hPN hP_lo Y hYN t ht hminor
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have h1 := hN_xr N (by omega) P hP1 hPN t ht hminor N le_rfl
  have h2 := hN_xr N (by omega) P hP1 hPN t ht hminor Y hYN
  have hsub : ‖primeInterval Y N t‖ ≤
      100000 * (Real.log (N : ℝ)) ^ 4 * scale N P := by
    rw [primeInterval_eq hYN t]
    exact (norm_sub_le _ _).trans (by linarith only [h1, h2])
  have hsqrtP : (N : ℝ) ^ (θ₁ / 2) / Real.sqrt 2 ≤ Real.sqrt (P : ℝ) := by
    have hh : (N : ℝ) ^ (θ₁ / 2) = Real.sqrt ((N : ℝ) ^ θ₁) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]; congr 1; ring
    have hs : Real.sqrt ((N : ℝ) ^ θ₁ / 2) ≤ Real.sqrt (P : ℝ) := Real.sqrt_le_sqrt hP_lo
    rw [Real.sqrt_div (by positivity), ← hh] at hs
    exact hs
  have hscale_pos : 0 ≤ scale N P := by unfold scale; positivity
  have hterm1 : (N : ℝ) / Real.sqrt (P : ℝ) ≤ Real.sqrt 2 * (N : ℝ) ^ (1 - θ₁ / 2) := by
    have hdiv := div_le_div_of_nonneg_left hN0.le (by positivity) hsqrtP
    calc
      (N : ℝ) / Real.sqrt (P : ℝ) ≤ (N : ℝ) / ((N : ℝ) ^ (θ₁ / 2) / Real.sqrt 2) := hdiv
      _ = Real.sqrt 2 * ((N : ℝ) / (N : ℝ) ^ (θ₁ / 2)) := by rw [div_div_eq_mul_div]; ring
      _ = Real.sqrt 2 * ((N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ (θ₁ / 2)) := by rw [Real.rpow_one]
      _ = Real.sqrt 2 * (N : ℝ) ^ (1 - θ₁ / 2) := by rw [← Real.rpow_sub hN0]
  have hterm2 : (N : ℝ) ^ (4 / 5 : ℝ) ≤ (N : ℝ) ^ (1 - θ₁ / 2) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hθ16])
  have hrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hscale_bd : scale N P ≤ 3 * (N : ℝ) ^ (1 - θ₁ / 2) := by
    unfold scale
    have hnp : 0 ≤ (N : ℝ) ^ (1 - θ₁ / 2) := by positivity
    have hrt2_mul : Real.sqrt 2 * (N : ℝ) ^ (1 - θ₁ / 2) ≤ 2 * (N : ℝ) ^ (1 - θ₁ / 2) :=
      mul_le_mul_of_nonneg_right hrt2 hnp
    linarith only [hterm1, hterm2, hrt2_mul]
  have hl_bd : (Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ (-(θ₁ / 4)) ≤ 1 / 300000 := hN_log N (by omega)
  have hl4_bd : 300000 * (Real.log (N : ℝ)) ^ 4 ≤ (N : ℝ) ^ (θ₁ / 4) := by
    have hr := mul_le_mul_of_nonneg_right hl_bd (Real.rpow_nonneg hN0.le (θ₁ / 4))
    have hinv : (N : ℝ) ^ (-(θ₁ / 4)) * (N : ℝ) ^ (θ₁ / 4) = 1 := by
      rw [← Real.rpow_add hN0, neg_add_cancel, Real.rpow_zero]
    rw [mul_assoc, hinv, mul_one] at hr
    linarith only [hr]
  calc
    ‖primeInterval Y N t‖
        ≤ 100000 * (Real.log (N : ℝ)) ^ 4 * scale N P := hsub
    _ ≤ 100000 * (Real.log (N : ℝ)) ^ 4 * (3 * (N : ℝ) ^ (1 - θ₁ / 2)) := by gcongr
    _ = (300000 * (Real.log (N : ℝ)) ^ 4) * (N : ℝ) ^ (1 - θ₁ / 2) := by ring
    _ ≤ (N : ℝ) ^ (θ₁ / 4) * (N : ℝ) ^ (1 - θ₁ / 2) := by gcongr
    _ = (N : ℝ) ^ (1 - θ₁ / 4) := by rw [← Real.rpow_add hN0]; congr 1; ring


end
end ShortPrimeWave
end

section
namespace ShortPrimeMajor
open Finset GoldbachMajorPhase
open scoped Classical
noncomputable section

def mangoldt (Y N : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Ioc Y N, (ArithmeticFunction.vonMangoldt k : ℂ) * E ((k:ℝ)*t)

def prime (Y N : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ (Ioc Y N).filter Nat.Prime, (Real.log k : ℂ) * E ((k:ℝ)*t)

def flat (Y N : ℕ) (t : ℝ) : ℂ := ∑ k ∈ Ioc Y N, E ((k:ℝ)*t)

private theorem interval_sum_sub (f : ℕ → ℂ) {Y N : ℕ} (hY : Y ≤ N) :
    ∑ k ∈ Ioc Y N, f k = (∑ k ∈ Icc 1 N, f k) - ∑ k ∈ Icc 1 Y, f k := by
  have hs : Icc 1 N = Icc 1 Y ∪ Ioc Y N := by
    ext k
    simp only [mem_Icc, mem_union, mem_Ioc]
    omega
  have hd : Disjoint (Icc 1 Y) (Ioc Y N) := by
    apply disjoint_left.mpr
    intro k hk h
    exact (not_lt_of_ge (mem_Icc.mp hk).2) (mem_Ioc.mp h).1
  rw [hs, sum_union hd]
  abel

theorem remove_powers {Y N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    ‖prime Y N t - mangoldt Y N t‖ ≤ 2 * Real.sqrt N * Real.log N := by
  let w (k : ℕ) : ℝ := if k.Prime then Real.log k else 0
  have hnon (k : ℕ) : 0 ≤ ArithmeticFunction.vonMangoldt k - w k := by
    by_cases hk : k.Prime <;> simp [w,hk,ArithmeticFunction.vonMangoldt_apply_prime]
  have hs : Ioc Y N ⊆ range (N+1) := by
    intro k hk
    exact mem_range.mpr (by have := (mem_Ioc.mp hk).2; omega)
  have hp : prime Y N t = ∑ k ∈ Ioc Y N, (w k : ℂ)*E ((k:ℝ)*t) := by
    unfold prime
    rw [sum_filter]
    exact sum_congr rfl (fun k _ => by by_cases hk : k.Prime <;> simp [w,hk])
  rw [norm_sub_rev, hp, mangoldt, ← sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ Ioc Y N, ‖(ArithmeticFunction.vonMangoldt k : ℂ)*E ((k:ℝ)*t) - (w k : ℂ)*E ((k:ℝ)*t)‖ := norm_sum_le _ _
    _ = ∑ k ∈ Ioc Y N, (ArithmeticFunction.vonMangoldt k - w k) := by
      apply sum_congr rfl
      intro k _
      rw [← sub_mul, norm_mul, norm_E, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (hnon k)]
    _ ≤ ∑ k ∈ range (N+1), (ArithmeticFunction.vonMangoldt k - w k) :=
      sum_le_sum_of_subset_of_nonneg hs (fun k _ _ => hnon k)
    _ = Chebyshev.psi N - Chebyshev.theta N := by
      rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le N)]
      simp [Chebyshev.psi,Chebyshev.theta,w,Finset.sum_filter,Finset.sum_sub_distrib]
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hN)

theorem interval_major_error
    (grh : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
       0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y N q a : ℕ) (β : ℝ), 2 ≤ Y → Y ≤ N →
       0 < q → a.Coprime q →
       ‖prime Y N ((a:ℝ)/q+β) - M q a * flat Y N β‖ ≤
         2 * C * q * scale q N * (1+(N:ℝ)*|β|) + 2 * Real.sqrt N * Real.log N := by
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.GrhWindowsMajorPhase grh
  refine ⟨C,hC,?_⟩
  intro Y N q a β hY hYN hq hcop
  have hN := hY.trans hYN
  let e (Z : ℕ) : ℂ := (∑ k ∈ Icc 1 Z, (ArithmeticFunction.vonMangoldt k : ℂ)*E ((k:ℝ)*((a:ℝ)/q+β))) -
    M q a * ∑ k ∈ Icc 1 Z, E ((k:ℝ)*β)
  have err (Z : ℕ) (hZ : 2 ≤ Z) :
      ‖e Z‖ ≤ C * q * scale q Z * (1+(Z:ℝ)*|β|) := by
    convert h Z q a β hZ hq hcop using 1 <;> try rfl
    unfold scale
    ring
  have eqv : mangoldt Y N ((a:ℝ)/q+β) - M q a * flat Y N β = e N - e Y := by
    dsimp [mangoldt,flat,e]
    rw [interval_sum_sub _ hYN,interval_sum_sub _ hYN]
    ring
  have e₂ : ‖e Y‖ ≤ C * q * scale q N * (1+(N:ℝ)*|β|) := by
    refine (err Y hY).trans ?_
    have hs := scale_mono q Y N hq hY hYN
    have hsz : 0 ≤ scale q N := zero_le_one.trans (scale_ge_one q N hq hN)
    gcongr
  have tri := norm_sub_le_norm_sub_add_norm_sub (prime Y N ((a:ℝ)/q+β))
    (mangoldt Y N ((a:ℝ)/q+β)) (M q a * flat Y N β)
  rw [eqv] at tri
  apply tri.trans
  have hpow := remove_powers (Y := Y) (by omega : 1 ≤ N) ((a:ℝ)/q+β)
  have hcomb := (norm_sub_le (e N) (e Y)).trans (add_le_add (err N hN) e₂)
  linarith

end
end ShortPrimeMajor
end

section
namespace UnbalancedDigital
open Finset Filter
open scoped Topology Classical
noncomputable section

theorem short_phase_cast (p : ℕ) (t : ℝ) :
    phase (p:ℤ) t = GoldbachMajorPhase.E ((p:ℝ)*t) := by
  unfold phase GoldbachMajorPhase.E
  push_cast
  congr 1
  ring

theorem short_prime_eq_major (Y N : ℕ) (t : ℝ) :
    windowWave ((Ioc Y N).filter Nat.Prime) (fun p => Real.log p) t =
      ShortPrimeMajor.prime Y N t := by
  unfold windowWave ShortPrimeMajor.prime
  simp only [short_phase_cast]

theorem short_prime_eq_minor (Y N : ℕ) (t : ℝ) :
    windowWave ((Ioc Y N).filter Nat.Prime) (fun p => Real.log p) t =
      ShortPrimeWave.primeInterval Y N t := by
  exact short_prime_eq_major Y N t

theorem short_flat_eq_major (Y N : ℕ) (β : ℝ) :
    windowWave (Ioc Y N) (fun _ => 1) β = ShortPrimeMajor.flat Y N β := by
  unfold windowWave ShortPrimeMajor.flat
  simp only [short_phase_cast, Complex.ofReal_one, one_mul]

theorem short_unit_mean (q a : ℕ) :
    GoldbachMajorArc.unitMean q a = GoldbachMajorPhase.M q a := by
  apply congrArg (fun z : ℂ => z / (q.totient:ℂ))
  apply sum_congr rfl
  intro d _
  change GoldbachMajorPhase.E ((d:ℝ)*((a:ℝ)/q)) = GoldbachMajorPhase.E ((a:ℝ)*d/q)
  exact congrArg GoldbachMajorPhase.E (by ring)

theorem short_window_integer_shift (I : Finset ℕ) (w : ℕ → ℝ) (k : ℤ) (x : ℝ) :
    windowWave I w (x + k) = windowWave I w x := by
  apply sum_congr rfl
  intro p _
  rw [show phase (p:ℤ) (x + k) = phase (p:ℤ) x by
    simpa using (packet_phase_periodic (p:ℤ)).int_mul k x]

theorem simple_arcs_covered {N P T : ℕ} (hT : 0 < T) (hPT : P*T < N) {u : ℝ}
    (hu : u ∈ ShortPrimeWave.arcs N P) :
    ∃ q ∈ Icc 1 P, ∃ a ∈ (range q).filter (fun a => a.Coprime q),
      inCutoffArc T q a u := by
  obtain ⟨q,a,hq,hqP,ha,hc,huq⟩ := hu
  let β := u - (a:ℝ)/q
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have hT0 : 0 < (T:ℝ) := by exact_mod_cast hT
  have hwidth : (P:ℝ)/(q*N) < cutoffWidth T q := by
    unfold cutoffWidth
    apply (div_lt_div_iff₀ (mul_pos hq0 hN0) (mul_pos hq0 hT0)).2
    have hpt : (P:ℝ)*T < N := by exact_mod_cast hPT
    nlinarith [mul_lt_mul_of_pos_left hpt hq0]
  have hβ : β ∈ Set.Ioc (-cutoffWidth T q) (cutoffWidth T q) := by
    have h := abs_lt.mp (huq.trans_lt hwidth)
    exact ⟨h.1,h.2.le⟩
  refine ⟨q,mem_Icc.mpr ⟨hq,hqP⟩, ?_⟩
  by_cases hag : a < q
  · refine ⟨a,mem_filter.mpr ⟨mem_range.mpr hag,hc⟩,0,β,?_,hβ⟩
    dsimp [β]
    push_cast
    ring
  · have heq : a = q := by omega
    subst a
    have h1 : q=1 := by simpa [Nat.Coprime] using hc
    subst q
    refine ⟨0,by decide,1,β,?_,hβ⟩
    dsimp [β]
    push_cast
    ring

theorem short_minor (θ : ℝ) (hθ : 0 < θ) (hsmall : 16*θ ≤ 1/1000) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ P T Y : ℕ, 1 ≤ P → P ≤ N → (N:ℝ)^θ/2 ≤ P →
      0 < T → P*T < N → Y ≤ N → ∀ u ∈ Set.Icc (0:ℝ) 1,
      (¬∃ q ∈ Icc 1 P, ∃ a ∈ (range q).filter (fun a => a.Coprime q), inCutoffArc T q a u) →
      ‖windowWave ((Ioc Y N).filter Nat.Prime) (fun p => Real.log p) u‖ ≤ (N:ℝ)^(1-θ/4) := by
  obtain ⟨N₀,_,h⟩ := ShortPrimeWave.minor_arc_sup_bound θ hθ hsmall
  refine ⟨N₀,?_⟩
  intro N hN P T Y hP hPN hθP hT hPT hY u hu hno
  rw [short_prime_eq_minor]
  exact h N hN P hP hPN hθP Y hY u hu (fun hmem => hno (simple_arcs_covered hT hPT hmem))

theorem short_major_raw :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y N q a : ℕ) (u β : ℝ) (j : ℤ), 2 ≤ Y → Y ≤ N →
      0 < q → a.Coprime q → u = (a:ℝ)/q + j + β →
      ‖windowWave ((Ioc Y N).filter Nat.Prime) (fun p => Real.log p) u -
        GoldbachMajorArc.unitMean q a * windowWave (Ioc Y N) (fun _ => 1) β‖ ≤
        2*C*q*GoldbachMajorPhase.scale q N*(1+(N:ℝ)*|β|) + 2*Real.sqrt N*Real.log N := by
  obtain ⟨C,hC,h⟩ := ShortPrimeMajor.interval_major_error LFunction_eq_zero_re
  refine ⟨C,hC,?_⟩
  intro Y N q a u β j hY hYN hq hcop hu
  have hu' : u = ((a:ℝ)/q + β) + j := by rw [hu]; ring
  rw [hu', short_window_integer_shift,short_prime_eq_major,short_flat_eq_major,short_unit_mean]
  exact h Y N q a β hY hYN hq hcop

end
end UnbalancedDigital
end

section
namespace UnbalancedDigital
open Filter
open scoped Topology
theorem short_major_budget (C : ℝ) (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∀ (q : ℕ) (β : ℝ),
      1 ≤ q → (q:ℝ) ≤ (N:ℝ)^(1/32:ℝ) → (N:ℝ)*|β| ≤ (N:ℝ)^(1/16:ℝ) →
      2*C*q*GoldbachMajorPhase.scale q N*(1+(N:ℝ)*|β|) + 2*Real.sqrt N*Real.log N ≤ (N:ℝ)^(3/4:ℝ) := by
  have logfac : Tendsto (fun n : ℕ => (Real.log (n:ℝ))^2 / (n:ℝ)^(1/16:ℝ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_two] using
      (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : 0<(1/16:ℝ))).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have powfac : Tendsto (fun n : ℕ => (n:ℝ)^(3/32:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0<(3/32:ℝ))).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (4:ℕ), logfac.eventually_le_const (by norm_num : (0:ℝ)<1),
    powfac.eventually_ge_atTop (36*C+2)] with N hN hlog hlarge
  intro q β hq hqr hb
  have hNR : 1 ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hqR : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have qN : (q:ℝ) ≤ N := hqr.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hNR (by norm_num : (1/32:ℝ) ≤ 1))
  have hN2 : 2 ≤ (N:ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
  have ln2 := Real.log_le_log (by norm_num : (0:ℝ)<2) hN2
  have hqlog := Real.log_le_log (by positivity : 0<(q:ℝ)) qN
  have logprod : Real.log (2*(q:ℝ)*N) ≤ 3*Real.log N := by
    rw [Real.log_mul (by positivity) hNp.ne', Real.log_mul (by norm_num) (by positivity)]
    linarith
  have logpos : 0 ≤ Real.log (2*(q:ℝ)*N) := Real.log_nonneg (by nlinarith)
  have big : 1 ≤ Real.log N := by
    have hl := GoldbachMajorPhase.log_scale_ge_one 1 2 (by decide) (by decide)
    have h4 : (4:ℝ)≤N := by exact_mod_cast hN
    exact (show (1:ℝ) ≤ Real.log 4 by norm_num at hl ⊢ <;> exact hl).trans (Real.log_le_log (by norm_num) h4)
  have l2 : (Real.log (N:ℝ))^2 ≤ (N:ℝ)^(1/16:ℝ) := by
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hNp _)).mp hlog |>.trans_eq (one_mul _)
  have l1 : Real.log (N:ℝ) ≤ (N:ℝ)^(1/16:ℝ) :=
    (show Real.log (N:ℝ) ≤ (Real.log N)^2 by nlinarith).trans l2
  have sqprod : (Real.log (2*(q:ℝ)*N))^2 ≤ 9*((N:ℝ)^(1/16:ℝ)) := by
    have hsp := pow_le_pow_left₀ logpos logprod 2
    nlinarith only [hsp,l2]
  have be : 1 + (N:ℝ)*|β| ≤ 2*(N:ℝ)^(1/16:ℝ) := by
    have h1 := Real.one_le_rpow hNR (by norm_num : 0 ≤ (1/16:ℝ))
    linarith
  have m1 : 2*C*q*GoldbachMajorPhase.scale q N*(1+(N:ℝ)*|β|) ≤
      36*C*(N:ℝ)^(21/32:ℝ) := by
    unfold GoldbachMajorPhase.scale
    rw [Real.sqrt_eq_rpow]
    calc
      _ ≤ 2*C*(N:ℝ)^(1/32:ℝ)*((N:ℝ)^(1/2:ℝ)*(9*(N:ℝ)^(1/16:ℝ)))*(2*(N:ℝ)^(1/16:ℝ)) := by gcongr
      _ = _ := by
        have he : (N:ℝ)^(1/32:ℝ)*(N:ℝ)^(1/2:ℝ)*(N:ℝ)^(1/16:ℝ)*(N:ℝ)^(1/16:ℝ) =
            (N:ℝ)^(21/32:ℝ) := by
          rw [← Real.rpow_add hNp, ← Real.rpow_add hNp, ← Real.rpow_add hNp]
          norm_num
        rw [← he]
        ring
  have m2 : 2*Real.sqrt (N:ℝ)*Real.log N ≤ 2*(N:ℝ)^(21/32:ℝ) := by
    rw [Real.sqrt_eq_rpow, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      _ ≤ (N:ℝ)^(1/2:ℝ)*(N:ℝ)^(1/16:ℝ) := by gcongr
      _ ≤ _ := by
        rw [← Real.rpow_add hNp]
        exact Real.rpow_le_rpow_of_exponent_le hNR (by norm_num)
  calc
    _ ≤ (36*C+2)*(N:ℝ)^(21/32:ℝ) := (add_le_add m1 m2).trans_eq (by ring)
    _ ≤ (N:ℝ)^(3/32:ℝ)*(N:ℝ)^(21/32:ℝ) := by gcongr
    _ = _ := by rw [← Real.rpow_add hNp]; norm_num

end UnbalancedDigital
end

section
namespace UnbalancedDigital
open Finset Filter
open scoped Topology Classical
noncomputable section

theorem short_arcs_and_outside (κ : ℝ) (hκ : 0 < κ) (hsm : κ ≤ 1/16000) :
    ∀ᶠ H : ℕ in atTop, ∀ P T : ℕ, 1 ≤ P → ((H:ℝ)^κ)/2 ≤ P → (P:ℝ) ≤ (H:ℝ)^κ →
      0<T → 24*P^2*T ≤ H → H ≤ 48*P^2*T →
    ArcApprox (Icc H (2*H-1)) P T ((2*(H:ℝ))^(3/4:ℝ)) ∧
    ∀ u ∈ Set.Icc (0:ℝ) 1, Outside P T u →
      ‖windowWave ((Icc H (2*H-1)).filter Nat.Prime) (fun p => Real.log p) u‖
        ≤ 2*(H:ℝ)^(1-κ/8) := by
  obtain ⟨K,hK,hm⟩ := short_major_raw
  obtain ⟨Nmaj,hmaj⟩ := eventually_atTop.mp (short_major_budget K hK)
  obtain ⟨Nmin,hmin⟩ := short_minor (κ/2) (by positivity) (by linarith)
  have huge : Tendsto (fun n : ℕ => (n:ℝ)^(1/32:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0<(1/32:ℝ))).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (max (max Nmaj Nmin) 5),huge.eventually_ge_atTop 96] with H hH h96
  intro P T hP hpLo hpUp hT hlo hhi
  let N := 2*H-1
  let Y := H-1
  have hH5 : 5 ≤ H := (le_max_right _ _).trans hH
  have hHN : H ≤ N := by dsimp [N]; omega
  have hNm : Nmaj ≤ N := ((le_max_left _ _).trans ((le_max_left _ _).trans hH)).trans hHN
  have hNn : Nmin ≤ N := ((le_max_right _ _).trans ((le_max_left _ _).trans hH)).trans hHN
  have hN2 : N ≤ 2*H := by dsimp [N]; omega
  have hHM : 1 ≤ (H:ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
  have hNM : 1 ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : 0 < (N:ℝ) := zero_lt_one.trans_le hNM
  have hHR : (H:ℝ) ≤ N := by exact_mod_cast hHN
  have hrN : (N:ℝ) ≤ 2*H := by exact_mod_cast hN2
  have hI : Icc H (2*H-1) = Ioc Y N := by
    ext p
    simp only [mem_Icc,mem_Ioc]
    dsimp [N,Y]
    omega
  have hpN : (P:ℝ) ≤ (N:ℝ)^(1/64:ℝ) :=
    hpUp.trans ((Real.rpow_le_rpow (Nat.cast_nonneg _) hHR hκ.le).trans
      (Real.rpow_le_rpow_of_exponent_le hNM (by linarith)))
  have hPN : P ≤ N := by
    exact_mod_cast hpN.trans (show (N:ℝ)^(1/64:ℝ) ≤ N by
      simpa using Real.rpow_le_rpow_of_exponent_le hNM (by norm_num : (1/64:ℝ) ≤ 1))
  have hβ (q : ℕ) (hq : 1 ≤ q) (β : ℝ) (hb : |β| ≤ cutoffWidth T q) :
      (N:ℝ)*|β| ≤ (N:ℝ)^(1/16:ℝ) := by
    have hqr : 1 ≤ (q:ℝ) := by exact_mod_cast hq
    have hTr : 0 < (T:ℝ) := by exact_mod_cast hT
    have hqpos := zero_lt_one.trans_le hqr
    have hβT : (abs β) * (T:ℝ) ≤ 1 := by
      have h := (le_div_iff₀ (mul_pos hqpos hTr)).mp hb
      calc
        _ ≤ (abs β) * ((q:ℝ)*T) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hTr.le hqr) (abs_nonneg _)
        _ ≤ _ := h
    have hHhi : (H:ℝ) ≤ 48*(P:ℝ)^2*T := by exact_mod_cast hhi
    have hs1 : (N:ℝ)*|β| ≤ 96*(P:ℝ)^2 := by
      calc
        _ ≤ (2*(48*(P:ℝ)^2*T))*|β| :=
          mul_le_mul_of_nonneg_right (hrN.trans (by linarith)) (abs_nonneg _)
        _ = (96*(P:ℝ)^2)*((abs β) * T) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hβT
    have hPN2 := pow_le_pow_left₀ (Nat.cast_nonneg P) hpN 2
    have he : ((N:ℝ)^(1/64:ℝ))^2 = (N:ℝ)^(1/32:ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hNpos.le]; norm_num
    rw [he] at hPN2
    have h96N : (96:ℝ) ≤ (N:ℝ)^(1/32:ℝ) :=
      h96.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hHR (by norm_num))
    calc
      _ ≤ _ := hs1
      _ ≤ (N:ℝ)^(1/32:ℝ)*(N:ℝ)^(1/32:ℝ) :=
        mul_le_mul h96N hPN2 (sq_nonneg _) (by positivity)
      _ = _ := by rw [← Real.rpow_add hNpos]; norm_num
  constructor
  · rw [hI]
    intro q hq a ha k β hb
    obtain ⟨hq1,hqp⟩ := mem_Icc.mp hq
    have han := (mem_filter.mp ha).2
    have hqN : (q:ℝ) ≤ (N:ℝ)^(1/32:ℝ) := (show (q:ℝ) ≤ P by exact_mod_cast hqp).trans
      (hpN.trans (Real.rpow_le_rpow_of_exponent_le hNM (by norm_num)))
    have raw := hm Y N q a ((a:ℝ)/q+k+β) β k (by dsimp [Y]; omega) (by dsimp [Y,N]; omega) hq1 han rfl
    exact raw.trans ((hmaj N hNm q β hq1 hqN (hβ q hq1 β hb)).trans
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hrN (by norm_num)))
  · intro u hu hout
    have powle : (N:ℝ)^(κ/2) ≤ (H:ℝ)^κ := by
      have hNsq : (N:ℝ) ≤ (H:ℝ)^2 := hrN.trans (by nlinarith [show (2:ℝ) ≤ H by exact_mod_cast (by omega : 2≤H)])
      calc
        _ ≤ ((H:ℝ)^2)^(κ/2) := Real.rpow_le_rpow (Nat.cast_nonneg _) hNsq (by positivity)
        _ = _ := by rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg H)]; congr 1; push_cast; ring
    have hpt : P*T < N := by
      have hp2 : P ≤ P^2 := by simpa using Nat.pow_le_pow_right hP (by decide : 1≤2)
      have hpp : P ≤ 24*P^2 := by omega
      have hc := Nat.mul_le_mul_right T hpp
      dsimp [N]
      omega
    rw [hI]
    have hh := hmin N hNn P T Y hP hPN ((div_le_div_of_nonneg_right powle (by norm_num)).trans hpLo) hT hpt
      (by dsimp [N,Y]; omega) u hu (fun ⟨q,hq,a,ha,hyes⟩ => hout q hq a ha hyes)
    apply hh.trans
    have hpos : 0 ≤ 1-κ/8 := by linarith
    rw [show (1-κ/2/4) = 1-κ/8 by ring]
    calc
      _ ≤ (2*(H:ℝ))^(1-κ/8) := Real.rpow_le_rpow (Nat.cast_nonneg _) hrN hpos
      _ = (2:ℝ)^(1-κ/8)*(H:ℝ)^(1-κ/8) := Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (show (2:ℝ)^(1-κ/8) ≤ 2 by
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (show 1-κ/8 ≤ 1 by linarith))
        (by positivity)

end
end UnbalancedDigital
end

section
namespace GoldbachRowScales
open Filter
open scoped Topology

noncomputable def parameter (H : ℕ) (r : ℝ) : ℕ := ⌊(H : ℝ)^r⌋₊

theorem natural_scale {b k : ℕ} (hb : 2 ≤ b) (hk : 4 ≤ k) :
    let H := b^(k/2-2)
    H^2 ≤ b^k ∧ b^k ≤ b^5*H^2 := by
  dsimp
  rw [← pow_mul, ←pow_add]
  constructor <;> apply Nat.pow_le_pow_right (by omega : 0 < b) <;> omega

theorem parameter_upper {H : ℕ} (r : ℝ) :
    (parameter H r : ℝ) ≤ (H : ℝ)^r := Nat.floor_le (by positivity)

theorem parameter_lower {H : ℕ} {r : ℝ} (hh : 2 ≤ (H : ℝ)^r) :
    (H : ℝ)^r ≤ 2*(parameter H r : ℝ) := by
  have h := Nat.lt_floor_add_one ((H : ℝ)^r)
  change (H : ℝ)^r ≤ 2*((⌊(H : ℝ)^r⌋₊ : ℕ):ℝ)
  linarith

theorem grid_coefficient {H W : ℕ} (hH : 0 < H) (hW : (W : ℝ) ≤ 2*H)
    (κ : ℝ) (hh : 2 ≤ (H : ℝ)^(1-8*κ)) :
    ((W / parameter H (1-8*κ) : ℕ) : ℝ) ≤ 4*(H : ℝ)^(8*κ) := by
  let M := parameter H (1-8*κ)
  have hpos : (0:ℝ) < H := by exact_mod_cast hH
  have hf := parameter_lower hh
  have ht : ((W/M:ℕ):ℝ) * M ≤ W := by exact_mod_cast Nat.div_mul_le_self W M
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hpos (1-8*κ))
  calc
    _ ≤ ((W/M:ℕ):ℝ) * (2*M) := by
      apply mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤ 4*(H:ℝ) := by nlinarith
    _ = (4*(H:ℝ)^(8*κ))*(H:ℝ)^(1-8*κ) := by
      rw [mul_assoc, ←Real.rpow_add hpos, show 8*κ+(1-8*κ)=1 by ring,Real.rpow_one]

theorem bad_rows {H W E J X : ℕ} {κ R Q V : ℝ} (hH : 0 < H)
    (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hV : 0 ≤ V)
    (hW : (W : ℝ) ≤ 2*H) (hX : (X : ℝ) ≤ R*(H:ℝ)^2)
    (hh : 2 ≤ (H : ℝ)^(1-8*κ)) (hJ : J ≤ (parameter H κ)^2)
    (hV' : V ≤ Q*(parameter H κ:ℝ)*(X:ℝ)*W*(H:ℝ)^κ)
    (hcount : (E:ℝ)*(parameter H (1-8*κ):ℝ)*((H:ℝ)^(1-7*κ))^2 ≤
      (J:ℝ)*((W / parameter H (1-8*κ):ℕ):ℝ)*V) :
    (E:ℝ) ≤ (16*Q*R)*(H:ℝ)^(34*κ) := by
  have hp : (0:ℝ) < H := by exact_mod_cast hH
  have hp' := parameter_upper (H:=H) κ
  have hf := parameter_lower hh
  have hjr : (J:ℝ) ≤ (parameter H κ:ℝ)^2 := by exact_mod_cast hJ
  have hj : (J:ℝ) ≤ ((H:ℝ)^κ)^2 := hjr.trans (by gcongr)
  have hg := grid_coefficient hH hW κ hh
  have hvar : V ≤ Q*(H:ℝ)^κ*(R*(H:ℝ)^2)*(2*H)*(H:ℝ)^κ := by
    apply hV'.trans
    gcongr
  have denom : 0 < (H:ℝ)^(1-8*κ)*((H:ℝ)^(1-7*κ))^2 := by positivity
  apply le_of_mul_le_mul_right _ denom
  calc
    _ ≤ 2*((E:ℝ)*(parameter H (1-8*κ):ℝ)*((H:ℝ)^(1-7*κ))^2) := by
      calc
        (E:ℝ)*((H:ℝ)^(1-8*κ)*((H:ℝ)^(1-7*κ))^2)
            ≤ (E:ℝ)*(2*(parameter H (1-8*κ):ℝ)*((H:ℝ)^(1-7*κ))^2) := by gcongr
        _ = _ := by ring
    _ ≤ 2*(((H:ℝ)^κ)^2*(4*(H:ℝ)^(8*κ))*(Q*(H:ℝ)^κ*(R*(H:ℝ)^2)*(2*H)*(H:ℝ)^κ)) := by
      apply mul_le_mul_of_nonneg_left (hcount.trans ?_) (by norm_num)
      gcongr
    _ = 16*Q*R*(H:ℝ)^(34*κ)*((H:ℝ)^(1-8*κ)*((H:ℝ)^(1-7*κ))^2) := by
      have hprod : ((H:ℝ)^κ)^2 * (H:ℝ)^(8*κ) * (H:ℝ)^κ * (H:ℝ)^2 * H * (H:ℝ)^κ =
          (H:ℝ)^(34*κ) * (H:ℝ)^(1-8*κ) * ((H:ℝ)^(1-7*κ))^2 := by
        rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_mul_natCast hp.le,
          ← Real.rpow_natCast _ 2, ← Real.rpow_one (H:ℝ)]
        simp only [← Real.rpow_add hp, ← Real.rpow_mul hp.le]
        congr 1
        ring
      linear_combination 16*Q*R*hprod

theorem smaller_than_X {H X : ℕ} {ε κ : ℝ} (hH : 1 ≤ H) (hHX : H ≤ X)
    (hκ : 0 ≤ κ) (he : 34*κ ≤ ε) : (H:ℝ)^(34*κ) ≤ (X:ℝ)^ε := by
  calc
    _ ≤ (H:ℝ)^ε := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hH) he
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hHX) (by linarith)

theorem good_rows {H : ℕ} {κ A F Z T Y : ℝ} (hH : 1 ≤ H) (_hκ : 0 ≤ κ)
    (hκ' : κ ≤ 1/8) (hA : 0 ≤ A) (hF : 0 ≤ F) (hT : 0 ≤ T)
    (hlog : 2*A ≤ (H:ℝ)^κ) (hfreq : F ≤ T*(H:ℝ)^(2*κ))
    (hrem : Z ≤ T*(H:ℝ)^κ)
    (hgood : Y ≤ (2*(H:ℝ)^(1-7*κ)+(parameter H (1-8*κ):ℝ)*A)*F + Z) :
    2*(parameter H (1-8*κ):ℝ)*A ≤ (H:ℝ)^(1-7*κ) ∧
    Y ≤ 4*T*(H:ℝ)^(1-5*κ) := by
  have hhr : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hp : (0:ℝ) < H := by linarith
  have hM := parameter_upper (H:=H) (1-8*κ)
  have hstep : 2*(parameter H (1-8*κ):ℝ)*A ≤ (H:ℝ)^(1-7*κ) := by
    calc
      _ = (parameter H (1-8*κ):ℝ)*(2*A) := by ring
      _ ≤ (H:ℝ)^(1-8*κ)*(H:ℝ)^κ := by gcongr
      _ = _ := by rw [← Real.rpow_add hp]; congr 1; ring
  refine ⟨hstep,hgood.trans ?_⟩
  have hmain : 2*(H:ℝ)^(1-7*κ)+(parameter H (1-8*κ):ℝ)*A ≤ 3*(H:ℝ)^(1-7*κ) := by
    have := Real.rpow_nonneg hp.le (1-7*κ)
    linarith
  have hfar := Real.rpow_le_rpow_of_exponent_le hhr (show κ ≤ 1-5*κ by linarith)
  have hz := hrem.trans (mul_le_mul_of_nonneg_left hfar hT)
  calc
    _ ≤ (3*(H:ℝ)^(1-7*κ))*(T*(H:ℝ)^(2*κ)) + T*(H:ℝ)^(1-5*κ) := by gcongr
    _ = _ := by
      have he : (H:ℝ)^(1-7*κ)*(H:ℝ)^(2*κ) = (H:ℝ)^(1-5*κ) := by
        rw [← Real.rpow_add hp]; congr 1; ring
      linear_combination 3*T*he

theorem eventually_log_budget {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ H : ℝ in atTop, ∀ z : ℝ, 1 ≤ z → z ≤ R*H^2 → C*(Real.log z+4)^4 ≤ H^κ := by
  let B := |Real.log R|+6
  have hB : 0 < B := by dsimp [B]; positivity
  have hcoef : 0 < (C*B^4)⁻¹ := by positivity
  have hlo := (isLittleO_log_rpow_rpow_atTop (4:ℝ) hκ).bound hcoef
  filter_upwards [hlo, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℝ)] with H hh hlog hH
  have hHp : 0 < H := by linarith
  have hlogp : 0 ≤ Real.log H := by linarith
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlogp _),
    abs_of_nonneg (Real.rpow_nonneg hHp.le _)] at hh
  norm_cast at hh
  intro z hz hzR
  have hz₀ : 0 ≤ Real.log z := Real.log_nonneg hz
  have hl := Real.log_le_log (by linarith : 0 < z) hzR
  rw [Real.log_mul hR.ne' (by positivity), Real.log_pow] at hl
  have hsz : Real.log z + 4 ≤ B*Real.log H := by
    norm_num at hl
    have hhB : |Real.log R| ≤ |Real.log R| * Real.log H :=
      le_mul_of_one_le_right (abs_nonneg _) hlog
    calc
      Real.log z + 4 ≤ |Real.log R| + 2*Real.log H + 4 := by linarith [le_abs_self (Real.log R)]
      _ ≤ _ := by dsimp [B]; linarith
  calc
    C*(Real.log z+4)^4 ≤ C*(B*Real.log H)^4 := by gcongr
    _ = (C*B^4)*(Real.log H)^4 := by ring
    _ ≤ H^κ := by
      have hp := mul_le_mul_of_nonneg_left hh (show 0 ≤ C*B^4 by positivity)
      simpa only [← mul_assoc, mul_inv_cancel₀ (by positivity : C*B^4 ≠ 0),one_mul] using hp

theorem log2_nat {n : ℕ} (hn : 0 < n) :
    (Nat.log 2 n : ℝ) ≤ 2*Real.log n := by
  have hh : (2 : ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast (Nat.pow_log_le_self 2 hn.ne')
  have hl := Real.log_le_log (by positivity : 0 < (2:ℝ)^Nat.log 2 n) hh
  rw [Real.log_pow] at hl
  have hlog₂ : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [mul_nonneg (show (0:ℝ) ≤ Nat.log 2 n by positivity) (sub_nonneg.mpr hlog₂)]

theorem prime_power_log_budget {n : ℕ} (hn : 0 < n) :
    ((5*(Nat.log 2 n+1):ℕ):ℝ)*Real.log n ≤ 10*(Real.log n+4)^4 := by
  have h := log2_nat hn
  have hn₀ := Real.log_natCast_nonneg n
  push_cast
  have hbig : Real.log n+4 ≤ (Real.log n+4)^2 := by nlinarith [sq_nonneg (Real.log n)]
  have hf : (Real.log n+4)^2 ≤ (Real.log n+4)^4 := by nlinarith [sq_nonneg ((Real.log n+4)^2-1)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) hn₀]

theorem phase_absorb {κ T : ℝ} (hκ : 0 < κ) :
    ∀ᶠ H : ℝ in atTop, 4*T*H^(1-5*κ) ≤ H^(1-4*κ) := by
  filter_upwards [(tendsto_rpow_atTop hκ).eventually_ge_atTop (4*T),eventually_gt_atTop (0:ℝ)] with H hT hH
  calc
    _ ≤ H^κ * H^(1-5*κ) := mul_le_mul_of_nonneg_right hT (Real.rpow_nonneg hH.le _)
    _ = _ := by rw [←Real.rpow_add hH]; congr 1; ring

theorem eventually_window_budgets {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) :
    ∀ᶠ H : ℕ in atTop, ∀ (X W : ℕ), 1 ≤ X → (X:ℝ) ≤ R*(H:ℝ)^2 → (W:ℝ) ≤ 2*H →
      2*(1+Real.log (4*X+W : ℕ)) ≤ (H:ℝ)^κ ∧
      (Real.log (48*(X:ℝ))+4)^4 ≤ (H:ℝ)^κ ∧
      (Real.log (96*(X:ℝ))+4)^4 ≤ (H:ℝ)^κ ∧
      ∀ a : ℕ, 1 ≤ a → a ≤ 4*X →
        ((5*(Nat.log 2 (a+W)+1):ℕ):ℝ)*Real.log (a+W : ℕ) ≤ (H:ℝ)^κ := by
  have hu := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_log_budget hκ (show 0 < 96*R+2 by positivity) 10 (by norm_num))
  filter_upwards [hu,eventually_ge_atTop (1:ℕ)] with H hbound hH
  change ∀ z : ℝ, 1 ≤ z → z ≤ (96*R+2)*(H:ℝ)^2 →
    10*(Real.log z+4)^4 ≤ (H:ℝ)^κ at hbound
  intro X W hX hx hw
  have hH₁ : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hX₁ : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hXn : 0 ≤ R*(H:ℝ)^2 := by positivity
  have hh₂ : (H:ℝ) ≤ H^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hH₁) (show 0 ≤ (H:ℝ) by positivity)]
  have hA' : ((4*X+W:ℕ):ℝ) ≤ (96*R+2)*(H:ℝ)^2 := by push_cast; nlinarith
  have hA₁ : (1:ℝ) ≤ (4*X+W:ℕ) := by push_cast; linarith
  have hBig := hbound _ hA₁ hA'
  have hlog := Real.log_natCast_nonneg (4*X+W)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_trans _ hBig
    nlinarith [sq_nonneg (Real.log (4*X+W:ℕ)), pow_nonneg hlog 3, pow_nonneg hlog 4]
  · have hh := hbound (48*X) (by linarith) (by nlinarith)
    nlinarith [show 0 ≤ (Real.log (48*(X:ℝ))+4)^4 by positivity]
  · have hh := hbound (96*X) (by linarith) (by nlinarith)
    nlinarith [show 0 ≤ (Real.log (96*(X:ℝ))+4)^4 by positivity]
  · intro a ha ha'
    have hf : (a+W:ℕ) ≤ 4*X+W := by omega
    have hlow : (1:ℝ) ≤ (a+W:ℕ) := by exact_mod_cast (show 1 ≤ a+W by omega)
    have hupp : ((a+W:ℕ):ℝ) ≤ (96*R+2)*(H:ℝ)^2 := (by exact_mod_cast hf : ((a+W:ℕ):ℝ) ≤ (4*X+W:ℕ)).trans hA'
    exact (prime_power_log_budget (by omega)).trans (hbound _ hlow hupp)

theorem combine_variance {c G T x w p : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hw : 0 ≤ w) (hp : 0 ≤ p) {A B : ℝ} (hA : A ≤ G) (hB : B ≤ G)
    (h : T ≤ p*(c*x*w*A) + p*(c*(2*x)*w*B)) : T ≤ (3*c)*p*x*w*G := by
  apply h.trans
  calc
    _ ≤ p*(c*x*w*G) + p*(c*(2*x)*w*G) := by gcongr
    _ = _ := by ring

end GoldbachRowScales
end

section
namespace GoldbachRowScales
open Filter
open scoped Topology

noncomputable def variance (c : ℝ) (p x w : ℕ) :=
  (p:ℝ)*(c*(x:ℝ)*w*(Real.log (48*(x:ℝ))+4)^4)

structure LongParameterBounds (H X x P T W M : ℕ) (τ ε κ c K : ℝ) : Prop where
  p_pos : 0 < P
  p_lower : (H:ℝ)^κ/2 ≤ P
  p_upper : (P:ℝ) ≤ (H:ℝ)^κ
  t_pos : 0 < T
  separated : 2*P < T
  t_lower : 24*P^2*T ≤ H
  t_upper : H ≤ 48*P^2*T
  m_pos : 0 < M
  m_le : M ≤ H
  tau_nonneg : 0 ≤ τ
  x_large : 1100000000000000000 ≤ x
  p_le : P ≤ x
  small_step : 2*(M:ℝ)*(1+Real.log (4*x+W:ℕ)) ≤ τ
  square_width : W^2 ≤ 16*x
  short_ratio : 3*(W:ℝ)/x ≤ 1/10000000000000
  bad_count : ∀ E : ℕ, (E:ℝ)*M*τ^2 ≤
    (P:ℝ)^2*(W/M:ℕ)*(variance c P x W + variance c P (2*x) W) →
    (E:ℝ) ≤ K*((X:ℝ)^ε)
  good_error : ∀ a : ℕ, 1 ≤ a → a ≤ 4*x → ∀ β : ℝ, |β| ≤ 1/(T:ℝ) →
    (2*τ+(M:ℝ)*(1+Real.log (4*x+W:ℕ)))*(1+W * |2*Real.pi*β|)+
      ((5*(Nat.log 2 (a+W)+1):ℕ):ℝ)*Real.log (a+W:ℕ) ≤ (H:ℝ)^(1-4*κ)

private theorem frequency {H P T W : ℕ} {κ β : ℝ}
    (hH : 1 ≤ H) (hW : W ≤ 2*H) (hHT : H ≤ 48*P^2*T) (ht : 0 < T)
    (hκ : 0 ≤ κ) (hp : (P:ℝ) ≤ (H:ℝ)^κ) (hβ : |β| ≤ 1/(T:ℝ)) :
    1 + W * |2*Real.pi*β| ≤ 1000*(H:ℝ)^(2*κ) := by
  have hT : (0:ℝ) < T := by exact_mod_cast ht
  have hb : |β| * T ≤ 1 := (le_div_iff₀ hT).mp hβ
  have hw : (W:ℝ) ≤ 2*H := by exact_mod_cast hW
  have hht : (H:ℝ) ≤ 48*(P:ℝ)^2*T := by exact_mod_cast hHT
  have h1 : (1:ℝ) ≤ (H:ℝ)^(2*κ) := Real.one_le_rpow (by exact_mod_cast hH) (by positivity)
  have hpp : (P:ℝ)^2 ≤ (H:ℝ)^(2*κ) := by
    rw [show 2*κ=κ*(2:ℕ) by push_cast; ring, Real.rpow_mul_natCast (by positivity)]
    gcongr
  have ht' : (W:ℝ) * |β| ≤ 96*(P:ℝ)^2 := by
    calc
      _ ≤ (96*(P:ℝ)^2*T) * |β| := by gcongr; linarith
      _ = 96*(P:ℝ)^2* (|β| * T) := by ring
      _ ≤ 96*(P:ℝ)^2*1 := by gcongr
      _ = _ := mul_one _
  rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*Real.pi by positivity)]
  calc
    _ = 1 + (2*Real.pi)*((W:ℝ) * |β|) := by ring
    _ ≤ 1 + 8*(96*(P:ℝ)^2) := by gcongr; linarith [Real.pi_lt_four]
    _ ≤ _ := by linarith

private theorem integer_scales {H : ℕ} {κ : ℝ} (hH : 1 ≤ H) (hκ : 0 < κ) (hκ₁ : κ ≤ 1/16000)
    (hP₀ : 2 ≤ (H:ℝ)^κ) (hM₀ : 2 ≤ (H:ℝ)^(1-8*κ)) (hT₀ : 48 ≤ (H:ℝ)^(1-2*κ)) (hsep₀ : 144 ≤ (H:ℝ)^(1-3*κ)) :
    let P := parameter H κ
    let M := parameter H (1-8*κ)
    let T := H/(24*P^2)
    0 < P ∧ (H:ℝ)^κ/2 ≤ P ∧ (P:ℝ) ≤ (H:ℝ)^κ ∧ 0 < M ∧ M ≤ H ∧ P ≤ H ∧
      0 < T ∧ 2*P < T ∧ 24*P^2*T ≤ H ∧ H ≤ 48*P^2*T := by
  let P := parameter H κ
  let M := parameter H (1-8*κ)
  let T := H/(24*P^2)
  have hhr : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hp : (0:ℝ) < H := by linarith
  have hPl := parameter_lower hP₀
  have hMl := parameter_lower hM₀
  have hP : 0 < P := by
    by_contra! hh
    have : P = 0 := by omega
    change (H:ℝ)^κ ≤ 2*(P:ℝ) at hPl
    simp [this] at hPl
    linarith
  have hM : 0 < M := by
    by_contra! hh
    have : M = 0 := by omega
    change (H:ℝ)^(1-8*κ) ≤ 2*(M:ℝ) at hMl
    simp [this] at hMl
    linarith
  have hPu := parameter_upper (H:=H) κ
  have hMu := parameter_upper (H:=H) (1-8*κ)
  have hbound {r : ℝ} (hr : r ≤ 1) : (parameter H r) ≤ H := by
    have h := (parameter_upper (H:=H) r).trans
      (Real.rpow_le_rpow_of_exponent_le hhr hr)
    rw [Real.rpow_one] at h
    exact_mod_cast h
  have h48 : 48*P^2 ≤ H := by
    have h' : 48*(P:ℝ)^2 ≤ (H:ℝ) := by
      calc
        _ ≤ (H:ℝ)^(1-2*κ)*((H:ℝ)^κ)^2 := by gcongr
        _ = _ := by
          rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
          norm_num <;> rw [show 1 - 2*κ + κ*2 = 1 by ring, Real.rpow_one]
    exact_mod_cast h'
  have hm : 0 < 24*P^2 := by positivity
  have h24 : 24*P^2 ≤ H := by omega
  have ht : 0 < T := (Nat.div_pos h24 hm)
  have h144 : 144*P^3 ≤ H := by
    have h' : 144*(P:ℝ)^3 ≤ (H:ℝ) := by
      calc
        _ ≤ (H:ℝ)^(1-3*κ)*((H:ℝ)^κ)^3 := by gcongr
        _ = _ := by
          rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
          norm_num <;> rw [show 1 - 3*κ + κ*3 = 1 by ring, Real.rpow_one]
    exact_mod_cast h'
  have hsep : 2*P < T := by
    have h3 : 3*P ≤ T := (Nat.le_div_iff_mul_le hm).mpr (by nlinarith)
    omega
  have hbt := Nat.mul_div_le H (24*P^2)
  have hbt' := Nat.mod_add_div H (24*P^2)
  have hrem := Nat.mod_lt H hm
  have hu : H ≤ 48*P^2*T := by
    have hh := Nat.mul_le_mul_left (24*P^2) (by omega : 1 ≤ T)
    change H % (24*P^2) + (24*P^2)*T = H at hbt'
    nlinarith
  exact ⟨hP,by linarith only [hPl],hPu,hM,hbound (by linarith),hbound (by linarith),ht,hsep,hbt,hu⟩

theorem rowWidth_tendsto {b : ℕ} (hb : 2 ≤ b) : Tendsto (GoldbachDigitRows.rowWidth b) atTop atTop := by
  change Tendsto ((fun n : ℕ => b^n) ∘ fun k : ℕ => k/2-2) atTop atTop
  apply (tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < b)).comp
  apply tendsto_atTop.mpr
  intro i
  filter_upwards [eventually_ge_atTop (2*i+4)] with k hk
  change i ≤ k/2-2
  omega

theorem eventually_long_parameters {b : ℕ} {κ ε c : ℝ}
    (hb : 2 ≤ b) (hκ : 0 < κ) (hκ₁ : κ ≤ 1/16000) (he : 34*κ ≤ ε) (hc : 0 ≤ c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ k : ℕ in atTop,
      let H := GoldbachDigitRows.rowWidth b k
      let X := b^k
      let x := X/3
      let P := parameter H κ
      let M := parameter H (1-8*κ)
      let T := H/(24*P^2)
      LongParameterBounds H X x P T (2*H-1) M ((H:ℝ)^(1-7*κ)) ε κ c K := by
  let R : ℝ := (b:ℝ)^5
  have hb₀ : 0 < b := by omega
  have hR : 0 < R := by dsimp [R]; positivity
  have tend := rowWidth_tendsto hb
  have tendR := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp tend
  have bigpow {r : ℝ} (hr : 0 < r) (N : ℝ) :
      ∀ᶠ k : ℕ in atTop, N ≤ ((GoldbachDigitRows.rowWidth b k : ℕ):ℝ)^r :=
    ((tendsto_rpow_atTop hr).comp tendR).eventually_ge_atTop N
  refine ⟨16*(3*c)*R,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 4, tend.eventually_ge_atTop 10000000000000000000,
    bigpow hκ 2,bigpow (show 0 < 1-8*κ by linarith) 2,
    bigpow (show 0 < 1-2*κ by linarith) 48,bigpow (show 0 < 1-3*κ by linarith) 144,
    tend.eventually (eventually_window_budgets hκ hR), tendR.eventually (phase_absorb (T:=1000) hκ)]
    with k hk hH hP₀ hM₀ hT₀ hsep₀ hlogs habs
  let H := GoldbachDigitRows.rowWidth b k
  let X := b^k
  let x := X/3
  let P := parameter H κ
  let M := parameter H (1-8*κ)
  let T := H/(24*P^2)
  let W := 2*H-1
  let τ := (H:ℝ)^(1-7*κ)
  change LongParameterBounds H X x P T W M τ ε κ c _
  change 10000000000000000000 ≤ H at hH
  obtain ⟨hl,hu⟩ := natural_scale hb hk
  change H^2 ≤ X at hl
  change X ≤ b^5*H^2 at hu
  have hxx : X ≤ 3*x+2 := by dsimp [x]; omega
  have hH₁ : 1 ≤ H := by omega
  have hHX : H ≤ X := by nlinarith [Nat.mul_le_mul_left H hH₁]
  have hh4 : H^2 ≤ 4*x := by
    have : 2 ≤ x := by dsimp [x]; omega
    omega
  have hHx : H ≤ x := by nlinarith [Nat.mul_le_mul_left H (by omega : 4 ≤ H)]
  have hXlarge : 1100000000000000000 ≤ x := by omega
  have hxX : x ≤ X := Nat.div_le_self ..
  have hXr : (X:ℝ) ≤ R*(H:ℝ)^2 := by dsimp [R]; exact_mod_cast hu
  have hxr : (x:ℝ) ≤ R*(H:ℝ)^2 := (by exact_mod_cast hxX : (x:ℝ) ≤ X).trans hXr
  have hw : W ≤ 2*H := Nat.sub_le ..
  have hwr : (W:ℝ) ≤ 2*H := by exact_mod_cast hw
  obtain ⟨hlogA,hlog1,hlog2,hlogpow⟩ := hlogs x W (by omega) hxr hwr
  obtain ⟨hP,hPl,hPu,hM,hMH,hPH,ht,hsep,h24,h48⟩ := integer_scales hH₁ hκ hκ₁ hP₀ hM₀ hT₀ hsep₀
  have hA : 0 ≤ 1+Real.log (4*x+W:ℕ) := by linarith [Real.log_natCast_nonneg (4*x+W)]
  have hτ : 0 ≤ τ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hstep := (good_rows (T:=1) (F:=0) (Z:=0) (Y:=0) hH₁ hκ.le
    (by linarith) hA (by norm_num) (by norm_num) hlogA (by positivity) (by positivity) (by simp)).1
  refine ⟨hP,hPl,hPu,ht,hsep,h24,h48,hM,hMH,hτ,hXlarge,hPH.trans hHx,hstep,?_,?_,?_,?_⟩
  · calc
      W^2 ≤ (2*H)^2 := Nat.pow_le_pow_left hw _
      _ ≤ 16*x := by nlinarith
  · have hx0 : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    apply (div_le_iff₀ hx0).mpr
    have hbig : 10000000000000000000 ≤ (H:ℝ) := by exact_mod_cast hH
    have hr : (H:ℝ)^2 ≤ 4*x := by exact_mod_cast hh4
    nlinarith [mul_nonneg (show (0:ℝ) ≤ H by positivity) (sub_nonneg.mpr hbig)]
  · intro E hcount
    have hvar : variance c P x W + variance c P (2*x) W ≤ (3*c)*(P:ℝ)*x*W*(H:ℝ)^κ := by
      apply combine_variance hc (by positivity) (by positivity) (by positivity) hlog1 hlog2
      simp only [variance,Nat.cast_mul,Nat.cast_ofNat]
      rw [show 48*(2*(x:ℝ))=96*x by ring]
    have hV : 0 ≤ variance c P x W + variance c P (2*x) W := by unfold variance; positivity
    have hh := bad_rows (J:=P^2) (by omega : 0 < H) hR.le (by positivity : 0 ≤ 3*c)
      hV hwr hxr hM₀ (by rfl) hvar (by simpa only [Nat.cast_pow] using hcount)
    exact hh.trans (mul_le_mul_of_nonneg_left (smaller_than_X hH₁ hHX hκ.le he) (by positivity))
  · intro a ha hau β hβ
    have hf := frequency hH₁ hw h48 ht hκ.le hPu hβ
    have hr : ((5*(Nat.log 2 (a+W)+1):ℕ):ℝ)*Real.log (a+W:ℕ) ≤ 1000*(H:ℝ)^κ := by
      have hh := hlogpow a ha hau
      linarith [Real.rpow_nonneg (Nat.cast_nonneg H) κ]
    exact (good_rows hH₁ hκ.le (by linarith) hA (by positivity) (by norm_num : (0:ℝ) ≤ 1000)
      hlogA hf hr le_rfl).2.trans habs
end GoldbachRowScales
end

section
open Finset

namespace GoldbachSeparatedVariance

theorem count_thick_exceptions
    (S : Finset ℕ) (X H L : ℕ) (error : ℕ → ℝ) (B τ : ℝ)
    (_hL : 0 < L)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a < b → a + L ≤ b)
    (hsupport : ∀ a ∈ S, X ≤ a ∧ a + L ≤ X + H)
    (hpersist : ∀ a ∈ S, ∀ i < L, τ ^ 2 ≤ (error (a + i)) ^ 2)
    (hmoment : ∑ y ∈ Ico X (X + H), (error y) ^ 2 ≤ B) :
    (S.card : ℝ) * L * τ ^ 2 ≤ B := by
  classical
  let F := S ×ˢ range L
  have hinj : Set.InjOn (fun z : ℕ × ℕ => z.1 + z.2) (F : Set (ℕ × ℕ)) := by
    rintro ⟨a,i⟩ ha ⟨b,j⟩ hb hab
    obtain ⟨ha, hi⟩ := mem_product.mp ha
    obtain ⟨hb, hj⟩ := mem_product.mp hb
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    dsimp at hab
    obtain h | h | h := lt_trichotomy a b
    · have := hsep a ha b hb h
      omega
    · subst b
      congr 1
      omega
    · have := hsep b hb a ha h
      omega
  calc
    (S.card : ℝ) * L * τ ^ 2 = ∑ z ∈ F, τ ^ 2 := by simp [F, Nat.cast_mul]
    _ ≤ ∑ z ∈ F, (error (z.1+z.2))^2 := by
      apply sum_le_sum
      intro z hz
      obtain ⟨ha,hi⟩ := mem_product.mp hz
      exact hpersist z.1 ha z.2 (mem_range.mp hi)
    _ = ∑ y ∈ F.image (fun z => z.1 + z.2), (error y)^2 := by
      rw [sum_image hinj]
    _ ≤ ∑ y ∈ Ico X (X+H), (error y)^2 := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro y hy
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
        obtain ⟨ha,hi⟩ := mem_product.mp hz
        have hh := hsupport z.1 ha
        have hi' := mem_range.mp hi
        apply mem_Ico.mpr
        omega
      · intro i _ _
        positivity
    _ ≤ B := hmoment

end GoldbachSeparatedVariance

namespace GoldbachSeparatedVariance
open Finset

theorem count_bad_family {ι : Type*} [DecidableEq ι]
    (S : Finset ℕ) (J : Finset ι) (X H L : ℕ)
    (f : ι → ℕ → ℂ) (V : ι → ℝ) (τ : ℝ)
    (hL : 0 < L) (hτ : 0 ≤ τ)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a < b → a + L ≤ b)
    (hsupport : ∀ a ∈ S, X ≤ a ∧ a + L ≤ X + H)
    (hshift : ∀ j ∈ J, ∀ a ∈ S, ∀ i < L, ‖f j (a+i) - f j a‖ ≤ τ)
    (hmoment : ∀ j ∈ J, ∑ y ∈ Ico X (X+H), ‖f j y‖ ^ 2 ≤ V j) :
    (((S.filter fun a => ∃ j ∈ J, 2 * τ < ‖f j a‖).card : ℝ) * L * τ ^ 2) ≤ ∑ j ∈ J, V j := by
  classical
  let B := fun j => S.filter fun a => 2 * τ < ‖f j a‖
  have hsub : (S.filter fun a => ∃ j ∈ J, 2 * τ < ‖f j a‖) ⊆ J.biUnion B := by
    intro a ha
    obtain ⟨ha, j, hj, he⟩ := mem_filter.mp ha
    exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨ha, he⟩⟩
  have hcard := (card_le_card hsub).trans (card_biUnion_le)
  have per (j : ι) (hj : j ∈ J) :
      ((B j).card : ℝ) * L * τ ^ 2 ≤ V j := by
    apply count_thick_exceptions (B j) X H L (fun y => ‖f j y‖) (V j) τ hL
    · intro a ha b hb
      exact hsep a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
    · intro a ha
      exact hsupport a (mem_filter.mp ha).1
    · intro a ha i hi
      obtain ⟨ham, he⟩ := mem_filter.mp ha
      have hs := hshift j hj a ham i hi
      have ht := norm_sub_norm_le (f j a) (f j (a+i))
      rw [norm_sub_rev] at ht
      exact pow_le_pow_left₀ hτ (by linarith) _
    · exact hmoment j hj
  calc
    _ ≤ (∑ j ∈ J, ((B j).card : ℝ)) * L * τ ^ 2 := by
      gcongr
      exact_mod_cast hcard
    _ = ∑ j ∈ J, ((B j).card : ℝ) * L * τ ^ 2 := by rw [sum_mul, sum_mul]
    _ ≤ _ := sum_le_sum per

theorem short_phase_from_prefixes
    (a w : ℕ → ℂ) (M : ℕ) (B L : ℝ) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hd : ∀ i, ‖w (i+1)-w i‖ ≤ L)
    (hp : ∀ j ≤ M, ‖∑ i ∈ range j, a i‖ ≤ B) :
    ‖∑ i ∈ range M, a i * w i‖ ≤ B * (1 + M * L) := by
  rw [← show (∑ i ∈ range M, a i • w i) = ∑ i ∈ range M, a i * w i by rfl]
  rw [sum_range_by_parts']
  simp only [smul_eq_mul]
  apply (norm_sub_le _ _).trans
  have hn : ‖(∑ i ∈ range M, a i) * w (M-1)‖ ≤ B := by
    rw [norm_mul]
    exact (mul_le_mul (hp M le_rfl) (hw _) (norm_nonneg _) hB).trans (by simp)
  have hs : ‖∑ i ∈ range (M-1), (∑ j ∈ range (i+1), a j) * (w (i+1)-w i)‖ ≤ M * (B*L) := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ i ∈ range (M-1), B*L := by
        apply sum_le_sum
        intro i hi
        rw [norm_mul]
        have hil := mem_range.mp hi
        exact mul_le_mul (hp _ (by omega)) (hd _) (norm_nonneg _) hB
      _ ≤ _ := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        gcongr
        exact_mod_cast Nat.sub_le M 1
  nlinarith only [hn, hs]

end GoldbachSeparatedVariance

namespace GoldbachSeparatedVariance
open Finset

def windowSum (f : ℕ → ℂ) (a h : ℕ) := ∑ i ∈ range h, f (a+i+1)

theorem windowSum_add (f : ℕ → ℂ) (a h i : ℕ) :
    windowSum f a (h+i) = windowSum f a h + windowSum f (a+h) i := by
  simp only [windowSum, sum_range_add, Nat.add_assoc]

theorem windowSum_shift (f : ℕ → ℂ) (a i h : ℕ) :
    windowSum f (a+i) h - windowSum f a h = windowSum f (a+h) i - windowSum f a i := by
  have eq : windowSum f a i + windowSum f (a+i) h =
      windowSum f a h + windowSum f (a+h) i := by
    rw [← windowSum_add, ← windowSum_add, Nat.add_comm i h]
  linear_combination eq

theorem norm_windowSum (f : ℕ → ℂ) (a h : ℕ) (A : ℝ)
    (hf : ∀ n ∈ Ioc a (a+h), ‖f n‖ ≤ A) :
    ‖windowSum f a h‖ ≤ h * A := by
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ i ∈ range h, A := by
      apply sum_le_sum
      intro i hi
      have h' := mem_range.mp hi
      exact hf _ (mem_Ioc.mpr (by omega))
    _ = _ := by simp

theorem count_bad_window_samples {ι : Type*} [DecidableEq ι]
    (S : Finset ℕ) (J : Finset ι) (X H L W : ℕ)
    (f : ι → ℕ → ℂ) (w : ι → ℕ) (V : ι → ℝ) (A τ : ℝ)
    (hL : 0 < L) (hτ : 0 ≤ τ) (hA : 0 ≤ A) (hstep : (2:ℝ)*L*A ≤ τ)
    (hw : ∀ j ∈ J, w j ≤ W)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a < b → a + L ≤ b)
    (hsupport : ∀ a ∈ S, X ≤ a ∧ a + L ≤ X + H)
    (hf : ∀ j ∈ J, ∀ n ∈ Ioc X (X+H+W), ‖f j n‖ ≤ A)
    (hmom : ∀ j ∈ J, ∑ y ∈ Ico X (X+H), ‖windowSum (f j) y (w j)‖ ^ 2 ≤ V j) :
    (((S.filter fun a => ∃ j ∈ J, 2 * τ < ‖windowSum (f j) a (w j)‖).card : ℝ) * L * τ ^ 2) ≤
      ∑ j ∈ J, V j := by
  apply count_bad_family S J X H L _ V τ hL hτ hsep hsupport _ hmom
  intro j hj a ha i hi
  have hw' := hw j hj
  have ha' := hsupport a ha
  change ‖windowSum (f j) (a+i) (w j) - windowSum (f j) a (w j)‖ ≤ τ
  rw [windowSum_shift]
  apply (norm_sub_le ..).trans
  have bnd (t : ℕ) (ht : X ≤ t) (hu : t+i ≤ X+H+W) :
      ‖windowSum (f j) t i‖ ≤ i * A := by
    apply norm_windowSum
    intro n hn
    have := mem_Ioc.mp hn
    exact hf j hj n (mem_Ioc.mpr (by omega))
  have h1 := bnd (a+w j) (by omega) (by omega)
  have h2 := bnd a ha'.1 (by omega)
  have h3 : (i : ℝ) * A ≤ L*A := by gcongr
  linarith

theorem prefixes_of_samples
    (f : ℕ → ℂ) (a M W : ℕ) (hM : 0 < M) (A T : ℝ)
    (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hf : ∀ n ∈ Ioc a (a+W), ‖f n‖ ≤ A)
    (hsamp : ∀ j, 0 < j → j*M ≤ W → ‖windowSum f a (j*M)‖ ≤ T) :
    ∀ h ≤ W, ‖windowSum f a h‖ ≤ T + M*A := by
  intro h hh
  let j := h/M
  let r := h % M
  have hr : r < M := Nat.mod_lt _ hM
  have hsplit : j*M+r = h := by simpa [j,r,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div h M
  have hbase : ‖windowSum f a (j*M)‖ ≤ T := by
    by_cases hj : j = 0
    · simpa [hj,windowSum] using hT
    · exact hsamp j (Nat.pos_of_ne_zero hj) ((Nat.le_add_right _ _).trans (hsplit.le.trans hh))
  have htail : ‖windowSum f (a+j*M) r‖ ≤ r*A := by
    apply norm_windowSum
    intro n hn
    have := mem_Ioc.mp hn
    exact hf _ (mem_Ioc.mpr (by omega))
  rw [← hsplit, windowSum_add]
  apply (norm_add_le _ _).trans
  have hr' : (r:ℝ)*A ≤ M*A := by gcongr
  linarith

theorem unit_phase_powers {z : ℂ} (hz : ‖z‖ = 1)
    (f : ℕ → ℂ) (a W : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hp : ∀ h ≤ W, ‖windowSum f a h‖ ≤ B) :
    ‖∑ i ∈ range W, f (a+i+1) * z^(a+i+1)‖ ≤ B * (1 + W * ‖z-1‖) := by
  apply short_phase_from_prefixes _ _ _ _ _ hB (norm_nonneg _)
  · intro i
    simp [norm_pow, hz]
  · intro i
    have hp' : z^(a+(i+1)+1) - z^(a+i+1) = z^(a+i+1)*(z-1) := by
      rw [show a+(i+1)+1 = (a+i+1)+1 by omega, pow_succ]
      ring
    rw [hp', norm_mul, norm_pow, hz, one_pow, one_mul]
  · exact hp

end GoldbachSeparatedVariance

namespace GoldbachSeparatedVariance
open Finset ArithmeticFunction
private theorem close_power_bases {a p q k s H : ℕ} (ha : 0 < a) (hp : 0 < p)
    (hk : 2 ≤ k) (hpq : p ≤ q) (hH : H^2 ≤ 16*s)
    (hl : s ≤ a*p^k) (hu : a*q^k ≤ s+H) : q ≤ p+4 := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
  let d := a*p^(j+1)
  have hd : 0 < d := Nat.mul_pos ha (pow_pos hp _)
  have hpD : p ≤ d := by
    calc
      p = p^1 := (pow_one p).symm
      _ ≤ p^(j+1) := Nat.pow_le_pow_right hp (by omega)
      _ ≤ d := by dsimp [d]; exact Nat.le_mul_of_pos_left _ ha
  have heq : a*p^(j+2) = d*p := by dsimp [d]; rw [pow_succ p (j+1)]; ring
  have hs : s ≤ d^2 := hl.trans (heq.le.trans (by simpa [sq] using Nat.mul_le_mul_left d hpD))
  have hle : H ≤ 4*d := by
    have hsq : H^2 ≤ (4*d)^2 := (hH.trans (Nat.mul_le_mul_left 16 hs)).trans_eq (by ring)
    by_contra! hgt
    exact (not_lt_of_ge hsq) (by simpa only [sq] using Nat.mul_self_lt_mul_self hgt)
  have hq : d*q ≤ a*q^(j+2) := by
    dsimp [d]
    rw [pow_succ q (j+1), Nat.mul_assoc]
    exact Nat.mul_le_mul_left a (Nat.mul_le_mul_right q (Nat.pow_le_pow_left hpq _))
  have hprod : d*q ≤ d*(p+4) := by
    calc _ ≤ s+H := hq.trans hu
         _ ≤ d*p+4*d := Nat.add_le_add (hl.trans heq.le) hle
         _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hprod hd

private def powerBases (a s H k : ℕ) : Finset ℕ :=
  (range (s+H+1)).filter fun p => p.Prime ∧ s ≤ a*p^k ∧ a*p^k ≤ s+H

private theorem powerBases_card {a s H k : ℕ} (ha : 0 < a) (hk : 2 ≤ k) (hw : H^2 ≤ 16*s) :
    (powerBases a s H k).card ≤ 5 := by
  let P := powerBases a s H k
  by_cases hP : P.Nonempty
  · let p := P.min' hP
    have hp : p ∈ P := P.min'_mem hP
    obtain ⟨hpprime,hlo,_⟩ := (mem_filter.mp hp).2
    have hsub : P ⊆ Icc p (p+4) := by
      intro q hq
      have hpq : p ≤ q := P.min'_le q hq
      exact mem_Icc.mpr ⟨hpq, close_power_bases ha hpprime.pos hk hpq hw hlo (mem_filter.mp hq).2.2.2⟩
    apply (card_le_card hsub).trans
    rw [Nat.card_Icc]
    omega
  · exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hP)).le.trans (Nat.zero_le _)


theorem proper_power_count {a W : ℕ} (hw : W^2 ≤ 16*a) :
    ((Ioc a (a+W)).filter fun n => ¬ n.Prime ∧ vonMangoldt n ≠ 0).card ≤
      5*(Nat.log 2 (a+W)+1) := by
  classical
  let K := Icc 2 (Nat.log 2 (a+W))
  let T (k : ℕ) := (powerBases 1 a W k).image (fun p => p^k)
  have sub : ((Ioc a (a+W)).filter fun n => ¬ n.Prime ∧ vonMangoldt n ≠ 0) ⊆ K.biUnion T := by
    intro n hn
    obtain ⟨hn, hnp, hm⟩ := mem_filter.mp hn
    obtain ⟨hnl,hnu⟩ := mem_Ioc.mp hn
    obtain ⟨k,hkL,hk,p,hpn,heq,hp⟩ := (isPrimePow_nat_iff_bounded_log n).mp
      (vonMangoldt_ne_zero_iff.mp hm)
    have hk2 : 2 ≤ k := by
      by_contra! hh
      have hk1 : k = 1 := by omega
      exact hnp (by simpa [heq, hk1] using hp)
    refine mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨hk2, hkL.trans (Nat.log_mono_right hnu)⟩,
      mem_image.mpr ⟨p, ?_, heq.symm⟩⟩
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega), hp, ?_, ?_⟩ <;> simp only [one_mul, ← heq] <;> omega
  calc
    _ ≤ ∑ k ∈ K, (T k).card := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _k ∈ K, 5 := sum_le_sum fun k hk =>
      card_image_le.trans (powerBases_card (by norm_num) (mem_Icc.mp hk).1 hw)
    _ ≤ _ := by simp only [sum_const, smul_eq_mul, K, Nat.card_Icc]; omega

theorem windowSum_eq_Ioc (f : ℕ → ℂ) (a h : ℕ) :
    windowSum f a h = ∑ n ∈ Ioc a (a+h), f n := by
  unfold windowSum
  apply sum_nbij' (fun i => a+i+1) (fun n => n-a-1)
  · intro i hi
    have := mem_range.mp hi
    exact mem_Ioc.mpr (by omega)
  · intro n hn
    have := mem_Ioc.mp hn
    exact mem_range.mpr (by omega)
  · intro i hi
    omega
  · intro n hn
    have := mem_Ioc.mp hn
    omega
  · intros
    rfl

theorem proper_power_wave_bound {a W : ℕ} (hw : W^2 ≤ 16*a)
    (f : ℕ → ℂ) (A : ℝ) (hA : 0 ≤ A)
    (hzero : ∀ n ∈ Ioc a (a+W), (n.Prime ∨ vonMangoldt n = 0) → f n = 0)
    (hf : ∀ n ∈ Ioc a (a+W), ‖f n‖ ≤ A) :
    ‖windowSum f a W‖ ≤ (5*(Nat.log 2 (a+W)+1) : ℕ)*A := by
  classical
  let Z := (Ioc a (a+W)).filter fun n => ¬n.Prime ∧ vonMangoldt n ≠ 0
  have eq : windowSum f a W = ∑ n ∈ Z, f n := by
    rw [windowSum_eq_Ioc]
    symm
    apply sum_subset (filter_subset ..)
    intro n hn h
    apply hzero _ hn
    by_contra! hn'
    exact h (mem_filter.mpr ⟨hn,hn'⟩)
  rw [eq]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _n ∈ Z, A := sum_le_sum fun n hn => hf n (mem_filter.mp hn).1
    _ = (Z.card : ℝ) * A := by simp
    _ ≤ _ := by gcongr; exact_mod_cast proper_power_count hw

end GoldbachSeparatedVariance

namespace GoldbachSeparatedVariance
open Finset

theorem sampled_major_arcs {ι : Type*} [DecidableEq ι]
    (S : Finset ℕ) (J : Finset ι) (X H L W M : ℕ)
    (f : ι → ℕ → ℂ) (A τ V : ℝ)
    (hL : 0 < L) (hM : 0 < M) (hτ : 0 ≤ τ) (hA : 0 ≤ A)
    (hstep : (2:ℝ)*L*A ≤ τ)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a < b → a + L ≤ b)
    (hsupport : ∀ a ∈ S, X ≤ a ∧ a + L ≤ X + H)
    (hf : ∀ j ∈ J, ∀ n ∈ Ioc X (X+H+W), ‖f j n‖ ≤ A)
    (hmom : ∀ j ∈ J, ∀ w : ℕ, 1 ≤ w → w ≤ W →
      ∑ y ∈ Ico X (X+H), ‖windowSum (f j) y w‖ ^ 2 ≤ V) :
    ∃ E ⊆ S,
      (E.card : ℝ)*L*τ^2 ≤ J.card * (W / M : ℕ) * V ∧
      ∀ a ∈ S, a ∉ E → ∀ j ∈ J, ∀ β : ℝ,
        ‖∑ i ∈ range W, f j (a+i+1) * Complex.exp (Complex.I * (β:ℂ))^(a+i+1)‖ ≤
          (2*τ + M*A) * (1 + W * |β|) := by
  classical
  let G := J ×ˢ Icc 1 (W/M)
  let g : ι × ℕ → ℕ → ℂ := fun j => f j.1
  let Len : ι × ℕ → ℕ := fun j => j.2*M
  let E := S.filter fun a => ∃ j ∈ G, 2*τ < ‖windowSum (g j) a (Len j)‖
  have lengths (j : ι × ℕ) (hj : j ∈ G) : 1 ≤ Len j ∧ Len j ≤ W := by
    obtain ⟨_,ht⟩ := mem_product.mp hj
    have hh := mem_Icc.mp ht
    exact ⟨Nat.mul_pos (by omega) hM, (Nat.le_div_iff_mul_le hM).mp hh.2⟩
  have count := count_bad_window_samples S G X H L W g Len (fun _ => V) A τ hL hτ hA hstep
    (fun j hj => (lengths j hj).2) hsep hsupport
    (fun j hj => hf j.1 (mem_product.mp hj).1)
    (fun j hj => hmom j.1 (mem_product.mp hj).1 _ (lengths j hj).1 (lengths j hj).2)
  refine ⟨E, filter_subset .., ?_, ?_⟩
  · convert count using 1
    simp [G,Nat.card_Icc]
  intro a ha he j hj β
  have hsamp (m : ℕ) (hm : 0 < m) (hmw : m*M ≤ W) :
      ‖windowSum (f j) a (m*M)‖ ≤ 2*τ := by
    by_contra! h
    exact he (mem_filter.mpr ⟨ha, ⟨(j,m),
      mem_product.mpr ⟨hj, mem_Icc.mpr ⟨hm, (Nat.le_div_iff_mul_le hM).mpr hmw⟩⟩, h⟩⟩)
  have hs := hsupport a ha
  have bound := prefixes_of_samples (f j) a M W hM A (2*τ) hA (by positivity) (fun n hn => by
    have := mem_Ioc.mp hn
    exact hf j hj n (mem_Ioc.mpr (by omega))) hsamp
  have hb : 0 ≤ 2*τ + M*A := by positivity
  apply (unit_phase_powers (z:=Complex.exp (Complex.I*(β:ℂ))) (by simp) (f j) a W _ hb bound).trans
  gcongr
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

end GoldbachSeparatedVariance

namespace GoldbachSeparatedVariance
open Finset ArithmeticFunction
open scoped Classical

noncomputable def unitMangoldt (q : ℕ) (u : ℕ → ℂ) (n : ℕ) : ℂ :=
  if IsUnit (n : ZMod q) then ((vonMangoldt n : ℝ) : ℂ) * u n else 0

noncomputable def weightedPrime (u : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n.Prime then (Real.log n : ℂ) * u n else 0

theorem unitMangoldt_norm {q n N : ℕ} (hn : 1 ≤ n) (hN : n ≤ N)
    {u : ℕ → ℂ} (hu : ‖u n‖ ≤ 1) :
    ‖unitMangoldt q u n‖ ≤ Real.log N := by
  unfold unitMangoldt
  split
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (vonMangoldt_nonneg)]
    calc
      _ ≤ vonMangoldt n * 1 := mul_le_mul_of_nonneg_left hu vonMangoldt_nonneg
      _ ≤ Real.log n := by simpa using (vonMangoldt_le_log (n:=n))
      _ ≤ _ := Real.log_le_log (by exact_mod_cast (show 0<n by omega)) (by exact_mod_cast hN)
  · simpa using Real.log_natCast_nonneg N

theorem remove_prime_powers {q a W : ℕ} (hq : 0 < q) (hqa : q ≤ a) (hw : W^2 ≤ 16*a)
    (u v : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1) (hv : ∀ n, ‖v n‖ ≤ 1) :
    ‖windowSum (fun n => (weightedPrime u n - unitMangoldt q u n) * v n) a W‖ ≤
      (5*(Nat.log 2 (a+W)+1) : ℕ) * Real.log (a+W : ℕ) := by
  have unit_of_prime (n : ℕ) (hn : n ∈ Ioc a (a+W)) (hp : n.Prime) :
      IsUnit (n : ZMod q) :=
    (ZMod.isUnit_iff_coprime n q).mpr (hp.coprime_iff_not_dvd.mpr (fun hd =>
      (not_le_of_gt (hqa.trans_lt (mem_Ioc.mp hn).1)) (Nat.le_of_dvd hq hd)))
  have prime_case (n : ℕ) (hn : n ∈ Ioc a (a+W)) (hp : n.Prime) :
      weightedPrime u n = unitMangoldt q u n := by
    simp [weightedPrime, unitMangoldt, hp, unit_of_prime n hn hp, vonMangoldt_apply_prime hp]
  apply proper_power_wave_bound hw _ _ (Real.log_natCast_nonneg _)
  · intro n hn hc
    rcases hc with hp | hh
    · simp [prime_case n hn hp]
    · by_cases hp : n.Prime
      · simp [prime_case n hn hp]
      · simp [weightedPrime, unitMangoldt, hp, hh]
  · intro n hn
    by_cases hp : n.Prime
    · rw [prime_case n hn hp, sub_self, zero_mul, norm_zero]
      exact Real.log_natCast_nonneg _
    · rw [weightedPrime, ite_eq_right hp, zero_sub, norm_mul, norm_neg]
      have h := mem_Ioc.mp hn
      exact (mul_le_mul (unitMangoldt_norm (q:=q) (by omega : 1 ≤ n) h.2 (hu n)) (hv n)
        (norm_nonneg _) (Real.log_natCast_nonneg _)).trans (by simp)

end GoldbachSeparatedVariance

namespace GoldbachSeparatedVariance
open Finset ArithmeticFunction

theorem prime_major_arc_rows {ι : Type*} [DecidableEq ι]
    (S : Finset ℕ) (J : Finset ι) (X H L W M : ℕ)
    (q : ι → ℕ) (u : ι → ℕ → ℂ) (α : ι → ℂ) (τ V : ℝ)
    (hL : 0 < L) (hM : 0 < M) (hτ : 0 ≤ τ)
    (hstep : (2:ℝ)*L*(1 + Real.log (X+H+W : ℕ)) ≤ τ)
    (hw : W^2 ≤ 16*X)
    (hq : ∀ j ∈ J, 0 < q j ∧ q j ≤ X)
    (hu : ∀ j ∈ J, ∀ n, ‖u j n‖ ≤ 1)
    (hα : ∀ j ∈ J, ‖α j‖ ≤ 1)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a < b → a + L ≤ b)
    (hsupport : ∀ a ∈ S, X ≤ a ∧ a + L ≤ X + H)
    (hmom : ∀ j ∈ J, ∀ w : ℕ, 1 ≤ w → w ≤ W →
      ∑ y ∈ Ico X (X+H), ‖(∑ n ∈ Ioc y (y+w), unitMangoldt (q j) (u j) n) - (w:ℂ)*α j‖^2 ≤ V) :
    ∃ E ⊆ S,
      (E.card : ℝ)*L*τ^2 ≤ J.card * (W / M : ℕ) * V ∧
      ∀ a ∈ S, a ∉ E → ∀ j ∈ J, ∀ θ : ℝ,
        ‖∑ n ∈ Ioc a (a+W), (weightedPrime (u j) n - α j) * Complex.exp (Complex.I * (θ:ℂ))^n‖ ≤
          (2*τ + M*(1+Real.log (X+H+W : ℕ))) * (1 + W*|θ|) +
            (5*(Nat.log 2 (a+W)+1) : ℕ)*Real.log (a+W : ℕ) := by
  classical
  let f (j : ι) (n : ℕ) := unitMangoldt (q j) (u j) n - α j
  let A := 1 + Real.log (X+H+W : ℕ)
  have hA : 0 ≤ A := by dsimp [A]; linarith [Real.log_natCast_nonneg (X+H+W)]
  have hf (j : ι) (hj : j ∈ J) (n : ℕ) (hn : n ∈ Ioc X (X+H+W)) : ‖f j n‖ ≤ A := by
    have hn' := mem_Ioc.mp hn
    apply (norm_sub_le _ _).trans
    dsimp [A]
    linarith [unitMangoldt_norm (q:=q j) (by omega : 1 ≤ n) hn'.2 (hu j hj n), hα j hj]
  have hm (j : ι) (hj : j ∈ J) (w : ℕ) (h1 : 1 ≤ w) (hW : w ≤ W) :
      ∑ y ∈ Ico X (X+H), ‖windowSum (f j) y w‖^2 ≤ V := by
    convert hmom j hj w h1 hW using 1
    apply sum_congr rfl
    intro y _
    simp [windowSum_eq_Ioc, f, sum_sub_distrib, Nat.card_Ioc]
  obtain ⟨E,hes,hcount,hgood⟩ := sampled_major_arcs S J X H L W M f A τ V hL hM hτ hA hstep hsep hsupport hf hm
  refine ⟨E,hes,hcount,?_⟩
  intro a ha he j hj θ
  let z := Complex.exp (Complex.I * (θ : ℂ))
  have hz : ‖z‖=1 := by simp [z]
  have htrue := hgood a ha he j hj θ
  change ‖windowSum (fun n => f j n * z^n) a W‖ ≤ _ at htrue
  have hs := hsupport a ha
  have hW : W^2 ≤ 16*a := hw.trans (Nat.mul_le_mul_left _ hs.1)
  have hpow := remove_prime_powers (q:=q j) (a:=a) (W:=W) (hq j hj).1 ((hq j hj).2.trans hs.1) hW
    (u j) (fun n => z^n) (hu j hj) (fun n => by simp [norm_pow,hz])
  have eq : (∑ n ∈ Ioc a (a+W), (weightedPrime (u j) n - α j) * z^n) =
      windowSum (fun n => f j n * z^n) a W +
      windowSum (fun n => (weightedPrime (u j) n - unitMangoldt (q j) (u j) n) * z^n) a W := by
    simp only [windowSum_eq_Ioc, ←sum_add_distrib]
    apply sum_congr rfl
    intro n _
    dsimp [f]
    ring
  rw [eq]
  exact (norm_add_le _ _).trans (add_le_add htrue hpow)

end GoldbachSeparatedVariance
end

section
/- Apache-2.0. Character averages from BinaryShiftExceptionUnion and
short-interval variance from WindowPowerException in the official repository.
Only the analytic arguments needed for the long prime window are included. -/
namespace UnbalancedVarianceSource
namespace GoldbachGRHWindow
noncomputable def additiveModel (q : ℕ) [NeZero q] (a : ZMod q) : ℂ :=
  (∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (u : ZMod q))) / (q.totient : ℂ)
end GoldbachGRHWindow

section
open Finset Complex GoldbachGRHWindow
open scoped ComplexConjugate
noncomputable section
namespace GoldbachTwistedMellin
variable {q : ℕ} [NeZero q]

/-- Fourier coefficient of the additive phase on the group of units. -/
noncomputable def additiveWeight (a : ZMod q) (χ : DirichletCharacter ℂ q) : ℂ :=
  conj (∑ r : ZMod q, conj (ZMod.stdAddChar (a*r))*χ r) / (q.totient:ℂ)

theorem weight_expansion (a : ZMod q) (χ : DirichletCharacter ℂ q) :
    additiveWeight a χ = (∑ r : ZMod q, ZMod.stdAddChar (a*r)*conj (χ r))/(q.totient:ℂ) := by
  simp [additiveWeight,map_sum]

private theorem units_filter (F : ZMod q → ℂ) :
    (∑ r : ZMod q, if IsUnit r then F r else 0) = ∑ u : (ZMod q)ˣ, F u := by
  classical
  rw [← Finset.sum_filter]
  have hs : (univ : Finset (ZMod q)).filter IsUnit = (univ : Finset (ZMod q)ˣ).map ⟨(↑), Units.val_injective⟩ := by
    ext r
    simp [IsUnit]
  rw [hs, Finset.sum_map]
  rfl

theorem additiveWeight_one (a : ZMod q) : additiveWeight a 1 = additiveModel q a := by
  classical
  rw [weight_expansion,additiveModel]
  congr 1
  rw [← units_filter (fun r : ZMod q => ZMod.stdAddChar (a*r))]
  refine sum_congr rfl fun r _ => ?_
  by_cases hr : IsUnit r
  · simp [MulChar.one_apply,hr]
  · simp [MulChar.map_nonunit _ hr,hr]

theorem additiveWeight_inversion (a s : ZMod q) :
    (∑ χ : DirichletCharacter ℂ q, additiveWeight a χ * χ s) =
      (if IsUnit s then ZMod.stdAddChar (a*s) else 0) := by
  classical
  have orth (r : ZMod q) : (∑ χ : DirichletCharacter ℂ q, conj (χ r)*χ s) =
      if r=s ∧ IsUnit s then (q.totient:ℂ) else 0 := by
    by_cases hr : IsUnit r
    · have inv (χ : DirichletCharacter ℂ q) : conj (χ r) = χ r⁻¹ := by
        have hχr : χ r ≠ 0 := (hr.map χ).ne_zero
        have hi : χ r⁻¹ = (χ r)⁻¹ := by
          calc
            _ = χ r⁻¹ * (χ r * (χ r)⁻¹) := by rw [mul_inv_cancel₀ hχr,mul_one]
            _ = _ := by rw [←mul_assoc,←map_mul,ZMod.inv_mul_of_unit r hr,map_one,one_mul]
        exact (MulChar.star_apply' χ r).trans ((MulChar.inv_apply_eq_inv' χ r).trans hi.symm)
      simp_rw [inv]
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hr s]
      by_cases h : r=s
      · subst s;simp [hr]
      · simp [h]
    · simp only [MulChar.map_nonunit _ hr,map_zero,zero_mul,sum_const_zero]
      split_ifs with h
      · exact False.elim (hr (h.1.symm ▸ h.2))
      · rfl
  have hφ : (q.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  calc
    _ = (∑ r : ZMod q, ZMod.stdAddChar (a*r)*(∑ χ : DirichletCharacter ℂ q, conj (χ r)*χ s))/(q.totient:ℂ) := by
      simp_rw [weight_expansion,div_mul_eq_mul_div,Finset.sum_mul,Finset.mul_sum,mul_assoc]
      rw [←Finset.sum_div,Finset.sum_comm]
    _ = _ := by
      simp_rw [orth]
      by_cases hs : IsUnit s
      · simp [hs,mul_ite,hφ]
      · simp [hs]


end GoldbachTwistedMellin
end
end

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
end UnbalancedVarianceSource
end

section
/- Apache-2.0. The two unit-character identities are from BinaryShiftExceptionUnion. -/
namespace UnbalancedVarianceSource.GoldbachGRHWindow
variable {q : ℕ} [NeZero q]
/-- Write the character of two natural residues without reducing either natural number. -/
theorem stdAddChar_nat_pair (a k : ℕ) :
    ZMod.stdAddChar ((a : ZMod q) * (k : ZMod q)) =
      Complex.exp (((2 * Real.pi * ((a : ℝ) * (k : ℝ) / (q : ℝ)) : ℝ) : ℂ) *
        Complex.I) := by
  have h := ZMod.stdAddChar_coe (N := q) (a * k : ℕ)
  push_cast at h
  rw [h]
  congr 1
  push_cast
  ring

/-- Express the unit-model coefficient as the exact reduced numerator sum
    occurring in the major-arc statements. -/
theorem additiveModel_eq_reduced_sum (a : ℕ) :
    additiveModel q (a : ZMod q) =
      (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        Complex.exp (((2 * Real.pi * ((a : ℝ) * (r : ℝ) / (q : ℝ)) : ℝ) : ℂ) *
          Complex.I)) / (q.totient : ℂ) := by
  unfold additiveModel
  congr 1
  apply Finset.sum_bij (fun (u : (ZMod q)ˣ) _ => (u : ZMod q).val)
  · intro u _
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (ZMod.val_lt (u : ZMod q)), ZMod.val_coe_unit_coprime u⟩
  · intro u _ v _ huv
    apply Units.ext
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun x : ℕ => (x : ZMod q)) huv
  · intro r hr
    obtain ⟨hrange, hcop⟩ := Finset.mem_filter.mp hr
    let hrunit : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hcop
    exact ⟨hrunit.unit, Finset.mem_univ _, by
      rw [IsUnit.unit_spec, ZMod.val_natCast_of_lt (Finset.mem_range.mp hrange)]⟩
  · intro u _
    rw [← stdAddChar_nat_pair (q := q) a ((u : ZMod q).val), ZMod.natCast_zmod_val]
theorem additiveModel_eq_unitMean (a : ℕ) :
    additiveModel q (a : ZMod q) = GoldbachMajorArc.unitMean q a := by
  rw [additiveModel_eq_reduced_sum, GoldbachMajorArc.unitMean]
  apply congrArg (fun z : ℂ => z / (q.totient : ℂ))
  apply Finset.sum_congr rfl
  intro r _
  unfold GoldbachMajorArc.phase
  rw [show (a : ℝ)*r/q = r*((a:ℝ)/q) by ring]

open UnbalancedDigital

theorem phase_eq_power (n : ℕ) (β : ℝ) :
    phase (n : ℤ) β = Complex.exp (Complex.I * ((2 * Real.pi * β : ℝ) : ℂ))^n := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem angle_split (a n : ℕ) (k : ℤ) (β : ℝ) :
    phase (n : ℤ) ((a : ℝ)/q+k+β) =
      ZMod.stdAddChar ((a : ZMod q)*(n : ZMod q)) * phase (n : ℤ) β := by
  rw [stdAddChar_nat_pair]
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  have hturn := Complex.exp_int_mul_two_pi_mul_I ((n : ℤ)*k)
  have hs : 2*(Real.pi:ℂ)*n*((a:ℂ)/q+(k:ℂ)+β)*Complex.I =
      (2*(Real.pi:ℂ)*((a:ℂ)*n/q)*Complex.I + 2*(Real.pi:ℂ)*n*β*Complex.I) +
      (((n:ℤ)*k:ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by push_cast; ring
  rw [hs, Complex.exp_add, hturn, mul_one]

theorem residual_eq_wave (q a k₀ w : ℕ) [NeZero q] (k : ℤ) (β : ℝ) :
    let V := Finset.Ioc k₀ (k₀+w)
    let val := fun n : ℕ => (if Nat.Prime n then ((Real.log n : ℝ) : ℂ) *
        ZMod.stdAddChar ((a : ZMod q)*(n : ZMod q)) else 0) - additiveModel q (a : ZMod q)
    windowWave (V.filter Nat.Prime) (fun n => Real.log n) ((a:ℝ)/q+k+β) -
      GoldbachMajorArc.unitMean q a * windowWave V (fun _ => 1) β =
      ∑ i ∈ Finset.range w, val (k₀+i+1) *
        Complex.exp (Complex.I * ((2*Real.pi*β:ℝ):ℂ))^(k₀+i+1) := by
  classical
  intro V val
  rw [windowWave, windowWave, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ n ∈ V, val n * phase (n:ℤ) β := by
      apply Finset.sum_congr rfl
      intro n _
      dsimp only [val]
      rw [angle_split, additiveModel_eq_unitMean]
      by_cases hn : Nat.Prime n <;> simp [hn] <;> ring
    _ = _ := by
      apply Finset.sum_bij' (fun n _ => n-(k₀+1)) (fun i _ => k₀+i+1)
      · intro n hn
        obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hn
        exact Finset.mem_range.mpr (by omega)
      · intro i hi
        have hi' := Finset.mem_range.mp hi
        exact Finset.mem_Ioc.mpr ⟨by omega,by omega⟩
      · intro n hn
        have hl := (Finset.mem_Ioc.mp hn).1
        omega
      · intro i _; omega
      · intro n hn
        have hl := (Finset.mem_Ioc.mp hn).1
        rw [show k₀+(n-(k₀+1))+1=n by omega, phase_eq_power]
end UnbalancedVarianceSource.GoldbachGRHWindow
end

section
open Finset
open scoped Classical
namespace GoldbachSeparatedVariance

open UnbalancedDigital UnbalancedVarianceSource
open UnbalancedVarianceSource.GoldbachGRHWindow
open UnbalancedVarianceSource.WindowGrhRational
open UnbalancedVarianceSource.GoldbachTwistedMellin

noncomputable def varianceBudget (P X W : ℕ) : ℝ :=
  P * (1080*WindowGrhClasses.classConst*X*W*(WindowGrhBound.logScale (3*X))^4)

theorem unit_model_norm {q : ℕ} [NeZero q] (a : ZMod q) :
    ‖additiveModel q a‖ ≤ 1 := by
  have h := (additive_weight_mass a).1
  have bound := single_le_sum (f:=fun χ : DirichletCharacter ℂ q => ‖additiveWeight a χ‖^2)
    (fun χ _ => sq_nonneg _) (mem_univ (1 : DirichletCharacter ℂ q))
  rw [h,additiveWeight_one] at bound
  nlinarith only [bound, sq_nonneg (‖additiveModel q a‖-1)]

private theorem unitMangoldt_eq_unitTerm {q : ℕ} [NeZero q] (a : ZMod q) (n : ℕ) :
    unitMangoldt q (fun m => (ZMod.stdAddChar (a*(m : ZMod q)) : ℂ)) n = unitTerm a n := by
  classical
  by_cases hn : IsUnit (n : ZMod q) <;> simp only [unitMangoldt, unitTerm, hn, ite_true, ite_false]

set_option maxHeartbeats 1200000 in
theorem wide_long_windows
    (S : Finset ℕ) (P X L W M : ℕ) (τ : ℝ)
    (hL : 0 < L) (hM : 0 < M) (hτ : 0 ≤ τ)
    (hX : 1100000000000000000 ≤ X) (hP : P ≤ X)
    (hstep : (2:ℝ)*L*(1+Real.log (4*X+W : ℕ)) ≤ τ)
    (hw : W^2 ≤ 16*X) (hshort : 3*(W:ℝ)/X ≤ 1/10000000000000)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s < t → s+L ≤ t)
    (hsupp : ∀ s ∈ S, X ≤ s ∧ s+L ≤ 4*X) :
    ∃ E ⊆ S,
      (E.card : ℝ)*L*τ^2 ≤ (P:ℝ)^2 * (W/M : ℕ) * (varianceBudget P X W + varianceBudget P (2*X) W) ∧
      ∀ s ∈ S, s ∉ E → ∀ q ∈ Icc 1 P, ∀ a ∈ range q, ∀ k : ℤ, ∀ β : ℝ,
        let I := Ioc s (s+W)
        ‖windowWave (I.filter Nat.Prime) (fun n => Real.log n) ((a:ℝ)/q+(k:ℝ)+β) -
          GoldbachMajorArc.unitMean q a * windowWave I (fun _ => 1) β‖ ≤
          (2*τ + M*(1+Real.log (4*X+W : ℕ))) * (1+W*|2*Real.pi*β|) +
          (5*(Nat.log 2 (s+W)+1) : ℕ) * Real.log (s+W : ℕ) := by
  classical
  let J := range P ×ˢ range P
  let q' (j : ℕ × ℕ) := j.1+1
  let u (j : ℕ × ℕ) (n : ℕ) : ℂ :=
    ZMod.stdAddChar ((j.2 : ZMod (j.1+1)) * (n : ZMod (j.1+1)))
  let α (j : ℕ × ℕ) := additiveModel (j.1+1) (j.2 : ZMod (j.1+1))
  have hpq {j : ℕ × ℕ} (hj : j ∈ J) : 0 < q' j ∧ q' j ≤ P :=
    ⟨Nat.zero_lt_succ _, mem_range.mp (mem_product.mp hj).1⟩
  have localBound (j : ℕ × ℕ) (hj : j ∈ J) (w : ℕ) (w1 : 1≤w) (wW : w≤W)
      (Y : ℕ) (hY : X ≤ Y) :
      ∑ y ∈ Ico Y (2*Y),
        ‖(∑ n ∈ Ioc y (y+w), unitMangoldt (q' j) (u j) n) - (w:ℂ)*α j‖^2 ≤ varianceBudget P Y W := by
    have qx : j.1+1 ≤ 3*Y := by have h := ((hpq hj).2.trans hP).trans hY; change j.1+1 ≤ Y at h; omega
    have xpositive : (0:ℝ) < X := by exact_mod_cast (by omega : 0<X)
    have hws : 3*(w:ℝ)/Y ≤ 1/10000000000000 := by
      apply le_trans _ hshort
      gcongr
    have hv := WindowGrhRational.rational_variance riemannHypothesis
      LFunction_ne_zero_of_half_lt_re LFunction_eq_zero_re
      (q:=j.1+1) (j.2 : ZMod (j.1+1)) (hX.trans hY) qx w1 hws
    simp only [q',u,α,unitMangoldt_eq_unitTerm]
    apply hv.trans
    have hφ : (j.1+1).totient ≤ P := (Nat.totient_le _).trans (hpq hj).2
    have hc : 0 ≤ WindowGrhClasses.classConst := by
      unfold WindowGrhClasses.classConst WindowGrhBound.spectralConst
      positivity
    unfold varianceBudget
    gcongr
  have hm (j : ℕ × ℕ) (hj : j ∈ J) (w : ℕ) (w1 : 1≤w) (wW : w≤W) :
      ∑ y ∈ Ico X (X+3*X),
        ‖(∑ n ∈ Ioc y (y+w), unitMangoldt (q' j) (u j) n) - (w:ℂ)*α j‖^2 ≤
          varianceBudget P X W + varianceBudget P (2*X) W := by
    rw [show X+3*X=2*(2*X) by omega, ← sum_Ico_consecutive _ (show X≤2*X by omega) (show 2*X≤2*(2*X) by omega)]
    exact add_le_add (localBound j hj w w1 wW X le_rfl) (localBound j hj w w1 wW (2*X) (by omega))
  have sx : X+3*X=4*X := by omega
  have st : (2:ℝ)*L*(1+Real.log (X+3*X+W : ℕ)) ≤ τ := by simpa only [sx] using hstep
  obtain ⟨E,hES,hcard,hg⟩ := prime_major_arc_rows S J X (3*X) L W M q' u α τ
    (varianceBudget P X W + varianceBudget P (2*X) W)
    hL hM hτ st hw (fun j hj => ⟨(hpq hj).1,(hpq hj).2.trans hP⟩)
    (fun _ _ _ => (Circle.norm_coe _).le) (fun _ _ => unit_model_norm _)
    hsep (fun s hs => by simpa only [sx] using hsupp s hs) hm
  refine ⟨E,hES,?_,?_⟩
  · simpa [J, sq] using hcard
  intro s hs he q hq a ha k β I
  have qq := mem_Icc.mp hq
  have aa := mem_range.mp ha
  have jp : (q-1,a) ∈ J := mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
  have hp := hg s hs he (q-1,a) jp (2*Real.pi*β)
  cases q with
  | zero => omega
  | succ q =>
    simp only [Nat.add_one_sub_one] at hp
    rw [residual_eq_wave]
    change ‖windowSum (fun n => (weightedPrime (fun m => (ZMod.stdAddChar ((a : ZMod (q+1))*(m : ZMod (q+1))) : ℂ)) n - additiveModel (q+1) (a : ZMod (q+1))) * Complex.exp (Complex.I*((2*Real.pi*β:ℝ):ℂ))^n) s W‖ ≤ _
    rw [windowSum_eq_Ioc]
    simpa only [weightedPrime,u,α,sx] using hp

end GoldbachSeparatedVariance
end

section
namespace UnbalancedFinish
open Finset Filter GoldbachDigitRows GoldbachRowScales UnbalancedDigital UnbalancedGrid
open GoldbachSeparatedVariance UnbalancedVarianceSource
open scoped Classical
noncomputable section

def varianceConstant : ℝ := 1080*WindowGrhClasses.classConst

theorem variance_eq (P X W : ℕ) : varianceBudget P X W = variance varianceConstant P X W := by
  unfold variance varianceBudget varianceConstant WindowGrhBound.logScale
  rw [show (16:ℝ)*(3*(X:ℝ))=48*(X:ℝ) by ring]

theorem verified_row_estimate (b : ℕ) (hb : 2≤b) (D : Finset ℕ) (hD : D ⊆ range b) (hd : 2≤D.card) :
    ∃ (γ C K : ℝ) (k₀ : ℕ), 0<γ ∧ γ≤1 ∧ 0≤C ∧ 0≤K ∧
      ∀ k ≥ k₀, ∃ B : Finset ℕ,
        (∀ a ∈ box b (k-suffixLength k) D, a ∉ B →
        ((row (upperExceptions b k D) (rowWidth b k) a).card : ℝ) ≤
          C*((D.card:ℝ)^suffixLength k)^(1-γ)) ∧
        (B.card:ℝ) ≤ K*((b:ℝ)^k)^badPrefixExponent b D.card := by
  let ε := badPrefixExponent b D.card
  let κ := min (1/32000 : ℝ) (ε/68)
  have he : 0<ε := badPrefixExponent_pos hb hd
  have hk : 0<κ := lt_min_iff.mpr ⟨by norm_num, by positivity⟩
  have hsmall : κ≤1/16000 := (min_le_left _ _).trans (by norm_num)
  have hrel : 34*κ≤ε := by have h := min_le_right (1/32000:ℝ) (ε/68); dsimp [κ]; linarith
  have hc : 0≤varianceConstant := by
    unfold varianceConstant WindowGrhClasses.classConst WindowGrhBound.spectralConst
    positivity
  obtain ⟨K,hK,pars⟩ := eventually_long_parameters hb hk hsmall hrel hc
  obtain ⟨γ,hγ,hγ₁,good⟩ := uniform_good_row b hb κ hk hsmall
  have Htend := rowWidth_tendsto hb
  have short := short_arcs_and_outside κ hk hsmall
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp ((pars.and (Htend.eventually good)).and (Htend.eventually short))
  refine ⟨γ,2,K,max 4 k₀,hγ,hγ₁,by norm_num,hK,?_⟩
  intro k hk'
  have hk4 : 4≤k := (le_max_left _ _).trans hk'
  obtain ⟨⟨hp,hgood⟩,hshort⟩ := hk₀ k ((le_max_right _ _).trans hk')
  let H := rowWidth b k
  let X := b^k
  let x := X/3
  let P := parameter H κ
  let M := parameter H (1-8*κ)
  let T := H/(24*P^2)
  let W := 2*H-1
  let τ := (H:ℝ)^(1-7*κ)
  change LongParameterBounds H X x P T W M τ ε κ varianceConstant K at hp
  have hH : 0<H := pow_pos (by omega : 0<b) _
  have hxgeom : 16*H^2 ≤ X ∧ X ≤ b^5*H^2 := scale b k hb hk4
  have h12 := UnbalancedFinishGeometry.center_room hH hxgeom.1 hp.x_large
  have hsep := centers_separated X H M hp.m_le
  have hsupport := centers_support X H M hp.m_le h12
  obtain ⟨E,heS,hcard,hwave⟩ := wide_long_windows (centers X H) P x M W M τ
    hp.m_pos hp.m_pos hp.tau_nonneg hp.x_large hp.p_le hp.small_step hp.square_width hp.short_ratio hsep hsupport
  obtain ⟨B,hB,hmap⟩ := bad_prefix_image (X:=X) hH E
  have hE := hp.bad_count E.card (by simpa only [variance_eq] using hcard)
  have hefinal : (B.card:ℝ) ≤ K*((b:ℝ)^k)^ε := by
    apply (show (B.card:ℝ)≤E.card by exact_mod_cast hB).trans
    simpa only [X,Nat.cast_pow] using hE
  refine ⟨B,?_,hefinal⟩
  intro a _ ha
  let A := row (upperExceptions b k D) H a
  by_cases hA : A.Nonempty
  · obtain ⟨n,hn⟩ := hA
    obtain ⟨hfit,ht,ha₂,hs'⟩ := member_geometry hb hk4 hn
    let t := a*H
    let s := (a-2)*H
    have hts : s+2*H=t := UnbalancedFinishGeometry.center_shift ha₂
    have hsr : s ∉ E := hmap a ha₂ hs' ha
    have hsup := hsupport s hs'
    obtain ⟨h1s, hs4⟩ := UnbalancedFinishGeometry.center_bounds hp.x_large hsup
    have hV : Ioc s (s+W) = Icc (t+1-2*H) (t+H-1-H) :=
      UnbalancedFinishGeometry.window_eq hH hts
    have hlong : ArcApprox (Icc (t+1-2*H) (t+H-1-H)) P T ((H:ℝ)^(1-4*κ)) := by
      intro q hq i hi turn β hβ
      have hv := hwave s hs' hsr q hq i (mem_filter.mp hi).1 turn β
      have hq₁ : (1:ℝ)≤q := by exact_mod_cast (mem_Icc.mp hq).1
      have hT : 0<(T:ℝ) := by exact_mod_cast hp.t_pos
      have hβ' : |β| ≤ 1/(T:ℝ) := hβ.trans (one_div_le_one_div_of_le hT
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hq₁ hT.le))
      rw [←hV]
      exact hv.trans (hp.good_error s h1s hs4 β hβ')
    have hpH : P≤H := by
      have hreal : (P:ℝ) ≤ (H:ℝ) := hp.p_upper.trans (by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hH : (1:ℝ)≤H)
          (show κ≤1 by linarith))
      exact_mod_cast hreal
    obtain ⟨hmain,hmin⟩ := hshort P T hp.p_pos hp.p_lower hp.p_upper hp.t_pos hp.t_lower hp.t_upper
    have htr : (t:ℝ) ≤ (b:ℝ)^5*(H:ℝ)^2 := by exact_mod_cast ht.le.trans hxgeom.2
    have hsize := UnbalancedFinishGeometry.cutoff_room hp.t_lower
    have hrow := hgood D hD hd (suffixLength k) t P T rfl hfit htr hp.p_pos hpH hp.separated
      hsize hmain hlong hmin
    have hoff := row_le_offsets (a:=a) (D:=D) (k:=k) hb
    dsimp only at hoff
    have hn : (row (upperExceptions b k D) H a).card ≤ (badOffset b D (suffixLength k) t).card :=
      hoff.trans (card_le_card (by
        intro z hz
        exact mem_filter.mpr (mem_filter.mp hz)))
    exact (show ((row (upperExceptions b k D) H a).card:ℝ) ≤
      (badOffset b D (suffixLength k) t).card by exact_mod_cast hn).trans hrow
  · have hzero : A = ∅ := not_nonempty_iff_eq_empty.mp hA
    change (A.card:ℝ) ≤ _
    rw [hzero]; simp only [card_empty,Nat.cast_zero]; positivity

end
end UnbalancedFinish
end

theorem Conjectures.Cuts.Task3e8fec3af7ee37ad032e7d14 : (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → ∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ x6 < (1 : ℝ) ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), ↑{x9 ∈ {x9 ∈ Finset.Ico (x1 ^ x8 / (2 : ℕ)) (x1 ^ x8) | ∀ x10 < x8, x9 / x1 ^ x10 % x1 ∈ x3} | Even x9 ∧ ¬∃ x10 ∈ Finset.range (x9 + (1 : ℕ)), Nat.Prime x10 ∧ Nat.Prime (x9 - x10) ∧ x10 ^ (2 : ℕ) ≤ x9}.card ≤ x7 * ((1 : ℝ) + ↑{x9 ∈ Finset.Ico (x1 ^ x8 / (2 : ℕ)) (x1 ^ x8) | ∀ x10 < x8, x9 / x1 ^ x10 % x1 ∈ x3}.card) ^ ((1 : ℝ) - x6)) :=
  GoldbachDigitRows.frozen_from_rows UnbalancedFinish.verified_row_estimate

end
