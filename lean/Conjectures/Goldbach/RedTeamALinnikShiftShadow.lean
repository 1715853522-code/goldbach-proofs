import Mathlib

/-!
# Reflecting a prime weight and controlling all its other convolutions

Each nontrivial orbit of reflection about n/2 gets one independent fair bit.
It doubles the weight on one side and removes the other side. The midpoint is
removed. A bounded-differences estimate on the finite cube controls both real
Fourier coordinates at the grid points and every convolution simultaneously.
For the convolution at m, at most as many bits are active as there are ordered
prime pairs. Only the diagonal and the two midpoint terms can bias its mean.
-/

open Finset Real
open scoped BigOperators

namespace LinnikShiftShadow

abbrev Bits := ℕ → Bool

def prepend (b : Bool) (ω : Bits) : Bits
  | 0 => b
  | k+1 => ω k

noncomputable def av : ℕ → (Bits → ℝ) → ℝ
  | 0, f => f (fun _ => false)
  | n+1, f => (av n (fun s => f (prepend false s)) +
    av n (fun s => f (prepend true s))) / 2

@[simp] theorem av_const (d : ℕ) (a : ℝ) : av d (fun _ => a) = a := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [av, ih]; ring

theorem av_add (d : ℕ) (f g : Bits → ℝ) :
    av d (fun s => f s + g s) = av d f + av d g := by
  induction d generalizing f g with
  | zero => rfl
  | succ d ih => simp only [av, ih]; ring

theorem av_mul (d : ℕ) (a : ℝ) (f : Bits → ℝ) :
    av d (fun s => a * f s) = a * av d f := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih => simp only [av, ih]; ring

theorem av_sum {ι : Type*} (d : ℕ) (S : Finset ι) (f : ι → Bits → ℝ) :
    av d (fun s => ∑ j ∈ S, f j s) = ∑ j ∈ S, av d (f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp only [sum_insert ha, av_add, ih]

theorem av_mono (d : ℕ) {f g : Bits → ℝ} (h : ∀ s, f s ≤ g s) :
    av d f ≤ av d g := by
  induction d generalizing f g with
  | zero => exact h _
  | succ d ih =>
    change (_ + _) / 2 ≤ (_ + _) / 2
    exact div_le_div_of_nonneg_right
      (add_le_add (ih fun s => h (prepend false s)) (ih fun s => h (prepend true s))) (by norm_num)

theorem exists_le_av (d : ℕ) (f : Bits → ℝ) : ∃ s, f s ≤ av d f := by
  induction d generalizing f with
  | zero => exact ⟨_, le_rfl⟩
  | succ d ih =>
    obtain ⟨s, hs⟩ := ih (fun s => f (prepend false s))
    obtain ⟨t, ht⟩ := ih (fun s => f (prepend true s))
    by_cases h : av d (fun s => f (prepend false s)) ≤ av d (fun s => f (prepend true s))
    · refine ⟨prepend false s, ?_⟩; simp only [av]; linarith
    · refine ⟨prepend true t, ?_⟩; simp only [av]; linarith

def Osc (d : ℕ) (c : ℕ → ℝ) (f : Bits → ℝ) : Prop :=
  ∀ i < d, ∀ s t : Bits, (∀ j, j ≠ i → s j = t j) → |f s - f t| ≤ c i

theorem osc_tail {d : ℕ} {c : ℕ → ℝ} {f : Bits → ℝ}
    (h : Osc (d+1) c f) (b : Bool) :
    Osc d (fun i => c (i+1)) (fun s => f (prepend b s)) := by
  intro i hi s t e
  apply h (i+1) (by omega)
  intro j hj
  cases j with
  | zero => rfl
  | succ j => exact e j (by omega)

theorem av_head_gap {d : ℕ} {c : ℕ → ℝ} {f : Bits → ℝ}
    (h : Osc (d+1) c f) :
    |av d (fun s => f (prepend true s)) - av d (fun s => f (prepend false s))| ≤ c 0 := by
  have hp (s : Bits) : |f (prepend true s) - f (prepend false s)| ≤ c 0 := by
    apply h 0 (by omega)
    intro j hj
    cases j with
    | zero => contradiction
    | succ j => rfl
  have h1 := av_mono d (f := fun s => f (prepend true s))
    (g := fun s => f (prepend false s) + c 0) (fun s => by linarith [(abs_le.mp (hp s)).2])
  have h2 := av_mono d (f := fun s => f (prepend false s))
    (g := fun s => f (prepend true s) + c 0) (fun s => by linarith [(abs_le.mp (hp s)).1])
  rw [av_add, av_const] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

noncomputable def varBudget (d : ℕ) (c : ℕ → ℝ) := ∑ i ∈ range d, (c i)^2

theorem av_exp_le (d : ℕ) (c : ℕ → ℝ) (f : Bits → ℝ) (h : Osc d c f) (t : ℝ) :
    av d (fun s => exp (t * f s)) ≤ exp (t * av d f + t^2 * varBudget d c / 8) := by
  induction d generalizing f c with
  | zero => simp [av, varBudget]
  | succ d ih =>
    let a := av d (fun s => f (prepend false s))
    let b := av d (fun s => f (prepend true s))
    let v := t^2 * varBudget d (fun i => c (i+1)) / 8
    have h0 := ih _ _ (osc_tail h false)
    have h1 := ih _ _ (osc_tail h true)
    have hsum : av (d+1) (fun s => exp (t * f s)) ≤
        (exp (t*a+v) + exp (t*b+v))/2 := by
      exact div_le_div_of_nonneg_right (add_le_add h0 h1) (by norm_num)
    have hg : |b-a| ≤ c 0 := av_head_gap h
    have hg2 : (b-a)^2 ≤ (c 0)^2 := by
      have h' := mul_self_le_mul_self (abs_nonneg (b-a)) hg
      simpa [sq, abs_mul_abs_self] using h'
    have hv : varBudget (d+1) c = varBudget d (fun i => c (i+1)) + (c 0)^2 := by
      simp [varBudget, sum_range_succ']
    have hmid : av (d+1) f = (a+b)/2 := rfl
    calc
      _ ≤ _ := hsum
      _ = exp (t*((a+b)/2)+v) * cosh (t*((a-b)/2)) := by
        rw [Real.cosh_eq, mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add]
        congr 2 <;> congr 1 <;> ring
      _ ≤ exp (t*((a+b)/2)+v) * exp ((t*((a-b)/2))^2/2) :=
        mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq _) (exp_pos _).le
      _ ≤ _ := by
        rw [← exp_add, hmid, hv]
        apply exp_le_exp.mpr
        dsimp [v]
        nlinarith only [mul_le_mul_of_nonneg_left hg2 (sq_nonneg t)]

theorem centered_exp (d : ℕ) (c : ℕ → ℝ) (f : Bits → ℝ) (h : Osc d c f) (t : ℝ) :
    av d (fun s => exp (t * (f s - av d f))) ≤ exp (t^2 * varBudget d c / 8) := by
  have eq (s : Bits) : exp (t * (f s - av d f)) =
      exp (-(t * av d f)) * exp (t * f s) := by rw [← exp_add]; congr 1; ring
  simp_rw [eq]
  rw [av_mul]
  calc
    _ ≤ exp (-(t * av d f)) * exp (t * av d f + t^2 * varBudget d c / 8) :=
      mul_le_mul_of_nonneg_left (av_exp_le d c f h t) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

theorem simultaneously {ι : Type*} (S : Finset ι) (d : ℕ) (F : ι → Bits → ℝ)
    (c : ι → ℕ → ℝ) (B : ι → ℝ) (u : ℝ) (hu : 0 < u)
    (hsize : 2 * (S.card : ℝ) ≤ exp (u^2))
    (hB : ∀ j ∈ S, 0 < B j) (ho : ∀ j ∈ S, Osc d (c j) (F j))
    (hv : ∀ j ∈ S, varBudget d (c j) ≤ (B j)^2) :
    ∃ s, ∀ j ∈ S, |F j s - av d (F j)| ≤ (2*u) * B j := by
  classical
  let val := fun (j : ι) (s : Bits) => u / B j * (F j s - av d (F j))
  let test := fun (j : ι) (s : Bits) => exp (val j s) + exp (-val j s)
  have one (j : ι) (hj : j ∈ S) : av d (test j) ≤ 2 * exp (u^2/8) := by
    have hb := hB j hj
    have he : (u / B j)^2 * varBudget d (c j) ≤ u^2 := by
      have h := mul_le_mul_of_nonneg_left (hv j hj) (sq_nonneg (u/B j))
      calc _ ≤ _ := h
           _ = u^2 := by field_simp
    have p := centered_exp d (c j) (F j) (ho j hj) (u / B j)
    have m := centered_exp d (c j) (F j) (ho j hj) (-(u / B j))
    simp only [neg_mul, neg_sq] at m
    have e : exp ((u/B j)^2 * varBudget d (c j)/8) ≤ exp (u^2/8) :=
      exp_le_exp.mpr (by linarith)
    dsimp only [test, val]
    rw [av_add]
    linarith [p.trans e, m.trans e]
  obtain ⟨s, hs⟩ := exists_le_av d (fun s => ∑ j ∈ S, test j s)
  rw [av_sum] at hs
  have sumBound : (∑ j ∈ S, test j s) ≤ exp (2*u^2) := by
    calc
      _ ≤ ∑ j ∈ S, av d (test j) := hs
      _ ≤ ∑ _j ∈ S, 2 * exp (u^2/8) := sum_le_sum one
      _ = (2*(S.card:ℝ))*exp (u^2/8) := by simp; ring
      _ ≤ exp (u^2) * exp (u^2/8) := mul_le_mul_of_nonneg_right hsize (exp_pos _).le
      _ ≤ _ := by rw [← exp_add]; apply exp_le_exp.mpr; nlinarith [sq_nonneg u]
  refine ⟨s, fun j hj => ?_⟩
  have ind : test j s ≤ ∑ i ∈ S, test i s :=
    single_le_sum (fun i _ => add_nonneg (exp_pos _).le (exp_pos _).le) hj
  have both := ind.trans sumBound
  change exp (val j s) + exp (-val j s) ≤ _ at both
  have p : val j s ≤ 2*u^2 := exp_le_exp.mp (by linarith [exp_pos (-val j s)])
  have m : -val j s ≤ 2*u^2 := exp_le_exp.mp (by linarith [exp_pos (val j s)])
  have ht : 0 < u/B j := div_pos hu (hB j hj)
  have he : u/B j * ((2*u)*B j) = 2*u^2 := by field_simp [(hB j hj).ne']
  apply abs_le.mpr
  dsimp only [val] at p m
  constructor
  · apply le_of_mul_le_mul_left (a := u/B j) _ ht
    rw [mul_neg, he]; linarith
  · apply le_of_mul_le_mul_left (a := u/B j) _ ht
    rw [he]; exact p

end LinnikShiftShadow

open Finset Real
open scoped BigOperators
namespace LinnikShiftShadow

theorem av_bit (d i : ℕ) (hi : i < d) (f : Bool → ℝ) :
    av d (fun s => f (s i)) = (f false + f true)/2 := by
  induction d generalizing i f with
  | zero => omega
  | succ d ih =>
    cases i with
    | zero => simp [av, prepend]
    | succ i =>
      change (av d (fun s => f (s i)) + av d (fun s => f (s i)))/2 = _
      rw [ih i (by omega)]; ring

theorem av_bits (d i j : ℕ) (hi : i < d) (hj : j < d) (hne : i ≠ j) (f : Bool → Bool → ℝ) :
    av d (fun s => f (s i) (s j)) =
      ((f false false + f false true) + (f true false + f true true))/4 := by
  induction d generalizing i j with
  | zero => omega
  | succ d ih =>
    cases i with
    | zero =>
      cases j with
      | zero => contradiction
      | succ j =>
        change (av d (fun s => f false (s j)) + av d (fun s => f true (s j)))/2 = _
        rw [av_bit d j (by omega), av_bit d j (by omega)]; ring
    | succ i =>
      cases j with
      | zero =>
        change (av d (fun s => f (s i) false) + av d (fun s => f (s i) true))/2 = _
        rw [av_bit d i (by omega) (fun b => f b false), av_bit d i (by omega) (fun b => f b true)]
        ring
      | succ j =>
        change (av d (fun s => f (s i) (s j)) + av d (fun s => f (s i) (s j)))/2 = _
        rw [ih i j (by omega) (by omega) (by omega)]; ring

noncomputable def w (n k : ℕ) : ℝ := if k ≤ n ∧ k.Prime then log k else 0
def orb (n k : ℕ) := min k (n-k)
def side (n k : ℕ) := decide (2*k < n)
noncomputable def base (n k : ℕ) : ℝ := if 2*k = n then 0 else w n k
def factor (b a : Bool) : ℝ := if b = a then 2 else 0
noncomputable def h (n : ℕ) (s : Bits) (k : ℕ) := base n k * factor (s (orb n k)) (side n k)

theorem w_bounds {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 0 ≤ w n k ∧ w n k ≤ log n := by
  have hln : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  unfold w
  split_ifs with hk
  · exact ⟨log_nonneg (by exact_mod_cast hk.2.one_le),
      log_le_log (by exact_mod_cast hk.2.pos) (by exact_mod_cast hk.1)⟩
  · exact ⟨le_rfl, hln⟩

theorem base_bounds {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 0 ≤ base n k ∧ base n k ≤ w n k := by
  unfold base
  split_ifs <;> simp [w_bounds hn k |>.1]

theorem h_bounds {n : ℕ} (hn : 1 ≤ n) (s : Bits) (k : ℕ) :
    0 ≤ h n s k ∧ h n s k ≤ 2 * w n k := by
  unfold h factor
  split_ifs <;> obtain ⟨hb, hw⟩ := base_bounds hn k <;> constructor <;> nlinarith [(w_bounds hn k).1]

theorem orb_le (n k : ℕ) : orb n k ≤ n := (min_le_right _ _).trans (Nat.sub_le _ _)

theorem orbit_eq {n k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) :
    orb n k = orb n l ↔ k = l ∨ k+l=n := by unfold orb; omega

theorem factor_mean (a : Bool) : (factor false a + factor true a)/2 = 1 := by
  cases a <;> norm_num [factor]

theorem av_h (n k : ℕ) : av (n+1) (fun s => h n s k) = base n k := by
  unfold h
  rw [av_mul, av_bit (n+1) (orb n k) (by have := orb_le n k; omega)
    (fun b => factor b (side n k)), factor_mean, mul_one]

theorem av_hh {n k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) (hkl : k ≠ l) (hr : k+l ≠ n) :
    av (n+1) (fun s => h n s k * h n s l) = base n k * base n l := by
  have ho : orb n k ≠ orb n l := fun e => ((orbit_eq hk hl).mp e).elim hkl hr
  have e (s : Bits) : h n s k * h n s l = (base n k * base n l) *
      (factor (s (orb n k)) (side n k) * factor (s (orb n l)) (side n l)) := by
    unfold h; ring
  simp_rw [e]
  rw [av_mul, av_bits (n+1) (orb n k) (orb n l) (Nat.lt_succ_of_le (orb_le _ _))
    (Nat.lt_succ_of_le (orb_le _ _)) ho (fun b c => factor b (side n k) * factor c (side n l))]
  cases side n k <;> cases side n l <;> norm_num [factor]

theorem killed (n : ℕ) (s : Bits) (k : ℕ) (hk : k ≤ n) :
    h n s k * h n s (n-k) = 0 := by
  have oo : orb n (n-k) = orb n k := (orbit_eq (Nat.sub_le _ _) hk).2 (Or.inr (by omega))
  by_cases mid : 2*k=n
  · simp [h, base, mid]
  · unfold h factor
    rw [oo]
    cases v : s (orb n k) <;> by_cases lt : 2*k < n <;>
      simp [side, lt, show (2*(n-k)<n) ↔ ¬(2*k<n) by omega]

theorem sum_diff_bound {ι : Type*} [DecidableEq ι] (S D : Finset ι) (f g : ι → ℝ)
    (L : ℝ) (hL : 0 ≤ L) (hb : ∀ k ∈ S, |f k - g k| ≤ L)
    (hz : ∀ k ∈ S, k ∉ D → f k = g k) :
    |∑ k ∈ S, f k - ∑ k ∈ S, g k| ≤ (D.card:ℝ) * L := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ S, |f k-g k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ S, if k ∈ D then L else 0 := by
      apply sum_le_sum
      intro k hk
      by_cases e : k ∈ D
      · simpa [e] using hb k hk
      · simp [e, hz k hk e]
    _ = ((S.filter (· ∈ D)).card:ℝ) * L := by rw [← sum_filter]; simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hL
      exact_mod_cast card_le_card (show S.filter (· ∈ D) ⊆ D from fun k hk => (mem_filter.mp hk).2)

end LinnikShiftShadow

open Finset Real
open scoped BigOperators
namespace LinnikShiftShadow

def pairs (n m : ℕ) : Finset ℕ :=
  (range (m+1)).filter (fun k => k ≤ n ∧ m-k ≤ n ∧ k.Prime ∧ (m-k).Prime)

def indices (n m : ℕ) := (pairs n m).image (orb n)

noncomputable def repl (n m : ℕ) (s : Bits) := ∑ k ∈ pairs n m, h n s k * h n s (m-k)
noncomputable def orig (n m : ℕ) := ∑ k ∈ pairs n m, w n k * w n (m-k)

theorem pair_facts {n m k : ℕ} (hk : k ∈ pairs n m) :
    k ≤ m ∧ k ≤ n ∧ m-k ≤ n := by
  obtain ⟨ha, hb⟩ := mem_filter.mp hk
  exact ⟨by simpa using ha, hb.1, hb.2.1⟩

theorem paired {n m k : ℕ} (hk : k ∈ pairs n m) : m-k ∈ pairs n m := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem_filter.mp hk
  have hkm : k ≤ m := by simpa using h1
  exact mem_filter.mpr ⟨mem_range.mpr (by omega), h3, by simpa [Nat.sub_sub_self hkm] using h2,
    h5, by simpa [Nat.sub_sub_self hkm] using h4⟩

theorem unfiltered (n m : ℕ) (v : ℕ → ℝ) (hv : ∀ k, ¬ (k ≤ n ∧ k.Prime) → v k = 0) :
    (∑ k ∈ range (m+1), v k * v (m-k)) = ∑ k ∈ pairs n m, v k * v (m-k) := by
  classical
  symm
  apply sum_subset (filter_subset _ _)
  intro k hk hn
  by_cases e : k ≤ n ∧ k.Prime
  · have hl : ¬ (m-k ≤ n ∧ (m-k).Prime) := fun l =>
        hn (mem_filter.mpr ⟨hk, e.1, l.1, e.2, l.2⟩)
    simp [hv _ hl]
  · simp [hv _ e]

theorem av_prod_bounds {n : ℕ} (hn : 1 ≤ n) (k l : ℕ) :
    0 ≤ av (n+1) (fun s => h n s k * h n s l) ∧
    av (n+1) (fun s => h n s k * h n s l) ≤ 4 * (log n)^2 := by
  have hlog := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have bound (s : Bits) (j : ℕ) : h n s j ≤ 2 * log n := by
    linarith [(h_bounds hn s j).2, (w_bounds hn j).2]
  constructor
  · simpa using (av_mono (n+1) (f := fun _ => 0) (g := fun s => h n s k * h n s l)
      fun s => mul_nonneg (h_bounds hn s k).1 (h_bounds hn s l).1)
  · apply le_trans _ (av_const (n+1) (4*(log n)^2)).le
    exact (av_mono (n+1) (f := fun s => h n s k * h n s l)
      (g := fun _ => 4 * (log n)^2) fun s => by
        calc
          _ ≤ (2*log n)*(2*log n) := mul_le_mul (bound s k) (bound s l) (h_bounds hn s l).1 (by positivity)
          _ = _ := by ring)

theorem repl_bias {n m : ℕ} (hn : 1 ≤ n) (hm : m ≠ n) :
    |av (n+1) (repl n m) - orig n m| ≤ 12*(log n)^2 := by
  classical
  unfold repl orig
  rw [av_sum]
  let D : Finset ℕ := {n/2, m-(n/2), m/2}
  have card : D.card ≤ 3 := (card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
  have hln := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have q := sum_diff_bound (pairs n m) D
    (fun k => av (n+1) (fun s => h n s k*h n s (m-k))) (fun k => w n k*w n (m-k))
    (4*(log n)^2) (by positivity) (fun k _ => by
      have aa := av_prod_bounds hn k (m-k)
      have wp := mul_nonneg (w_bounds hn k).1 (w_bounds hn (m-k)).1
      have wu := mul_le_mul (w_bounds hn k).2 (w_bounds hn (m-k)).2 (w_bounds hn (m-k)).1 hln
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (log n)], by linarith⟩) (fun k hk hd => by
        obtain ⟨km, kn, ln⟩ := pair_facts hk
        simp only [D, mem_insert, mem_singleton, not_or] at hd
        rw [av_hh kn ln (by omega) (by omega)]
        simp only [base, ite_eq_right (show 2*k≠n by omega), ite_eq_right (show 2*(m-k)≠n by omega)])
  have hc : (D.card:ℝ) ≤ 3 := by exact_mod_cast card
  exact q.trans (by nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (log n))])

noncomputable def pairOsc (n m i : ℕ) : ℝ := if i ∈ indices n m then 16*(log n)^2 else 0

theorem repl_osc {n : ℕ} (hn : 1 ≤ n) (m : ℕ) : Osc (n+1) (pairOsc n m) (repl n m) := by
  classical
  intro i hi s t eq
  have hln := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have unch {k : ℕ} (hk : orb n k ≠ i) : h n s k = h n t k := by simp [h,eq _ hk]
  by_cases act : i ∈ indices n m
  · rw [pairOsc, ite_eq_left act]
    let D : Finset ℕ := {i, n-i, m-i, m-(n-i)}
    have card : D.card ≤ 4 := (card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_insert_le _ _).trans
        (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)) 1)
    have prodBounds (s : Bits) (k : ℕ) :
        0 ≤ h n s k*h n s (m-k) ∧ h n s k*h n s (m-k) ≤ 4*(log n)^2 := by
      have a (j : ℕ) : h n s j ≤ 2*log n := by linarith [(h_bounds hn s j).2, (w_bounds hn j).2]
      refine ⟨mul_nonneg (h_bounds hn s k).1 (h_bounds hn s _).1, ?_⟩
      calc _ ≤ (2*log n)*(2*log n) := mul_le_mul (a _) (a _) (h_bounds hn s _).1 (by positivity)
           _ = _ := by ring
    have q := sum_diff_bound (pairs n m) D (fun k => h n s k*h n s (m-k))
      (fun k => h n t k*h n t (m-k)) (4*(log n)^2) (by positivity) (fun k _ => by
        obtain ⟨sl,su⟩ := prodBounds s k
        obtain ⟨tl,tu⟩ := prodBounds t k
        exact abs_le.mpr ⟨by linarith,by linarith⟩) (fun k hk hd => by
          obtain ⟨km,kn,ln⟩ := pair_facts hk
          simp only [D, mem_insert, mem_singleton, not_or] at hd
          rw [unch (k:=k) (by unfold orb; omega), unch (k:=m-k) (by unfold orb; omega)])
    have hc : (D.card:ℝ) ≤ 4 := by exact_mod_cast card
    exact q.trans (by nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (log n))])
  · have ee {k : ℕ} (hk : k ∈ pairs n m) : orb n k ≠ i := fun e =>
        act (mem_image.mpr ⟨k,hk,e⟩)
    have same : repl n m s = repl n m t := by
      apply sum_congr rfl
      intro k hk
      rw [unch (ee hk), unch (ee (paired hk))]
    rw [same, sub_self, abs_zero, pairOsc, ite_eq_right act]

theorem repl_var (n m : ℕ) : varBudget (n+1) (pairOsc n m) ≤
    (16*(log n)^2 * sqrt ((pairs n m).card + 1:ℝ))^2 := by
  classical
  have hc : ((range (n+1)).filter (· ∈ indices n m)).card ≤ (pairs n m).card :=
    (card_le_card (show (range (n+1)).filter (· ∈ indices n m) ⊆ indices n m from
      fun k hk => (mem_filter.mp hk).2)).trans card_image_le
  have hcR : ((((range (n+1)).filter (· ∈ indices n m)).card:ℕ):ℝ) ≤ (pairs n m).card := by exact_mod_cast hc
  have sqr := Real.sq_sqrt (show 0 ≤ ((pairs n m).card:ℝ)+1 by positivity)
  unfold varBudget pairOsc
  simp only [ite_pow, zero_pow (by decide : 2 ≠ 0), ← sum_filter, sum_const, nsmul_eq_mul, mul_pow, sqr]
  nlinarith only [mul_le_mul_of_nonneg_right hcR (sq_nonneg (16*(log n)^2)), sq_nonneg (16*(log n)^2)]

end LinnikShiftShadow

open Finset Real
open scoped BigOperators
namespace LinnikShiftShadow

noncomputable def linear (n : ℕ) (a : ℕ → ℝ) (s : Bits) :=
  ∑ k ∈ range (n+1), h n s k * a k

noncomputable def linearOrig (n : ℕ) (a : ℕ → ℝ) :=
  ∑ k ∈ range (n+1), w n k * a k

theorem av_linear (n : ℕ) (a : ℕ → ℝ) :
    av (n+1) (linear n a) = ∑ k ∈ range (n+1), base n k * a k := by
  unfold linear
  rw [av_sum]
  apply sum_congr rfl
  intro k hk
  calc
    _ = av (n+1) (fun s => a k * h n s k) := by congr 1; funext s; ring
    _ = a k * base n k := (av_mul (n+1) (a k) (fun s => h n s k)).trans (by rw [av_h])
    _ = _ := mul_comm _ _

theorem base_gap {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : |base n k - w n k| ≤ log n := by
  have hb := base_bounds hn k
  have hw := w_bounds hn k
  rw [abs_of_nonpos (sub_nonpos.mpr hb.2)]
  linarith

theorem linear_bias {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℝ) (ha : ∀ k, |a k| ≤ 1) :
    |av (n+1) (linear n a) - linearOrig n a| ≤ log n := by
  rw [av_linear, linearOrig]
  have hln : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  have q := sum_diff_bound (range (n+1)) {n/2} (fun k => base n k * a k)
    (fun k => w n k * a k) (log n) hln (fun k _ => by
      rw [← sub_mul, abs_mul]
      simpa using mul_le_mul (base_gap hn k) (ha k) (abs_nonneg _) hln) (fun k _ hk => by
      have ne : 2*k ≠ n := by simp only [mem_singleton] at hk; omega
      simp [base, ne])
  simpa using q

theorem linear_osc {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℝ) (ha : ∀ k, |a k| ≤ 1) :
    Osc (n+1) (fun _ => 4*log n) (linear n a) := by
  classical
  intro i hi s t eq
  have hln : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  let D : Finset ℕ := {i, n-i}
  have card : D.card ≤ 2 := by
    exact (card_insert_le _ _).trans (by simp)
  have q := sum_diff_bound (range (n+1)) D (fun k => h n s k*a k)
    (fun k => h n t k*a k) (2*log n) (by positivity) (fun k _ => by
      have hs := h_bounds hn s k
      have ht := h_bounds hn t k
      have hw := (w_bounds hn k).2
      have ab : |h n s k - h n t k| ≤ 2*log n := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [← sub_mul, abs_mul]
      simpa using mul_le_mul ab (ha k) (abs_nonneg _) (by positivity)) (fun k hk hkD => by
      have hk' : k ≤ n := by simpa using hk
      have hnq : orb n k ≠ i := by
        simp only [D, mem_insert, mem_singleton, not_or] at hkD
        unfold orb; omega
      simp only [h, eq _ hnq])
  have cardR : (D.card : ℝ) ≤ 2 := by exact_mod_cast card
  exact q.trans (by nlinarith [mul_le_mul_of_nonneg_right cardR hln])

theorem linear_var {n : ℕ} (hn : 1 ≤ n) :
    varBudget (n+1) (fun _ => 4*log n) ≤ (4*log n*sqrt (n+1:ℕ))^2 := by
  have sqr := Real.sq_sqrt (show 0 ≤ ((n+1:ℕ):ℝ) by positivity)
  simp only [varBudget, sum_const, card_range, nsmul_eq_mul, mul_pow, sqr]
  exact le_of_eq (by ring)

end LinnikShiftShadow

open Finset Real
open scoped BigOperators
namespace LinnikShiftShadow

noncomputable def phase (x : ℝ) : ℂ := Complex.exp ((2*Real.pi*x : ℝ) * Complex.I)

@[simp] theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

theorem phase_int (a : ℤ) : phase a = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I a using 1
  congr 1; push_cast; ring

theorem phase_fract (k : ℕ) (t : ℝ) : phase (k*t) = phase (k*Int.fract t) := by
  have e : (k:ℝ)*t = (((k:ℤ)*⌊t⌋:ℤ):ℝ) + k*Int.fract t := by
    push_cast
    rw [← mul_add, Int.floor_add_fract]
  rw [e, phase_add, phase_int, one_mul]

theorem phase_sub_norm (x y : ℝ) : ‖phase x - phase y‖ ≤ (2*Real.pi) * |x-y| := by
  have e : phase x - phase y = phase y * (phase (x-y) - 1) := by
    rw [mul_sub, ← phase_add, mul_one]; congr 2; ring
  rw [e, norm_mul, phase_norm, one_mul]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := (2*Real.pi)*(x-y))
  simpa only [phase, mul_comm Complex.I, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (show 0 ≤ 2*Real.pi by positivity)] using h

noncomputable def fourier (n : ℕ) (a : ℕ → ℝ) (t : ℝ) :=
  ∑ k ∈ range (n+1), (a k:ℂ)*phase ((k:ℝ)*t)

theorem fourier_fract (n : ℕ) (a : ℕ → ℝ) (t : ℝ) : fourier n a t = fourier n a (Int.fract t) := by
  unfold fourier
  exact sum_congr rfl fun k hk => congrArg _ (phase_fract k t)

noncomputable def grid (n j : ℕ) : ℝ := j/(n:ℝ)^2

theorem near_grid {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ∃ j ∈ range (n^2), |Int.fract t - grid n j| ≤ 1/(n:ℝ)^2 := by
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  let v := Int.fract t * (n:ℝ)^2
  have v0 : 0 ≤ v := mul_nonneg (Int.fract_nonneg _) (sq_nonneg _)
  have vlt : v < (n:ℝ)^2 := by
    dsimp [v]; simpa only [one_mul] using
      mul_lt_mul_of_pos_right (Int.fract_lt_one t) (sq_pos_of_pos hn')
  refine ⟨⌊v⌋₊, mem_range.mpr ((Nat.floor_lt (by positivity)).mpr (by exact_mod_cast vlt)), ?_⟩
  have low := Nat.floor_le v0
  have high := Nat.lt_floor_add_one v
  dsimp [v] at low high
  unfold grid
  have hp : 0 < (n:ℝ)^2 := by positivity
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr low))]
  field_simp
  linarith

theorem fourier_lipschitz {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℝ) (ha : ∀ k, |a k| ≤ log n)
    (t u : ℝ) (gap : |t-u| ≤ 1/(n:ℝ)^2) : ‖fourier n a t - fourier n a u‖ ≤ 16*log n := by
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 ≤ log n := log_nonneg h1
  unfold fourier
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ range (n+1), ‖(a k:ℂ)*phase (k*t) - (a k:ℂ)*phase (k*u)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ range (n+1), (log n)*((2*Real.pi)*((n:ℝ)*(1/(n:ℝ)^2))) := by
      apply sum_le_sum
      intro k hk
      have kn : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by simpa using hk)
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      apply mul_le_mul (ha k) _ (norm_nonneg _) hl
      apply (phase_sub_norm _ _).trans
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul kn gap (abs_nonneg _) hpos.le) (by positivity)
    _ ≤ _ := by
      simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      have q : ((n:ℝ)+1)*(log n*((2*Real.pi)*((n:ℝ)*(1/(n:ℝ)^2)))) =
          (((n:ℝ)+1)/n) * (2*Real.pi) * log n := by field_simp
      rw [q]
      have rat : ((n:ℝ)+1)/n ≤ 2 := (div_le_iff₀ hpos).mpr (by linarith)
      have p : ((n:ℝ)+1)/n * (2*Real.pi) ≤ 16 := by
        calc _ ≤ 2*(2*Real.pi) := mul_le_mul_of_nonneg_right rat (by positivity)
             _ ≤ 16 := by linarith [Real.pi_lt_four]
      exact mul_le_mul_of_nonneg_right p hl

end LinnikShiftShadow

open Finset Real
open scoped BigOperators
namespace LinnikShiftShadow

abbrev Observation := ℕ ⊕ (ℕ × Bool)

def observations (n : ℕ) : Finset Observation :=
  (range (2*n+1)).disjSum ((range (n^2)) ×ˢ (univ : Finset Bool))

noncomputable def coord (b : Bool) (z : ℂ) : ℝ := if b then z.im else z.re
noncomputable def row (n j : ℕ) (b : Bool) (k : ℕ) : ℝ := coord b (phase (k * grid n j))

theorem row_bound (n j : ℕ) (b : Bool) (k : ℕ) : |row n j b k| ≤ 1 := by
  cases b with
  | false => exact (Complex.abs_re_le_norm _).trans_eq (phase_norm _)
  | true => exact (Complex.abs_im_le_norm _).trans_eq (phase_norm _)

noncomputable def obs (n : ℕ) : Observation → Bits → ℝ
  | .inl m => repl n m
  | .inr (j,b) => linear n (row n j b)

noncomputable def oscBound (n : ℕ) : Observation → ℕ → ℝ
  | .inl m => pairOsc n m
  | .inr _ => fun _ => 4*log n

noncomputable def scale (n : ℕ) : Observation → ℝ
  | .inl m => 16*(log n)^2 * sqrt ((pairs n m).card + 1:ℝ)
  | .inr _ => 4*log n * sqrt (n+1:ℕ)

theorem log_large {n : ℕ} (hn : 16 ≤ n) : 1 ≤ log n :=
  (le_log_iff_exp_le (by exact_mod_cast (show 0<n by omega))).2
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast (show 3≤n by omega)))

theorem sample {n : ℕ} (hn : 16 ≤ n) : ∃ s, ∀ i ∈ observations n,
    |obs n i s - av (n+1) (obs n i)| ≤ (4*sqrt (log n)) * scale n i := by
  have h1 : 1 ≤ n := by omega
  have hpos : 0 < log (n:ℝ) := by linarith [log_large hn]
  have hnR : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hcard : (observations n).card = (2*n+1) + n^2*2 := by
    simp [observations]
  have sm : 2*((observations n).card:ℝ) ≤ exp ((2*sqrt (log n))^2) := by
    rw [mul_pow, sq_sqrt hpos.le]
    have ec : exp ((2:ℝ)^2 * log n) = (n:ℝ)^4 := by
      rw [show (2:ℝ)^2 = (4:ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log (by positivity)]
    rw [ec, hcard]
    push_cast
    have s2 : (4:ℝ)*n ≤ (n:ℝ)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hnR) (show (0:ℝ) ≤ n by positivity)]
    nlinarith [sq_nonneg ((n:ℝ)^2 - 5), sq_nonneg ((n:ℝ)-1)]
  obtain ⟨s,hs⟩ := simultaneously (observations n) (n+1) (obs n) (oscBound n) (scale n)
    (2*sqrt (log n)) (by positivity) sm (fun i _ => by
      rcases i with m | ⟨j,b⟩ <;> dsimp [scale] <;> positivity) (fun i _ => by
      rcases i with m | ⟨j,b⟩
      · exact repl_osc h1 m
      · exact linear_osc h1 _ (row_bound n j b)) (fun i _ => by
      rcases i with m | ⟨j,b⟩
      · exact repl_var n m
      · exact linear_var h1)
  exact ⟨s, fun i hi => (hs i hi).trans_eq (by ring)⟩

theorem sqrt_succ_bound {a : ℝ} (ha : 1 ≤ a) : sqrt (a+1) ≤ 2*sqrt a := by
  apply sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, sq_sqrt (by linarith)]
  linarith

theorem log_scale {n : ℕ} (hn : 16 ≤ n) : log n ≤ sqrt n * (log n)^2 := by
  have hL := log_large hn
  have hN : 1 ≤ sqrt (n:ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ)≤n by exact_mod_cast (show 1≤n by omega))
  nlinarith [mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ log (n:ℝ) by linarith),
    mul_nonneg (sub_nonneg.mpr hN) (sq_nonneg (log (n:ℝ)))]

theorem lin_size {n : ℕ} (hn : 16 ≤ n) :
    (4*sqrt (log n))*(4*log n*sqrt (n+1:ℕ)) ≤ 32*sqrt n*(log n)^2 := by
  have hl := log_large hn
  have hlog : sqrt (log n) ≤ log n := sqrt_le_iff.mpr
    ⟨by linarith, by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0≤log (n:ℝ) by linarith)]⟩
  have hs : sqrt (n+1:ℕ) ≤ 2*sqrt (n:ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      sqrt_succ_bound (a:=(n:ℝ)) (by exact_mod_cast (show 1 ≤ n by omega))
  calc
    _ ≤ (4*log n)*(4*log n*(2*sqrt (n:ℝ))) := by gcongr
    _ = _ := by ring

theorem conv_size {n K : ℕ} (hn : 16 ≤ n) (hK : 0 < K) :
    (4*sqrt (log n))*(16*(log n)^2*sqrt ((K:ℝ)+1)) + 12*(log n)^2 ≤
      256*(log n)^2*(1+sqrt ((K:ℝ)*log n)) := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hS := sqrt_succ_bound hk
  have hl := log_large hn
  have z : 0 ≤ log n := by linarith
  rw [sqrt_mul (by positivity : (0:ℝ)≤K)]
  calc
    _ ≤ (4*sqrt (log n))*(16*(log n)^2*(2*sqrt (K:ℝ))) + 12*(log n)^2 := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg (log n)) (mul_nonneg (sqrt_nonneg (K:ℝ)) (sqrt_nonneg (log n))),
                           sq_nonneg (log n)]

theorem grid_coord (n j : ℕ) (b : Bool) (s : Bits) :
    coord b (fourier n (fun k => h n s k - w n k) (grid n j)) =
    linear n (row n j b) s - linearOrig n (row n j b) := by
  cases b <;> simp only [coord, Bool.false_eq_true, ite_false, ite_true, fourier, linear, linearOrig,
    row, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero, sub_mul, sum_sub_distrib]

theorem result {n : ℕ} (hn : 16 ≤ n) : ∃ s : Bits,
    (∀ t : ℝ, ‖fourier n (fun k => h n s k - w n k) t‖ ≤ 256*sqrt n*(log n)^2) ∧
    ∀ m ≤ 2*n, m ≠ n → |repl n m s - orig n m| ≤
      256*(log n)^2*(1+sqrt ((pairs n m).card * log n)) := by
  have h1 : 1 ≤ n := by omega
  obtain ⟨s,hs⟩ := sample hn
  refine ⟨s, ?_, ?_⟩
  · intro t
    obtain ⟨j,hj,hclose⟩ := near_grid h1 t
    let f := fun k => h n s k - w n k
    have hb (k : ℕ) : |f k| ≤ log n := by
      dsimp [f]
      exact abs_le.mpr ⟨by linarith [(h_bounds h1 s k).1,(w_bounds h1 k).2],
                         by linarith [(h_bounds h1 s k).2,(w_bounds h1 k).2]⟩
    have point (b : Bool) : |coord b (fourier n f (grid n j))| ≤ 33*sqrt n*(log n)^2 := by
      rw [grid_coord]
      have hmem : Sum.inr (j,b) ∈ observations n := by simp [observations,hj]
      have hh := hs (.inr (j,b)) hmem
      change |linear n (row n j b) s - av (n+1) (linear n (row n j b))| ≤ _ at hh
      have sz := (show _ ≤ _ from hh.trans (lin_size hn))
      have lb := linear_bias h1 _ (row_bound n j b)
      have tr := abs_sub_le (linear n (row n j b) s) (av (n+1) (linear n (row n j b))) (linearOrig n (row n j b))
      linarith [log_scale hn]
    have re := point false
    have im := point true
    change |(fourier n f (grid n j)).re| ≤ _ at re
    change |(fourier n f (grid n j)).im| ≤ _ at im
    have d := fourier_lipschitz h1 f hb (Int.fract t) (grid n j) hclose
    have tri := norm_add_le (fourier n f (Int.fract t)-fourier n f (grid n j)) (fourier n f (grid n j))
    rw [sub_add_cancel] at tri
    rw [fourier_fract]
    linarith [Complex.norm_le_abs_re_add_abs_im (fourier n f (grid n j)),log_scale hn,
      mul_nonneg (sqrt_nonneg (n:ℝ)) (sq_nonneg (log (n:ℝ)))]
  · intro m hm hmn
    by_cases hp : 0 < (pairs n m).card
    · have mem : Sum.inl m ∈ observations n := inl_mem_disjSum.mpr (mem_range.mpr (by omega))
      have hh := hs (.inl m) mem
      change |repl n m s - av (n+1) (repl n m)| ≤ _ at hh
      have tr := abs_sub_le (repl n m s) (av (n+1) (repl n m)) (orig n m)
      exact tr.trans ((add_le_add hh (repl_bias h1 hmn)).trans (conv_size hn hp))
    · have empty : pairs n m = ∅ := card_eq_zero.mp (by omega)
      simp [repl,orig,empty]
      positivity

end LinnikShiftShadow

theorem Conjectures.Goldbach.RedTeamALinnikShiftShadow : (
by
  classical
  exact
    let e := fun x : ℝ => Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)
    let w := fun n p : ℕ => if p ≤ n ∧ p.Prime then Real.log p else 0
    let rep := fun (v : ℕ → ℝ) (m : ℕ) => ∑ k ∈ Finset.range (m+1), v k * v (m-k)
    let pairs := fun n m : ℕ => ((Finset.range (m+1)).filter (fun k =>
      k ≤ n ∧ m-k ≤ n ∧ k.Prime ∧ (m-k).Prime)).card
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, Even n →
      ∃ h : ℕ → ℝ, (∀ k, 0 ≤ h k ∧ h k ≤ 2*w n k) ∧ rep h n = 0 ∧
        (∀ t : ℝ, ‖∑ k ∈ Finset.range (n+1), ((h k - w n k : ℝ) : ℂ)*e (k*t)‖
          ≤ C * Real.sqrt n * (Real.log n)^2) ∧
        ∀ m ≤ 2*n, m ≠ n →
          |rep h m - rep (w n) m| ≤ C*(Real.log n)^2 *
            (1 + Real.sqrt ((pairs n m:ℝ)*Real.log n))
) := by
  classical
  refine ⟨256, by norm_num, 16, ?_⟩
  intro n hn _
  have h1 : 1 ≤ n := by omega
  obtain ⟨s, hf, hr⟩ := LinnikShiftShadow.result hn
  refine ⟨LinnikShiftShadow.h n s, fun k => LinnikShiftShadow.h_bounds h1 s k, ?_, hf, ?_⟩
  · apply Finset.sum_eq_zero
    intro k hk
    exact LinnikShiftShadow.killed n s k (by simpa using hk)
  · intro m hm hmn
    have hw (k : ℕ) (hk : ¬(k ≤ n ∧ k.Prime)) : LinnikShiftShadow.w n k = 0 := by
      simp [LinnikShiftShadow.w,hk]
    have hs (k : ℕ) (hk : ¬(k ≤ n ∧ k.Prime)) : LinnikShiftShadow.h n s k = 0 := by
      have b := LinnikShiftShadow.h_bounds h1 s k
      rw [hw k hk] at b
      linarith [b.1,b.2]
    change |(∑ k ∈ Finset.range (m+1), LinnikShiftShadow.h n s k * LinnikShiftShadow.h n s (m-k)) -
      ∑ k ∈ Finset.range (m+1), LinnikShiftShadow.w n k * LinnikShiftShadow.w n (m-k)| ≤ _
    rw [LinnikShiftShadow.unfiltered n m _ hs, LinnikShiftShadow.unfiltered n m _ hw]
    exact hr m hm hmn
