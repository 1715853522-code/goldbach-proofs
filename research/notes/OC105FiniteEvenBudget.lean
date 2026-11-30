import Mathlib
import Conjectures.Cuts.Task18e52fc2df7589fa986d789e
import Conjectures.Cuts.Taskefe3e130aa35ff5e27bf2ad1

/-!
# A finite signed divisor-layer reduction of OC-0105

The final theorem has three analytic hypotheses on the original dyadic windows.
The cell baseline limit and the factor-parity decomposition are proved below.
The baseline proof retunes the explicit-formula estimates in the accepted
`Task18e52fc2df7589fa986d789e`. The final assembly uses the accepted
covariance identity `Taskefe3e130aa35ff5e27bf2ad1`.
-/

open Filter Finset
open scoped BigOperators Classical Topology

noncomputable section
namespace OC105FiniteEvenBudget

def primeWeight (p : ℕ) : ℝ := if p.Prime then Real.log p else 0

def baseline (B H : ℕ) (a b : ℕ → ℕ → ℝ) : ℝ :=
  (∑ j ∈ range B, (∑ s ∈ range H, a j s) * ∑ t ∈ range H, b j t) / H

section CellEstimates
open GoldbachOC103 Vx V7e V86 V1e V6i
open Conjectures.Cuts.Task18e52fc2df7589fa986d789e_aux (w w_le_mangoldt)

structure TightBudgets (ε : ℝ) (D L H X : ℝ) : Prop where
  scale_ge_four : 4 ≤ X
  log_ge_one : 1 ≤ Real.log X
  smoothing_ge_one : 1 ≤ X^(2/3 : ℝ)
  smoothing_le_half : X^(2/3 : ℝ) ≤ X/2
  split_ge_two : 2 ≤ X^(5/16 : ℝ)
  split_le_scale : X^(5/16 : ℝ) ≤ X
  low_budget : 2*L/(Real.log X)^4 ≤ ε
  high_budget :
    576*H*X^2*(Real.log X)^14/
      (X^(2/3 : ℝ)*(X^(5/16 : ℝ))^2) ≤ X^(3/4 : ℝ)*ε
  residual_budget :
    D*(X^(2/3 : ℝ)*Real.log X +
      Real.sqrt X*Real.log X/X^(2/3 : ℝ) +
      X^2*Real.log X/(X^(2/3 : ℝ)*X)) ≤ X^(3/4 : ℝ)*ε

variable (ε : ℝ) (hε : 0 < ε)
include hε

theorem eventual_tight_budgets (D L H : ℝ) (hD : 0 ≤ D) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → TightBudgets ε D L H X := by
  have hd := eventually_power_log_bound (2/3) 1 2 1 0 (by norm_num) (by norm_num)
  have hr := eventually_power_log_bound (2/3) (3/4) (3*D) (ε) 1
    (by norm_num) hε
  have hh := eventually_power_log_bound (17/24) (3/4) (576*H) (ε) 14
    (by norm_num) hε
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5/16)).eventually_ge_atTop 2
  have he : ∀ᶠ X : ℝ in atTop, TightBudgets ε D L H X := by
    filter_upwards [hd, hr, hh, ht, eventually_ge_atTop (4 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (2*L/ε))]
      with X hδ hres hhi hV hX hlog
    have hX1 : 1 ≤ X := by linarith
    have hXp : 0 < X := by linarith
    have hL1 : 1 ≤ Real.log X := (le_max_left _ _).trans hlog
    have hL800 : 2*L/ε ≤ Real.log X := (le_max_right _ _).trans hlog
    have hLp : 0 < Real.log X := by linarith
    refine ⟨hX, hL1, Real.one_le_rpow hX1 (by norm_num), ?_, hV, ?_, ?_, ?_, ?_⟩
    · have h := hδ.2
      norm_num only [pow_zero, mul_one, Real.rpow_one, one_mul] at h
      exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (by
        simpa only [mul_comm] using h)
    · exact (Real.rpow_le_rpow_of_exponent_le hX1
        (by norm_num : (5/16 : ℝ) ≤ 1)).trans_eq (Real.rpow_one X)
    · apply (div_le_iff₀ (pow_pos hLp 4)).mpr
      have hp : Real.log X ≤ (Real.log X)^4 := by
        simpa using pow_le_pow_right₀ hL1 (by norm_num : 1 ≤ 4)
      have h2 : 2 * L ≤ (ε : ℝ) * Real.log X := by simpa only [mul_comm] using (div_le_iff₀ hε).mp hL800
      calc
        2 * L ≤ (ε : ℝ) * Real.log X := h2
        _ ≤ (ε : ℝ) * (Real.log X)^4 :=
          mul_le_mul_of_nonneg_left hp hε.le
    · have hid := high_packet_power_identity X hXp
      have heq : 576*H*X^2*(Real.log X)^14/
          (X^(2/3 : ℝ)*(X^(5/16 : ℝ))^2)=
            576*H*X^(17/24 : ℝ)*(Real.log X)^14 := by
        calc
          _ = (576*H)*(X^2/(X^(2/3 : ℝ)*(X^(5/16 : ℝ))^2))*(Real.log X)^14 := by ring
          _ = _ := by rw [hid]
      rw [heq]
      simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, one_mul] using hhi.2
    · calc
        _ ≤ D*(3*X^(2/3 : ℝ)*Real.log X) :=
          mul_le_mul_of_nonneg_left (smoothing_residual_le X hX1) hD
        _ ≤ X^(3/4 : ℝ)*ε := by
          simpa only [pow_one, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, one_mul]
            using hres.2
  exact eventually_atTop.mp he

theorem tight_principal_window (hzero : ActualZeroWeightBounds) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ h : ℕ,
      X^(3/4 : ℝ) ≤ (h : ℝ) → (h : ℝ) ≤ X →
      ‖V42 h X‖ ≤ (h : ℝ)*(4*ε) := by
  obtain ⟨C, hC, Xz, hz⟩ := hzero
  obtain ⟨D, hD, hpoint⟩ := V10s
  obtain ⟨Xb, hb⟩ := eventual_tight_budgets ε hε D C C hD.le
  refine ⟨max Xz Xb, ?_⟩
  intro X hX h hlower hupper
  have hbud := hb X ((le_max_right _ _).trans hX)
  have hX4 := hbud.scale_ge_four
  have hXpos : 0 < X := by linarith
  have hδ : 0 < X^(2/3 : ℝ) := Real.rpow_pos_of_pos hXpos _
  have hV : 0 < X^(5/16 : ℝ) := Real.rpow_pos_of_pos hXpos _
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  obtain ⟨hlo, hcount⟩ := hz X ((le_max_left _ _).trans hX) hX4
    hbud.log_ge_one hbud.split_ge_two hbud.split_le_scale
  let S := V3b X
  let A := S.filter (fun c => |c.val.1.im| ≤ X^(5/16 : ℝ))
  let R := S.filter (fun c => ¬ |c.val.1.im| ≤ X^(5/16 : ℝ))
  let K := C*(Real.log X)^14/(X^(5/16 : ℝ)*Real.sqrt (X^(5/16 : ℝ)))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hS : ∀ c ∈ S, |c.val.1.im| ≤ X := by
    intro c hc
    exact (V5l X c).mp hc
  have hlow : (∑ c ∈ A, X^(c.val.1.re-1)) ≤ C/(Real.log X)^4 :=
    hlo A (fun c hc => (mem_filter.mp hc).2)
  have hhigh : ∀ v : ℝ, X^(5/16 : ℝ) ≤ v →
      (∑ c ∈ R.filter (fun c => |c.val.1.im| ≤ v), X^(c.val.1.re-1)) ≤
        K*v*Real.sqrt v := by
    intro v hv
    exact weight_count_clamp R X (X^(5/16 : ℝ)) K v hV hbud.split_le_scale hK hv
      (fun c hc => hS c (mem_filter.mp hc).1) hcount
  have hpacket := smoothed_packet_of_weight_bounds S (fun c => c.val.1)
    X X h (X^(2/3 : ℝ)) (X^(5/16 : ℝ)) (C/(Real.log X)^4) K
    (by linarith) le_rfl (by linarith) hh hupper hδ hbud.smoothing_le_half hV hK
    (fun c _ => c.property.1.1) (fun c _ => c.property.1.2.1.le) hlow hhigh
  have hLowBudget : 2*(h : ℝ)*(C/(Real.log X)^4) ≤ (h : ℝ)*ε := by
    calc
      _ = (h : ℝ)*(2*C/(Real.log X)^4) := by ring
      _ ≤ (h : ℝ)*(ε) := mul_le_mul_of_nonneg_left hbud.low_budget hh
      _ = _ := by ring
  have hHighBudget : 576*X^2*K/(X^(2/3 : ℝ)*Real.sqrt (X^(5/16 : ℝ))) ≤
      (h : ℝ)*ε := by
    dsimp only [K]
    rw [high_coefficient_normalization C X (X^(5/16 : ℝ)) (X^(2/3 : ℝ)) hV hδ]
    exact hbud.high_budget.trans (mul_le_mul_of_nonneg_right hlower hε.le)
  have hPacketBudget :
      ‖V3q (fun u => ∑ c ∈ S, Ve u (h : ℝ) c.val.1)
        (X^(2/3 : ℝ)) X‖ ≤ (h : ℝ)*(2*ε) := by
    linarith
  have hres := hpoint X X (X^(2/3 : ℝ)) X h hX4
    ⟨le_rfl, by linarith⟩ hupper hbud.smoothing_ge_one hbud.smoothing_le_half
    (by linarith)
  have hResidualBudget :
      ‖V42 h X +
        V3q (fun u => ∑ c ∈ S, Ve u (h : ℝ) c.val.1)
          (X^(2/3 : ℝ)) X‖ ≤ (h : ℝ)*ε := by
    exact hres.trans (hbud.residual_budget.trans
      (mul_le_mul_of_nonneg_right hlower hε.le))
  have hnorm : ‖V42 h X‖ ≤
      ‖V42 h X +
        V3q (fun u => ∑ c ∈ S, Ve u (h : ℝ) c.val.1)
          (X^(2/3 : ℝ)) X‖ +
      ‖V3q (fun u => ∑ c ∈ S, Ve u (h : ℝ) c.val.1)
          (X^(2/3 : ℝ)) X‖ := by
    simpa only [add_sub_cancel_right] using
      norm_sub_le (V42 h X +
        V3q (fun u => ∑ c ∈ S, Ve u (h : ℝ) c.val.1)
          (X^(2/3 : ℝ)) X)
        (V3q (fun u => ∑ c ∈ S, Ve u (h : ℝ) c.val.1)
          (X^(2/3 : ℝ)) X)
  linarith only [hnorm, hPacketBudget, hResidualBudget, mul_nonneg hh hε.le]

theorem uniform_nat_window_tight :
    ∃ M : ℕ, ∀ x h : ℕ, M ≤ x →
      (x : ℝ)^(3/4 : ℝ) ≤ (h : ℝ) → h ≤ x →
      ‖V42 h (x : ℝ)‖ ≤ (h : ℝ)*(4*ε) := by
  obtain ⟨X₀, hX₀⟩ := tight_principal_window ε hε actual_zero_weight_bounds
  obtain ⟨M, hM⟩ := exists_nat_ge X₀
  refine ⟨M, ?_⟩
  intro x h hx hlower hupper
  exact hX₀ x (hM.trans (by exact_mod_cast hx)) h hlower (by exact_mod_cast hupper)

/-! ## From the smoothed window to `psi` -/

theorem tight_psi_window :
    ∃ M : ℕ, ∀ x h : ℕ, M ≤ x →
      (x : ℝ)^(3/4 : ℝ) ≤ (h : ℝ) → h ≤ x →
      |(Chebyshev.psi ((x : ℝ) + (h : ℝ)) - Chebyshev.psi (x : ℝ)) - (h : ℝ)| ≤
        (h : ℝ)*(4*ε) := by
  obtain ⟨M, hM⟩ := uniform_nat_window_tight ε hε
  refine ⟨M, fun x h hx hl hu => ?_⟩
  rw [← GoldbachR11WindowBridge.norm_actual_principal_window_eq_abs_psi]
  exact hM x h hx hl hu

/-! ## Prime logarithmic weight inside a window -/

/-- The prime-power defect is eventually below a `1 *(2*ε)` fraction of `x ^ (3 / 4)`. -/
theorem prime_power_eventual :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      Real.log 4 * Real.sqrt X + 2 * X ^ (1/3 : ℝ) * Real.log X ≤ X ^ (3/4 : ℝ) *(2*ε) := by
  have h1 := eventually_power_log_bound (1/2) (3/4) (Real.log 4) (ε) 0
    (by norm_num) hε
  have h2 := eventually_power_log_bound (1/3) (3/4) 2 (ε) 1
    (by norm_num) hε
  have he : ∀ᶠ X : ℝ in atTop,
      Real.log 4 * Real.sqrt X + 2 * X ^ (1/3 : ℝ) * Real.log X ≤
        X ^ (3/4 : ℝ) *(2*ε) := by
    filter_upwards [h1, h2] with X hA hB
    have hs : Real.sqrt X = X ^ (1/2 : ℝ) := Real.sqrt_eq_rpow X
    have hA' : Real.log 4 * X ^ (1/2 : ℝ) ≤ (ε : ℝ) * X ^ (3/4 : ℝ) := by
      simpa only [pow_zero, mul_one, one_mul] using hA.2
    have hB' : 2 * X ^ (1/3 : ℝ) * Real.log X ≤ (ε : ℝ) * X ^ (3/4 : ℝ) := by
      simpa only [pow_one] using hB.2
    rw [hs]
    linarith
  exact eventually_atTop.mp he

/-- Two-sided prime weight in a window of length `H` starting just after `a`. -/
theorem cell_two_sided (M : ℕ) (h2M : 2 ≤ M)
    (hwin : ∀ x h : ℕ, M ≤ x → (x : ℝ)^(3/4 : ℝ) ≤ (h : ℝ) → h ≤ x →
      |(Chebyshev.psi ((x : ℝ) + (h : ℝ)) - Chebyshev.psi (x : ℝ)) - (h : ℝ)| ≤
        (h : ℝ)*(4*ε))
    {a H : ℕ} (hM : M ≤ a) (hpow : (a : ℝ)^(3/4 : ℝ) ≤ (H : ℝ)) (hH : H ≤ a)
    {X : ℝ} (hsum : (a : ℝ) + (H : ℝ) ≤ X)
    (hpp : Real.log 4 * Real.sqrt X + 2 * X ^ (1/3 : ℝ) * Real.log X ≤
      X ^ (3/4 : ℝ) *(2*ε))
    (hXH : X ^ (3/4 : ℝ) ≤ (H : ℝ)) :
    |∑ p ∈ Finset.Ioc a (a + H), w p - (H : ℝ)| ≤ (H : ℝ) *(8*ε) := by
  have hb := hwin a H hM hpow hH
  rw [GoldbachPrimeBridge.psi_nat_add_sub] at hb
  have hB : Chebyshev.theta ((a : ℝ) + (H : ℝ)) - Chebyshev.theta (a : ℝ) =
      ∑ p ∈ Finset.Ioc a (a + H), w p := GoldbachDyadicBridge.theta_nat_add_sub a H
  have hup : ∑ p ∈ Finset.Ioc a (a + H), w p ≤
      ∑ n ∈ Finset.Ioc a (a + H), (ArithmeticFunction.vonMangoldt n : ℝ) :=
    Finset.sum_le_sum (fun p _ => w_le_mangoldt p)
  have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (h2M.trans hM)
  have hXpos : (0 : ℝ) ≤ X := by linarith
  have hE0 := (Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound
    (by linarith : (2 : ℝ) ≤ (a : ℝ) + (H : ℝ))).2
  have hsqrt : Real.sqrt ((a : ℝ) + (H : ℝ)) ≤ Real.sqrt X := Real.sqrt_le_sqrt hsum
  have hcube : ((a : ℝ) + (H : ℝ)) ^ (1/3 : ℝ) ≤ X ^ (1/3 : ℝ) :=
    Real.rpow_le_rpow (by linarith) hsum (by norm_num)
  have hlog : Real.log ((a : ℝ) + (H : ℝ)) ≤ Real.log X :=
    Real.log_le_log (by linarith) hsum
  have hE1 : Chebyshev.psi ((a : ℝ) + (H : ℝ)) - Chebyshev.theta ((a : ℝ) + (H : ℝ)) ≤
      Real.log 4 * Real.sqrt X + 2 * X ^ (1/3 : ℝ) * Real.log X := by
    calc
      _ ≤ Real.log 4 * Real.sqrt ((a : ℝ) + (H : ℝ)) +
            2 * ((a : ℝ) + (H : ℝ)) ^ (1/3 : ℝ) * Real.log ((a : ℝ) + (H : ℝ)) := hE0
      _ ≤ Real.log 4 * Real.sqrt X +
            2 * X ^ (1/3 : ℝ) * Real.log ((a : ℝ) + (H : ℝ)) := by
          have hlogpos : 0 ≤ Real.log ((a : ℝ) + (H : ℝ)) :=
            Real.log_nonneg (by linarith)
          have t1 := mul_le_mul_of_nonneg_left hsqrt
            (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))
          have t2 := mul_le_mul_of_nonneg_left hcube
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hlogpos)
          linarith
      _ ≤ Real.log 4 * Real.sqrt X + 2 * X ^ (1/3 : ℝ) * Real.log X := by
          have hrpow : 0 ≤ X ^ (1/3 : ℝ) := Real.rpow_nonneg hXpos _
          have t3 := mul_le_mul_of_nonneg_left hlog
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hrpow)
          linarith
  have hE : Chebyshev.psi ((a : ℝ) + (H : ℝ)) - Chebyshev.theta ((a : ℝ) + (H : ℝ)) ≤
      (H : ℝ) *(2*ε) := by
    calc
      _ ≤ Real.log 4 * Real.sqrt X + 2 * X ^ (1/3 : ℝ) * Real.log X := hE1
      _ ≤ X ^ (3/4 : ℝ) *(2*ε) := hpp
      _ ≤ (H : ℝ) *(2*ε) := mul_le_mul_of_nonneg_right hXH (by positivity)
  have hdef0 : (0 : ℝ) ≤ Chebyshev.psi (a : ℝ) - Chebyshev.theta (a : ℝ) :=
    sub_nonneg.mpr (Chebyshev.theta_le_psi _)
  have hrel : (∑ n ∈ Finset.Ioc a (a + H), (ArithmeticFunction.vonMangoldt n : ℝ)) =
      (∑ p ∈ Finset.Ioc a (a + H), w p) +
        ((Chebyshev.psi ((a : ℝ) + (H : ℝ)) - Chebyshev.theta ((a : ℝ) + (H : ℝ))) -
          (Chebyshev.psi (a : ℝ) - Chebyshev.theta (a : ℝ))) := by
    rw [← GoldbachPrimeBridge.psi_nat_add_sub]
    linarith
  have hlow : (H : ℝ) - (H : ℝ) *(8*ε) ≤ ∑ p ∈ Finset.Ioc a (a + H), w p := by
    have h1 := (abs_le.mp hb).1
    linarith
  have hhigh : ∑ p ∈ Finset.Ioc a (a + H), w p ≤ (H : ℝ) + (H : ℝ) *(8*ε) := by
    have h2 := (abs_le.mp hb).2
    linarith
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith
  · linarith





/-- Both true-prime cell means have relative error tending uniformly to zero. -/
theorem central_cells : ∃ K : ℕ, ∀ k ≥ K,
    let X := 2 ^ k
    let H := 2 ^ (k - k/4)
    let C := 2 ^ (k/4 - 3)
    ∀ j ∈ Finset.range C,
      |∑ t ∈ Finset.range H, w (X/2+j*H+t) - (H:ℝ)| ≤ (H:ℝ)*(8*ε) ∧
      |∑ t ∈ Finset.range H, w (X-(X/2+j*H+t)) - (H:ℝ)| ≤ (H:ℝ)*(8*ε) := by
  obtain ⟨M, hwin⟩ := tight_psi_window ε hε
  obtain ⟨X₀, hpp⟩ := prime_power_eventual ε hε
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge X₀
  let M' : ℕ := max M 2
  have h2M' : 2 ≤ M' := Nat.le_max_right _ _
  have hwin' : ∀ x h : ℕ, M' ≤ x → (x : ℝ)^(3/4 : ℝ) ≤ (h : ℝ) → h ≤ x →
      |(Chebyshev.psi ((x : ℝ) + (h : ℝ)) - Chebyshev.psi (x : ℝ)) - (h : ℝ)| ≤
        (h : ℝ)*(4*ε) := fun x h hx hl hu =>
    hwin x h ((Nat.le_max_left _ _).trans hx) hl hu
  refine ⟨max (M' + 20) K₀, ?_⟩
  intro k hk
  dsimp only
  intro j hj
  set X : ℕ := 2 ^ k
  set H : ℕ := 2 ^ (k - k / 4)
  set C : ℕ := 2 ^ (k / 4 - 3)
  have hkM : M' + 20 ≤ k := (Nat.le_max_left _ _).trans hk
  have hkK : K₀ ≤ k := (Nat.le_max_right _ _).trans hk
  have hk20 : 20 ≤ k := by omega
  have hjC : j < C := Finset.mem_range.mp hj
  have hk4 : 3 ≤ k / 4 := by omega
  change (|∑ x13 ∈ Finset.range H, w (X / 2 + j * H + x13) - (H : ℝ)| ≤ (H : ℝ) *(8*ε)) ∧
    (|∑ x13 ∈ Finset.range H, w (X - (X / 2 + j * H + x13)) - (H : ℝ)| ≤ (H : ℝ) *(8*ε))
  have hCH : C * H = 2 ^ (k - 3) := by
    dsimp [C, H]
    rw [← pow_add]
    congr 1
    omega
  have hXdef : X = 2 * 2 ^ (k - 1) := by
    dsimp [X]
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk1]
    rw [pow_succ']
  have hXhalf : X / 2 = 2 ^ (k - 1) := by
    rw [hXdef]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have hXeven : X = 2 * (X / 2) := by rw [hXhalf]; exact hXdef
  have h8H : 8 * H ≤ X := GoldbachDyadicBridge.eight_mul_length_le_dyadic k (by omega)
  have hk3 : 2 ^ (k - 1) = 4 * 2 ^ (k - 3) := by
    have hk1 : k - 1 = (k - 3) + 2 := by omega
    rw [hk1, pow_add]
    ring
  have hP1 : 1 ≤ 2 ^ (k - 3) := Nat.one_le_two_pow
  have hMP : M' < 2 ^ (k - 3) := by
    have hMlt : M' < 2 ^ M' := Nat.lt_two_pow_self
    calc M' < 2 ^ M' := hMlt
      _ ≤ 2 ^ (k - 3) := pow_le_pow_right' (by decide) (by omega)
  have hCHle : C * H ≤ X / 2 := by
    rw [hCH, hXhalf, hk3]
    omega
  have hjH : j * H ≤ C * H := Nat.mul_le_mul_right H (le_of_lt hjC)
  have hjHle : j * H ≤ X / 2 := le_trans hjH hCHle
  have hAH : j * H + H ≤ C * H := by
    have h1 : j * H + H = (j + 1) * H := by ring
    rw [h1]
    exact Nat.mul_le_mul_right H (by omega)
  have hAHle : j * H + H ≤ X / 2 := le_trans hAH hCHle
  have hH1 : 1 ≤ H := Nat.one_le_two_pow
  have hXpp : X₀ ≤ (X : ℝ) := by
    calc X₀ ≤ (K₀ : ℝ) := hK₀
      _ ≤ (k : ℝ) := by exact_mod_cast hkK
      _ ≤ (X : ℝ) := by exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self (n := k)))
  have hppX : Real.log 4 * Real.sqrt (X : ℝ) + 2 * (X : ℝ) ^ (1/3 : ℝ) *
      Real.log (X : ℝ) ≤ (X : ℝ) ^ (3/4 : ℝ) *(2*ε) := hpp _ hXpp
  have hXH : (X : ℝ) ^ (3/4 : ℝ) ≤ (H : ℝ) :=
    GoldbachDyadicBridge.rpow_three_quarters_le_of_cube_le_fourth X H
      (GoldbachDyadicBridge.dyadic_cube_le_length_fourth k)
  -- the forward cell
  have hx0 : 1 ≤ X / 2 + j * H := by omega
  have hx0le : X / 2 + j * H ≤ X := by omega
  have hS1 : (∑ x13 ∈ Finset.range H, w (X / 2 + j * H + x13))
      = ∑ p ∈ Finset.Ioc (X / 2 + j * H - 1) (X / 2 + j * H - 1 + H), w p :=
    (GoldbachDyadicBridge.sum_Ioc_pred_eq_range w (X / 2 + j * H) H hx0).symm
  have hM1 : M' ≤ X / 2 + j * H - 1 := by omega
  have hHle1 : H ≤ X / 2 + j * H - 1 := by omega
  have hpow1 : ((X / 2 + j * H - 1 : ℕ) : ℝ)^(3/4 : ℝ) ≤ (H : ℝ) :=
    GoldbachDyadicBridge.rpow_three_quarters_le_of_cube_le_fourth _ _
      ((pow_le_pow_left' (by omega : X / 2 + j * H - 1 ≤ X) 3).trans
        (GoldbachDyadicBridge.dyadic_cube_le_length_fourth k))
  have hsum1 : ((X / 2 + j * H - 1 : ℕ) : ℝ) + (H : ℝ) ≤ (X : ℝ) := by
    exact_mod_cast (by omega : X / 2 + j * H - 1 + H ≤ X)
  have hU1 : |∑ x13 ∈ Finset.range H, w (X / 2 + j * H + x13) - (H : ℝ)| ≤
      (H : ℝ) *(8*ε) := by
    rw [hS1]
    exact cell_two_sided ε hε M' h2M' hwin' hM1 hpow1 hHle1 hsum1 hppX hXH
  -- the reflected cell
  have hm : H ≤ X / 2 - j * H := by omega
  have hS2 : (∑ x13 ∈ Finset.range H, w (X - (X / 2 + j * H + x13)))
      = ∑ p ∈ Finset.Ioc (X / 2 - j * H - H + 1 - 1)
          (X / 2 - j * H - H + 1 - 1 + H), w p := by
    calc
      (∑ x13 ∈ Finset.range H, w (X - (X / 2 + j * H + x13)))
          = ∑ t ∈ Finset.range H, w (X / 2 - j * H - t) := by
            refine Finset.sum_congr rfl (fun t ht => ?_)
            have ht' : t < H := Finset.mem_range.mp ht
            have hAt : j * H + t ≤ X / 2 := by omega
            congr 1
            omega
      _ = ∑ s ∈ Finset.range H, w (X / 2 - j * H - H + 1 + s) := by
            rw [← Finset.sum_range_reflect (fun s => w (X / 2 - j * H - H + 1 + s)) H]
            refine Finset.sum_congr rfl (fun t ht => ?_)
            have ht' : t < H := Finset.mem_range.mp ht
            congr 1
            omega
      _ = ∑ p ∈ Finset.Ioc (X / 2 - j * H - H + 1 - 1)
            (X / 2 - j * H - H + 1 - 1 + H), w p :=
            (GoldbachDyadicBridge.sum_Ioc_pred_eq_range w
              (X / 2 - j * H - H + 1) H (by omega)).symm
  have hM2 : M' ≤ X / 2 - j * H - H + 1 - 1 := by omega
  have hHle2 : H ≤ X / 2 - j * H - H + 1 - 1 := by omega
  have hpow2 : ((X / 2 - j * H - H + 1 - 1 : ℕ) : ℝ)^(3/4 : ℝ) ≤ (H : ℝ) :=
    GoldbachDyadicBridge.rpow_three_quarters_le_of_cube_le_fourth _ _
      ((pow_le_pow_left' (by omega : X / 2 - j * H - H + 1 - 1 ≤ X) 3).trans
        (GoldbachDyadicBridge.dyadic_cube_le_length_fourth k))
  have hsum2 : ((X / 2 - j * H - H + 1 - 1 : ℕ) : ℝ) + (H : ℝ) ≤ (X : ℝ) := by
    exact_mod_cast (by omega : X / 2 - j * H - H + 1 - 1 + H ≤ X)
  have hU2 : |∑ x13 ∈ Finset.range H, w (X - (X / 2 + j * H + x13)) - (H : ℝ)| ≤
      (H : ℝ) *(8*ε) := by
    rw [hS2]
    exact cell_two_sided ε hε M' h2M' hwin' hM2 hpow2 hHle2 hsum2 hppX hXH
  exact ⟨hU1, hU2⟩

end CellEstimates

def N (k : ℕ) : ℕ := 2^k
def H (k : ℕ) : ℕ := 2^(k-k/4)
def B (k : ℕ) : ℕ := 2^(k/4-3)
def index (k j t : ℕ) : ℕ := N k/2+j*H k+t
noncomputable def forward (k j t : ℕ) : ℝ := primeWeight (index k j t)
noncomputable def reflected (k j t : ℕ) : ℝ := primeWeight (N k-index k j t)
noncomputable def base (k : ℕ) : ℝ :=
  baseline (B k) (H k) (forward k) (reflected k)

private theorem cells_size (k : ℕ) (hk : 12 ≤ k) : B k * H k * 8 = N k := by
  change 2^(k/4-3)*2^(k-k/4)*(2:ℕ)^3 = 2^k
  rw [← pow_add, ← pow_add]
  congr 1
  omega

private theorem product_estimate (A Q h δ : ℝ) (hh : 0 ≤ h) (hδ : 0 ≤ δ)
    (hδ' : δ ≤ 1) (ha : |A-h| ≤ δ*h) (hq : |Q-h| ≤ δ*h) :
    |A*Q-h^2| ≤ 3*δ*h^2 := by
  have hu : |Q| ≤ 2*h := by
    calc
      |Q| = |(Q-h)+h| := by ring_nf
      _ ≤ |Q-h|+|h| := abs_add_le _ _
      _ ≤ 2*h := by rw [abs_of_nonneg hh]; linarith only [hq, mul_le_mul_of_nonneg_right hδ' hh]
  calc
    _ = |(A-h)*Q + h*(Q-h)| := by ring_nf
    _ ≤ |(A-h)*Q| + |h*(Q-h)| := abs_add_le _ _
    _ ≤ δ*h*(2*h)+h*(δ*h) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hh]
      exact add_le_add (mul_le_mul ha hu (abs_nonneg _) (mul_nonneg hδ hh))
        (mul_le_mul_of_nonneg_left hq hh)
    _ = _ := by ring

/-- Limit of the exact product of masses used in the frozen OC-0105 expression. -/
theorem baseline_limit : Tendsto (fun k => base k / (N k : ℝ)) atTop (𝓝 (1/8)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := min ε 1
  have hd : 0 < δ := lt_min he (by norm_num)
  have hd1 : δ ≤ 1 := min_le_right _ _
  have hde : δ ≤ ε := min_le_left _ _
  obtain ⟨K, hK⟩ := central_cells (δ/8) (by positivity)
  filter_upwards [eventually_ge_atTop (max 12 K)] with k hk
  have hsize := cells_size k ((le_max_left _ _).trans hk)
  have hsizeR : (B k:ℝ) * (H k:ℝ) * 8 = (N k:ℝ) := by exact_mod_cast hsize
  have hp : 0 < (N k:ℝ) := by dsimp [N]; positivity
  have hh : 0 < (H k:ℝ) := by dsimp [H]; positivity
  let F := fun j => ∑ t ∈ range (H k), forward k j t
  let G := fun j => ∑ t ∈ range (H k), reflected k j t
  have hcell (j : ℕ) (hj : j ∈ range (B k)) :
      |F j * G j - (H k:ℝ)^2| ≤ 3*δ*(H k:ℝ)^2 := by
    have ⟨hf, hg⟩ := hK k ((le_max_right _ _).trans hk) j hj
    change |F j - (H k:ℝ)| ≤ (H k:ℝ)*(8*(δ/8)) at hf
    change |G j - (H k:ℝ)| ≤ (H k:ℝ)*(8*(δ/8)) at hg
    apply product_estimate _ _ _ _ hh.le hd.le hd1 <;> linarith only [hf, hg]
  have hsum := (abs_sum_le_sum_abs (fun j => F j * G j - (H k:ℝ)^2) (range (B k))).trans
    (sum_le_sum hcell)
  rw [sum_sub_distrib, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul] at hsum
  have heq : base k / (N k:ℝ) - 1/8 =
      ((∑ j ∈ range (B k), F j*G j) - (B k:ℝ)*(H k:ℝ)^2) / ((H k:ℝ)*(N k:ℝ)) := by
    change ((∑ j ∈ range (B k), F j*G j) / (H k:ℝ)) / (N k:ℝ) - 1/8 = _
    field_simp
    rw [← hsizeR]
    ring
  rw [Real.dist_eq, heq, abs_div, abs_of_pos (mul_pos hh hp), div_lt_iff₀ (mul_pos hh hp)]
  apply hsum.trans_lt
  rw [← hsizeR]
  have hB : 0 < (B k:ℝ) := by dsimp [B]; positivity
  have hmargin := mul_pos (show 0 < 8*ε-3*δ by linarith) (mul_pos hB (sq_pos_of_pos hh))
  linarith only [hmargin]

open ArithmeticFunction

/-- Positive-part logarithmic truncation of the Möbius divisor sum. -/
def weight (h : ℝ) (q : ℕ) : ℝ :=
  ∑ d ∈ q.divisors, (moebius d : ℝ) * max (h - Real.log d) 0

/-- At complementary logarithmic cutoffs the entire error is a signed
    divisor sum. At the square root it vanishes on odd-parity composites. -/
theorem complementary_cutoffs {q : ℕ} (hq : Squarefree q) (h1 : q ≠ 1) (h : ℝ) :
    vonMangoldt q = weight h q - (moebius q:ℝ) * weight (Real.log q-h) q := by
  have hq0 := hq.ne_zero
  have hμ : (∑ d ∈ q.divisors, (moebius d:ℝ)) = 0 := by
    rw [← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
        ArithmeticFunction.moebius_mul_coe_zeta]
    simp [h1]
  have total : (∑ d ∈ q.divisors, (moebius d:ℝ)*(h-Real.log d)) = vonMangoldt q := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hμ, zero_mul, zero_sub]
    have hl := sum_moebius_mul_log_eq (n := q)
    change (∑ d ∈ q.divisors, (moebius d:ℝ)*Real.log d) = -vonMangoldt q at hl
    rw [hl, neg_neg]
  rw [← total, weight, weight, ← Nat.sum_div_divisors q
      (fun d => (moebius d:ℝ)*max (Real.log q - h - Real.log d) 0), mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  have hdq := (Nat.mem_divisors.mp hd).1
  have hd0 := (Nat.pos_of_mem_divisors hd).ne'
  have hprod : q/d*d = q := Nat.div_mul_cancel hdq
  have hsq : Squarefree (q/d*d) := by rw [hprod]; exact hq
  have mm := isMultiplicative_moebius.map_mul_of_coprime (Nat.coprime_of_squarefree_mul hsq)
  rw [hprod] at mm
  have sq := moebius_sq_eq_one_of_squarefree hsq.of_mul_left
  have mu : (moebius q:ℝ)*(moebius (q/d):ℝ) = (moebius d:ℝ) := by
    exact_mod_cast (show moebius q * moebius (q/d) = moebius d by
      rw [mm]
      linear_combination moebius d * sq)
  rw [← mul_assoc, mu, Nat.cast_div hdq (by exact_mod_cast hd0),
      Real.log_div (by exact_mod_cast hq0) (by exact_mod_cast hd0),
      show Real.log q-h-(Real.log q-Real.log d) = -(h-Real.log d) by ring]
  rcases le_total (h-Real.log d) 0 with hle | hge
  · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
  · rw [max_eq_left hge, max_eq_right (by linarith)]; ring

def centre (q : ℕ) : ℝ := weight (Real.log q / 2) q

theorem centre_prime {q : ℕ} (hq : q.Prime) : centre q = primeWeight q / 2 := by
  have hn := Real.log_natCast_nonneg q
  have hne := hq.ne_one.symm
  simp [centre, weight, hq.divisors, hne, hq, primeWeight, moebius_apply_prime,
    max_eq_right (show Real.log q / 2 - Real.log q ≤ 0 by linarith),
    max_eq_left (show 0 ≤ Real.log q / 2 by linarith)]

theorem centre_odd_composite {q : ℕ} (sf : Squarefree q) (large : 1 < q)
    (composite : ¬q.Prime) (odd : Odd (cardFactors q)) : centre q = 0 := by
  have mu : moebius q = -1 := by rw [moebius_apply_of_squarefree sf, odd.neg_one_pow]
  have v : vonMangoldt q = 0 := vonMangoldt_eq_zero_iff.mpr
    (fun pp => composite (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨sf, pp⟩))
  have mid := complementary_cutoffs sf large.ne' (Real.log q / 2)
  rw [v, mu, show Real.log q - Real.log q / 2 = Real.log q / 2 by ring] at mid
  push_cast at mid
  unfold centre
  linarith

def squarefreeWeight (q : ℕ) : ℝ := if Squarefree q then centre q else 0

def evenWeight (q : ℕ) : ℝ :=
  if Squarefree q ∧ ¬q.Prime ∧ Even (cardFactors q) then centre q else 0

theorem partition {q : ℕ} (large : 1 < q) :
    squarefreeWeight q = primeWeight q / 2 + evenWeight q := by
  by_cases pr : q.Prime
  · simp [squarefreeWeight, evenWeight, pr, pr.squarefree, centre_prime pr]
  · have zero : primeWeight q = 0 := ite_eq_right pr
    by_cases sf : Squarefree q
    · by_cases ev : Even (cardFactors q)
      · simp [squarefreeWeight, evenWeight, sf, zero, pr, ev]
      · simp [squarefreeWeight, evenWeight, sf, zero, pr, ev,
          centre_odd_composite sf large pr (Nat.not_even_iff_odd.mp ev)]
    · simp [squarefreeWeight, evenWeight, sf, zero]

/-- Test a function on the reflected integers in the frozen cells, using the
actual prime weight on the forward side. -/
def mass (k : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (B k), ∑ t ∈ range (H k), forward k j t * f (N k - index k j t)

def moment (k : ℕ) : ℝ := mass k squarefreeWeight

def low (k : ℕ) : ℝ :=
  mass k (fun q => if cardFactors q < 200 then evenWeight q else 0)

def tail (k : ℕ) : ℝ :=
  mass k (fun q => if cardFactors q < 200 then 0 else max (evenWeight q) 0)

private theorem reflected_gt_one {k j t : ℕ} (hk : 12 ≤ k)
    (hj : j ∈ range (B k)) (ht : t ∈ range (H k)) : 1 < N k - index k j t := by
  have hsize := cells_size k hk
  have off : j * H k + t < B k * H k := calc
    _ < j * H k + H k := Nat.add_lt_add_left (mem_range.mp ht) _
    _ = (j + 1) * H k := by ring
    _ ≤ B k * H k := Nat.mul_le_mul_right _ (mem_range.mp hj)
  have large : 12 ≤ N k := hk.trans Nat.lt_two_pow_self.le
  unfold index
  omega

theorem moment_eq (k : ℕ) (hk : 12 ≤ k) :
    moment k = mass k primeWeight / 2 + mass k evenWeight := by
  unfold moment mass
  rw [sum_div]
  simp_rw [sum_div]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  rw [partition (reflected_gt_one hk hj ht)]
  ring

theorem moment_le (k : ℕ) (hk : 12 ≤ k) :
    moment k ≤ mass k primeWeight / 2 + low k + tail k := by
  rw [moment_eq k hk, add_assoc]
  apply add_le_add le_rfl
  unfold low tail mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro t ht
  let q := N k - index k j t
  have hp : 0 ≤ forward k j t := by unfold forward primeWeight; split_ifs <;> positivity
  change forward k j t * evenWeight q ≤
    forward k j t * (if cardFactors q < 200 then evenWeight q else 0) +
    forward k j t * (if cardFactors q < 200 then 0 else max (evenWeight q) 0)
  by_cases h : cardFactors q < 200
  · simp [h]
  · simp only [h, ite_false, mul_zero, zero_add]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hp

def differences (k : ℕ) : ℝ :=
  ∑ j ∈ range (B k), (∑ s ∈ range (H k), ∑ t ∈ range (H k),
    (forward k j s - forward k j t) * (reflected k j s - reflected k j t)) / (2 * (H k : ℝ))

theorem differences_eq (k : ℕ) : differences k = mass k primeWeight - base k := by
  have cov := Conjectures.Cuts.Taskefe3e130aa35ff5e27bf2ad1 k
  change differences k = ∑ j ∈ range (B k), ((∑ t ∈ range (H k),
    forward k j t * reflected k j t) - ((∑ t ∈ range (H k), forward k j t) *
      ∑ t ∈ range (H k), reflected k j t) / (H k : ℝ)) at cov
  rw [cov, sum_sub_distrib, ← sum_div]
  rfl

/-- The proposed finite-layer subproblem, in eventual-bound form. A strict
limsup bound below 0.110272 suffices for this hypothesis. -/
def LowEvenBudget : Prop := ∀ᶠ k : ℕ in atTop, low k ≤ (0.110272 : ℝ) * N k

def CentreMomentFloor : Prop := ∀ᶠ k : ℕ in atTop, (0.1650396 : ℝ) * N k ≤ moment k

def PositiveTailBudget : Prop := ∀ᶠ k : ℕ in atTop, tail k ≤ (0.000079978 : ℝ) * N k

/-- The analytic estimates are explicit hypotheses on the same dyadic target. -/
theorem differences_of_budgets {m l t b : ℝ}
    (hm : ∀ᶠ k : ℕ in atTop, m * N k ≤ moment k)
    (hl : ∀ᶠ k : ℕ in atTop, low k ≤ l * N k)
    (ht : ∀ᶠ k : ℕ in atTop, tail k ≤ t * N k)
    (hb : 1 / 8 < b) (margin : b - 1 / 64 ≤ 2 * (m - l - t)) :
    ∃ K : ℕ, ∀ k ≥ K, -(N k : ℝ) / 64 ≤ differences k := by
  apply eventually_atTop.mp
  filter_upwards [hm, hl, ht, baseline_limit.eventually (gt_mem_nhds hb),
    eventually_ge_atTop 12] with k hmk hlk htk hbk hk
  have hn : 0 < (N k : ℝ) := by unfold N; positivity
  have hb' := (div_lt_iff₀ hn).mp hbk
  have scale := mul_le_mul_of_nonneg_right margin hn.le
  rw [differences_eq]
  linarith only [hmk, hlk, htk, moment_le k hk, hb', scale]

/-- Conclusion transcribed verbatim from the OC-0105 task statement. -/
theorem oc105_of_finite_even_budget
    (hm : CentreMomentFloor) (hl : LowEvenBudget) (ht : PositiveTailBudget) :
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0;
    ∃ K : ℕ, ∀ k ≥ K, let n : ℕ := 2^k;
    let H : ℕ := 2^(k-k/4);
    let B : ℕ := 2^(k/4-3);
    let p := fun j t : ℕ => n/2+j*H+t;
    let a := fun j t : ℕ => w (p j t);
    let b := fun j t : ℕ => w (n-p j t);
    -(n:ℝ)/64 ≤ (∑ j ∈ Finset.range B, (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H, (a j s-a j t)*(b j s-b j t)) / (2*(H:ℝ)))
    := by
  change ∃ K : ℕ, ∀ k ≥ K, -(N k : ℝ) / 64 ≤ differences k
  exact differences_of_budgets (m := 0.1650396) (b := 0.1250001) hm hl ht (by norm_num) (by norm_num)

theorem relaxed_low_budget (hm : CentreMomentFloor)
    (hl : ∀ᶠ k : ℕ in atTop, low k ≤ (0.1102938 : ℝ) * N k)
    (ht : ∀ᶠ k : ℕ in atTop, tail k ≤ (0.000058214 : ℝ) * N k) :
    ∃ K : ℕ, ∀ k ≥ K, -(N k : ℝ) / 64 ≤ differences k :=
  differences_of_budgets (m := 0.1650396) (b := 0.1250001) hm hl ht (by norm_num) (by norm_num)

/-- Necessary prime-pair mass for an eventual proof of OC-0105. -/
theorem pair_floor_of_oc105
    (goal : ∃ K : ℕ, ∀ k ≥ K, -(N k : ℝ) / 64 ≤ differences k)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (7 / 64 - ε) * N k ≤ mass k primeWeight := by
  have close := baseline_limit.eventually
    (lt_mem_nhds (show (1 / 8 : ℝ) - ε < 1 / 8 by linarith))
  filter_upwards [close, eventually_atTop.mpr goal] with k hb hg
  have hn : 0 < (N k : ℝ) := by unfold N; positivity
  have hfloor := (lt_div_iff₀ hn).mp hb
  rw [differences_eq] at hg
  linarith only [hfloor, hg]

#print axioms baseline_limit
#print axioms partition
#print axioms moment_eq
#print axioms moment_le
#print axioms oc105_of_finite_even_budget
#print axioms relaxed_low_budget
#print axioms pair_floor_of_oc105

end OC105FiniteEvenBudget
