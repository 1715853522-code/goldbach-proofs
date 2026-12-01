import Mathlib

/-!
# KL-stable posterior negative correlation gain

Proves L-log-rank-kl-stable-posterior-gain using density reflection and
one-sided KL stability for centered finite matrices.
-/

private lemma kl_nonneg {k : ℕ} (μ u : Fin k → ℝ)
    (hμ : ∀ x, 0 < μ x) (hμ1 : ∑ x, μ x = 1)
    (hu : ∀ x, 0 ≤ u x) (hu1 : ∑ x, u x = 1) :
    0 ≤ ∑ x, u x * Real.log (u x / μ x) := by
  have hterm : ∀ x : Fin k, u x - μ x ≤ u x * Real.log (u x / μ x) := by
    intro x
    by_cases hux : u x = 0
    · rw [hux]
      simp
      linarith [hμ x]
    · have hux_pos : 0 < u x := lt_of_le_of_ne (hu x) (Ne.symm hux)
      have hlog : Real.log (μ x / u x) ≤ μ x / u x - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (hμ x) hux_pos)
      have hneg : Real.log (μ x / u x) = -Real.log (u x / μ x) := by
        rw [Real.log_div (hμ x).ne' hux_pos.ne', Real.log_div hux_pos.ne' (hμ x).ne']
        ring
      have h1 : 1 - μ x / u x ≤ Real.log (u x / μ x) := by linarith
      have h2 : u x * (1 - μ x / u x) ≤ u x * Real.log (u x / μ x) :=
        mul_le_mul_of_nonneg_left h1 hux_pos.le
      have h3 : u x * (1 - μ x / u x) = u x - μ x := by
        field_simp [hux_pos.ne']
      linarith
  calc (0 : ℝ) = (∑ x, u x) - (∑ x, μ x) := by rw [hu1, hμ1, sub_self]
    _ = ∑ x, (u x - μ x) := by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ x, u x * Real.log (u x / μ x) := Finset.sum_le_sum fun x _ => hterm x

private lemma kl_le_log_of_density_le {k : ℕ} (μ f : Fin k → ℝ) (C : ℝ)
    (hμ : ∀ x, 0 < μ x) (hf0 : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    (hsum : ∑ x, μ x * f x = 1) :
    (∑ x, (μ x * f x) * Real.log ((μ x * f x) / μ x)) ≤ Real.log C := by
  have hterm : ∀ x : Fin k,
      (μ x * f x) * Real.log ((μ x * f x) / μ x) ≤ (μ x * f x) * Real.log C := by
    intro x
    have hdiv : (μ x * f x) / μ x = f x := mul_div_cancel_left₀ (f x) (hμ x).ne'
    rw [hdiv]
    by_cases hfx : f x = 0
    · simp [hfx]
    · have hfx_pos : 0 < f x := lt_of_le_of_ne (hf0 x) (Ne.symm hfx)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hfx_pos (hfC x))
        (mul_nonneg (hμ x).le hfx_pos.le)
  calc ∑ x, (μ x * f x) * Real.log ((μ x * f x) / μ x)
      ≤ ∑ x, (μ x * f x) * Real.log C := Finset.sum_le_sum fun x _ => hterm x
    _ = (∑ x, μ x * f x) * Real.log C := (Finset.sum_mul _ _ _).symm
    _ = Real.log C := by rw [hsum, one_mul]

theorem Conjectures.LogRank.KlStablePosteriorGain :
    ∀ (m n : ℕ) (A : (Fin m) → (Fin n) → ℝ) (μ px u gx : (Fin m) → ℝ) (ν py v gy : (Fin n) → ℝ)
    (κ a M N D h d γ ξ : ℝ)
    (hμ : ∀ x, 0<μ x) (hν : ∀ y, 0<ν y) (hμ1 : ∑ x, μ x=1) (hν1 : ∑ y, ν y=1)
    (hu : ∀ x, 0≤u x) (hv : ∀ y, 0≤v y) (hu1 : ∑ x, u x=1) (hv1 : ∑ y, v y=1)
    (hgx : ∀ x, 0≤gx x ∧ gx x≤a*M) (hgy : ∀ y, 0≤gy y ∧ gy y≤a*N)
    (hgx1 : ∑ x, μ x*gx x=1) (hgy1 : ∑ y, ν y*gy y=1)
    (hκ : 0≤κ) (hM : 0<M) (hN : 0<N) (haM : 1<a*M) (haN : 1<a*N)
    (hDu : (∑ x, u x*Real.log (u x/μ x))≤D)
    (hDv : (∑ y, v y*Real.log (v y/ν y))≤D)
    (hrow : ∀ x, ∑ y, ν y*A x y=0) (hcol : ∀ y, ∑ x, μ x*A x y=0)
    (hstable : ∀ (u : (Fin m) → ℝ) (v : (Fin n) → ℝ), (∀ x, 0≤u x) → (∑ x, u x=1) →
      (∀ y, 0≤v y) → (∑ y, v y=1) →
      (∑ x, u x * ∑ y, v y * A x y)≤κ*((∑ x, u x*Real.log (u x/μ x))+(∑ y, v y*Real.log (v y/ν y))))
    (hmain : (∑ x, u x * ∑ y, v y * A x y)≤ -h)
    (hpx : ∀ x, px x-μ x=γ*(u x-μ x*gx x))
    (hpy : ∀ y, py y-ν y=ξ*(v y-ν y*gy y))
    (hγ : 3/(32*M)≤γ) (hξ : 3/(32*N)≤ξ) (hd : 0≤d)
    (herror : M*N*d+κ*(2+a*(M+N)*D+Real.log (a*M)+Real.log (a*N))≤h),
    (9/1024 : ℝ)*d≤ -(∑ x, (px x - μ x) * ∑ y, (py y - ν y) * A x y) := by
  intro m n A μ px u gx ν py v gy κ a M N D h d γ ξ
    hμ hν hμ1 hν1 hu hv hu1 hv1 hgx hgy hgx1 hgy1
    hκ hM hN haM haN hDu hDv hrow hcol hstable hmain hpx hpy hγ hξ hd herror
  let qx : Fin m → ℝ := fun x => μ x * gx x
  let qy : Fin n → ℝ := fun y => ν y * gy y
  have hqx_nn : ∀ x, 0 ≤ qx x := fun x => mul_nonneg (hμ x).le (hgx x).1
  have hqy_nn : ∀ y, 0 ≤ qy y := fun y => mul_nonneg (hν y).le (hgy y).1
  have hqx1 : ∑ x, qx x = 1 := hgx1
  have hqy1 : ∑ y, qy y = 1 := hgy1
  have hD_nn : 0 ≤ D := le_trans (kl_nonneg μ u hμ hμ1 hu hu1) hDu
  have haM_pos : 0 < a * M := by linarith
  have haN_pos : 0 < a * N := by linarith
  have haM1_pos : 0 < a * M - 1 := by linarith
  have haN1_pos : 0 < a * N - 1 := by linarith
  -- Term 1: compensating mean <qx, A qy>
  have hKL_qx : (∑ x, qx x * Real.log (qx x / μ x)) ≤ Real.log (a * M) :=
    kl_le_log_of_density_le μ gx (a * M) hμ (fun x => (hgx x).1) (fun x => (hgx x).2) hgx1
  have hKL_qy : (∑ y, qy y * Real.log (qy y / ν y)) ≤ Real.log (a * N) :=
    kl_le_log_of_density_le ν gy (a * N) hν (fun y => (hgy y).1) (fun y => (hgy y).2) hgy1
  have hcomp : (∑ x, qx x * ∑ y, qy y * A x y) ≤ κ * (Real.log (a * M) + Real.log (a * N)) :=
    (hstable qx qy hqx_nn hqx1 hqy_nn hqy1).trans
      (mul_le_mul_of_nonneg_left (add_le_add hKL_qx hKL_qy) hκ)
  -- Term 2: cross mean -<u, A qy> via density reflection ry
  let fy : Fin n → ℝ := fun y => (a * N - gy y) / (a * N - 1)
  let ry : Fin n → ℝ := fun y => ν y * fy y
  have hfy0 : ∀ y, 0 ≤ fy y := fun y => div_nonneg (by linarith [(hgy y).2]) haN1_pos.le
  have hfyC : ∀ y, fy y ≤ (a * N) / (a * N - 1) := fun y =>
    div_le_div_of_nonneg_right (by linarith [(hgy y).1]) haN1_pos.le
  have hry_nn : ∀ y, 0 ≤ ry y := fun y => mul_nonneg (hν y).le (hfy0 y)
  have hry1 : ∑ y, ry y = 1 := by
    have hsplit : ∀ y : Fin n, ry y = (a * N / (a * N - 1)) * ν y - (1 / (a * N - 1)) * (ν y * gy y) := by
      intro y
      dsimp only [ry, fy]
      ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hν1, hgy1]
    field_simp [haN1_pos.ne']
  have hKL_ry : (∑ y, ry y * Real.log (ry y / ν y)) ≤ 1 / (a * N - 1) := by
    have h1 := kl_le_log_of_density_le ν fy ((a * N) / (a * N - 1)) hν hfy0 hfyC hry1
    have h2 : Real.log ((a * N) / (a * N - 1)) ≤ (a * N) / (a * N - 1) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos haN_pos haN1_pos)
    have h3 : (a * N) / (a * N - 1) - 1 = 1 / (a * N - 1) := by
      field_simp [haN1_pos.ne']
      ring
    linarith
  have hcross_y_id : (a * N - 1) * (∑ x, u x * ∑ y, ry y * A x y) =
      -(∑ x, u x * ∑ y, qy y * A x y) := by
    have hinner : ∀ x : Fin m, (a * N - 1) * (∑ y, ry y * A x y) = -(∑ y, qy y * A x y) := by
      intro x
      rw [Finset.mul_sum]
      have hterm : ∀ y : Fin n, (a * N - 1) * (ry y * A x y) =
          (a * N) * (ν y * A x y) - qy y * A x y := by
        intro y
        dsimp only [ry, fy, qy]
        field_simp [haN1_pos.ne']
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hrow x]
      ring
    calc (a * N - 1) * (∑ x, u x * ∑ y, ry y * A x y)
        = ∑ x, u x * ((a * N - 1) * (∑ y, ry y * A x y)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring
      _ = ∑ x, u x * -(∑ y, qy y * A x y) := by simp_rw [hinner]
      _ = -(∑ x, u x * ∑ y, qy y * A x y) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro x _
          ring
  have hcross_y : -(∑ x, u x * ∑ y, qy y * A x y) ≤ κ * (a * N * D + 1) := by
    rw [← hcross_y_id]
    have hst := hstable u ry hu hu1 hry_nn hry1
    have h1 : (a * N - 1) * (∑ x, u x * ∑ y, ry y * A x y) ≤
        (a * N - 1) * (κ * (D + 1 / (a * N - 1))) := by
      apply mul_le_mul_of_nonneg_left _ haN1_pos.le
      exact hst.trans (mul_le_mul_of_nonneg_left (add_le_add hDu hKL_ry) hκ)
    have h2 : (a * N - 1) * (κ * (D + 1 / (a * N - 1))) = κ * ((a * N - 1) * D + 1) := by
      field_simp [haN1_pos.ne']
    have h3 : κ * ((a * N - 1) * D + 1) ≤ κ * (a * N * D + 1) := by
      apply mul_le_mul_of_nonneg_left _ hκ
      linarith
    linarith
  -- Term 3: cross mean -<qx, A v> via density reflection rx
  let fx : Fin m → ℝ := fun x => (a * M - gx x) / (a * M - 1)
  let rx : Fin m → ℝ := fun x => μ x * fx x
  have hfx0 : ∀ x, 0 ≤ fx x := fun x => div_nonneg (by linarith [(hgx x).2]) haM1_pos.le
  have hfxC : ∀ x, fx x ≤ (a * M) / (a * M - 1) := fun x =>
    div_le_div_of_nonneg_right (by linarith [(hgx x).1]) haM1_pos.le
  have hrx_nn : ∀ x, 0 ≤ rx x := fun x => mul_nonneg (hμ x).le (hfx0 x)
  have hrx1 : ∑ x, rx x = 1 := by
    have hsplit : ∀ x : Fin m, rx x = (a * M / (a * M - 1)) * μ x - (1 / (a * M - 1)) * (μ x * gx x) := by
      intro x
      dsimp only [rx, fx]
      ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hμ1, hgx1]
    field_simp [haM1_pos.ne']
  have hKL_rx : (∑ x, rx x * Real.log (rx x / μ x)) ≤ 1 / (a * M - 1) := by
    have h1 := kl_le_log_of_density_le μ fx ((a * M) / (a * M - 1)) hμ hfx0 hfxC hrx1
    have h2 : Real.log ((a * M) / (a * M - 1)) ≤ (a * M) / (a * M - 1) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos haM_pos haM1_pos)
    have h3 : (a * M) / (a * M - 1) - 1 = 1 / (a * M - 1) := by
      field_simp [haM1_pos.ne']
      ring
    linarith
  have hcross_x_id : (a * M - 1) * (∑ x, rx x * ∑ y, v y * A x y) =
      -(∑ x, qx x * ∑ y, v y * A x y) := by
    have hswap1 : (∑ x, rx x * ∑ y, v y * A x y) = ∑ y, v y * ∑ x, rx x * A x y := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro x _
      ring
    have hswap2 : (∑ x, qx x * ∑ y, v y * A x y) = ∑ y, v y * ∑ x, qx x * A x y := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [hswap1, hswap2]
    have hinner : ∀ y : Fin n, (a * M - 1) * (∑ x, rx x * A x y) = -(∑ x, qx x * A x y) := by
      intro y
      rw [Finset.mul_sum]
      have hterm : ∀ x : Fin m, (a * M - 1) * (rx x * A x y) =
          (a * M) * (μ x * A x y) - qx x * A x y := by
        intro x
        dsimp only [rx, fx, qx]
        field_simp [haM1_pos.ne']
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hcol y]
      ring
    calc (a * M - 1) * (∑ y, v y * ∑ x, rx x * A x y)
        = ∑ y, v y * ((a * M - 1) * (∑ x, rx x * A x y)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y _
          ring
      _ = ∑ y, v y * -(∑ x, qx x * A x y) := by simp_rw [hinner]
      _ = -(∑ y, v y * ∑ x, qx x * A x y) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro y _
          ring
  have hcross_x : -(∑ x, qx x * ∑ y, v y * A x y) ≤ κ * (a * M * D + 1) := by
    rw [← hcross_x_id]
    have hst := hstable rx v hrx_nn hrx1 hv hv1
    have h1 : (a * M - 1) * (∑ x, rx x * ∑ y, v y * A x y) ≤
        (a * M - 1) * (κ * (1 / (a * M - 1) + D)) := by
      apply mul_le_mul_of_nonneg_left _ haM1_pos.le
      exact hst.trans (mul_le_mul_of_nonneg_left (add_le_add hKL_rx hDv) hκ)
    have h2 : (a * M - 1) * (κ * (1 / (a * M - 1) + D)) = κ * ((a * M - 1) * D + 1) := by
      field_simp [haM1_pos.ne']
      ring
    have h3 : κ * ((a * M - 1) * D + 1) ≤ κ * (a * M * D + 1) := by
      apply mul_le_mul_of_nonneg_left _ hκ
      linarith
    linarith
  -- Bilinear expansion of posterior difference correlation
  have hexpand : (∑ x, (px x - μ x) * ∑ y, (py y - ν y) * A x y) =
      (γ * ξ) * ((∑ x, u x * ∑ y, v y * A x y) -
        (∑ x, u x * ∑ y, qy y * A x y) -
        (∑ x, qx x * ∑ y, v y * A x y) +
        (∑ x, qx x * ∑ y, qy y * A x y)) := by
    have hinner : ∀ x : Fin m,
        ∑ y, (py y - ν y) * A x y = ξ * ((∑ y, v y * A x y) - (∑ y, qy y * A x y)) := by
      intro x
      simp_rw [hpy]
      have hterm : ∀ y : Fin n, ξ * (v y - ν y * gy y) * A x y =
          ξ * (v y * A x y - qy y * A x y) := by
        intro y
        dsimp only [qy]
        ring
      simp_rw [hterm]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    simp_rw [hpx, hinner]
    have houter : ∀ x : Fin m,
        γ * (u x - μ x * gx x) * (ξ * ((∑ y, v y * A x y) - (∑ y, qy y * A x y))) =
        (γ * ξ) * (u x * (∑ y, v y * A x y) - u x * (∑ y, qy y * A x y) -
          qx x * (∑ y, v y * A x y) + qx x * (∑ y, qy y * A x y)) := by
      intro x
      dsimp only [qx]
      ring
    simp_rw [houter]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  -- Combine all four bounds
  have hsum_le : (∑ x, u x * ∑ y, v y * A x y) -
      (∑ x, u x * ∑ y, qy y * A x y) -
      (∑ x, qx x * ∑ y, v y * A x y) +
      (∑ x, qx x * ∑ y, qy y * A x y) ≤ -(M * N * d) := by
    have halg : κ * (a * N * D + 1) + κ * (a * M * D + 1) +
        κ * (Real.log (a * M) + Real.log (a * N)) =
        κ * (2 + a * (M + N) * D + Real.log (a * M) + Real.log (a * N)) := by ring
    linarith
  have hneg_ge : M * N * d ≤ -((∑ x, u x * ∑ y, v y * A x y) -
      (∑ x, u x * ∑ y, qy y * A x y) -
      (∑ x, qx x * ∑ y, v y * A x y) +
      (∑ x, qx x * ∑ y, qy y * A x y)) := by linarith
  have hγ_pos : 0 < 3 / (32 * M) := by positivity
  have hξ_pos : 0 < 3 / (32 * N) := by positivity
  have hγξ_ge : (9 / 1024 : ℝ) / (M * N) ≤ γ * ξ := by
    have hmul : (3 / (32 * M)) * (3 / (32 * N)) ≤ γ * ξ :=
      mul_le_mul hγ hξ hξ_pos.le (le_trans hγ_pos.le hγ)
    have hcoeff : (3 / (32 * M)) * (3 / (32 * N)) = (9 / 1024 : ℝ) / (M * N) := by
      field_simp [hM.ne', hN.ne']
      ring
    linarith
  have hMNd_nn : 0 ≤ M * N * d := by positivity
  rw [hexpand]
  have hgoal1 : ((9 / 1024 : ℝ) / (M * N)) * (M * N * d) ≤
      (γ * ξ) * -((∑ x, u x * ∑ y, v y * A x y) -
        (∑ x, u x * ∑ y, qy y * A x y) -
        (∑ x, qx x * ∑ y, v y * A x y) +
        (∑ x, qx x * ∑ y, qy y * A x y)) :=
    mul_le_mul hγξ_ge hneg_ge hMNd_nn (le_trans (by positivity) hγξ_ge)
  have hcancel : ((9 / 1024 : ℝ) / (M * N)) * (M * N * d) = (9 / 1024 : ℝ) * d := by
    field_simp [hM.ne', hN.ne']
  linarith
