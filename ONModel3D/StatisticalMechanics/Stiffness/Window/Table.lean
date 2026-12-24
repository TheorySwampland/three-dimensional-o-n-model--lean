module

public import ONModel3D.StatisticalMechanics.Stiffness.Window.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Integration

/-! The gain of one periodic table at small rotations is at most its averaged
curvature and prediction on cubes of a fixed size, up to the surface and collar
terms of the cubes, continuity/pressure-stiffness.md, (3)–(5). The cube size,
the collar and the table are fixed before the rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Window

open Filter PhaseDiagram LeeYang
open FixedCenter.Large (Covering torusGain descend)
open FixedCenter.Large.Angle (cubeForm cubeTable lift reading refer continuous_reading
  refer_reading_form_le gain_le_average_of_window ratioPositive)

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {m d r : ℕ}

/-- The averaged curvature and prediction of a table with period `r`. -/
def tableForm (N : ℕ+) {i j : Fin N} (β : ℝ) (h : i ≠ j) (m d r : ℕ) [NeZero r] (hd : 1 ≤ d)
    (a : Site × Fin 3 → ℝ) : ℝ :=
  ((r:ℝ)^3)⁻¹ * ∑ θ : Fin 3 → ZMod r, cubeForm N β h m d hd a (lift r θ)

/-- The averaged reference mean of the readings with a large truncation. -/
theorem average_reading_le (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) (h : i ≠ j)
    [NeZero r] (hm : 0 < m) (hd : 1 ≤ d) (hdm : d ≤ m) {a : Site × Fin 3 → ℝ}
    (ha : ∀ e, |a e| ≤ 1) {Λ : ℝ} (hΛ : 0 < Λ) :
    ((m:ℝ)^3)⁻¹ * (((r:ℝ)^3)⁻¹ * ∑ θ : Fin 3 → ZMod r,
      refer N β m (reading β h m Λ (cubeTable a m (lift r θ)))) ≤
      tableForm N β h m d r hd a + (33 * β * Real.sqrt (d / m) + 432 * β^2 * m^3 / Λ) := by
  have hr : (0:ℝ) < (r:ℝ)^3 := by
    have : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
    positivity
  have hcard : (Fintype.card (Fin 3 → ZMod r) : ℝ) = (r:ℝ)^3 := by simp [ZMod.card]
  have hs := Finset.sum_le_sum fun θ (_ : θ ∈ (Finset.univ : Finset (Fin 3 → ZMod r))) =>
    refer_reading_form_le (N := N) hβ hz h hm hd hdm ha hΛ (lift r θ)
  simp only [add_assoc] at hs
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hcard] at hs
  have h1 := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hr.le)
  rw [mul_add, inv_mul_cancel_left₀ hr.ne'] at h1
  rw [mul_left_comm]
  exact h1

/-- The gain of a fixed table for all small rotations, on every covering. -/
theorem exists_table_gain (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) (h : i ≠ j)
    [NeZero r] (hm : 2 ≤ m) (hd : 1 ≤ d) (hdm : d ≤ m) {a : Site × Fin 3 → ℝ}
    (ha : ∀ e, |a e| ≤ 1) (hr : FixedCenter.Large.Angle.Periodic r a) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t, 0 < t → t ≤ t₀ → ∀ c : Covering, ∀ᶠ n in atTop,
      torusGain (N := N) β (c.map n) i j (fun e => t * descend (c.map n) a e) ≤
        t^2 / 2 * Fintype.card (c.Cell n) * (tableForm N β h m d r hd a +
          (72 * β / m + 33 * β * Real.sqrt (d / m) + ε)) := by
  have hm0 : 0 < m := by omega
  have hmr : (0:ℝ) < m := Nat.cast_pos.mpr hm0
  let Λ : ℝ := 1728 * β^2 * m^3 / ε
  have hΛ : 0 < Λ := by positivity
  obtain ⟨s₀, hs₀, hw⟩ := exists_window_covering hβ hz
    (Y := fun θ : Fin 3 → ZMod r => reading (N := N) β h m Λ (cubeTable a m (lift r θ)))
    (fun _ => continuous_reading β h m Λ _) (show 0 < ε / 4 by positivity)
  let B : ℝ := 36 * ((β + 1) * m^3) + 237600 * (β + 1)^3 * m^6 / ε
  have hB : 0 < B := by positivity
  refine ⟨min (min s₀ 1) B⁻¹, lt_min (lt_min hs₀ one_pos) (inv_pos.mpr hB), fun t h0 ht c => ?_⟩
  have t1 : t ≤ 1 := ht.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ts : t ≤ s₀ := ht.trans ((min_le_left _ _).trans (min_le_left _ _))
  have tB : t * B ≤ 1 := (le_inv_mul_iff₀ hB).mp (by
    rw [mul_one]; exact ht.trans (min_le_right _ _)) |>.trans_eq' (mul_comm _ _)
  have b1 : 36 * (t * ((β + 1) * m^3)) ≤ 1 := by
    refine le_trans ?_ tB
    have : 0 ≤ t * (237600 * (β + 1)^3 * m^6 / ε) := by positivity
    simp only [B, mul_add]
    linarith
  have b2 : 59400 * (β + 1)^3 * t * m^6 ≤ ε / 4 := by
    have h1 : t * (237600 * (β + 1)^3 * m^6 / ε) ≤ 1 := by
      refine le_trans ?_ tB
      have : 0 ≤ t * (36 * ((β + 1) * m^3)) := by positivity
      simp only [B, mul_add]
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hε.le
    have h3 : t * (237600 * (β + 1)^3 * m^6 / ε) * ε = 4 * (59400 * (β + 1)^3 * t * m^6) := by
      field_simp
      ring
    linarith
  have ht2 : t^2 / 2 ≤ s₀ := by nlinarith
  have hmain := gain_le_average_of_window h hβ hz (ratioPositive hβ.le h) hm ha hr c h0 b1
    (Λ := Λ) (W := t^2 / 2 * (ε / 4)) (fun η hη => (hw _ (by positivity) ht2 c).mono
      fun n hn P τ _ => (hn P τ).trans (add_le_add_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right hη.le) (Nat.cast_nonneg _)) _))
    (show 0 < t^2 / 2 * (ε / 4) by positivity)
  have hform := average_reading_le (r := r) hβ hz h hm0 hd hdm ha hΛ
  have hL : 432 * β^2 * m^3 / Λ = ε / 4 := by
    simp only [Λ]
    field_simp
    norm_num
  rw [hL] at hform
  filter_upwards [hmain] with n hn
  refine hn.trans ?_
  rw [mul_comm (t^2/2) (Fintype.card (c.Cell n) : ℝ), mul_assoc (Fintype.card (c.Cell n) : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have e1 := mul_le_mul_of_nonneg_left hform (show 0 ≤ t^2 / 2 by positivity)
  have e2 := mul_le_mul_of_nonneg_left b2 (show 0 ≤ t^2 / 2 by positivity)
  have e3 : 36 * β * t^2 / m = t^2 / 2 * (72 * β / m) := by ring
  have e4 : 29700 * (β + 1)^3 * t^3 * m^6 = t^2 / 2 * (59400 * (β + 1)^3 * t * m^6) := by ring
  rw [e3, e4, mul_assoc (t^2/2)]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Window
end
