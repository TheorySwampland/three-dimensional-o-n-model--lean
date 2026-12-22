module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Angle.Count

/-! At a specified arrival compare the height to the linearization
at the center. For large separations the norm-one bound suffices.
This also makes the estimate independent of the diameter constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal

open Wave MeasureTheory Metric
open scoped InnerProductSpace

variable {F : Space → ℝ} {v : ℕ} {x y z : Space} {a : ℝ}

theorem tangent_estimate (h : Variation F v a) (ha : a ≤ 1)
    (hd : ‖y-x‖ ≤ 64 * (2:ℝ)^v) :
    fderiv ℝ F x (y-x) ≤ F y - F x + (1/(2:ℝ)^v * ‖y-x‖^2) * ‖fderiv ℝ F x‖ := by
  let A := fderiv ℝ F x
  let G := fun z => F z - A z
  have ht (z) (hz : z ∈ closedBall x ‖y-x‖) :
      ‖fderiv ℝ G z‖ ≤ (‖y-x‖ * ‖A‖) / (2:ℝ)^v := by
    rw [mem_closedBall,dist_eq_norm] at hz
    have hh := h.bound z x (hz.trans hd)
    change ‖fderiv ℝ (F - ⇑A) z‖ ≤ _
    rw [fderiv_sub (h.diff z) A.differentiableAt,A.fderiv,le_div_iff₀ (by positivity)]
    exact hh.trans (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (norm_nonneg _) ha).trans hz) (norm_nonneg _))
  have hg := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (h.diff z).sub A.differentiableAt) ht (mem_closedBall_self (norm_nonneg _))
    (by rw [mem_closedBall,dist_eq_norm])
  change ‖(F y-A y) - (F x-A x)‖ ≤ _ at hg
  rw [Real.norm_eq_abs] at hg
  have hh := (abs_le.mp hg).1
  rw [show ‖y-x‖ * ‖A‖ / (2:ℝ)^v * ‖y-x‖ = (1/(2:ℝ)^v * ‖y-x‖^2) * ‖A‖ by ring] at hh
  change A (y-x) ≤ _ + _ * ‖A‖
  rw [map_sub]
  linarith only [hh]

theorem normal_distance (A : Form) (v : Space) :
    ⟪(direction A : Space),v⟫_ℝ ≤ ‖v‖ := by
  simpa only [Angle.norm_direction,one_mul] using
    real_inner_le_norm (direction A : Space) v

theorem tangent (h : Variation F v a) (ha : a ≤ 1) {K A r : ℝ} (hr : 0 ≤ r)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hz : ‖z-y‖ ≤ K*r)
    (hF : F z ≤ F x + A*r*‖fderiv ℝ F x‖) :
    ⟪(direction (fderiv ℝ F x) : Space),y-x⟫_ℝ ≤ (A + 3*K)*r + (2/(2:ℝ)^v)*‖y-x‖^2 := by
  have h₁ := normal_distance (fderiv ℝ F x) (y-x)
  have hp : 0 < (2:ℝ)^v := by positivity
  by_cases hd : (2:ℝ)^v ≤ ‖y-x‖
  · have ht : ‖y-x‖ ≤ 2/(2:ℝ)^v * ‖y-x‖^2 := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_left hd (norm_nonneg (y-x)),sq_nonneg ‖y-x‖]
    exact h₁.trans (ht.trans (le_add_of_nonneg_left (by positivity)))
  by_cases hk : (2:ℝ)^v ≤ K*r
  · linarith only [h₁,hd,hk,mul_nonneg hA hr,mul_nonneg hK hr,
      show 0 ≤ 2/(2:ℝ)^v * ‖y-x‖^2 by positivity]
  have hu := (norm_sub_le_norm_sub_add_norm_sub z y x).trans (add_le_add hz le_rfl)
  have he := tangent_estimate h ha
    (by linarith only [hu,hd,hk,hp] : ‖z-x‖ ≤ 64*(2:ℝ)^v)
  have h₂ : ⟪(direction (fderiv ℝ F x) : Space),z-x⟫_ℝ ≤ A*r + 1/(2:ℝ)^v * ‖z-x‖^2 := by
    rw [direction_inner (h.pos x),div_le_iff₀ (h.pos x),add_mul]
    exact he.trans (add_le_add (by linarith only [hF]) le_rfl)
  have h₃ : 1/(2:ℝ)^v * ‖z-x‖^2 ≤ 2*K*r + 2/(2:ℝ)^v*‖y-x‖^2 := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,add_div' _ _ _ hp.ne',div_le_div_iff_of_pos_right hp]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hu 2,sq_nonneg (K*r-‖y-x‖),
      mul_le_mul_of_nonneg_left (le_of_not_ge hk) (mul_nonneg hK hr)]
  have he' := normal_distance (fderiv ℝ F x) (y-z)
  rw [norm_sub_rev] at he'
  rw [← sub_add_sub_cancel y z x,inner_add_right]
  rw [sub_add_sub_cancel]
  linarith only [h₂,h₃,he',hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal
end
