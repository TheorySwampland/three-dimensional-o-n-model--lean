module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Cap.Mass
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! In coordinates scaled by the square root of the cap parameter,
the whole family lies in one fixed compact ball. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open Real Set Metric
open QFTInfra.Foundation (Point radius)

variable {s : ℝ}

private theorem chord_origin (x : Point 2) :
    chord 0 x = radius x^2 / (1+radius x^2/4) := by
  have h0 : radius (0 : Point 2) = 0 := by simp [QFTInfra.Foundation.radius]
  norm_num [chord,Stress.Geometry.radius_neg,h0]

private theorem scaled_radius (hs : 0 ≤ s) (x : Point 2) :
    radius (sqrt s • x)^2 = s*radius x^2 := by
  rw [Stress.Geometry.radius_smul (sqrt_nonneg _),mul_pow,sq_sqrt hs]

theorem cap_scale (hs : 0 < s) (x : Point 2) :
    cap s 0 (sqrt s • x) =
      smoothTransition (1 - radius x^2 / (1+s*radius x^2/4)) := by
  rw [cap, chord_origin, scaled_radius hs.le]
  congr 1
  have h : 0 < 1 + s*radius x^2/4 := by positivity
  field_simp [hs.ne',h.ne']

theorem localWeight_scale (Δ : ℝ) (hs : 0 < s) (x : Point 2) :
    localWeight Δ s 0 (sqrt s • x) = (1+s*radius x^2/4)^(-(3-Δ)) *
      smoothTransition (1 - radius x^2 / (1+s*radius x^2/4)) := by
  simp only [localWeight, weight, Stress.Geometry.interaction_radius, scaled_radius hs.le, cap_scale hs]

theorem localWeight_scaled_support (Δ : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
    tsupport (fun x : Point 2 => localWeight Δ s 0 (sqrt s • x)) ⊆ closedBall 0 2 := by
  apply closure_minimal ?_ isClosed_closedBall
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  refine (Collision.norm_le_radius x).trans (le_of_not_gt fun he => hx ?_)
  have hsq : (4:ℝ) ≤ radius x^2 := calc
    _ = (2:ℝ)^2 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (show 2 < radius x from he).le 2
  have hm := mul_le_mul_of_nonneg_right hs.2 (sq_nonneg (radius x))
  have hp : 0 < 1+s*radius x^2/4 := by
    have h := hs.1
    positivity
  have hfrac : 1 ≤ radius x^2 / (1+s*radius x^2/4) :=
    (le_div_iff₀ hp).mpr (by linarith only [hm,hsq])
  change localWeight Δ s 0 (sqrt s • x) = 0
  rw [localWeight_scale Δ hs.1, smoothTransition.zero_of_nonpos (sub_nonpos.mpr hfrac), mul_zero]

theorem localWeight_support (Δ : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
    tsupport (localWeight Δ s 0) ⊆ closedBall 0 (2*sqrt s) := by
  apply closure_minimal ?_ isClosed_closedBall
  intro x hx
  let y : Point 2 := (sqrt s)⁻¹ • x
  have he : sqrt s • y = x := smul_inv_smul₀ (sqrt_pos.mpr hs.1).ne' x
  have hy : y ∈ tsupport (fun z : Point 2 => localWeight Δ s 0 (sqrt s • z)) :=
    subset_tsupport _ (by change localWeight Δ s 0 (sqrt s • y) ≠ 0; rwa [he])
  have hb := localWeight_scaled_support Δ hs hy
  rw [mem_closedBall,dist_zero_right] at hb ⊢
  rw [← he,norm_smul,Real.norm_of_nonneg (sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hb (sqrt_nonneg _)).trans_eq (mul_comm _ _)

theorem localWeight_compact (Δ : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
    HasCompactSupport (localWeight Δ s 0) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (localWeight_support Δ hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
