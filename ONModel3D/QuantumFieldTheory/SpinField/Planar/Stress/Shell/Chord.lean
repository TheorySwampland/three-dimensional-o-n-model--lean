module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Expansion.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
public import UniqueCFT.Conformal.LowOrderInversion

/-!
# A plane reflection followed by unit inversion

The plane has height two. Its reflection sends the half-radius ball
outside the radius-two sphere, so inversion maps it strictly into the
same half-radius ball. The exact chord length will cancel the two
magnetic transformation factors.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction Stress.Geometry QFTInfra.CFT Insertion.Radial
open QFTInfra.Field.CorrelationFunction


namespace Plane

theorem as_frame (x : Point 2) :
    plane 2 x = (Matrix.diagonal ![(1 : ℝ), 1, -1]).mulVec x + (4 : ℝ) • axis 2 := by
  funext i
  fin_cases i <;> norm_num [plane, Matrix.mulVec_diagonal, axis]
  ring

theorem orthogonal :
    (Matrix.diagonal ![(1 : ℝ), 1, -1]).transpose * Matrix.diagonal ![(1 : ℝ), 1, -1] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_mul_diagonal]

theorem distance (x y : Point 2) : radius (plane 2 x - plane 2 y) = radius (x - y) := by
  rw [as_frame, as_frame, add_sub_add_right_eq_sub, ← Matrix.mulVec_sub, radius_mulVec orthogonal]

theorem radius_sub (x y : Point 2) : radius x ≤ radius (x - y) + radius y := by
  simp only [← interaction_radius, Scaling.Collision.radius_eq_length, Harmonic.Magnetic.length,
    WithLp.toLp_sub]
  exact norm_le_norm_sub_add _ _

theorem far {x : Point 2} (hx : radius x ≤ 1 / 2) : 2 ≤ radius (plane 2 x) := by
  have hz : radius (plane 2 0) = 4 := by
    rw [as_frame, Matrix.mulVec_zero, zero_add, radius_smul (by norm_num : (0 : ℝ) ≤ 4)]
    simp [radius, axis, Pi.single_apply]
  have h := radius_sub (plane 2 0) (plane 2 x)
  rw [hz, distance, zero_sub, radius_neg] at h
  linarith

theorem far_ne {x : Point 2} (hx : radius x ≤ 1 / 2) : plane 2 x ≠ 0 := by
  intro h
  have := far hx
  rw [h] at this
  norm_num [radius] at this

def step (x : Point 2) : Point 2 := inversion (plane 2 x)

theorem step_injective : Function.Injective step :=
  inv_injective.comp (plane_involutive 2).injective

theorem step_ne {x : Point 2} (hx : radius x ≤ 1 / 2) : step x ≠ 0 :=
  inv_ne (far_ne hx)

theorem step_inside {x : Point 2} (hx : radius x ≤ 1 / 2) : radius (step x) ≤ 1 / 2 := by
  rw [step, inv_radius (far_ne hx), one_div]
  exact inv_anti₀ zero_lt_two (far hx)

theorem chord {x y : Point 2} (hx : radius x ≤ 1 / 2) (hy : radius y ≤ 1 / 2) :
    radius (step x - step y) =
      radius (x - y) * (radius (step x) * radius (step y)) := by
  have he : radius (step x - step y) = radius (plane 2 x - plane 2 y) /
      (radius (plane 2 x) * radius (plane 2 y)) :=
    UniqueCFT.radius_sub_inversion (far_ne hx) (far_ne hy)
  rw [he, distance, step, step, inv_radius (far_ne hx), inv_radius (far_ne hy),
    div_eq_mul_inv, mul_inv]

end Plane

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
