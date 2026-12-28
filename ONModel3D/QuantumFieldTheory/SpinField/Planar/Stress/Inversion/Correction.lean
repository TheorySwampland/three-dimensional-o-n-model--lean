module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Pair

/-! The errors in midpoint, orientation and relative width are all
exactly the square of the half-width times a function continuous at zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Inversion

open Filter Matrix Geometry ScalarStressKernel

variable {x u : Point 2} {h : ℝ}

def centerError (x u : Point 2) (h : ℝ) : Point 2 :=
  (product x u h ^ 2)⁻¹ •
    (((4 * (x ⬝ᵥ u) ^ 2 - radius x ^ 2 - h ^ 2) / radius x ^ 2) • x -
      (2 * (x ⬝ᵥ u)) • u)

def widthError (x u : Point 2) (h : ℝ) : ℝ :=
  (4 * (x ⬝ᵥ u) ^ 2 - 2 * radius x ^ 2 - h ^ 2) /
    (product x u h * (radius x ^ 2 + product x u h))

def orientError (x u : Point 2) (h : ℝ) : Point 2 :=
  widthError x u h • ((reflection x).mulVec u) + (product x u h)⁻¹ • u

theorem center_shift (hx : x ≠ 0) (hu : radius u = 1) (hp : 0 < product x u h) :
    center x u h - inversion x = h ^ 2 • centerError x u h := by
  have hr := radius_pos hx
  funext i
  simp only [center, inversion, centerError, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp
  rw [product_sq x hu]
  ring

theorem ratio_shift (hu : radius u = 1) (hp : 0 < product x u h) :
    radius x ^ 2 / product x u h - 1 = h ^ 2 * widthError x u h := by
  have ht : 0 < radius x ^ 2 + product x u h := by positivity
  rw [widthError]
  field_simp
  linear_combination -(product_sq x hu h)

theorem width_shift (hx : x ≠ 0) (hu : radius u = 1) (hp : 0 < product x u h) :
    width x u h = (h / radius x ^ 2) * (1 + h ^ 2 * widthError x u h) := by
  have hr := radius_pos hx
  rw [← ratio_shift hu hp, add_sub_cancel, width]
  field_simp

theorem orient_shift (hx : x ≠ 0) (hu : radius u = 1) (hp : 0 < product x u h) :
    orient x u h - (reflection x).mulVec u = h ^ 2 • orientError x u h := by
  have he : secant x u h = secant x u 0 + h ^ 2 • u := by
    rw [secant, secant, zero_pow (by decide : 2 ≠ 0), add_zero, add_smul]
    abel
  rw [orient, he, secant_zero hx, smul_add, smul_smul, orientError, smul_add, smul_smul,
    smul_smul,     ← ratio_shift hu hp]
  funext i
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  ring

theorem continuousAt_centerError (hx : x ≠ 0) (u : Point 2) :
    ContinuousAt (centerError x u) 0 := by
  have hr := radius_pos hx
  have hp : ContinuousAt (product x u) 0 := (continuous_product x u).continuousAt
  have h0 : 0 < product x u 0 := by rw [product_zero]; positivity
  unfold centerError
  fun_prop (disch := positivity)

theorem continuousAt_widthError (hx : x ≠ 0) (u : Point 2) :
    ContinuousAt (widthError x u) 0 := by
  have hr := radius_pos hx
  have hp : ContinuousAt (product x u) 0 := (continuous_product x u).continuousAt
  have h0 : 0 < product x u 0 := by rw [product_zero]; positivity
  unfold widthError
  fun_prop (disch := positivity)

theorem continuousAt_orientError (hx : x ≠ 0) (u : Point 2) :
    ContinuousAt (orientError x u) 0 := by
  have hr := radius_pos hx
  have hp : ContinuousAt (product x u) 0 := (continuous_product x u).continuousAt
  have h0 : 0 < product x u 0 := by rw [product_zero]; positivity
  have hw := continuousAt_widthError hx u
  unfold orientError
  fun_prop (disch := positivity)

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
