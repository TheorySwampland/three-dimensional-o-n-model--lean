module

public import ONModel3D.StatisticalMechanics.Cylinder.Chart.Derivative
public import ONModel3D.StatisticalMechanics.Cylinder.Chart.Integral
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic

/-! Local density of surface measure in the ordered rotation coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart

open MeasureTheory Set Filter Rotor
open scoped Pointwise ENNReal Topology

variable {N L : ℕ+}

open Direction FixedCenter.Large.Radial

def weight (u : Field N) : ℝ :=
  |(fderiv ℝ projected u).det| * height (projected u) ^ N.val

theorem weight_nonneg (u : Field N) : 0 ≤ weight u :=
  mul_nonneg (abs_nonneg _) (pow_nonneg (height_pos _).le _)

theorem weight_zero (N : ℕ+) : weight (0 : Field N) = 1 := by
  rw [weight, (projected_deriv N).fderiv, projected_zero, height_zero]
  simp [ContinuousLinearMap.det]

theorem continuousAt_weight (N : ℕ+) : ContinuousAt (weight (N := N)) 0 := by
  have hc := projected_smooth_zero N
  exact (ContinuousLinearMap.continuous_det.continuousAt.comp
    (hc.continuousAt_fderiv one_ne_zero)).abs.mul
      (((continuous_height N).continuousAt.comp hc.continuousAt).pow _)

theorem point_as_ray {a : Field N} (ha : point 1 a ∈ upper N) :
    point 1 a = ray (projected a) := (ray_ratio ha).symm

theorem image_as_ray {A : Set (Field N)} (hu : MapsTo (point 1) A (upper N)) :
    point 1 '' A = ray '' (projected '' A) := by
  rw [image_image]
  exact image_congr fun a ha => point_as_ray (hu ha)

theorem integral_point {A : Set (Field N)} (ha : MeasurableSet A)
    (hu : MapsTo (point 1) A (upper N)) (hi : InjOn projected A)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Spin N → E) :
    area N • (∫ s in point 1 '' A, F s ∂sphereLaw N) =
      ∫ a in A, weight a • F (point 1 a) := by
  have hd (x : Field N) (hx : x ∈ A) :
      HasFDerivWithinAt projected (fderiv ℝ projected x) A x :=
    ((projected_smooth (hu hx)).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  have hm : MeasurableSet (projected '' A) :=
    ha.image_of_continuousOn_injOn (fun x hx => (hd x hx).continuousWithinAt) hi
  rw [image_as_ray hu, integral_ray hm,
    integral_image_eq_integral_abs_det_fderiv_smul volume ha hd hi]
  apply setIntegral_congr_fun ha
  intro x hx
  dsimp only
  rw [weight, point_as_ray (hu hx), smul_smul]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart
end
