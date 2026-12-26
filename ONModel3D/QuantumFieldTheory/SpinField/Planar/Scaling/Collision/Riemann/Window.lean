module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardGrid
import Mathlib.MeasureTheory.Integral.Prod

/-! Integration of real Schwartz tests sampled at the lower corners of
the half-open cubic cells. The product estimate includes the diagonal. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open StatisticalMechanics.PhaseDiagram (abs_spinTwoPoint_le_one)

theorem rounded_le (f : RealTest) {a : Spacing} (ha : a.val ≤ 1) (x : Point 2) :
    |f (rounded a x)| ≤ gridBound f x := by
  simpa only [Complex.norm_real, Real.norm_eq_abs] using!
    grid_le (F := fun y => (f y : ℂ)) f (fun _ => by simp) ha x

theorem integrable_rounded (f : RealTest) {a : Spacing} (ha : a.val ≤ 1) :
    Integrable (fun x => f (rounded a x)) :=
  (integrable_gridBound f).mono'
    (f.continuous.measurable.comp (measurable_rounded a)).aestronglyMeasurable
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (rounded_le f ha x))

theorem integral_rounded (f : RealTest) {a : Spacing} (ha : a.val ≤ 1) :
    (∫ x, f (rounded a x)) = gridMass a f :=
  OrderedPhase.integral_grid_real a (fun i => f (latticePoint a.val i)) (integrable_rounded f ha)

theorem integrable_pair_grid (ν : State) (z : UnitFn) (f g : RealTest) (a : Spacing)
    (ha : a.val ≤ 1) :
    Integrable (fun u : Point 2 × Point 2 =>
      grid ν z a u.1 u.2 * f (rounded a u.1) * g (rounded a u.2)) := by
  have hf := f.continuous.measurable.comp (measurable_rounded a)
  have hg := g.continuous.measurable.comp (measurable_rounded a)
  have hi := (integrable_rounded f ha).abs.mul_prod (integrable_rounded g ha).abs
  refine (hi.const_mul ((z a).val ^ 2)).mono'
    (((measurable_grid ν z a).mul (hf.comp measurable_fst)).mul
      (hg.comp measurable_snd)).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [grid, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) (abs_spinTwoPoint_le_one ν _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
end
