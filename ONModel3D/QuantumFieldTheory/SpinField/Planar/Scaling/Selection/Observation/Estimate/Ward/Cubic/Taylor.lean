module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic.Step

/-! # Axiswise Taylor estimates from one through four physical differences -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic

open Critical NonGaussian MeasureTheory Filter Stress.Fixed

open Discrete (diff)
open Detector (point)
open QFTInfra.Foundation
open scoped ContDiff Topology

open Construction.Displacement renaming step → axisStep
open Construction.Displacement (step_mem negative_mem)

variable {a : Spacing} {f g : Site → ℝ} {B C : ℝ} {n : ℕ}

theorem Regular.first (hf : Regular a B (n+1) f) (i : Fin 3) (z : Site) :
    |f (z+axisStep i) - f z| ≤ B * a.val := by
  rw [step_one a f,abs_mul,abs_of_pos a.property,mul_comm B]
  exact mul_le_mul_of_nonneg_left ((hf.move (step_mem i)).bound z) a.property.le

theorem Regular.second (hf : Regular a B 2 f) (i : Fin 3) (z : Site) :
    |f (z+axisStep i) - (f z + a.val * diff a i f z)| ≤ B * a.val^2 / 2 := by
  have he := ((hf.move (step_mem i)).move (step_mem i)).bound (z-axisStep i)
  rw [step_two,abs_mul,abs_of_nonneg (by positivity : 0 ≤ a.val^2/2)]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)

theorem Regular.third (hf : Regular a B 3 f) (i : Fin 3) (z : Site) :
    |f (z+axisStep i) - (f z + a.val * diff a i f z + a.val^2/2 * diff a i (diff a i f) z)| ≤
      B * a.val^3 / 4 := by
  have he (y) : |cube a i f y| ≤ B :=
    (((hf.move (step_mem i)).move (step_mem i)).move (step_mem i)).bound y
  have ha : 0 < a.val := a.property
  rw [step_three,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ a.val^3/8)]
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (he _) (he _)))
    (by positivity)).trans_eq (by ring)

theorem Regular.fourth (hf : Regular a B 4 f) (i : Fin 3) (z : Site) :
    |f (z+axisStep i) - (f z + a.val * diff a i f z + a.val^2/2 * diff a i (diff a i f) z)| ≤
      B * a.val^4 / 8 := by
  have he := ((((hf.move (step_mem i)).move (step_mem i)).move (step_mem i)).move
    (step_mem i)).bound (z-axisStep i-axisStep i)
  rw [step_four,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ a.val^4/8)]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic
end
