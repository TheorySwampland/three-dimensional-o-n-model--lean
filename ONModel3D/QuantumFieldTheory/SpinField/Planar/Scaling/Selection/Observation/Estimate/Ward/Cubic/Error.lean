module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic.Coefficient

/-! # Power gains of each coefficient under an axis step -/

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

variable (hf : Regular a B 4 f) (z : Site) (i : Fin 3)

include hf

theorem Regular.constant_error : |constantError a f z i| ≤ B * a.val^4 := by
  have he : constantError a f z i =
      f (z+axisStep i) - (f z + a.val * diff a i f z +
        a.val^2 / 2 * diff a i (diff a i f) z) := by
    rw [constantError,linear,quad,cubic]
    ring
  rw [he]
  exact (hf.fourth i z).trans (div_le_self (mul_nonneg hf.nonneg (by positivity)) (by norm_num))

theorem Regular.linear_error (j : Fin 3) :
    |linearError a f z i j| ≤ B * a.val^3 := by
  let g := diff a j f
  let d := diff a j (diff a j g)
  have he : linearError a f z i j =
      (g (z+axisStep i) - (g z + a.val * diff a i g z +
        a.val^2 / 2 * diff a i (diff a i g) z)) -
        a.val^2/6 * (d (z+axisStep i) - d z) := by
    rw [linearError,linear,linear,quad,cubic_order]
    unfold d g
    ring
  have ha : 0 < a.val := a.property
  have hB := hf.nonneg
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a.val^2/6)]
  refine (add_le_add ((hf.central j).third i z) (mul_le_mul_of_nonneg_left
    ((((hf.central j).central j).central j).first i z) (by positivity))).trans ?_
  linarith only [show 0 ≤ B * a.val^3 by positivity]

theorem Regular.quad_error (j k : Fin 3) :
    |quadError a f z i j k| ≤ B * a.val^2 := by
  let g := diff a j (diff a k f)
  have he : quadError a f z i j k =
      (g (z+axisStep i) - (g z + a.val * diff a i g z)) / 2 := by
    rw [quadError,quad,quad,cubic_order]
    unfold g
    ring
  rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [show 0 ≤ B * a.val^2 from mul_nonneg hf.nonneg (by positivity),
    show |g (z+axisStep i) - (g z + a.val * diff a i g z)| ≤ B * a.val^2 / 2 from
      ((hf.central k).central j).second i z]

theorem Regular.cubic_error (j k l : Fin 3) :
    |cubicError a f z i j k l| ≤ B * a.val := by
  rw [cubicError,cubic,cubic,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 6)]
  exact (div_le_self (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 6)).trans
    ((((hf.central k).central j).central l).first i z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic
end
