module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Digit

/-! Spatial translation of the whole-plane action of an arbitrary finite digit matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Scaling.Equator.Plane (Bit place block)
open Scaling.Equator.Plane.Bridge (Row Config place_zero)
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Loop.Time.Light.Plane (Whole atom)
open Sheet.Mirror.MatrixAction (action action_limit)
open scoped Matrix.Norms.L2Operator ComplexInnerProductSpace

attribute [local irreducible] action

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {s t u : Finset Bit}

open Sheet.Mirror.MatrixAction (action_sum action_unique)

set_option maxHeartbeats 900000 in
theorem action_slide (d : Sweep.Site) (M : Matrix (Row s) (Row s) ℂ) :
    transport hν d * action hν M =
      action hν (Matrix.reindex (relabel (slide d) s) (relabel (slide d) s) M) *
        transport hν d := by
  classical
  let e := relabel (slide d) s
  rw [action_sum hν M,action_sum hν (Matrix.reindex _ _ M)]
  apply ContinuousLinearMap.ext
  intro v
  simp only [mul_apply_eq_comp,sum_apply,smul_apply,map_sum,map_smul]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hm : Matrix.reindex e e M (e x) (e y) = M x y := by
    simp [Matrix.reindex_apply,Matrix.submatrix_apply]
  rw [hm]
  exact congrArg (fun A : Whole ν →L[ℂ] Whole ν => M x y • A v) (unit_slide hν d x y)

attribute [local irreducible] Edge.digit

theorem digit_slide (d : Sweep.Site) (M : Matrix (Row s) (Row s) ℂ) :
    transport hν d * Edge.digit hν s M * transport hν (-d) =
      Edge.digit hν (s.map (slide d).toEmbedding)
        (Matrix.reindex (relabel (slide d) s) (relabel (slide d) s) M) := by
  rw [action_unique hν M _ (Edge.digit_strong hν _ M),
    action_unique hν _ _ (Edge.digit_strong hν _ (Matrix.reindex _ _ M)),
    action_slide,mul_assoc,transport_neg,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position
end
