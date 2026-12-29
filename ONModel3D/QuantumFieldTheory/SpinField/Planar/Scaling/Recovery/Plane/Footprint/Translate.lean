module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Rigid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Move.Field
import Mathlib.Topology.MetricSpace.IsometricSMul

/-! The spatial translation of the original planar field acts on the
footprint by the same translation of its support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint

open MeasureTheory Set QFTInfra.Foundation Critical NonGaussian Scaling
open Scaling.Selection.Letter.Packet.Field.Annulus (move)
open Recovery.Smooth.Exterior.Ball (motion)
open Scaling.Transformation.Similarity (rigid rigid_apply)

private theorem planeLift_sub (z w : ℂ) : planeLift (z-w) = planeLift z-planeLift w := by
  funext i
  fin_cases i <;> simp [planeLift,Complex.sub_re,Complex.sub_im]

/-- Pull back the observation of `E` by the field shift corresponding to `z ↦ z-w`. -/
theorem translate_J {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {μ : FieldLaw 2} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (w : ℂ) (E : Set ℂ) :
    (J μ E).comap (move (planeLift w)) = J μ ((fun z => z-w) ⁻¹' E) := by
  let Q : Matrix (Fin 3) (Fin 3) ℝ := 1
  have hQ : Q.transpose * Q = 1 := by simp [Q]
  let g := IsometryEquiv.subRight w
  have h (z : ℂ) : Q.mulVec (planeLift z) + -planeLift w = planeLift (g z) := by
    change (1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec (planeLift z) + -planeLift w = planeLift (z-w)
    rw [Matrix.one_mulVec,← sub_eq_add_neg,planeLift_sub]
  have hm : motion Q hQ (-planeLift w) = move (planeLift w) := by
    funext ω
    apply ContinuousLinearMap.ext
    intro f
    apply congrArg ω
    apply SchwartzMap.ext
    intro x
    change rigid Q hQ (-planeLift w) f x = f (x-planeLift w)
    rw [rigid_apply,show Q = 1 from rfl,Matrix.one_mulVec,sub_eq_add_neg]
  rw [← hm]
  exact rigid_J hν hS hp hμ hQ g h E

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint
end
