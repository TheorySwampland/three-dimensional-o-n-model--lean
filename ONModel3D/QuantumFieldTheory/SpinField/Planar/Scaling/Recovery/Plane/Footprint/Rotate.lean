module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Rigid
public import Mathlib.Analysis.Complex.Isometry
import Mathlib.Tactic.Linarith

/-! The time coordinate is fixed by the matrix of a planar rotation.
The two spatial coordinates undergo multiplication by a unit complex number. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint

open MeasureTheory Set QFTInfra.Foundation Critical NonGaussian Scaling
open Recovery.Smooth.Exterior.Ball (motion)

/-- The three-dimensional embedding of planar complex multiplication. -/
def planeMatrix (a : Circle) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1,0,0; 0,(a:ℂ).re,-(a:ℂ).im; 0,(a:ℂ).im,(a:ℂ).re]

theorem planeMatrix_orthogonal (a : Circle) : (planeMatrix a).transpose * planeMatrix a = 1 := by
  have h : (a:ℂ).re * (a:ℂ).re + (a:ℂ).im * (a:ℂ).im = 1 := by
    rw [← Complex.normSq_apply,← Complex.sq_norm,Circle.norm_coe,one_pow]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,planeMatrix,Fin.sum_univ_succ] <;> linarith

private theorem planeMatrix_lift (a : Circle) (v z : ℂ) :
    (planeMatrix a).mulVec (planeLift z) + -planeLift v = planeLift (rotation a z-v) := by
  funext i
  fin_cases i <;>
    simp [planeLift,planeMatrix,rotation_apply,Complex.mul_re,Complex.mul_im] <;> ring

/-- Rotate the planar footprint about any center using the actual field action on a cluster law. -/
theorem rotate_J {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {μ : FieldLaw 2} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (a : Circle) (v : ℂ) (E : Set ℂ) :
    (J μ E).comap (motion (planeMatrix a) (planeMatrix_orthogonal a) (-planeLift v)) =
      J μ ((fun z => rotation a z-v) ⁻¹' E) := by
  let g := (rotation a).toIsometryEquiv.trans (IsometryEquiv.subRight v)
  exact rigid_J hν hS hp hμ (planeMatrix_orthogonal a) g (planeMatrix_lift a v) E

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint
end
