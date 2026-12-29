module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Bound.Conditional

/-! A quantum block with a reflected contraction on the same time layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Time

open MeasureTheory StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light.Plane (Whole)
open scoped ComplexConjugate

structure Tested {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (b : Bool) (j : Fin 3) (m : ℤ) (A : Whole ν →L[ℂ] Whole ν)
    extends Block hν A where
  side : Measurable[observed 2 (half b j m)] value
  reflected : ∃ C : Whole ν →L[ℂ] Whole ν, ‖C‖ ≤ 1 ∧ ∃ Q : Block hν C,
    ∀ σ, Q.value σ = value σ * conj (value (reflection j m σ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Time
end
