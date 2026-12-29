module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Word.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Whole.Unit

/-! An endpoint prepared on both transverse cuts. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner

open MeasureTheory
open Equator.Plane.Bridge (Config)
open Recovery.Plane.Sheet.Mirror
open NonGaussian (betaChi)

def Both {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    (m n : ℤ) (x : Light.Plane.Whole ν) : Prop :=
  Word.Prepared hν false (0 : Fin 2).succ m x ∧
    Word.Prepared hν false (0 : Fin 2).succ n (Symmetry.Flip.swap.unitary hν x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner
end
