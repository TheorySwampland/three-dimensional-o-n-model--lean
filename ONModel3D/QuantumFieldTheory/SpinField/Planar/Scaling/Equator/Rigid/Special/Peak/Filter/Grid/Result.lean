module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Grid.Annular

/-! Uniform scalar preparation and the two transfer estimates
on a common neighborhood of a compact family of primary laws. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open Critical NonGaussian MeasureTheory
open Equator.Plane.Bridge (Config)

variable {ν : ProbabilityMeasure Config} {S : LatticeFamily} {p : RealTest}
    {F : Set (FieldLaw 2)}

theorem filters (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hc : IsCompact F) (hF : F ⊆ primaryLaws ν S p) :
    Available ν S p F 4 :=
  filters_of_annular hν hS hp hc hF fun μ _ => Grid.annular hν hS hp μ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter
