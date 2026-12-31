module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Grid.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bridge.WardSpecial

/-! Use the physical local charge on the very same realization,
closed subspace and positive integer mesh as the filter tests. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open Critical NonGaussian MeasureTheory
open Equator.Plane.Bridge (Config)
open Axis.Purity.Insert (Grid)
open Selection.Speed (spacing)

variable {ν : ProbabilityMeasure Config} {S : LatticeFamily} {p : RealTest}

theorem Grid.annular (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (μ : FieldLaw 2) : Grid.AnnularInput hν hS hp μ := by
  intro t ht hl hn ρ hρ π X r U hu W hW ha he H d I hI N hpos hN g K hc
  exact Radial.Forecast.local_of_physical g r hn hW d I hI hN K hc hpos

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter
