module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Column.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Column.Time

/-! Contours for every prescribed subsequence. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Flux

open Critical NonGaussian MeasureTheory Filter
open Equator.Rigid.Special.Axis.Purity.Insert (Grid Column)
open Selection.Network.Eliminate.Origin.Cap
open Stress.Fixed renaming Observable → Probe
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {U : Ultrafilter ℕ} {j : ℕ → ℕ}

theorem contour (h : Uniqueness.Realizes ν S p u Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Equator.Rigid.Measured ν S p) (hU : (U : Filter ℕ) ≤ atTop)
    (hj : Tendsto j atTop atTop) :
    ∃ (T : Fin 3 → ℕ → Probe) (C : ℝ), Contour U (u ∘ j) T C :=
  contour_of_time h hν hS hp hw hU hj (physical_time hν)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Flux
end
