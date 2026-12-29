module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Row.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Hilbert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Weak.Row

/-! # The entire physical vacuum sector lies in the genuine whole-plane image -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit data block layer sample block_mono)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure Config}

open Ultra

variable (hν : IsFreeBoundaryState betaChi ν)
  {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
  (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

include hW in
theorem row_strong {X : operators Wave.Layer} {i : ℕ} {B : Finset Sweep.Site}
    (hX : rowOn W X i B) (x : Whole ν) :
    Tendsto (rowImage hν X i x) W (𝓝 (step hν (Edge.rowWeak ν W i X x))) := by
  obtain ⟨z,hz⟩ := rowImage_limit_of_atoms hν W X i
    (fun _ y => Edge.row_atom hν hW hX y) x
  rwa [← Edge.rowImage_limit hν W i X x hz]

variable {t : ℕ → ℝ} (ht : Tendsto t U atTop)

/-- A bounded physical reading cannot generate a regular mode escaping
the whole-plane realization at the finite comparison boundary. -/
theorem physical_core :
    physical hν (nested_le U hW) ht ≤ core hν (nested_le U hW) t :=
  physical_of_rows hν hW ht fun _ _ _ hX x => ⟨_,row_strong hν hW hX x⟩

theorem realize_range (x : Hilbert hν (nested_le U hW) ht) :
    realize hν (nested_le U hW) ht x ∈
      LinearMap.range (embed hν (nested_le U hW)).toLinearMap :=
  physical_core hν hW ht (inject_mem hν _ ht x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
