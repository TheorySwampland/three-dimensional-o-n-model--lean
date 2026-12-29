module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Replacement.Complete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Reverse
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! A single bounded annular test for each lattice orientation
replaces a normalized thermal reading on both full sequences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed
open scoped Topology

variable {ν : Bond.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {u v : ℕ → ℕ} {hu : ∀ i, 0 < u i} {hv : ∀ i, 0 < v i} {Q : FieldLaw 2}
open NonGaussian (betaChi)

theorem prepared {k : ℕ} {C : ℝ} (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (hb : Bond.AnnularSource ν hS p) (hc : 0 < C) (hf : Dose.Transport.Flow ν k C)
    (hu' : StrictMono u) (hv' : StrictMono v)
    (hl : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S p) (reciprocal (u i) (hu i))) Q)
    (hr : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S p) (reciprocal (v i) (hv i))) Q) :
    Prepared ν hS p u hu v hv :=
  prepare hν hp Current.bounded_twist hb hu' hv' hl hr
    (fun _ ha _ hε => Reverse.tail hν hS hp (hb.recovers hν) hc hf ha hε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
end
