module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Realization
import ONModel3D.StatisticalMechanics.Cylinder
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Lattice

/-! Moving from the original probe to any supplied critical input
does not require another choice of normalization or reconstruction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory

open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Critical Critical.Interaction NonGaussian Scaling MeasureTheory

variable (r : Realization) {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}

theorem Realization.at_input (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) :
    Planar.Joint.Limit ν S r.z r.μ r.M r.W r.K r.Δ ∧
    Planar.Joint.Classification ν S r.z r.μ r.W r.Δ := by
  have he := StatisticalMechanics.free_unique hν r.free
  have hf : S = r.S := (IsLatticeField.eq_latticeField hS).trans
    (IsLatticeField.eq_latticeField r.raw).symm
  rw [he,hf]
  exact ⟨r.limit,r.classification⟩

include r in
theorem Realization.all_probes (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    {p : RealTest} (hp : p ≠ 0) : ∃ μ : FieldLaw 2, clusterLaws ν S p = {μ} :=
  probe_from_conformal hν hS (r.at_input hν hS).1.legacy p hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory
end
