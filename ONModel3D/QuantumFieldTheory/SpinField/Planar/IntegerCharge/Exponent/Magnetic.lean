module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Generator
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Strict
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Regular

/-! Choose the complex two-point unit once. Both the lattice estimates and
the response to two independent windows use the same limiting law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent

open Critical NonGaussian Scaling Scaling.Collision Filter

theorem exists_magnetic {ν : State} {S : LatticeFamily}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hfull : HasFullLimit ν S) :
    ∃ z μ Δ, Magnetic ν S z μ Δ := by
  obtain ⟨z, μ, Δ, h, hg, hu⟩ := exists_unit hν hS hfull
  exact ⟨z, μ, Δ, h, hg, hu, h.strict_of_double hg (h.double hg hu)⟩

theorem Magnetic.regular {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ : ℝ} (h : Magnetic ν S z μ Δ) : FirstZero.RegularLaw μ :=
  FirstZero.RegularLaw.of_limit (FirstZero.law_regular h.free h.raw z) h.limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent
