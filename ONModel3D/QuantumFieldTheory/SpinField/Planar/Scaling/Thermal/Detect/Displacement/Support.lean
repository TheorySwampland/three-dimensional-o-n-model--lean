module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Resample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Cut
public import MaximalCorrelation.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! Translations of a local observable in a row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

theorem InBox.move (hX : InBox ν r X) (hν : Row β ν)
    {u : Site} (hu : u ∈ box s) : InBox ν (r + s) (shift u X) := by
  apply (hX.shift_image hν.reflected u).mono
  rintro _ ⟨x,hx,rfl⟩
  change u + x ∈ box (r + s)
  rw [add_comm u x]
  exact add_mem hx hu

theorem InBox.difference (hX : InBox ν r X) (hν : Row β ν) (i : Fin 3) :
    InBox ν (r + 1) (incr (step i) X) :=
  ((Detect.Displacement.InBox.move hX) hν (step_mem i)).sub (hX.enlarge (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement
end
