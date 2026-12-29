module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Transfer.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear

/-! Bounded odd tests and their sixth moment on the free cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd
open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}
    {P : Parity}

abbrev moment (β : ℝ) (r : ℕ) (X : Observable) : ℝ := sixth (freeCube β (2*r)) X

theorem Test.high_moment (hX : Test r X P) (L : ℝ) :
    moment β r (tail L X) ≤ moment β r X :=
  integral_mono ((bounded_pow (hX.high L).bounded _).integrable _)
    ((bounded_pow hX.bounded _).integrable _)
    fun σ => pow_le_pow_left₀ (abs_nonneg _) (tail_le L X σ) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd
end
