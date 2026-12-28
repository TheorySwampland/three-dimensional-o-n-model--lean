module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Weak

/-!
# Single-box approximation from a noisy observation of the exterior

First fix the accuracy and choose one sufficient precision. The positive
excess moment transfers a weak-signal estimate to that precision. The
retained observables are averages on a fixed number of cells of the
original annulus.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

namespace White

open Filter Matrix
open Gaussian (Table Frame)

/-- The precision of the full report may depend on the target accuracy.
Only finitely many normalized magnetic coordinates remain in the output,
with the same exterior support and with independent unit Gaussian noise. -/
theorem single_of_regular (hν : IsFreeBoundaryState betaChi ν)
    {η L : ℝ} (hη : 0 < η) (hL : 0 < L)
    (hg : ∀ N, Charge.Regular (boxSum ν) (3/2+η) L N)
    (hs : Predict ν) : SingleBox ν :=
  singleBox hs (price hν hη hL hg) (weak hν hη hL hg) (compress hν hη hL hg)

end White

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report
end
