module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Path
public import MaximalCorrelation.MirrorAverage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Translate

/-! The mirror norm as a reflected covariance in a row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

open QFTInfra.LatticeMaximalCorrelation (Normal Slab translate mem_shift)
open ProbabilityTheory

theorem shift_mean (hν : Row β ν) (hX : Measurable X) (u : Site) :
    (∫ σ, shift u X σ ∂ν.toMeasure) = ∫ σ, X σ ∂ν.toMeasure :=
  Transfer.invariant (hν.reflected.stationary u) hX

theorem square (hν : Row β ν) (hX : InBox ν r X) (hs : r ≤ s) :
    mirror ν X s ^ 2 = axis.reflectedCov ν.toMeasure (2 * s) X +
      (∫ σ, X σ ∂ν.toMeasure) ^ 2 := by
  have hθ := axis.mirror_preserving hν.reflected (2 * s)
  have hi : MemLp (axis.reflect (2 * s) X) 2 ν.toMeasure :=
    hX.memLp.comp_measurePreserving hθ
  have he : (∫ σ, axis.reflect (2 * s) X σ ∂ν.toMeasure) = ∫ σ, X σ ∂ν.toMeasure :=
    Transfer.invariant hθ hX.measurable
  rw [Detect.mirror_sq hν hX.measurable hX.memLp hX.dependsOn hs, Normal.reflectedCov,
    covariance_eq_sub hX.memLp hi, he, sq, sub_add_cancel]
  rw [← Normal.axis_mirror]
  rfl

theorem mirror_antitone (hν : Row β ν) (hX : InBox ν r X)
    {h : ℕ} (hr : r ≤ h) (hs : h ≤ s) : mirror ν X s ≤ mirror ν X h := by
  apply le_of_sq_le_sq _ (mirror_nonneg ..)
  rw [square hν hX (hr.trans hs), square hν hX hr]
  exact add_le_add_left
    (axis.reflectedCov_antitone hν.reflected (InBox.slab hX)
      (by omega) (by omega)) _

/-- Paying for the displacement in the mirror distance. -/
theorem shift_le (hν : Row β ν) (hX : InBox ν r X) {h l : ℕ}
    (hr : r ≤ h) (hs : h + l ≤ s) {u : Site} (hu : u ∈ box l) :
    mirror ν (shift u X) s ≤ mirror ν X h := by
  apply le_of_sq_le_sq _ (mirror_nonneg ..)
  rw [square hν ((Detect.Displacement.InBox.move hX) hν hu) (by omega), square hν hX hr,
    shift_mean hν hX.measurable, Normal.reflectedCov_shift axis
      hν.reflected _ _ hX.memLp]
  have := coord_le hu 2
  rw [axis, Normal.axis_ht]
  exact add_le_add_left
    (axis.reflectedCov_antitone hν.reflected (InBox.slab hX)
      (by omega) (by omega)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement
end
