module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Slice

/-! The marked numerator acquires the same scalar as the partition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize

open Reference Finset Filter Metric
open scoped Classical Topology

variable {A : Type} [MeasurableSpace A] (Z : Tilt A)

open Attach (sheet marked)
open Vacuum (average)

variable [Nonempty A]

theorem sheet_eq (z : ℂ) (x : ↥Z.zone → A) :
    sheet Z z Z.zone x = Z.raw ∅ (Translation.complete Z.zone x) z := by
  rw [sheet,Finset.prod_apply,Tilt.raw,sdiff_empty]
  refine prod_congr rfl fun i hi => ?_
  simp [Vacuum.initial,Translation.complete,hi]

def scaledSheet (p : Factor) (z : ℂ) : (↥Z.zone → A) → ℂ :=
  sheet (tilt Z p) z Z.zone

theorem sheet_scale (p : Factor) (z : ℂ) :
    scaledSheet Z p z = effective Z p z • sheet Z z Z.zone := by
  funext x
  rw [Pi.smul_apply,smul_eq_mul,sheet_eq]
  exact (sheet_eq (tilt Z p) z x).trans (raw Z p _ z)

variable [Fintype A]

def numerator (F : Test A) (z : ℂ) :=
  average Z (marked Z F * sheet Z z Z.zone)

theorem numerator_scale (p : Factor) (F : Test A) (z : ℂ) :
    numerator (tilt Z p) F z = effective Z p z * numerator Z F z := by
  change average Z (marked Z F * scaledSheet Z p z) = _
  rw [sheet_scale,mul_smul_comm,map_smul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize
end
