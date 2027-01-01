module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Initial

/-! Freeze the reading at zero width. The stationary sheet of the
chosen supply controls every legal unmarked word without a gap price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Network.Flow Letter.Period.Magnetic
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Metric MeasureTheory Finset
open scoped Classical

namespace Original

open Network.Flow.Slot (Local)
open Network.Eliminate (low)
open Calibration.High (Supply)
open Equator.Rigid (normalizedKernel)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] (X : Supply κ Q Δ p d u η)
    (s : Resolution) (m : ℕ) (S : Finset (Fin (s.count m)))

local notation "K" => normalizedKernel Q

def zeroWidth : Wide := ⟨0,le_rfl,zero_le_one⟩

def bare := Flow.value X.F.cost X.F.period_pos X.o zeroWidth.width

theorem measurable_bare : Measurable (bare X) :=
  (Flow.measurable_value X.F.period_pos X.o).comp (measurable_const.prodMk measurable_id)

theorem bare_bound (w : Family) (hw : Plain w) :
    |bare X w| ≤ max 1 ‖X.o‖ * X.F.cost ^ w.1 := by
  have hz : Flow.count w.2 = 0 := sum_eq_zero fun j _ => hw j
  simpa only [bare,load,hz,pow_zero,mul_one,show zeroWidth.val = 0 from rfl,zero_mul,
    Real.exp_zero] using Grade.value_le X.F X.o zeroWidth w

theorem bare_eq (φ : Mark.Space ℝ →ₗ[ℝ] ℝ) (hφ : Mark.Agrees φ K Δ)
    (w : Family) (hl : Legal X.F.protect X.F.ratio.val w.2) (hw : Plain w) :
    bare X w = φ (Mark.word ℝ w) := by
  have hz : Flow.count w.2 = 0 := sum_eq_zero fun j _ => hw j
  rw [bare,X.stable,Calibration.High.weight,hz,pow_zero,one_mul]
  exact (hφ.reference_plain X.h.fit X.valid.sound hl hw).symm

end Original

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
