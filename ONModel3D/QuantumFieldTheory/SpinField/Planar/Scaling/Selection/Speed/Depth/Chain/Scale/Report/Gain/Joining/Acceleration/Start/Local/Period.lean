module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Equation

/-! On a direction fixed by the full period map every power of the period
acts identically. The ordinary arm sum then gives the local column itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Support (Fiber)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r U T b : ℝ} {X : Finset Site}

open Network.Flow.Slot (Mass)
open Filter
open scoped Topology NNReal

variable {τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {θ : Wide} {R : ℕ} {o : F.Tables} {V : Flow.Family → ℝ} {P : Tuning κ}
    (s : F.Solvable τ P R o V) (h : Slot.Room F u θ (F.ratio.val^3))
    (p : Slot.Placement F u) (S : (τ → ℝ) →L[ℝ] κ → ℝ)

set_option maxHeartbeats 700000 in
theorem fixed_column (y : Table.Map F.Tone) (v : Fin R → ℝ)
    (hb : |(1/2:ℝ)| * ‖Joint.Change.power s θ y‖ < 1)
    (hv : Joint.Change.power s θ y v = v) :
    unitArms h (p.column θ (Joint.Change.lift s θ S y v)) =
      Joint.Change.localColumn s h p S y v := by
  have he (n : ℕ) : (Joint.Change.power s θ y ^ n) v = v := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih => rw [pow_succ,ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,hv,ih]
  let c := (p.column θ).comp (Joint.Change.lift s θ S y)
  have ht := (h.armSum_powers c hb).mapL (ContinuousLinearMap.apply ℝ (Mass F u) v)
  have hu := (unitArms_sum h).mapL (ContinuousLinearMap.apply ℝ (Mass F u) (c v))
  refine hu.unique (ht.congr_fun fun n => ?_)
  change h.advance n (c v) = h.advance n (c ((Joint.Change.power s θ y ^ (n+1)) v))
  rw [he]

theorem vacuum_fixed (y : Table.Map F.Tone) (v : Fin R → ℝ)
    (hb : |(1/2:ℝ)| * ‖Joint.Change.power s θ y‖ < 1)
    (hv : Joint.Change.power s θ y v = v) :
    (weights h p o y (Joint.Change.lift s θ S y v)).2 =
      Slot.pairing h.fit.one h.upper θ Flow.vacant o y (Joint.Change.localColumn s h p S y v) :=
  congrArg (Slot.pairing h.fit.one h.upper θ Flow.vacant o y)
    (fixed_column s h p S y v hb hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
