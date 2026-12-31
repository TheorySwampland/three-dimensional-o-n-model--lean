module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Recenter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Segment

/-! A single template vector determines both the inserted arms and the
disconnected vacuum reading. Sum the unit-scale advances in operator norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Support (Fiber)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r U T b : ℝ} {X : Finset Site}

open Network.Flow.Slot (Mass)
open Coefficients (Values)

variable [Fintype κ] {θ : Wide} (h : Slot.Room F u θ (F.ratio.val^3))
    (p : Slot.Placement F u) (o : F.Tables)

def amplitude (F : Frame κ) : (κ → ℝ) →L[ℝ] (Fin F.ends.count → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    ∑ j, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) j).smulRight
      (F.ends.right j i)

theorem amplitude_apply (F : Frame κ) (v : κ → ℝ) (i : Fin F.ends.count) :
    amplitude F v i = ∑ j, v j * F.ends.right j i := by
  rw [amplitude,ContinuousLinearMap.pi_apply,_root_.sum_apply]
  rfl

def unitArms : Mass F u →L[ℝ] Mass F u := ∑' n, h.advance n

omit [Fintype κ] in
theorem unitArms_sum : HasSum h.advance (unitArms h) := by
  refine Summable.hasSum (Summable.of_norm_bounded (g := Slot.Room.budget F) ?_ h.advance_norm)
  exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_left _

def weights (x : Table.Map F.Tone) (v : κ → ℝ) : Values F :=
  (amplitude F v,Slot.pairing h.fit.one h.upper θ Flow.vacant o x
    (unitArms h (p.column θ v)))

theorem weights_analytic {x : ℝ → Table.Map F.Tone} {v : ℝ → κ → ℝ}
    (hx : AnalyticAt ℝ x 0) (hv : AnalyticAt ℝ v 0) :
    AnalyticAt ℝ (fun t => weights h p o (x t) (v t)) 0 := by
  exact ((amplitude F).analyticAt _ |>.comp hv).prod
    (Flow.analytic_apply ((Slot.pairing_analytic h.fit.one h.upper θ Flow.vacant o _).comp hx)
      (((unitArms h).analyticAt _).comp (((p.column θ).analyticAt _).comp hv)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
