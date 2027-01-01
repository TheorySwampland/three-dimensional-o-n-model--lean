module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Iterate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Panel

/-! Fix the reference measurement on every history, including
those constructed from the perturbed outer table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Critical Network Network.Flow Network.Flow.Slot Filter
open scoped Topology Ring

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {h : Room F u η γ} {p : Placement F u}
    {H U : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (m : Panel h p H U)

local notation "E" => Mass F u
local notation "V" => (κ → ℝ)

def probe : Line V →L[ℝ] U :=
  -m.π.comp ((BoundedContinuousFunction.evalCLM ℝ (0:ℤ)).comp
    (state ((m.a*γ) • m.t) m.f m.g m.D))

def lowMap : U →L[ℝ] U := m.π.comp (m.t.comp m.i)

def central : E →L[ℝ] Line V := relay h m.a m.v m.r

theorem system_base :
    system (m.a • h.positive) (p.column η) (m.g.comp m.f) m.r = denominator F γ m.v := by
  rw [m.denominator_base,base,column_series h p m.r _ m.read]
  rfl

theorem stream_base :
    stream (m.a • h.positive) (p.column η) (m.g.comp m.f) m.r = central m := by
  rw [stream,system_base m]
  rfl

theorem probe_state (x : Line V) :
    (m.i.comp m.π) (state ((m.a*γ) • m.t) m.f m.g m.D x 0) = -m.i (probe m x) := by
  change m.i (m.π _) = -m.i (-m.π _)
  rw [map_neg,neg_neg]
  rfl

variable [CompleteSpace H]

theorem now_base : now (probe m) (central m) m.S = 1 := by
  ext1 y
  exact m.project_S y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
