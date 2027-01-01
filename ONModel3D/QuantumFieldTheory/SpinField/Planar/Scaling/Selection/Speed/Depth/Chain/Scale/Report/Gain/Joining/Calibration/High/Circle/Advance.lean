module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Probe

/-! On the homogeneous half of the line the state equation has no
forcing term. One advance is the radial action including the contour
weight. -/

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

variable [CompleteSpace H]

theorem probe_advance (w : Line V)
    (hw : ∀ j ≤ (0:ℤ), denominator F γ m.v w j = 0) :
    probe m w = ((m.a*γ) • lowMap m) (probe m (delay 1 w)) := by
  let X := state ((m.a*γ) • m.t) m.f m.g m.D
  have hρ := (mul_pos m.positive h.radius).le
  rw [m.denominator_base] at hw
  have hx : X w 0 = ((m.a*γ) • m.t) (X (delay 1 w) 0) := by
    unfold X
    rw [state_delay m.control hρ m.radius,delay_apply,Nat.cast_one,
      state_step m.control hρ m.radius w 0,hw _ (by omega),map_zero,add_zero]
  have he := congrArg (m.i.comp m.π) hx
  unfold X at he
  rw [probe_state,m.split.commute,probe_state,map_neg,neg_inj] at he
  have hp := congrArg m.π he
  rw [m.retract,_root_.smul_apply,map_smul] at hp
  exact hp

theorem advance_previous :
    ((m.a*γ) • lowMap m) * previous (probe m) (central m) m.S = 1 := by
  ext1 z
  have he := probe_advance m (central m (m.S z))
    (relay_past h m.v m.r m.a m.invertible (m.S z))
  exact he.symm.trans (m.project_S z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
