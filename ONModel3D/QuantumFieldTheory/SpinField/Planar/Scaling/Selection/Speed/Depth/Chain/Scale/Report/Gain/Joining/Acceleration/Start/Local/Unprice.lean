module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Balance

/-! The same disconnected scalar is recovered after the cost of a
frame changes. Only the two lengths and the endpoint words enter the
termwise comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Support (Fiber)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r U T b : ℝ} {X : Finset Site}

variable {G : Frame κ} {c : ℝ}

variable [Fintype κ] {η : Wide}

theorem vacuum_transfer (hp : G.period = F.period) (hl : G.long = F.long)
    (he : G.ends = F.ends) (V : Flow.Family → ℝ) (v : κ → ℝ) (n : ℕ) :
    vacuumTerm G v V n = vacuumTerm F v V n := by
  cases F
  cases G
  dsimp only at hp hl he
  subst_vars
  rfl

theorem vacuum_discount (h : Slot.Room F u η (F.ratio.val^3)) (p : Slot.Placement F u)
    (o : F.Tables) (x : Table.Map F.Tone) (v : κ → ℝ) (hc : 0 < c)
    (hp : G.period = F.period) (hl : G.long = F.long) (he : G.ends = F.ends)
    {V : Flow.Family → ℝ}
    (hV : V = Calibration.High.weight c (value F.cost F.period_pos (F.put o η.width x) η.width)) :
    HasSum (fun n : ℕ => (c⁻¹)^n * vacuumTerm G v V n) (weights h p o x v).2 := by
  refine (vacuum_sum h p o x v).congr_fun fun n => ?_
  rw [hV,vacuum_balance G hc,vacuum_transfer hp hl he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
