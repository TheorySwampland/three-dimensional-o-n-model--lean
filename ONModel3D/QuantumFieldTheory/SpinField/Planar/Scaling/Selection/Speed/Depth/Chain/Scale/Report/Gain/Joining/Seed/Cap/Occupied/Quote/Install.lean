module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote.Cost
import Mathlib.Tactic.NormNum

/-! Install the actual registration with the full protective spacing and the quoted price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote

open Network Network.Flow Network.Flow.Mark
open Spherical.Mixed.Magnetic (mark mark_pos)
open Spherical.Mixed.Pocket (surface)
open Spherical.Projection.Registration
open Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension (itemBudget Admissible)
open Critical
open Acceleration.Start.Realization.Raw (central)
open scoped Classical

variable {κ : Type} {F : Frame κ} {o : F.Tables}


variable [Fintype κ]
    (l : Grade.Gain F o) (b : Book κ) (Q : FieldLaw 2) (Δ C A : ℝ)

set_option maxHeartbeats 1200000 in
theorem install (hf : Fit F) (ha : F.protect ≤ A) (hF : Fit {F with protect := A})
    (hl : 6 ≤ F.long) :
    ∃ M : Model F, M.cost = cost l b Q Δ C ∧ Ready l b Q Δ C A (chosen F b) M := by
  have hk : (16:ℝ) ≤ 96 := by norm_num
  have hc := cost_one l b Q Δ C
  have hp := zero_lt_one.trans_le l.one
  let m := Arm.strong hf ha hF hk hc (loss_pos F) hp
  let M : Model F := {m with mark := mark l (chosen F b), mark_pos := mark_pos l (chosen F b)}
  have hg := Arm.strong_geometry hf ha hF hk hc (loss_pos F) hp hl
  have hr : M.radius = 24 := by change (96:ℝ)/4 = 24; norm_num
  have he : 4*M.radius = 96 := by rw [hr]; norm_num
  refine ⟨M,rfl,rfl,hr,min_le_left ..,min_le_left ..,rfl,hc,cost_le l b Q Δ C,?_,?_,?_⟩
  · rw [he]
    exact ⟨hg.large,hg.long,hg.pos,hg.surround,hg.fit⟩
  · rw [hr]
    exact loss_small F
  refine ⟨?_,le_rfl,chosen_small F b⟩
  rw [hr]
  exact le_max_right ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote
end
