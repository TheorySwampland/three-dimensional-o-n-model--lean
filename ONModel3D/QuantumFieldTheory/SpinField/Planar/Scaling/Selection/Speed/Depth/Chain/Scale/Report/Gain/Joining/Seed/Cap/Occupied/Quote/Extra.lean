module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote.Cost

/-! Use the same geometric protection to price terminal observations at their smaller width. -/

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

variable {κ : Type} {F : Frame κ} {o : F.Tables} {ξ C A : ℝ}


variable
    {l : Grade.Gain F o} {b : Book κ} {Q : FieldLaw 2} {Δ : ℝ}

def trim (l : Grade.Gain F o) (b : Book κ) (ξ : ℝ) (M : Model F) : Model F :=
  { M with
    mark := mark l (thin F b ξ)
    mark_pos := mark_pos l (thin F b ξ)
    loss := fineLoss F ξ
    loss_pos := fineLoss_pos F ξ }

variable [Fintype κ]

def extra (l : Grade.Gain F o) (b : Book κ) (Q : FieldLaw 2) (Δ ξ : ℝ) :=
  itemBudget l b (thin F b ξ) (F.slice l.sheet (thin F b ξ).width)
    (central F Q Δ) Δ (fineLoss F ξ) 24

theorem primary {η : Wide} {M : Model F}
    (h : Ready l b Q Δ (max C (extra l b Q Δ ξ)) A η M) :
    Ready l b Q Δ C A η M :=
  { h with enough := (le_max_left ..).trans h.enough }

theorem trim_admissible {η : Wide} {M : Model F}
    (h : Ready l b Q Δ (max C (extra l b Q Δ ξ)) A η M) :
    Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension.Admissible l b
      (thin F b ξ) (F.slice l.sheet (thin F b ξ).width)
      (central F Q Δ) Δ (trim l b ξ M) := by
  refine ⟨?_,le_rfl,thin_small F b ξ⟩
  change itemBudget l b (thin F b ξ) _ _ Δ (fineLoss F ξ) M.radius ≤ M.cost
  rw [h.radius]
  exact (le_max_right ..).trans h.enough

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote
end
