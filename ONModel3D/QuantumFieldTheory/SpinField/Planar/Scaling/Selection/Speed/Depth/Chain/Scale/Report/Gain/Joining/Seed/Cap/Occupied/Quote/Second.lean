module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote.Extra
import Mathlib.Tactic.Linarith

/-! Both price bounds hold on the original frame, with identical guard, radius and cost. -/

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


variable [Fintype κ]
    {l : Grade.Gain F o} {b : Book κ} {Q : FieldLaw 2} {Δ : ℝ}

theorem second {η : Wide} {M : Model F}
    (h : Ready l b Q Δ (max C (extra l b Q Δ ξ)) A η M) (hξ : 0 < ξ) :
    Ready l b Q Δ C A (thin F b ξ) (trim l b ξ M) ∧
    32^3 * (trim l b ξ M).loss ≤ ξ ∧
    (thin F b ξ).val + (trim l b ξ M).loss ≤ ξ := by
  refine ⟨?_,fineLoss_le F hξ,thin_affordable F b hξ⟩
  refine ⟨h.guard,h.radius,?_,(thin_le F b ξ).trans (min_le_left ..),
    rfl,h.affordable,(primary h).enough,?_,?_,trim_admissible h⟩
  · exact (min_le_left ..).trans (min_le_left ..)
  · exact ⟨h.geometry.large,h.geometry.long,h.geometry.pos,h.geometry.surround,h.geometry.fit⟩
  change fineLoss F ξ * Arm.width F M.radius ≤ 1
  rw [h.radius]
  rcases le_total (Arm.width F 24) 0 with hw|hw
  · exact (mul_nonpos_of_nonneg_of_nonpos (fineLoss_pos F ξ).le hw).trans zero_le_one
  exact (mul_le_mul_of_nonneg_right (min_le_left ..) hw).trans (loss_small F)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote
end
