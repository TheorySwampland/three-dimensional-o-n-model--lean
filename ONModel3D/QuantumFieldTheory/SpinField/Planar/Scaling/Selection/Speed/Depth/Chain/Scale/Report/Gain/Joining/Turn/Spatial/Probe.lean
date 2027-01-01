module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Coordinates

/-! Read the entire moving column before restricting to the fixed subspace. On a rotated word its probe agrees exactly with the original probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment

open Critical Reference
set_option maxRecDepth 4096
open Selection.Network Selection.Network.Flow
open Selection.Network.Eliminate (low Label averaged realize bandTurn bandTurn_apply bandTurn_mul)
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixed sector action action_flow action_starProjection)
open Recovery.Letter.Restart.Symmetry (Group3)
open Coordinate (chart)
open Grade.Fixed (includeBand reduceBand)
open scoped RealInnerProductSpace Classical

namespace Price

variable {κ : Type} [Fintype κ] {Q : FieldLaw 2} {Δ P p : ℝ}
    (sp : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ P))
local notation "L" => low Q Δ p
local notation "Z" => sector sp.system sp.orthogonal p
local notation "turn" => bandTurn sp.system sp.orthogonal

variable {F : Frame κ}

theorem moved_front (h : Mark.Group.Band.Covariant sp e (Mark.column F ℝ)) (g : Group3)
    (x : κ → ℝ) :
    Mark.Group.action ℝ g (Mark.fill (Mark.column F ℝ) x) =
      Mark.fill (Mark.column F ℝ) (rotate sp e g x) := by
  obtain ⟨y,rfl⟩ := (chart e).surjective x
  rw [rotate_apply,ContinuousLinearEquiv.symm_apply_apply]
  simpa only [Mark.fill_apply,Coordinate.component,Algebra.algebraMap_self,RingHom.id_apply]
    using h.expand g y

open Recovery.Letter (Word)
open Carrier.Spin (carryWord)
open Acceleration.Menu (Signal fold)
variable {A : Type} [Fintype A] {u r σ : ℝ} {m j i b k : ℕ}
    {s : Signal A F u Δ σ} {β : Group3 →* Equiv.Perm A}

theorem moved_probe (h : Mark.Group.Band.Covariant sp e (Mark.column F ℝ))
    (ht : Natural s β) (hr : ClearAt F r) (g : Group3) (w : Word A m) (x : κ → ℝ) :
    fold F (fun a => s.weight r m j i b k (F.ends.inner a) (carryWord β g m w))
      (rotate sp e g x) = fold F (fun a => s.weight r m j i b k (F.ends.inner a) w) x := by
  rw [← fold_at,← fold_at,← moved_front sp e h,turn_column ht g hr,Equiv.symm_apply_apply]

end Price

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
