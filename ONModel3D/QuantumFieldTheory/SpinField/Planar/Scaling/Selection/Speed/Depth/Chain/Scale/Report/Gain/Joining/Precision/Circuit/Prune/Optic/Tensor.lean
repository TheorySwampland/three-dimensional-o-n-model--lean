module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic.Room

/-! Pull the exterior observation back to one bounded table of all unassigned coordinates. The price on a point is the product of its individual slot prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic

open Network Network.Flow Acceleration Calibration
open Letter.Period.Magnetic
open Shield.Frontier.Letter.Activation.Route.Trace.Chart (Room)
open Shield.Spectator.Placed (Far)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {u w c γ : ℝ} {n j : ℕ}
    {M : Model G} (pole : Atlas.Space) (hz : ‖pole‖ = 1)

set_option maxHeartbeats 1100000
open Placement (Layout)
variable (L : Layout F u w j) (P : Slot.Local F w)
    (θ : Wide) (o : F.Tables) (hA : 1 ≤ F.protect) (hu : u < 1/2) (hw : w < 1/2)

def table : Table.Map (Fin j → Slot.Local F u) :=
  N.pull L.assemble (fun x => L.ratio x θ.val)
    L.measurable_assemble (L.measurable_ratio _) (L.cost_pos _).le
    (fun x => L.ratio_le x hA hu θ.nonneg)
    (Slot.readAt hA hw θ P.val o (F.slice o θ.width))

local notation "T₀" => table L P θ o hA hu hw

theorem tensor_eval (Y : Fin j → Slot.Mass F u) :
    Visit.test θ o hA hw P.val (L.product θ hA hu Y) =
      N.eval _ (N.tensor _ j Y) T₀ := rfl

theorem at_points (y : Fin j → Slot.Local F u) :
    (∏ i, Slot.price F θ.val (y i).val) * T₀ y =
      Visit.test θ o hA hw P.val (L.product θ hA hu (fun i => Slot.point θ (y i))) := by
  rw [tensor_eval,show (fun i => Slot.point θ (y i)) =
    (fun i => Slot.price F θ.val (y i).val • N.dirac (y i)) from rfl,
    (N.tensor (Slot.Local F u) j).map_smul_univ (fun i => Slot.price F θ.val (y i).val)
      (fun i => N.dirac (y i)),N.tensor_dirac,map_smul,_root_.smul_apply,
      N.eval_dirac,smul_eq_mul]

theorem sum {C : Type} [Fintype C] (Y : C → Fin j → Slot.Mass F u) (f : C → ℝ) :
    (∑ i, f i * Visit.test θ o hA hw P.val (L.product θ hA hu (Y i))) =
      ∑ i, f i * N.eval _ (N.tensor _ j (Y i)) T₀ := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic
end
