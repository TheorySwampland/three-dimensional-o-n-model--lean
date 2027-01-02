module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Domain

/-! Enlarge either component of a coherent measurement while preserving its signed value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar

open Finset Filter Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Channel damp drop price_damp)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed (Bare)
open Translation.Reversal.Direct
open Activation.Route.Trace (enlarge measurable_enlarge)
open Slot (price price_pos)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {r u B : ℝ} {a b η θ : Wide}
    {X Y V L R : Finset Site}

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {U W S : Finset Site} {T : Tables F u r}

theorem insert_pair (ht : Coherent η T) (ha : η.val ≤ a.val)
    (h : RoomFor r u u u X V U) (g : RoomFor r u u u Y V W)
    (hX : X ⊆ Y) (μ : Space F u r X) (ν : Space F u r V) (j : ℕ) :
    pair h a μ ν (T U a j) = pair g a (N.reindex (enlarge hX) (measurable_enlarge hX) μ)
      ν (T W a j) := by
  rw [pair_apply,pair_apply,N.eval_product,N.eval_product,N.eval_reindex]
  refine congrArg (N.eval _ μ) (Table.ext fun w => ?_)
  rw [N.pre_apply,N.average_apply,N.average_apply]
  refine congrArg (N.eval _ ν) (Table.ext fun z => ?_)
  rw [N.slice_apply,N.slice_apply,together,together,N.pull_apply,N.pull_apply]
  have he := ht ha ha j (h.joined (w,z)) (g.joined (enlarge hX w,z)) rfl
  have hp := (price_pos F a.val (h.joined (w,z)).val).ne'
  have he' : T U a j (h.joined (w,z)) = T W a j (g.joined (enlarge hX w,z)) :=
    mul_left_cancel₀ hp he
  exact congrArg (RoomFor.factor a (w,z) * ·) he'

theorem insert_pair_right (ht : Coherent η T) (ha : η.val ≤ a.val)
    (h : RoomFor r u u u V X U) (g : RoomFor r u u u V Y W)
    (hX : X ⊆ Y) (μ : Space F u r V) (ν : Space F u r X) (j : ℕ) :
    pair h a μ ν (T U a j) = pair g a μ
      (N.reindex (enlarge hX) (measurable_enlarge hX) ν) (T W a j) := by
  rw [pair_swap h _ _ _ (ht.invariant ha j),pair_swap g _ _ _ (ht.invariant ha j)]
  exact insert_pair ht ha h.swap g.swap hX ν μ j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
