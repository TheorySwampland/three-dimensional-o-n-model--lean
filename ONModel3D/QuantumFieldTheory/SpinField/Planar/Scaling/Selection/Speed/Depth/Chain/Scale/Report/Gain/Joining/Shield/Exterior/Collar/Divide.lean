module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Transport

/-! Test a true signed kernel on separated inputs. The new insertion goes to one side, while the untouched side changes price. -/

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

open Activation.Record.Union (tensor tensor_product)
open Translation.Reversal.Passive (damp_factor)

namespace Step

variable (s : Step η θ) {D : Program F u r η θ B} (hs : Splits D)
    (hx : X ⊆ L) (hy : Y ⊆ R)
    (h : RoomFor r u u u X Y V) (h₁ : RoomFor r u u u L Y V)
    (h₂ : RoomFor r u u u R X V) (hv : ∀ j ∈ V, j ∈ L ↔ j ∉ R)
    (i : ℕ) {f : Table.Map (Fiber F u r V)} (hf : Stack.Symmetric s.b f)

include hs hv hf in
theorem divide_point (w : Fiber F u r X) (z : Fiber F u r Y) :
    together h s.a ((s.move D (Subset.refl V) i).testTable f) (w,z) =
      (tensor (s.move D hx i) (s.hold (Subset.refl Y))).testTable
        (together h₁ s.b f) (w,z) +
      (tensor (s.move D hy i) (s.hold (Subset.refl X))).testTable
        (together h₂ s.b f) (z,w) := by
  rw [s.test_move,s.test_move,mul_comm (damp F _ z.val),← mul_add,
    ← hs.separate hx hy h h₁ h₂ hv s.lower.le i hf w z,together,N.pull_apply,
    s.move_apply,← mul_assoc,damp_factor h]
  exact mul_assoc _ _ _

include hs hv hf in
theorem divide (x : Space F u r X) (y : Space F u r Y) :
    pair h s.a x y ((s.move D (Subset.refl V) i).testTable f) =
      pair h₁ s.b ((s.move D hx i).push x) ((s.hold (Subset.refl Y)).push y) f +
      pair h₂ s.b ((s.move D hy i).push y) ((s.hold (Subset.refl X)).push x) f := by
  rw [pair_apply,pair_apply,pair_apply,← tensor_product,← tensor_product,
    Channel.push_eval,Channel.push_eval,← N.product_swap x y,N.eval_push,← map_add]
  apply congrArg (N.eval _ (N.product x y))
  refine Table.ext fun ⟨w,z⟩ => ?_
  conv_rhs => rw [← Table.eval_apply,map_add,Table.eval_apply,Table.eval_apply]
  rw [N.pull_apply,one_mul]
  exact s.divide_point hs hx hy h h₁ h₂ hv i hf w z

end Step

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
