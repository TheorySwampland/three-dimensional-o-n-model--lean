module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Price

/-! Transport a product of signed inputs between prices. Each damping factor is applied to its own input before the two regions are joined. -/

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

variable (s : Step η θ) (h : RoomFor r u u u X Y V) (h₁ : RoomFor r u u u L Y V)
    (hx : X ⊆ L) (w : Fiber F u r X) (z : Fiber F u r Y)

theorem test_hold (f : Table.Map (Fiber F u r V)) :
    (tensor (s.hold hx) (s.hold (Subset.refl Y))).testTable (together h₁ s.b f) (w,z) =
      (damp F (s.a.val-s.b.val) w.val * damp F (s.a.val-s.b.val) z.val) *
        (RoomFor.factor s.b (w,z) * f (h.joined (w,z))) := by
  change N.eval _ (N.product (damp F _ w.val • N.dirac (enlarge hx w))
    (damp F _ z.val • N.dirac z)) (together h₁ s.b f) = _
  simp only [map_smul,_root_.smul_apply,smul_eq_mul,N.product_dirac,N.eval_dirac,
    together,N.pull_apply,mul_assoc]
  exact mul_left_comm _ _ _

theorem test_move (D : Program F u r η θ B) (i : ℕ) (f : Table.Map (Fiber F u r V)) :
    (tensor (s.move D hx i) (s.hold (Subset.refl Y))).testTable (together h₁ s.b f) (w,z) =
      (damp F (s.a.val-s.b.val) w.val * damp F (s.a.val-s.b.val) z.val) *
        N.eval _ ((plain (D L)).run s.b i (enlarge hx w)) (view h₁ s.b z f) := by
  change N.eval _ (N.product (damp F _ w.val • (plain (D L)).run s.b i (enlarge hx w))
    (damp F _ z.val • N.dirac z)) (together h₁ s.b f) = _
  simp only [map_smul,_root_.smul_apply,smul_eq_mul,mul_assoc]
  exact mul_left_comm _ _ _

theorem move_apply (D : Program F u r η θ B) (i : ℕ)
    (f : Table.Map (Fiber F u r L)) :
    (s.move D hx i).testTable f w = damp F (s.a.val-s.b.val) w.val *
      N.eval _ ((plain (D L)).run s.b i (enlarge hx w)) f := by
  change N.eval _ (damp F _ w.val • (plain (D L)).run s.b i (enlarge hx w)) f = _
  rw [map_smul,_root_.smul_apply,smul_eq_mul]

theorem pair_hold {f g : Table.Map (Fiber F u r V)}
    (hf : ∀ v, f v = damp F (s.a.val-s.b.val) v.val * g v)
    (x : Space F u r X) (y : Space F u r Y) :
    pair h s.a x y f =
      pair h₁ s.b ((s.hold hx).push x) ((s.hold (Subset.refl Y)).push y) g := by
  rw [pair_apply,pair_apply,← tensor_product,Channel.push_eval]
  apply congrArg (N.eval _ (N.product x y))
  refine Table.ext fun ⟨w,z⟩ => ?_
  rw [s.test_hold h,together,N.pull_apply,hf,← mul_assoc,damp_factor h]
  exact mul_assoc _ _ _

end Step

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
