module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Silent

/-! An exterior point is charged at its own graph price. Testing against these points determines every signed exterior reading and is invariant under regrouping. -/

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

open Stress.Fixed.Construction.Mesh.Root (embed)
variable {H A Z U Y₀ Y₁ : Finset Site} {n : ℕ}

open Acceleration.Support (point)
open Precision.Shuffle (splitAt)

variable (h : RoomFor r u u u X Y V) (a : Wide)
    (μ : Input F u r X) (P : Reading F u r V) (m : ℕ)

theorem pair_point (x : Space F u r X) (z : Fiber F u r Y)
    (f : Table.Map (Fiber F u r V)) :
    pair h a x (point a z) f =
      N.eval _ x (Slot.price F a.val z.val • view h a z f) := by
  simp only [pair_apply,point,map_smul,_root_.smul_apply,smul_eq_mul,N.eval_product]
  rfl

theorem exterior_point (hp : ∀ j, Stack.Symmetric a (P a j)) (z : Fiber F u r Y) :
    value h a μ (point a z) P m =
      Slot.price F a.val z.val * exterior h a μ P m z := by
  rw [value_exterior h a μ P m hp,point,map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac]

theorem value_point (hp : ∀ j, Stack.Symmetric a (P a j))
    (he : ∀ z, value h a μ (point a z) P m = 0) (ν : Space F u r Y) :
    value h a μ ν P m = 0 := by
  refine value_dirac h a μ P m hp (fun z => ?_) ν
  have hz := he z
  rw [exterior_point h a μ P m hp] at hz
  rw [value_exterior h a μ P m hp,N.eval_dirac]
  exact (mul_eq_zero.mp hz).resolve_left (price_pos ..).ne'

theorem point_congr (h' : RoomFor r u u u X U V) (hp : ∀ j, Stack.Symmetric a (P a j))
    (z : Fiber F u r Y) (w : Fiber F u r U) (he : nodes z.val = nodes w.val) :
    value h a μ (point a z) P m = value h' a μ (point a w) P m := by
  refine Precision.Shuffle.congr fun i j _ => ?_
  rw [pair_point,pair_point]
  apply congrArg (N.eval _ (μ i))
  refine Table.ext fun x => ?_
  change Slot.price F a.val z.val * view h a z (P a j) x =
    Slot.price F a.val w.val * view h' a w (P a j) x
  apply mul_left_cancel₀ (price_pos F a.val x.val).ne'
  rw [mul_left_comm,mul_left_comm (Slot.price F a.val x.val),view_price,view_price]
  exact hp j _ _ ((nodes_join ..).trans ((congrArg (nodes x.val ∪ ·) he).trans
    (nodes_join ..).symm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
