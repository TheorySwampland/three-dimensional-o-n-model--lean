module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Factor.Commute

/-! Move a signed input along the relative evolution on the left component alone. The measure is independent of the size or location of the region on the right. -/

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
open Activation.Route.Trace
open Slot (price price_pos)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {r u B : ℝ} {a b η θ : Wide}
    {X Y V L R : Finset Site}

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

namespace Step

variable (s : Step η θ)

def scatter (s : Step η θ) (D : Program F u r η θ B) (Y : Finset Site)
    (m : ℕ) (x : Space F u r X) : Space F u r (X ∪ Y) :=
  match m with
  | 0 => (s.hold subset_union_left).push x
  | n+1 =>
    ((n+1:ℕ):ℝ)⁻¹ • ∑ i ∈ range (n+1),
      (scatter s.back D Y (n-i) (s.front.hit D i x) -
        s.back.hit D i (scatter s.front D Y (n-i) x))
termination_by m
decreasing_by all_goals omega

theorem pair_sub (h : RoomFor r u u u X R V) (a : Wide)
    (x z : Space F u r X) (y : Space F u r R) (f : Table.Map (Fiber F u r V)) :
    pair h a (x-z) y f = pair h a x y f - pair h a z y f := by
  simp only [pair_apply,N.eval_product,map_sub,_root_.sub_apply]

theorem scatter_step (D : Program F u r η θ B) (Y : Finset Site)
    (m : ℕ) (x : Space F u r X) (y : Space F u r R)
    (h : RoomFor r u u u (X ∪ Y) R (V ∪ Y))
    (f : Table.Map (Fiber F u r (V ∪ Y))) :
    ((m+1:ℕ):ℝ) * pair h s.b (s.scatter D Y (m+1) x) (s.keep y) f =
      ∑ i ∈ range (m+1),
        (pair h s.b (s.back.scatter D Y (m-i) (s.front.hit D i x)) (s.keep y) f -
          pair h s.b (s.back.hit D i (s.front.scatter D Y (m-i) x)) (s.keep y) f) := by
  rw [scatter,pair_smul,mul_inv_cancel_left₀ (Nat.cast_pos.mpr (Nat.succ_pos m)).ne',
    pair_sum]
  exact sum_congr rfl fun _ _ => pair_sub ..

end Step

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
