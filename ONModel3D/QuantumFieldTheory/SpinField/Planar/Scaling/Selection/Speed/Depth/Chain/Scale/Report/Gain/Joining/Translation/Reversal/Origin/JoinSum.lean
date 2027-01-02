module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.JoinStamp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Subset

/-! Convolve the two finite sums over marked sets at their exact degrees. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset Network Network.Flow Acceleration Calibration
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Support (Space Fiber)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed
open Direct.Stack (Same Symmetric)
open Mark.Tree (nodes nodes_join)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v w r : ℝ} {X Y Z : Finset Site} {η : Wide}

open Translation.Reversal.Passive (Joins Legal both)
open Precision.Seed (stamp Mark)
variable {T : Finset Site} {k : ℕ} {h : RoomFor r u u u X Y (X ∪ Y)}
set_option maxHeartbeats 1000000

theorem join_sum (hd : Disjoint X Y)
    (p : ∀ i, ↥(X.powersetCard i) → Space F u r X)
    (q : ∀ i, ↥(Y.powersetCard i) → Space F u r Y)
    (s : ↥((X ∪ Y).powersetCard k) → Space F u r (X ∪ Y))
    (he : ∀ i, ∀ hi : i ≤ k, ∀ a b, Same η (s ⟨_,join_mem hd hi a b⟩)
      (h.glue η (p i a) (q (k-i) b)))
    (f : Table.Map (Mark F u r (X ∪ Y))) (hf : Legal (X ∪ Y) η f) :
    N.eval _ (∑ z, Precision.Seed.stamp F u r (X ∪ Y) z.val (s z)) f =
      ∑ i ∈ range (k+1), N.eval _ (N.product
        (∑ a, Precision.Seed.stamp F u r X a.val (p i a))
        (∑ b, Precision.Seed.stamp F u r Y b.val (q (k-i) b))) (both h η f) := by
  rw [map_sum,_root_.sum_apply]
  let g := fun (i : ℕ) (a : ↥(X.powersetCard i)) (b : ↥(Y.powersetCard (k-i))) =>
    N.eval _ (N.product (Precision.Seed.stamp F u r X a.val (p i a))
      (Precision.Seed.stamp F u r Y b.val (q (k-i) b))) (both h η f)
  refine (sum_splice hd _ g (fun i hi a b => stamp_join
    (mem_powersetCard.mp a.property).1 (mem_powersetCard.mp b.property).1
    (he i hi a b) f hf)).trans ?_
  refine sum_congr rfl fun i _ => ?_
  simp only [g,map_sum,_root_.sum_apply]
  exact sum_comm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
