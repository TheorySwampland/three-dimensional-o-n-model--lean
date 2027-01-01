module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup.Discard

/-! The ordinary kernel and each signed active kernel split over disjoint realized parent supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup

open Finset Acceleration Turn
open Register (Geometry Packet lattice contact_iff)
open Draw (Marked Mark output Choice markedPackets mem_markedPackets Agrees Includes Available
  attached splits mem_splits fuse exteriorSet combined ensemble outside)
open Translation.Packet (packets packets_eq mem_packets)
open Translation.Vacuum (blocks distant)
open Stress.Fixed.Construction.Mesh.Root
open Precision.Count (Connected)
open Lift (marker)
open scoped Classical

variable {H r u δ : ℝ} {m : ℕ} {M A U B X Y : Finset Site}
    {S D P T V W : Finset (Finset Site)} {p q : Marked}

variable (K L : Site → ℝ)

theorem channel_product (hb : B ⊆ A) (hx : X ⊆ B) :
    channel K L A B X = (∏ y ∈ A \ B, L y) * active K L B X := by
  rw [channel,← prod_sdiff hb,active]
  refine congrArg₂ (· * ·) (prod_congr rfl fun y hy => ?_) (prod_congr rfl fun y hy => ?_)
  · have hn := (mem_sdiff.mp hy).2
    have hm : y ∉ X := fun h => hn (hx h)
    simp only [coefficient,ite_eq_right hn,ite_eq_right hm]
  simp only [coefficient,ite_eq_left hy]

theorem active_congr {X' : Finset Site} (he : ∀ y ∈ B, y ∈ X ↔ y ∈ X') :
    active K L B X = active K L B X' := by
  refine prod_congr rfl fun y hy => ?_
  simp only [he y hy]

theorem row_product (ht : Packet H T) (hd : Disjoint B (Register.support T)) (X : Finset Site) :
    active K L (B ∪ Register.support T) X =
      active K L B X * ∏ i : ↥T, active K L i.val X := by
  have he : (T : Set (Finset Site)).PairwiseDisjoint id := by
    intro Y hY Z hZ hn
    exact ((Register.apart_iff (ht.nonneg hY)).mpr (ht.apart Y hY Z hZ hn)).disjoint
  rw [active,prod_union hd]
  refine congrArg (_ * ·) ?_
  change (∏ y ∈ T.biUnion id, _) = _
  rw [prod_biUnion he,← prod_attach]
  rfl

theorem occupancy
    (h : ∀ x, x ∈ U ↔ Block.index 0 m x ∈ A) (hs : p.1 ⊆ labels H U) :
    output m p.2 ⊆ A := by
  intro y hy
  obtain ⟨i,hi,he⟩ := Draw.root hy
  obtain ⟨X,hX,hi⟩ := Register.mem_support.mp hi
  rw [← Block.mem_tile.mp he]
  exact (h i).mp ((mem_labels.mp (hs hX)).1 hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup
end
