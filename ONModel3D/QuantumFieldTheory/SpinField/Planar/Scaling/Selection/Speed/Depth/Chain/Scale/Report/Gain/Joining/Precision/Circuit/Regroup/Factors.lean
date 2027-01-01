module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup.Expand

/-! Factor the perturbed kernel into its retained block, standard inactive letters and the exact signed kernels in marked output rows. -/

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

variable (p : Marked) (c : Choice m H S T)
    (g : Geometry m H r u δ) (hp : Packet H p.1)
    (ht : T ∈ packets H (outside m H P M p))
    (K L : Site → ℝ)

include g hp ht in
theorem title_union :
    output m (gather p c).2 = output m p.2 ∪ Register.support T := by
  have he := split g hp ht c
  have hd : Disjoint p.1 (combined (ensemble c)).1 := by
    refine disjoint_left.mpr fun X hX hx => ?_
    obtain ⟨i,hi⟩ := (Draw.mem_assemble (c := c)).mp hx
    exact disjoint_left.mp (he.distinct none (some i) (by simp)) hX hi
  have h₁ : Agrees p (gather p c) := Draw.fuse_first ⟨p,combined (ensemble c)⟩
  have h₂ : Agrees (combined (ensemble c)) (gather p c) := Draw.fuse_second (v := ⟨p,combined (ensemble c)⟩) hd
  rw [← Draw.partition_output c g (allowed (mem_packets.mp ht).2),h₁.output_eq,h₂.output_eq,
    ← union_biUnion]
  rfl

def factors (K L : Site → ℝ) (v : ↥(options m (A \ M) p)) (w : Far m (A \ M) c) :=
  ((∏ y ∈ A \ ((M ∪ output m p.2) ∪ Register.support T), L y) *
    (active K L (M ∪ output m p.2) (discarded m p v.val) *
    ∏ i, active K L i.val (discarded m (c i).val (w i).val)))

include g hp ht in
theorem factor (hM : M ⊆ A) (h₁ : output m p.2 ⊆ A) (h₂ : Register.support T ⊆ A)
    (v : ↥(options m (A \ M) p)) (w : Far m (A \ M) c) :
    channel K L A (M ∪ output m (gather p c).2) (discarded m (gather p c) (together p c v w)) =
      factors p c K L v w := by
  let z := (partsEquiv p c (A \ M)).symm (v,w)
  have hg := split g hp ht c
  have hx : discarded m (gather p c) (collect z) ⊆ output m (gather p c).2 := (hg.combine z).inside
  have hu := title_union p c g hp ht
  have hs : M ∪ output m (gather p c).2 ⊆ A := by
    rw [hu]
    exact union_subset hM (union_subset h₁ h₂)
  rw [← together_eq,channel_product K L hs (hx.trans subset_union_right),hu,← union_assoc,
    row_product K L (mem_packets.mp ht).2 (apart ht).flip.disjoint,factors]
  refine congrArg (_ * ·) (congrArg₂ (· * ·) (active_congr K L (fun y hy =>
    hg.discarded_near z none hy)) (prod_congr rfl fun i _ => ?_))
  refine active_congr K L fun y hy => hg.discarded_at z (some i) ?_
  change y ∈ output m (c i).val.2
  rwa [Draw.output_choice]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup
end
