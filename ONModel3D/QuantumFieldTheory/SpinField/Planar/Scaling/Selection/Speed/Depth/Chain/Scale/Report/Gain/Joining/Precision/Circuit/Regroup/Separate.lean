module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup.Fill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Local

/-! Keep one vacancy assignment at the retained branch and let each ordinary output use its own independent one. -/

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

abbrev Far (m : ℕ) (A : Finset Site) (c : Choice m H S T) :=
  ∀ i, ↥(options m A (c i).val)

def partsEquiv (A : Finset Site) :
    Parts m A (branch p c) ≃ (↥(options m A p) × Far m A c) where
  toFun v := (v none,fun i => v (some i))
  invFun v
    | none => v.1
    | some i => v.2 i
  left_inv v := by funext i; cases i <;> rfl
  right_inv _ := rfl

def together (v : ↥(options m A p)) (w : Far m A c) :=
  v.val ∪ univ.biUnion fun i => (w i).val

theorem together_eq (v : ↥(options m A p)) (w : Far m A c) :
    collect ((partsEquiv p c A).symm (v,w)) = together p c v w := by
  ext X
  rw [mem_collect,together,mem_union,mem_biUnion]
  constructor
  · rintro ⟨_|i,h⟩
    · exact .inl h
    exact .inr ⟨i,mem_univ _,h⟩
  rintro (h|⟨i,_,h⟩)
  · exact ⟨none,h⟩
  exact ⟨some i,h⟩

set_option maxHeartbeats 800000 in
theorem separate (g : Geometry m H r u δ) (hp : Packet H p.1)
    (ht : T ∈ packets H (outside m H P M p))
    {G : Type*} [AddCommMonoid G] (A : Finset Site)
    (f : Finset (Finset Site) → G) :
    ∑ V ∈ options m A (gather p c), f V =
      ∑ v : ↥(options m A p), ∑ w : Far m A c, f (together p c v w) := by
  rw [(split g hp ht c).sum]
  let d := partsEquiv p c A
  have he := Fintype.sum_equiv d.symm (fun z => f (together p c z.1 z.2))
    (fun v => f (collect v)) (fun z => congrArg f (together_eq p c z.1 z.2).symm)
  exact he.symm.trans (Fintype.sum_prod_type _)

theorem far_options (hP : ∀ Y ∈ P, Y ⊆ A)
    (ht : T ∈ packets H (outside m H P M p)) (i : ↥T) :
    options m (A \ M) (c i).val = options m A (c i).val := by
  have hy := mem_filter.mp ((mem_packets.mp ht).1 i.property)
  have hz : output m (c i).val.2 ⊆ A \ M := by
    rw [Draw.output_choice]
    exact fun y h => mem_sdiff.mpr ⟨hP _ hy.1 h,fun hm =>
      disjoint_left.mp hy.2.disjoint h (mem_union_left _ hm)⟩
  ext V
  rw [mem_options,mem_options]
  exact ⟨fun h => h.relocate (hz.trans sdiff_subset),fun h => h.relocate hz⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup
end
