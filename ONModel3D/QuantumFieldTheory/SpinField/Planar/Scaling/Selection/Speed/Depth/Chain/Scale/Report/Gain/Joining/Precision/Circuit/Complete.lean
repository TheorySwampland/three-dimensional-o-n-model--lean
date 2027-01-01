module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Marker
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Branch

/-! The completed packet preserves every existing mark and contributes no extra averaging cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Acceleration Turn
open Draw (Marked Mark markedPackets mem_markedPackets Agrees output)
open Register (Geometry Packet)
open Stress.Fixed.Construction.Mesh.Root
open Lift (marker marked_only supplement)
open scoped Classical

variable {H r u δ : ℝ} {m : ℕ} {M A : Finset Site}
    {V D S : Finset (Finset Site)} {p q : Marked}

def markerRow (m : ℕ) (A : Finset Site) : Marked :=
  ⟨A.image (marker m),fun X => ⟨Register.anchor X.val,Register.anchor_mem (by
    obtain ⟨X,hX⟩ := X
    obtain ⟨y,_,rfl⟩ := mem_image.mp hX
    exact singleton_nonempty _)⟩⟩

def complete (m : ℕ) (p : Marked) (A : Finset Site) : Marked :=
  Draw.fuse ⟨p,markerRow m A⟩

theorem complete_fst (m : ℕ) (p : Marked) (A : Finset Site) :
    (complete m p A).1 = supplement m p.1 A := rfl

theorem complete_agrees (m : ℕ) (p : Marked) (A : Finset Site) :
    Agrees p (complete m p A) := Draw.fuse_first ⟨p,markerRow m A⟩

theorem complete_orig (m : ℕ) (p : Marked) (A : Finset Site) :
    Draw.part (complete m p A) p.1 = p :=
  (Draw.part_agrees (complete_agrees m p A).1).eq_of_fst (complete_agrees m p A)
    (Draw.part_fst (complete_agrees m p A).1)

theorem complete_price (h : Disjoint A (output m p.2)) :
    Draw.price (complete m p A).1 = Draw.price p.1 := by
  rw [complete_fst,supplement,Draw.price_union (insert_apart h).symm]
  have h₁ : Draw.price (A.image (marker m)) = 1 := by
    rw [Draw.price_product]
    refine prod_eq_one fun X hX => ?_
    obtain ⟨y,_,rfl⟩ := mem_image.mp hX
    rw [marker,card_singleton,Nat.cast_one,inv_one]
  rw [h₁,mul_one]

theorem complete_inside (g : Geometry m H r u δ) (he : ∀ y ∈ M, marker m y ∈ S)
    (hp : p ∈ markedPackets H S) (ha : A ⊆ M \ output m p.2) :
    complete m p A ∈ markedPackets H S := by
  obtain ⟨hs,h⟩ := mem_markedPackets.mp hp
  have hd : Disjoint A (output m p.2) :=
    disjoint_left.mpr fun _ hy => (mem_sdiff.mp (ha hy)).2
  refine mem_markedPackets.mpr ⟨union_subset hs ?_,insert_packet g h hd⟩
  exact image_subset_iff.mpr fun y hy => he _ (mem_sdiff.mp (ha hy)).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
