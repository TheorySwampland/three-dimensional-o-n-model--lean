module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Available

/-! Partition the children actually needed by a row, retaining all current stops whether the channel consults them or not. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster

open Finset Acceleration Turn
open Draw (Mark Marked output)
open Register (Packet Geometry lattice)
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Calibration.Parent (Length address)
open Letter.Period.Magnetic.Report (zone tile)
open Letter.Period.Magnetic.Packing (Grid)
open scoped Classical

variable {m a : ℕ} {H r u δ t : ℝ} {V W U A M Z B X Y : Finset Site}
    {D S T : Finset (Finset Site)} {p q : Marked}
    {x y z : Site} {i : Grid m} {J : Finset (Grid m)}

def claim (J : Finset (Grid m)) (Y : Finset Site) (D : Finset (Finset Site)) :=
  Register.support D ∪ coreSites J Y

theorem claim_eq (J : Finset (Grid m)) (Y : Finset Site) (D : Finset (Finset Site)) :
    claim J Y D = Register.support D ∪ Raise.children J Y D := by
  rw [claim,Raise.children,coreSites]
  ext
  simp only [mem_union,mem_sdiff]
  tauto

theorem core_disjoint (h : Disjoint Y Z) (J : Finset (Grid m)) :
    Disjoint (coreSites J Y) (coreSites J Z) :=
  disjoint_left.mpr fun _ hy hz => disjoint_left.mp h (parent hy) (parent hz)

theorem prevents (g : Geometry m H r u δ) (hp : Packet H p.1)
    (hm : B.image (Block.index 0 m) ⊆ M)
    (ho : (lattice H).Apart (output m p.2) M) :
    Disjoint (Register.support p.1) B := by
  have h := Draw.covers (S := p.1) g hm p Subset.rfl hp ho
  refine disjoint_left.mpr fun x hx hb => ?_
  obtain ⟨X,hX,hx⟩ := Register.mem_support.mp hx
  exact (mem_filter.mp (h hX)).2 x hx x hb ((lattice H).self _)

theorem avoids (g : Geometry m H r u δ) (hp : Packet H p.1)
    (hm : B.image (Block.index 0 m) ⊆ M)
    (ho : (lattice H).Apart Y M) (he : output m p.2 ⊆ Y)
    (hd : D ⊆ p.1) (J : Finset (Grid m)) : Disjoint (claim J Y D) B := by
  rw [claim,disjoint_union_left]
  refine ⟨?_,disjoint_left.mpr fun x hx hb => disjoint_left.mp ho.disjoint
    (parent hx) (hm (mem_image_of_mem _ hb))⟩
  exact Disjoint.mono (biUnion_subset_biUnion_of_subset_left id hd) Subset.rfl
    (prevents g hp hm (ho.restrict he Subset.rfl))

theorem separated {E : Finset (Finset Site)} (hJ : Core H J) (g : Geometry m H r u δ)
    (hp : Packet H p.1) (hq : Packet H q.1) (hd : D ⊆ p.1) (he : E ⊆ q.1)
    (hy : output m p.2 ⊆ Y) (hz : output m q.2 ⊆ Z)
    (ho : (lattice H).Apart Y Z) : Disjoint (claim J Y D) (claim J Z E) := by
  have h₁ : Register.support D ⊆ Register.support p.1 := biUnion_subset_biUnion_of_subset_left id hd
  have h₂ : Register.support E ⊆ Register.support q.1 := biUnion_subset_biUnion_of_subset_left id he
  rw [claim,claim,disjoint_union_left,disjoint_union_right,disjoint_union_right]
  refine ⟨⟨?_,Disjoint.mono h₁ Subset.rfl
    (hJ.disjoint g hp ((ho.restrict hy Subset.rfl).disjoint))⟩,
    ⟨(Disjoint.mono h₂ Subset.rfl (hJ.disjoint g hq
      (ho.flip.restrict hz Subset.rfl).disjoint)).symm,core_disjoint ho.disjoint J⟩⟩
  refine disjoint_left.mpr fun x hx hz' => ?_
  obtain ⟨X,hX,hx⟩ := Register.mem_support.mp (h₁ hx)
  obtain ⟨Y,hY,hx'⟩ := Register.mem_support.mp (h₂ hz')
  have h := Draw.distinct g hp hq (ho.restrict hy hz) hX hY hx hx'
  rw [sub_self,norm_zero] at h
  exact g.positive.not_ge h.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster
end
