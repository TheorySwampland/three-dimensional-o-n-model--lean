module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Outer

/-! The reflected square only needs two disjoint signs and disjointness
from its mirror. The bound is taken along the original tail of states. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Collision Filter QFTInfra.Foundation
open FirstZero.Return (Tail)
open FirstZero.Orbit (fine fine_le)
open Cloud (Stage Packet one)
open Replica.Free (Dose)

variable {ν : Path} {z : UnitFn} {U : Tail} {L : Filter Stage}
    {P N : Stage → List Dose} {X Y : List (Point 2)}

theorem SeparatedBound.one_bound_of_disjoint_on (hp : Packet L P X) (hn : Packet L N Y) (hl : L ≤ fine U)
    (h : SeparatedBound ν z U) (hd : X.Disjoint Y)
    {w : Ring.Wall} (hw : ((X ++ Y).map w.mirror).Disjoint (X ++ Y)) :
    ∃ C : ℝ, ∀ᶠ a in L,
      |one (ν a.2) z a.2 w.axis (w.height a.2) (P a) (N a) (P a) (N a)| ≤ C := by
  rw [List.map_append,List.disjoint_append_left,List.disjoint_append_right,
    List.disjoint_append_right] at hw
  have hf := hl.trans (fine_le U)
  have hP := (hn.mirror hf w).append hp hf hw.2.1
  have hN := (hp.mirror hf w).append hn hf hw.1.2
  refine h.value_bound_on hP hN hl ?_
  rw [List.disjoint_append_left,List.disjoint_append_right,List.disjoint_append_right]
  exact ⟨⟨hd.symm.map w.mirror_injective,hw.2.2⟩,⟨hw.1.1.symm,hd⟩⟩

theorem SeparatedBound.one_bound_on (hp : Packet L P X) (hn : Packet L N Y) (hl : L ≤ fine U)
    (h : SeparatedBound ν z U) (hd : X.Disjoint Y)
    {w : Ring.Wall} (hw : ∀ x ∈ X ++ Y, 0 < w.gap x) :
    ∃ C : ℝ, ∀ᶠ a in L,
      |one (ν a.2) z a.2 w.axis (w.height a.2) (P a) (N a) (P a) (N a)| ≤ C := by
  refine SeparatedBound.one_bound_of_disjoint_on hp hn hl h hd ?_
  intro y hy hy'
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  have he := hw _ hy'
  rw [w.mirror_gap] at he
  exact (neg_neg_of_pos (hw x hx)).asymm he

theorem SeparatedBound.one_bound_other_on (hp : Packet L P X) (hn : Packet L N Y) (hl : L ≤ fine U)
    (h : SeparatedBound ν z U) (hd : X.Disjoint Y)
    {w : Ring.Wall} (hw : ∀ x ∈ X ++ Y, w.gap x < 0) :
    ∃ C : ℝ, ∀ᶠ a in L,
      |one (ν a.2) z a.2 w.axis (w.height a.2) (P a) (N a) (P a) (N a)| ≤ C := by
  refine SeparatedBound.one_bound_of_disjoint_on hp hn hl h hd ?_
  intro y hy hy'
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  have he := hw _ hy'
  rw [w.mirror_gap] at he
  exact (neg_pos.mpr (hw x hx)).asymm he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
