module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Tensor.One

/-! The reflected copy exchanges the two signs. If the original packet
and its mirror are disjoint, the single-layer square is another separated
table entry, with repetitions allowed within each sign. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Filter QFTInfra.Foundation
open Replica.Free (Dose)

variable {ν : State} {z : UnitFn} {Δ : ℝ} {L : Filter Stage}
    {P N : Stage → List Dose} {X Y : List (Point 2)}

theorem Packet.one_bound_of_disjoint_on (hp : Packet L P X) (hn : Packet L N Y) (hl : L ≤ fine)
    (h : SeparatedBound ν z) (hd : X.Disjoint Y)
    {w : Ring.Wall} (hw : ((X ++ Y).map w.mirror).Disjoint (X ++ Y)) :
    ∃ C : ℝ, ∀ᶠ a in L,
      |one ν z a.2 w.axis (w.height a.2) (P a) (N a) (P a) (N a)| ≤ C := by
  rw [List.map_append,List.disjoint_append_left,List.disjoint_append_right,
    List.disjoint_append_right] at hw
  have hP := (hn.mirror hl w).append hp hl hw.2.1
  have hN := (hp.mirror hl w).append hn hl hw.1.2
  refine hP.value_bound_on hN hl h ?_
  rw [List.disjoint_append_left,List.disjoint_append_right,List.disjoint_append_right]
  exact ⟨⟨hd.symm.map w.mirror_injective,hw.2.2⟩,⟨hw.1.1.symm,hd⟩⟩

theorem Packet.one_bound_on (hp : Packet L P X) (hn : Packet L N Y) (hl : L ≤ fine)
    (h : SeparatedBound ν z) (hd : X.Disjoint Y)
    {w : Ring.Wall} (hw : ∀ x ∈ X ++ Y, 0 < w.gap x) :
    ∃ C : ℝ, ∀ᶠ a in L,
      |one ν z a.2 w.axis (w.height a.2) (P a) (N a) (P a) (N a)| ≤ C := by
  refine hp.one_bound_of_disjoint_on hn hl h hd ?_
  intro y hy hy'
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  have he := hw _ hy'
  rw [w.mirror_gap] at he
  exact (neg_neg_of_pos (hw x hx)).asymm he

theorem Packet.one_bound_other_on (hp : Packet L P X) (hn : Packet L N Y) (hl : L ≤ fine)
    (h : SeparatedBound ν z) (hd : X.Disjoint Y)
    {w : Ring.Wall} (hw : ∀ x ∈ X ++ Y, w.gap x < 0) :
    ∃ C : ℝ, ∀ᶠ a in L,
      |one ν z a.2 w.axis (w.height a.2) (P a) (N a) (P a) (N a)| ≤ C := by
  refine hp.one_bound_of_disjoint_on hn hl h hd ?_
  intro y hy hy'
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  have he := hw _ hy'
  rw [w.mirror_gap] at he
  exact (neg_pos.mpr (hw x hx)).asymm he

theorem Packet.one_bound_of_disjoint (hp : Packet L P X) (hn : Packet L N Y) (hl : L ≤ fine)
    (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ)) (hd : X.Disjoint Y)
    {w : Ring.Wall} (hw : ((X ++ Y).map w.mirror).Disjoint (X ++ Y)) :
    ∃ C : ℝ, ∀ᶠ a in L,
      |one ν z a.2 w.axis (w.height a.2) (P a) (N a) (P a) (N a)| ≤ C := by
  have _ := hg
  exact hp.one_bound_of_disjoint_on hn hl h.separated hd hw

theorem Packet.one_bound (hp : Packet L P X) (hn : Packet L N Y) (hl : L ≤ fine)
    (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ)) (hd : X.Disjoint Y)
    {w : Ring.Wall} (hw : ∀ x ∈ X ++ Y, 0 < w.gap x) :
    ∃ C : ℝ, ∀ᶠ a in L,
      |one ν z a.2 w.axis (w.height a.2) (P a) (N a) (P a) (N a)| ≤ C := by
  have _ := hg
  exact hp.one_bound_on hn hl h.separated hd hw

theorem Packet.one_bound_other (hp : Packet L P X) (hn : Packet L N Y) (hl : L ≤ fine)
    (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ)) (hd : X.Disjoint Y)
    {w : Ring.Wall} (hw : ∀ x ∈ X ++ Y, w.gap x < 0) :
    ∃ C : ℝ, ∀ᶠ a in L,
      |one ν z a.2 w.axis (w.height a.2) (P a) (N a) (P a) (N a)| ≤ C := by
  have _ := hg
  exact hp.one_bound_other_on hn hl h.separated hd hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
