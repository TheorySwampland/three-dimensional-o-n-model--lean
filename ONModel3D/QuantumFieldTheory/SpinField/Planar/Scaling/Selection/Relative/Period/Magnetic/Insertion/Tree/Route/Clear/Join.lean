module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Clear.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Part
import Mathlib.Tactic.Linarith

/-! Adjoining a local diagram keeps the same cut. All its items lie on exactly the side of the cut containing the cleared center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Clear

open Finset Network Network.Flow
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Room (Ratio Fragment triangle of_fit)
open Network.Flow.Mark (Book)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} {F : Frame κ} {O Y : Flow.Family} {u : ℝ}
    {g q : Flow.Sphere} {n : ℕ} {a : Fin O.1}


variable (hc : Room.Cut F.protect F.ratio.val O g n a) (ho : Room.ClearAt F O q) (hl : Legal F.protect F.ratio.val Y.2)
    (hy : ∀ i, Room.LocalAt F.protect F.ratio.val q (Y.2 i))

include hc ho hl hy

theorem cut_join :
    Room.Cut F.protect F.ratio.val (join O Y) g n (Fin.castAdd Y.1 a) := by
  refine ⟨hc.ratio,Legal.join ho.legal hl (fun i j => (hy j).free (ho.clear i)),?_⟩
  simpa only [join,Fin.append_left] using hc.mark

omit hl in
theorem local_position {i : Item} (hi : i ∈ nodes Y) :
    Within F.protect F.ratio.val i (O.2 a) ↔ hit q.1 g = true := by
  obtain ⟨b,rfl⟩ := mem_nodes.mp hi
  have hi := hy b
  unfold Room.LocalAt at hi
  rw [hit_iff hc ho]
  refine ⟨fun hw => (ho.clear a).resolve_left (fun ha => ?_),fun ha => ?_⟩
  · apply Room.apart_excludes hc.ratio _ hw
    rw [Apart]
    linarith only [hi,ha,triangle (O.2 a).center (Y.2 b).center q.1,
      radius_flip (O.2 a).center (Y.2 b).center]
  rw [Within]
  linarith only [hi,ha,triangle (Y.2 b).center q.1 (O.2 a).center,radius_flip q.1 (O.2 a).center]

omit hl in
theorem inner_join :
    inner F.protect F.ratio.val (join O Y) (Fin.castAdd Y.1 a) =
      inner F.protect F.ratio.val O a ∪ (if hit q.1 g then nodes Y else ∅) := by
  simp only [inner,nodes_join,filter_union]
  simp only [join,Fin.append_left]
  refine congrArg (fun t : Finset Item => _ ∪ t) ?_
  ext i
  rw [mem_filter]
  by_cases hi : i ∈ nodes Y
  · rw [local_position hc ho hy hi]
    cases hit q.1 g <;> simp [hi]
  cases hit q.1 g <;> simp [hi]

omit hl in
theorem outer_join :
    outer F.protect F.ratio.val (join O Y) (Fin.castAdd Y.1 a) =
      outer F.protect F.ratio.val O a ∪ (if hit q.1 g then ∅ else nodes Y) := by
  simp only [outer,nodes_join,filter_union]
  simp only [join,Fin.append_left]
  refine congrArg (fun t : Finset Item => _ ∪ t) ?_
  ext i
  rw [mem_filter]
  by_cases hi : i ∈ nodes Y
  · have hn : i ≠ O.2 a := by
      rintro rfl
      obtain ⟨b,hb⟩ := mem_nodes.mp hi
      have he := (hy b).free (ho.clear a)
      rw [hb] at he
      exact Mark.Tree.free_irrefl hc.ratio.one hc.ratio.large.le _ he
    rw [local_position hc ho hy hi]
    cases hit q.1 g <;> simp [hi,hn]
  cases hit q.1 g <;> simp [hi]

theorem inner_nodes :
    nodes (innerPart F.ratio.val g (join O Y)) = nodes (innerPart F.ratio.val g O) ∪
      (if hit q.1 g then nodes Y else ∅) := by
  rw [nodes_inner (cut_join hc ho hl hy),inner_join hc ho hy,nodes_inner hc]
  simp only [join,Fin.append_left]
  rw [union_right_comm]

theorem outer_nodes :
    nodes (outerPart F.ratio.val F.ratio.property g (join O Y)) =
      nodes (outerPart F.ratio.val F.ratio.property g O) ∪
        (if hit q.1 g then ∅ else nodes Y) := by
  rw [nodes_outer (cut_join hc ho hl hy),outer_join hc ho hy,nodes_outer hc]
  simp only [join,Fin.append_left]
  rw [union_right_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Clear
end
