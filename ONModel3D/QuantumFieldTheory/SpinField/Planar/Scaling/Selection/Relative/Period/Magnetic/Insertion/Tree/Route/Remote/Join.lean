module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Remote.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Part

/-! Adjoining a local diagram keeps the same cut. All its items lie on exactly the side of the cut containing the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Remote

open Finset Network Network.Flow
open Network.Flow.Mark.Tree (Clear Surround nodes mem_nodes nodes_join)
open Network.Flow.Room (Ratio Fragment triangle of_fit)
open Network.Flow.Mark (Book)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} {F : Frame κ} {O Y : Flow.Family} {u : ℝ}
    {g : Flow.Sphere} {n : ℕ} {a : Fin O.1}


variable (hc : Room.Cut F.protect F.ratio.val O g n a) (ho : Mark.Book.Remote F O) (hf : Fit F) (hu : u < 1/2)
    (hy : Slot.ValidLocal F u Y)

include hc ho hf hu hy

theorem cut_join :
    Room.Cut F.protect F.ratio.val (join O Y) g n (Fin.castAdd Y.1 a) := by
  refine ⟨hc.ratio,ho.join hf hu hy,?_⟩
  simpa only [join,Fin.append_left] using hc.mark

theorem local_position {i : Item} (hi : i ∈ nodes Y) :
    Within F.protect F.ratio.val i (O.2 a) ↔ hit 0 g = true :=
  ((ho.insert hf hu hy).inner _ (mem_nodes.mpr ⟨a,rfl⟩) _ hi).trans (hit_iff hc ho).symm

theorem inner_join :
    inner F.protect F.ratio.val (join O Y) (Fin.castAdd Y.1 a) =
      inner F.protect F.ratio.val O a ∪ (if hit 0 g then nodes Y else ∅) := by
  simp only [inner,nodes_join,filter_union]
  simp only [join,Fin.append_left]
  refine congrArg (fun t : Finset Item => _ ∪ t) ?_
  ext i
  rw [mem_filter]
  by_cases hi : i ∈ nodes Y
  · rw [local_position hc ho hf hu hy hi]
    cases hit 0 g <;> simp [hi]
  cases hit 0 g <;> simp [hi]

theorem outer_join :
    outer F.protect F.ratio.val (join O Y) (Fin.castAdd Y.1 a) =
      outer F.protect F.ratio.val O a ∪ (if hit 0 g then ∅ else nodes Y) := by
  simp only [outer,nodes_join,filter_union]
  simp only [join,Fin.append_left]
  refine congrArg (fun t : Finset Item => _ ∪ t) ?_
  ext i
  rw [mem_filter]
  by_cases hi : i ∈ nodes Y
  · have hn : i ≠ O.2 a := by
      rintro rfl
      exact disjoint_left.mp (ho.insert hf hu hy).separate (mem_nodes.mpr ⟨a,rfl⟩) hi
    rw [local_position hc ho hf hu hy hi]
    cases hit 0 g <;> simp [hi,hn]
  cases hit 0 g <;> simp [hi]

theorem inner_nodes :
    nodes (innerPart F.ratio.val g (join O Y)) = nodes (innerPart F.ratio.val g O) ∪
      (if hit 0 g then nodes Y else ∅) := by
  rw [nodes_inner (cut_join hc ho hf hu hy),inner_join hc ho hf hu hy,nodes_inner hc]
  simp only [join,Fin.append_left]
  rw [union_right_comm]

theorem outer_nodes :
    nodes (outerPart F.ratio.val F.ratio.property g (join O Y)) =
      nodes (outerPart F.ratio.val F.ratio.property g O) ∪
        (if hit 0 g then ∅ else nodes Y) := by
  rw [nodes_outer (cut_join hc ho hf hu hy),outer_join hc ho hf hu hy,nodes_outer hc]
  simp only [join,Fin.append_left]
  rw [union_right_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Remote
end
