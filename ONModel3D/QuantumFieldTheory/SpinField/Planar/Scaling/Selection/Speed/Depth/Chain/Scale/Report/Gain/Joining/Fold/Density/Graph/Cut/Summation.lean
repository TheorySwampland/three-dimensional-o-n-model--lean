module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Context

/-! Each branch contributes to the sum over parents exactly once.
Subtracting the child totals therefore leaves the top of the forest,
including the case of an empty diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam

open Finset Cut Network Diagram Diagram.Forest WordJet
open scoped Classical

variable {s : Shape} {a b : ℝ} {x : Data s}

theorem sum_children (hx : Valid a b x) (ha : 1 < a) (hb : a^2 < b)
    (f : Branch s → Direction) :
    (∑ p : Option (Branch s), ∑ i ∈ children a b x univ p, f i) = ∑ i, f i := by
  have hd : Set.PairwiseDisjoint (↑(univ : Finset (Option (Branch s)))) (children a b x univ) := by
    intro p _ q _ hn
    exact disjoint_left.mpr fun i hi hj => hn ((existsUnique_parent hx ha hb (mem_univ i)).unique hi hj)
  have hu : univ.biUnion (children a b x univ) = univ := by
    ext i
    obtain ⟨p,hp⟩ := (existsUnique_parent hx ha hb (mem_univ i)).exists
    exact iff_of_true (mem_biUnion.mpr ⟨p,mem_univ _,hp⟩) (mem_univ _)
  rw [← sum_biUnion hd,hu]

theorem sum_parent (hx : Valid a b x) (ha : 1 < a) (hb : a^2 < b)
    (d : Option (Branch s) → Direction) (f : Branch s → Direction)
    (hd : ∀ p, d p = ∑ i ∈ children a b x univ p, (f i + d (some i))) :
    d none = ∑ i, f i := by
  have h := sum_congr (s₁ := univ) rfl fun p _ => hd p
  rw [Fintype.sum_option,sum_children hx ha hb,sum_add_distrib] at h
  exact add_right_cancel h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam
end
