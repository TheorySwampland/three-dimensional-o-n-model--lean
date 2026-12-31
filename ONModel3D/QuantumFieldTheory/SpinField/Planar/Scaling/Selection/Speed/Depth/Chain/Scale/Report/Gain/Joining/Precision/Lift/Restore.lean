module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas.Vacuum
import Mathlib.Tactic.Tauto

/-! For a fixed value of every letter, removing an object restores
all original letters at its sites. Disjointness is used only inside
admissible families. No original letter variable is divided out. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift

open Finset Reference
open scoped Classical

variable {I X A : Type*} [CommMonoid A] {U : I → Finset X} {c : Finset X}
    {s t b : Finset I} {G : Gas I}

def tile (U : I → Finset X) (p : X → A) (i : I) := ∏ x ∈ U i, p x

def term (U : I → Finset X) (c : Finset X) (p : X → A) (V : I → A) (t : Finset I) :=
  (∏ i ∈ t, V i) * ∏ x ∈ c \ t.biUnion U, p x

theorem restore (h : (t : Set I).PairwiseDisjoint U) (hc : ∀ i ∈ t, U i ⊆ c)
    (hb : b ⊆ t) (p : X → A) :
    (∏ i ∈ t \ b, tile U p i) * (∏ x ∈ c \ t.biUnion U, p x) =
      ∏ x ∈ c \ b.biUnion U, p x := by
  have hd : Disjoint ((t \ b).biUnion U) (b.biUnion U) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    obtain ⟨j,hj,hx'⟩ := mem_biUnion.mp hx'
    obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
    exact Finset.disjoint_left.mp (h hi (hb hj) (fun he => hi' (he.symm ▸ hj))) hx hx'
  have he : (t \ b).biUnion U ∪ b.biUnion U = t.biUnion U := by
    rw [← union_biUnion,sdiff_union_of_subset hb]
  have hm : (t \ b).biUnion U ⊆ c \ b.biUnion U := by
    intro x hx
    refine mem_sdiff.mpr ⟨?_,Finset.disjoint_left.mp hd hx⟩
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact hc i (mem_sdiff.mp hi).1 hx
  have hr : c \ t.biUnion U = (c \ b.biUnion U) \ (t \ b).biUnion U := by
    rw [← he]
    ext x
    simp only [mem_sdiff,mem_union]
    tauto
  unfold tile
  rw [← prod_biUnion (h.subset (coe_subset.mpr (sdiff_subset (s := t) (t := b)))),hr,
    mul_comm,prod_sdiff hm]

structure Supports (G : Gas I) (s : Finset I) (U : I → Finset X) (c : Finset X) : Prop where
  inside : ∀ i ∈ s, U i ⊆ c
  edge : ∀ i ∈ s, ∀ j ∈ s, ¬ Disjoint (U i) (U j) → G.clash i j

theorem Supports.separate (h : Supports G s U c) (ht : t ∈ G.families s) :
    (t : Set I).PairwiseDisjoint U := by
  obtain ⟨hs,ha⟩ := G.mem_families.mp ht
  intro i hi j hj hne
  exact Classical.byContradiction fun hn =>
    hne (ha i hi j hj (h.edge i (hs hi) j (hs hj) hn))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift
end
