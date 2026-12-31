module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Ends

/-! An added chain around the whole local tree applies the single chain rule to its complete interior value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree

open Finset
open QFTInfra.Foundation (radius)
open scoped Classical

variable {A B : ℝ} {s t : Finset Item} {i j k : Item}

variable {X : Type*} [CommMonoid X] (R : Item → X → X)

theorem wrap (hA : 1 ≤ A) (hB : 1 ≤ B) (hi : ∀ j ∈ t, Within A B j i) :
    Insertion A B {i} t (fun _ => True) := by
  constructor
  · exact disjoint_singleton_left.mpr fun h => lt_irrefl _ (smaller hA hB (hi i h))
  · intro k hk j hj
    rw [mem_singleton.mp hk]
    exact fun h => (smaller hA hB (hi j hj)).not_ge (smaller hA hB h).le
  intro k hk j hj
  rw [mem_singleton.mp hk]
  exact iff_true_intro (hi j hj)

variable {R} {x y : X}

theorem wrapped (hA : 1 ≤ A) (hB : 1 ≤ B) (hi : ∀ j ∈ t, Within A B j i)
    (hx : Evaluates A B R t x) (hy : Evaluates A B R ({i} ∪ t) y) : y = R i x := by
  have he := (wrap hA hB hi).graft hA hB hy hx
  exact he.unique (encloses_single hA hB (C := fun _ => True) trivial R x) hA hB

theorem nodes_ring_zero (q : Sphere) : nodes (ring q 0) = ∅ := by
  ext i
  simp [mem_nodes,ring]

theorem nodes_ring_succ (q : Sphere) (n : ℕ) :
    nodes (ring q (n+1)) = {Sum.inr (q.1,q.2,n)} := by
  ext i
  simp [mem_nodes,ring,eq_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree
end
