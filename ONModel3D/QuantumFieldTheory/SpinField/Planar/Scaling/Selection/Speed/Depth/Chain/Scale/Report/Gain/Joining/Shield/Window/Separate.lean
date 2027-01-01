module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Window.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Window.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cut.Disjoint

/-! Projection of the stopped antichain does not create any overlap
between its earlier branches. Extend even the input pixels through
the digit map to check disjointness on the whole cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Physical.Window

variable {m n : ℕ} {L R : Experiment.Layout m} {Λ : Finset Site}
    (h : Experiment.Extends (region L Λ) R n)

def send : L.Index → R.Index
  | .inl (v,d) => .inr ⟨(n,R.down n v.val d),R.closed _ _
      (h.node 0 _ ((L.base _).mpr v.property)) d⟩
  | .inr z => place h z

theorem digit (z : ↥L.nodes) (d : ↥(box m)) :
    send h (daughter L z d) = daughter R (h.embed z) d := by
  rcases z with ⟨⟨_|i,z⟩,hz⟩
  · rfl
  exact congrArg Sum.inr (Subtype.ext (Prod.ext rfl (h.child i z hz d).symm))

theorem send_below {x y : L.Index} (hy : y ∈ below L x) :
    send h y ∈ below R (send h x) := by
  have hh : Descends L x y := (mem_filter.mp hy).2
  clear hy
  induction hh with
  | first => exact below_self ..
  | step d _ ih =>
    rw [digit]
    exact below_closed _ _ _ ih d

private theorem place_mem {S : Finset R.Index} {z : ↥L.nodes}
    (hz : z ∈ select h S) : place h z ∈ S :=
  (mem_filter.mp hz).2

attribute [local instance 2000] indexDecidable stopDecidable

theorem disjoint {S : Finset R.Index}
    (hs : (S : Set R.Index).Pairwise (fun x y => Disjoint (below R x) (below R y))) :
    (chosen h S : Set (region L Λ).Index).Pairwise fun x y => Disjoint (below L x) (below L y) := by
  intro x hx y hy hn
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have he : place h i ≠ place h j :=
    fun he => hn (congrArg Sum.inr (place_injective h he))
  have hd := hs (place_mem h hi) (place_mem h hj) he
  exact disjoint_left.mpr fun z h₁ h₂ =>
    disjoint_left.mp hd (send_below h h₁) (send_below h h₂)

end Physical.Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
