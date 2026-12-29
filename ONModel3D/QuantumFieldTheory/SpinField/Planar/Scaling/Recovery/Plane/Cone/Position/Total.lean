module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Atom.Refine

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position

open MeasureTheory
open Scaling.Equator.Plane (Bit)
open Scaling.Equator.Plane.Bridge (Row)
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light.Plane (Whole atom)
open scoped InnerProductSpace

/-- Tests on complete patterns extending a fixed finite digit set
determine a whole-plane operator. -/
theorem ext (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : Finset Bit)
    {X Y : Whole ν →L[ℂ] Whole ν}
    (h : ∀ (t : Finset Bit), Disjoint s t → ∀ a b : Row (s ∪ t),
      ⟪atom ν a,X (atom ν b)⟫_ℂ = ⟪atom ν a,Y (atom ν b)⟫_ℂ) : X = Y := by
  apply Light.Edge.Coarse.ext ν
  intro p a q b
  let t := (p ∪ q) \ s
  have hd : Disjoint s t := disjoint_sdiff_self_right
  have hsub : p ∪ q ⊆ s ∪ t := by
    intro i hi
    by_cases hs : i ∈ s
    · exact Finset.mem_union_left t hs
    exact Finset.mem_union_right s (Finset.mem_sdiff.mpr ⟨hi,hs⟩)
  have hp : p ⊆ s ∪ t := Finset.subset_union_left.trans hsub
  have hq : q ⊆ s ∪ t := Finset.subset_union_right.trans hsub
  rw [Light.Plane.atom_refine ν hp a,Light.Plane.atom_refine ν hq b]
  simp only [map_sum,sum_inner,inner_sum]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : Light.Wave.restrictBits hp x = a <;>
    by_cases hy : Light.Wave.restrictBits hq y = b
  · simpa only [ite_eq_left hx,ite_eq_left hy] using h t hd x y
  all_goals simp [hx,hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position
end
