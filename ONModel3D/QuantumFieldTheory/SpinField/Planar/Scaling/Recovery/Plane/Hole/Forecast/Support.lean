module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Forecast.Cut

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Forecast.Cut

open MeasureTheory Finset UniqueCFT.Entropy Project Assembly
open Scaling.Equator.Loop.Time.Light.Wave (onRegion restrictBits)

variable {α ι : Type} [DecidableEq α] [DecidableEq ι] {D : Finset α}
    (c : Cut ι D) (μ : ProbabilityMeasure (α → Bool))

omit [DecidableEq ι] in
theorem disjoint (S : Finset ι) : Disjoint (S.biUnion c.Y) (S.biUnion c.Z) := by
  refine disjoint_left.mpr fun b hb hb' => ?_
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hb
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp hb'
  by_cases he : j = k
  · subst k
    exact disjoint_left.mp (c.hd j) hj hk
  exact disjoint_left.mp (c.hp j k he) (mem_union_left _ hj) (mem_union_right _ hk)

theorem supported (S : Finset ι) :
    let R := S.biUnion c.Y ∪ S.biUnion c.Z
    ∃ h : R ⊆ D, ∃ x : Matrix (Pattern R) (Pattern R) ℂ,
      c.projection μ S = onRegion h x := by
  intro R
  have hy : S.biUnion c.Y ⊆ D := fit S c.hy
  have hz : S.biUnion c.Z ⊆ D := fit S c.hz
  have h₁ (j : ι) (hj : j ∈ S) : c.Y j ⊆ R :=
    fun _ h => mem_union_left _ (mem_biUnion.mpr ⟨j,hj,h⟩)
  have h₂ (j : ι) (hj : j ∈ S) : c.Z j ⊆ R :=
    fun _ h => mem_union_right _ (mem_biUnion.mpr ⟨j,hj,h⟩)
  let u (p : Pattern R) := ∏ j ∈ S,
    if hj : j ∈ S then single μ (h₁ j hj) (h₂ j hj) p else 0
  refine ⟨union_subset hy hz,control _ _ u, T_onRegion hy hz (c.disjoint S) u ?_⟩
  intro p
  apply prod_congr rfl
  intro j hj
  rw [dite_eq_left hj]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Forecast.Cut
end
