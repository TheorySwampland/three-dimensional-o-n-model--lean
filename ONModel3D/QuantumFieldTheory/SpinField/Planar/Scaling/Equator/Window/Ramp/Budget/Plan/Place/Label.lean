module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Finite

/-! Bounds for the union of two white panels. A label present in
both panels contributes just once to the union. After retaining the
masked old panel every additional label lies in the trial region. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan

open Finset StatisticalMechanics
open Bridge (tags Limited)

variable {Y₀ Y : Panel} {U W : Finset Site} {Z : ℝ}

theorem limited (hz : 0 ≤ Z) (h₀ : Y₀.Fits U Z) (hy : Y.Fits W Z) (hw : W ⊆ U) :
    Limited (tags Y₀ ∪ tags Y) (2*Z) ∧ ∀ j ∈ tags Y₀ ∪ tags Y, j.1 ∈ U := by
  rw [two_mul]
  refine ⟨(Bridge.tags_limited hz h₀).union (Bridge.tags_limited hz hy),?_⟩
  intro j hj
  rcases mem_union.mp hj with hj | hj
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact h₀.1 hx
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact hw (hy.1 hx)

theorem masked_tags (Y₀ : Panel) (hy : Y.support ⊆ W) :
    tags (mask Y₀ W) ⊆ tags Y₀ ∪ tags Y ∧
      ∀ j ∈ (tags Y₀ ∪ tags Y) \ tags (mask Y₀ W), j.1 ∈ W := by
  refine ⟨(image_mono (fun x => (x,Y₀.weight x)) sdiff_subset).trans subset_union_left,?_⟩
  intro j hj
  obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
  rcases mem_union.mp hj with hj | hj
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    by_contra he
    exact hn (mem_image_of_mem (fun i => (i,Y₀.weight i)) (mem_sdiff.mpr ⟨hx,he⟩))
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact hy hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan
