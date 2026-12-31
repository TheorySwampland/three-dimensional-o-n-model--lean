module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Solution

/-! An injective change of the item labels preserving containment transports the full tree evaluation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree

open Finset
open QFTInfra.Foundation (radius)
open scoped Classical

variable {A B : ℝ} {s t : Finset Item} {i j k : Item}

variable {X : Type*} [CommMonoid X] {R : Item → X → X} {v w : Item → X} {x y : X}

variable {f : Item → Item} {p : Option Item} {Y : Type*} [CommMonoid Y]

theorem parent_image (hf : Function.Injective f)
    (hr : ∀ x y, Within A B (f x) (f y) ↔ Within A B x y) :
    parent A B (s.image f) (p.map f) (f i) ↔ parent A B s p i := by
  cases p with
  | none =>
    constructor
    · intro h j hj hi
      exact h _ (mem_image_of_mem f hj) ((hr _ _).mpr hi)
    intro h y hy hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact h j hj ((hr _ _).mp hi)
  | some j =>
    constructor
    · intro h
      have hm : f j ∈ s.image f := h.1
      obtain ⟨a,ha,ha'⟩ := mem_image.mp hm
      exact ⟨(hf ha') ▸ ha,
        (hr _ _).mp h.2.1,fun k hk hi hj =>
        h.2.2 _ (mem_image_of_mem f hk) ((hr _ _).mpr hi) ((hr _ _).mpr hj)⟩
    intro h
    refine ⟨mem_image_of_mem f h.1,(hr _ _).mpr h.2.1,?_⟩
    intro y hy hi hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
    exact h.2.2 _ hk ((hr _ _).mp hi) ((hr _ _).mp hj)

theorem children_image (hf : Function.Injective f)
    (hr : ∀ x y, Within A B (f x) (f y) ↔ Within A B x y) :
    children A B (s.image f) (p.map f) = (children A B s p).image f := by
  ext y
  rw [mem_children,mem_image,mem_image]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,h⟩
    exact ⟨i,mem_children.mpr ⟨hi,(parent_image hf hr).mp h⟩,rfl⟩
  rintro ⟨i,hi,rfl⟩
  obtain ⟨hi,h⟩ := mem_children.mp hi
  exact ⟨⟨i,hi,rfl⟩,(parent_image hf hr).mpr h⟩

theorem product_image (G : X →* Y) {w : Item → Y} (hf : Function.Injective f)
    (hr : ∀ x y, Within A B (f x) (f y) ↔ Within A B x y)
    (he : ∀ i, w (f i) = G (v i)) (p : Option Item) :
    product A B (s.image f) w (p.map f) = G (product A B s v p) := by
  rw [product,children_image hf hr,prod_image hf.injOn,product,map_prod]
  exact prod_congr rfl fun i _ => he i

theorem Evaluates.image (h : Evaluates A B R s x) (G : X →* Y)
    {R' : Item → Y → Y} (hf : Function.Injective f)
    (hr : ∀ x y, Within A B (f x) (f y) ↔ Within A B x y)
    (he : ∀ i ∈ s, ∀ y, R' (f i) (G y) = G (R i y)) :
    Evaluates A B R' (s.image f) (G x) := by
  obtain ⟨v,hv,rfl⟩ := h
  let w := Function.extend f (G ∘ v) (fun _ => 1)
  have hw (i : Item) : w (f i) = G (v i) := hf.extend_apply _ _ _
  refine ⟨w,?_,(product_image G hf hr hw none).symm⟩
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  rw [hw,hv i hi]
  exact ((congrArg (R' (f i)) (product_image G hf hr hw (some i))).trans (he i hi _)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree
end
