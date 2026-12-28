module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered.Definition

/-! Exact spin labels and privately randomized labels on opposite sides
of the intermediate strip. The two sets of exact spins within a side
need not be disjoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered

open MeasureTheory Finset White
open Buffer

variable {A B J V W : Finset Site} {D F N : Finset Tag}

theorem labels_union (A B : Finset Site) (F N : Finset Tag) :
    labels (A ∪ B) (F ∪ N) = labels A F ∪ labels B N := by
  rw [labels, labels, labels, truth_union, image_union]
  ac_rfl

theorem labels_subset (ha : A ⊆ B) (hf : F ⊆ D) : labels A F ⊆ labels B D :=
  union_subset_union (image_mono _ ha) (image_mono _ hf)

theorem labels_inter (hj : J ⊆ V) (hf : F ⊆ D) :
    labels V F ∩ labels J D = labels J F := by
  ext x
  cases x with
  | inl x =>
    simp [labels,truth]
    exact fun h => hj h
  | inr t =>
    simp [labels,truth]
    exact fun h => hf h

theorem tag_disjoint (hd : Disjoint A B)
    (hf : ∀ j ∈ F, j.1 ∈ A) (hn : ∀ j ∈ N, j.1 ∈ B) : Disjoint F N :=
  disjoint_left.mpr fun j hj hk => disjoint_left.mp hd (hf j hj) (hn j hk)

theorem labels_disjoint (hd : Disjoint A B) (ht : Disjoint F N) :
    Disjoint (labels A F) (labels B N) := by
  apply disjoint_left.mpr
  intro x hx hy
  cases x with
  | inl i =>
    simp [labels, truth] at hx hy
    exact disjoint_left.mp hd hx hy
  | inr i =>
    simp [labels, truth] at hx hy
    exact disjoint_left.mp ht hx hy

theorem tag_site {Y : Panel} (hs : Y.support ⊆ A) :
    ∀ j ∈ Bridge.tags Y, j.1 ∈ A := by
  intro j hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  exact hs hx

theorem tag_subset (Y : Panel) (hs : A ⊆ Y.support) :
    Bridge.tags (part Y A) ⊆ Bridge.tags Y :=
  image_mono _ hs

theorem tag_union (Y : Panel) (A B : Finset Site) :
    Bridge.tags (part Y (A ∪ B)) = Bridge.tags (part Y A) ∪ Bridge.tags (part Y B) :=
  image_union _ _

theorem tag_both (hf : ∀ j ∈ F, j.1 ∈ A) (hn : ∀ j ∈ N, j.1 ∈ B) :
    ∀ j ∈ F ∪ N, j.1 ∈ A ∪ B := by
  intro j hj
  exact mem_union.mpr ((mem_union.mp hj).imp (hf j) (hn j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered
end
