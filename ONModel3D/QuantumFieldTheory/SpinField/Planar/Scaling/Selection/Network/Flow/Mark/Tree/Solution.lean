module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Shape

/-! Products of the immediate children determine each branch. Uniqueness uses the strictly increasing outer radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree

open Finset
open QFTInfra.Foundation (radius)
open scoped Classical

variable {A B : ℝ} {s t : Finset Item} {i j k : Item}

variable {X : Type*} [CommMonoid X] {R : Item → X → X} {v w : Item → X} {x y : X}

def product (A B : ℝ) (s : Finset Item) (v : Item → X) (p : Option Item) :=
  ∏ i ∈ children A B s p, v i

def Solves (A B : ℝ) (s : Finset Item) (R : Item → X → X) (v : Item → X) : Prop :=
  ∀ i ∈ s, v i = R i (product A B s v (some i))

def Evaluates (A B : ℝ) (R : Item → X → X) (s : Finset Item) (x : X) : Prop :=
  ∃ v, Solves A B s R v ∧ x = product A B s v none

theorem branch_induction (hA : 1 ≤ A) (hB : 1 ≤ B) {P : Item → Prop}
    (h : ∀ i ∈ s, (∀ j ∈ children A B s (some i), P j) → P i) :
    ∀ i ∈ s, P i := by
  intro i hi
  by_contra hn
  let u := s.filter fun k => ¬P k
  obtain ⟨j,hj,hmin⟩ := u.exists_min_image (fun z => A*z.last B)
    ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩
  obtain ⟨hjs,hj'⟩ := mem_filter.mp hj
  apply hj'
  refine h j hjs fun k hk => ?_
  by_contra hnk
  have hku : k ∈ u := mem_filter.mpr ⟨(mem_children.mp hk).1,hnk⟩
  exact (smaller hA hB (child_inside hk)).not_ge (hmin k hku)

theorem product_congr {p : Option Item} (h : ∀ i ∈ s, v i = w i) :
    product A B s v p = product A B s w p :=
  prod_congr rfl fun i hi => h i (mem_children.mp hi).1

theorem Solves.unique (h₁ : Solves A B s R v) (h₂ : Solves A B s R w)
    (hA : 1 ≤ A) (hB : 1 ≤ B) : ∀ i ∈ s, v i = w i := by
  refine branch_induction hA hB fun i hi ih => ?_
  rw [h₁ i hi,h₂ i hi]
  exact congrArg (R i) (prod_congr rfl ih)

theorem Evaluates.unique (h₁ : Evaluates A B R s x) (h₂ : Evaluates A B R s y)
    (hA : 1 ≤ A) (hB : 1 ≤ B) : x = y := by
  obtain ⟨v,hv,rfl⟩ := h₁
  obtain ⟨w,hw,rfl⟩ := h₂
  exact product_congr (hv.unique hw hA hB)

theorem Evaluates.congr {R' : Item → X → X} (h : Evaluates A B R s x)
    (hr : ∀ i ∈ s, ∀ y, R i y = R' i y) : Evaluates A B R' s x := by
  obtain ⟨v,hv,rfl⟩ := h
  exact ⟨v,fun i hi => (hv i hi).trans (hr _ hi _),rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree
end
