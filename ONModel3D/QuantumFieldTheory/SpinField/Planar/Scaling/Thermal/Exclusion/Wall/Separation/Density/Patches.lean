module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.PartialRead
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.CellStep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Change

/-! A uniformly bounded number of disjoint patches is reduced to its
joint finite record. The discrepancy bound is independent of the
number of letters available on a patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory

variable {α β : Type} {A : α → Set Site} {I : α → Finset Site} {u : α → Spin → β}
    {s : Finset α} {i : α} {X Y Z : Reading} {C ε : ℝ}

open Stress.Fixed (IsBoundedObservable)

structure Separated (I : α → Finset Site) (A : α → Set Site) : Prop where
  contains : ∀ i, A i ⊆ I i
  misses : ∀ i j, j ≠ i → Disjoint (A j) (I i : Set Site)

theorem Separated.scope (h : Separated I A) (i : α) :
    (⋃ j, A j) ∩ collar (I i) ⊆ A i ∪ rim (I i) := by
  rintro x ⟨hx,ha|hr⟩
  · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    by_cases h₀ : j = i
    · exact .inl (h₀ ▸ hj)
    exact (Set.disjoint_left.mp (h.misses i j h₀) hj ha).elim
  exact .inr hr

theorem Separated.finite (h : Separated I A)
    (hu : ∀ i, DependsOn (u i) (A i))
    (hp : ∀ i, LocalStep (I i) (A i ∪ rim (I i)) (refreshCell (A i) (u i)) ε)
    (hz : IsBoundedObservable Z) (hn : ∀ σ, 0 ≤ Z σ)
    (hd : ∀ i, DependsOn Z (I i : Set Site)ᶜ)
    (hc : 1 ≤ C) (hb : ∀ i, PatchBound Z (rim (I i)) C)
    (hx : Valid X) (hs : DependsOn X (⋃ i, A i)) (s : Finset α) :
    ∃ Y : Reading, Change Z X Y (s.card * Real.sqrt (C * (2*ε))) ∧ PartialRead A u s Y := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨X,?_,PartialRead.start u hs⟩
    simpa using Change.refl Z hx
  | @insert i s hi ih =>
    obtain ⟨Y,hY,hy⟩ := ih
    have h₁ := (hp i).change Set.subset_union_right
      (Set.union_subset_union (h.contains i) Set.Subset.rfl) (h.scope i)
      hz hn (hd i) hY.valid (hy.on hu) hc (hb i)
    refine ⟨_,?_,hy.next hu hi (fun j hj => (h.misses i j hj).mono_right (h.contains i))⟩
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact hY.trans h₁

theorem Separated.record [Fintype α] (h : Separated I A)
    (hu : ∀ i, DependsOn (u i) (A i))
    (hp : ∀ i, LocalStep (I i) (A i ∪ rim (I i)) (refreshCell (A i) (u i)) ε)
    (hz : IsBoundedObservable Z) (hn : ∀ σ, 0 ≤ Z σ)
    (hd : ∀ i, DependsOn Z (I i : Set Site)ᶜ)
    (hc : 1 ≤ C) (hb : ∀ i, PatchBound Z (rim (I i)) C)
    (hx : Valid X) (hs : DependsOn X (⋃ i, A i)) :
    ∃ g : (α → β) → ℝ, (∀ b, g b ∈ Set.Icc (0:ℝ) 1) ∧
      Change Z X (fun σ => g (fun i => u i σ)) (Fintype.card α * Real.sqrt (C * (2*ε))) := by
  obtain ⟨Y,hY,hy⟩ := h.finite hu hp hz hn hd hc hb hx hs Finset.univ
  obtain ⟨g,hg,rfl⟩ := hy.finish hY.valid
  exact ⟨g,hg,hY⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
