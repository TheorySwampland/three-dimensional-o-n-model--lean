module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.CellDraw

/-! A finite collection of disjoint angular observations can be
redrawn one patch at a time. Each processed patch leaves only its
finite letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory

variable {α β : Type} {A : α → Set Site} {I : α → Finset Site} {u : α → Spin → β}
    {s : Finset α} {i : α} {X Y Z : Reading} {C ε : ℝ}

open StatisticalMechanics

/-- Comparing two configurations requires only the letters on s
and the original angular data on the remaining patches. -/
def PartialRead (A : α → Set Site) (u : α → Spin → β)
    (s : Finset α) (X : Reading) : Prop :=
  ∀ σ τ : Spin, (∀ i ∈ s, u i σ = u i τ) →
    (∀ i ∉ s, ∀ x ∈ A i, σ x = τ x) → X σ = X τ

theorem PartialRead.start (u : α → Spin → β) (hd : DependsOn X (⋃ i, A i)) :
    PartialRead A u ∅ X := by
  intro σ τ _ h
  refine hd fun x hx => ?_
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  exact h i (Finset.notMem_empty _) x hi

theorem PartialRead.on (h : PartialRead A u s X) (hu : ∀ i, DependsOn (u i) (A i)) :
    DependsOn X (⋃ i, A i) := by
  intro σ τ he
  have hd (i) := Set.subset_iUnion A i
  exact h _ _ (fun i _ => (hu i).mono (hd i) he) (fun i _ x hx => he x (hd i hx))

theorem PartialRead.next [DecidableEq α] (h : PartialRead A u s X)
    (hu : ∀ i, DependsOn (u i) (A i)) (hi : i ∉ s)
    (ha : ∀ j, j ≠ i → Disjoint (A j) (A i)) :
    PartialRead A u (insert i s) (refreshCell (A i) (u i) X) := by
  classical
  intro σ τ h₁ h₂
  rw [refreshCell_eq,refreshCell_eq,h₁ i (Finset.mem_insert_self ..)]
  refine congrArg (· / _) (integral_congr_ae (.of_forall fun ζ => ?_))
  have hv (j) (hj : j ≠ i) (η : Spin) : u j (paste (A i) (ζ,η)) = u j η := by
    refine hu j fun x hx => ?_
    have hx' := Set.disjoint_left.mp (ha j hj) hx
    simp [paste,keep,hx']
  refine h _ _ (fun j hj => ?_) (fun j hj x hx => ?_)
  · have hj' : j ≠ i := by rintro rfl; exact hi hj
    rw [hv _ hj',hv _ hj',h₁ j (Finset.mem_insert_of_mem hj)]
  by_cases h₃ : x ∈ A i
  · simp [paste,keep,h₃]
  have hj' : j ≠ i := by rintro rfl; exact h₃ hx
  simp [paste,keep,h₃,h₂ j (by simp [hj',hj]) x hx]

theorem PartialRead.finish [Fintype α] (h : PartialRead A u Finset.univ X) (hx : Valid X) :
    ∃ g : (α → β) → ℝ, (∀ b, g b ∈ Set.Icc (0:ℝ) 1) ∧
      X = fun σ => g (fun i => u i σ) := by
  classical
  let B := fun σ i => u i σ
  let g := fun b => if he : ∃ σ, B σ = b then X he.choose else 0
  refine ⟨g,fun b => ?_,?_⟩
  · unfold g
    split
    · exact hx.2 _
    exact ⟨le_rfl,zero_le_one⟩
  funext σ
  have hb : ∃ τ, B τ = B σ := ⟨σ,rfl⟩
  change X σ = g (B σ)
  rw [show g (B σ) = X hb.choose from dite_eq_left hb]
  exact h _ _ (fun i _ => congrFun hb.choose_spec.symm i)
    (fun i hi => (hi (Finset.mem_univ i)).elim)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
