module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Refresh.Risk

/-! # Keeping the remaining observations during a replacement

At stage `s` the indices in `s` reveal their full sigma algebras.
All other indices reveal only their records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Refresh

open MeasureTheory

variable {I Ω L : Type} [MeasurableSpace L]

theorem separate (R : I → MeasurableSpace Ω) (i : I) :
    (⨆ j, R j) = R i ⊔ ⨆ j, ⨆ (_ : j ≠ i), R j := by
  refine le_antisymm (iSup_le fun j => ?_)
    (sup_le (le_iSup R i) (iSup_le fun j => iSup_le fun _ => le_iSup R j))
  by_cases h : j = i
  · rw [h]
    exact le_sup_left
  exact le_sup_of_le_right (le_iSup_of_le j (le_iSup_of_le h le_rfl))

variable (A : I → MeasurableSpace Ω) (u : I → Ω → L)

variable [DecidableEq I]

abbrev stage (s : Finset I) : MeasurableSpace Ω :=
  ⨆ i, if i ∈ s then A i else MeasurableSpace.comap (u i) inferInstance

theorem empty_stage :
    stage A u ∅ = MeasurableSpace.comap (fun x i => u i x) inferInstance := by
  rw [MeasurableSpace.comap_process_pi u]
  simp only [stage,Finset.notMem_empty,ite_false]

theorem full_stage [Fintype I] :
    stage A u Finset.univ = ⨆ i, A i := by
  simp only [stage,Finset.mem_univ,ite_true]

variable {A u}

theorem change_stage {i : I} {s : Finset I} (hi : i ∉ s)
    (hu : ∀ j, Measurable[A j] (u j))
    {D : MeasurableSpace Ω} (hd : ∀ j, j ≠ i → A j ≤ D) :
    ∃ C : MeasurableSpace Ω, C ≤ D ∧
      stage A u s = MeasurableSpace.comap (u i) inferInstance ⊔ C ∧
      stage A u (insert i s) = A i ⊔ C := by
  classical
  let R (t : Finset I) (j : I) :=
    if j ∈ t then A j else MeasurableSpace.comap (u j) inferInstance
  refine ⟨⨆ j, ⨆ (_ : j ≠ i), R s j,?_,?_,?_⟩
  · refine iSup_le fun j => iSup_le fun hj => le_trans ?_ (hd j hj)
    dsimp only [R]
    split
    · exact le_rfl
    · exact (hu j).comap_le
  · change (⨆ j, R s j) = _
    rw [separate (R s) i]
    simp only [R,ite_eq_right hi]
  · change (⨆ j, R (insert i s) j) = _
    rw [separate (R (insert i s)) i]
    have hr : R (insert i s) i = A i := by simp [R]
    rw [hr]
    refine congrArg (A i ⊔ ·) (iSup_congr fun j => iSup_congr fun hj => ?_)
    simp only [R,Finset.mem_insert,hj,false_or]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Refresh
end
