module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Correspondence
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Option

/-! Number occurrences without choosing a representative for
each distinct value. Matching the two lists by a permutation
keeps the positions of repeated labels separate. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align

variable {α : Type} {u v : List α}

def prepend {m n : ℕ} (e : Fin m ≃ Fin n) : Fin (m+1) ≃ Fin (n+1) :=
  (finSuccEquiv m).trans ((Equiv.optionCongr e).trans (finSuccEquiv n).symm)

theorem prepend_zero {m n : ℕ} (e : Fin m ≃ Fin n) : prepend e 0 = 0 := by simp [prepend]

theorem prepend_succ {m n : ℕ} (e : Fin m ≃ Fin n) (i : Fin m) :
    prepend e i.succ = (e i).succ := by simp [prepend]

theorem permute (h : u.Perm v) :
    ∃ e : Fin u.length ≃ Fin v.length, ∀ i, v.get (e i) = u.get i := by
  induction h with
  | nil => exact ⟨Equiv.refl _,fun _ => rfl⟩
  | cons a _ ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨prepend e,fun i => ?_⟩
    cases i using Fin.cases with
    | zero => rw [prepend_zero]; rfl
    | succ i => rw [prepend_succ]; exact he i
  | swap a b w =>
    refine ⟨Equiv.swap (0 : Fin (w.length+2)) (Fin.succ 0),fun i => ?_⟩
    cases i using Fin.cases with
    | zero => rw [Equiv.swap_apply_left]; rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rw [Equiv.swap_apply_right]; rfl
      | succ j =>
        have h₀ : j.succ.succ ≠ (0 : Fin (w.length+2)) := Fin.succ_ne_zero _
        have h₁ : j.succ.succ ≠ (0 : Fin (w.length+1)).succ := by
          intro h
          have hh := congrArg Fin.val h
          change j.val+1+1 = 0+1 at hh
          omega
        rw [Equiv.swap_apply_of_ne_of_ne h₀ h₁]
        rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e,he⟩ := ih₁
    obtain ⟨f,hf⟩ := ih₂
    exact ⟨e.trans f,fun i => (hf _).trans (he i)⟩

theorem embed {w : Multiset α} (h : (v : Multiset α) = ↑u + w) :
    ∃ e : Fin u.length ↪ Fin v.length, (∀ i, v.get (e i) = u.get i) ∧
      (∀ k, (∀ i, e i ≠ k) → v.get k ∈ w) ∧ v.length = u.length + w.card := by
  have hp : (u ++ w.toList).Perm v := by
    apply Multiset.coe_eq_coe.mp
    rw [← Multiset.coe_add,Multiset.coe_toList,h]
  obtain ⟨e,he⟩ := permute hp
  let a : Fin u.length → Fin (u ++ w.toList).length :=
    fun i => ⟨i.val,by rw [List.length_append]; omega⟩
  have ha : Function.Injective a := fun i j h =>
    Fin.ext (show (a i).val = (a j).val from congrArg Fin.val h)
  refine ⟨⟨e ∘ a,e.injective.comp ha⟩,?_,?_,?_⟩
  · intro i
    change v.get (e (a i)) = u.get i
    rw [he,List.get_eq_getElem,
      List.getElem_append_left (show (a i).val < u.length from i.isLt)]
    rfl
  · intro k hk
    let j := e.symm k
    have h₀ : e j = k := e.apply_symm_apply _
    have hj : u.length ≤ j.val := by
      by_contra! hlt
      exact hk ⟨j.val,hlt⟩ h₀
    rw [← h₀,he,List.get_eq_getElem,List.getElem_append_right hj]
    exact Multiset.mem_toList.mp (List.getElem_mem _)
  · simpa only [List.length_append,Multiset.length_toList] using hp.length_eq.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align
