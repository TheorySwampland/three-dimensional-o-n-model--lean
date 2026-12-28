module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation.Face

/-! # Rectangular sums of the mixed first difference -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation

open Finset Filter

variable {ι E U : Type*} [DecidableEq ι] [Fintype ι]

section Algebra

variable [AddCommGroup E] [Module ℝ E]

theorem sum_D_one {s : Finset ι} {i : ι} (hi : i ∉ s)
    (f : (ι → ℕ) → E) (n : ι → ℕ) :
    ∑ m ∈ face s n, D i 1 f m = ∑ m ∈ face (insert i s) n, f m := by
  simp only [D,one_smul,sum_sub_distrib,sum_lag hi,face_insert]
  exact sub_eq_iff_eq_add.mpr (sum_filter_add_sum_filter_not
    (face s n) (fun m => m i = n i) f).symm

theorem sum_face (a : List ι) (ha : a.Nodup) {s : Finset ι} (hs : ∀ j ∈ a, j ∉ s)
    (f : (ι → ℕ) → E) (n : ι → ℕ) :
    ∑ m ∈ face s n, applyList (a.map (fun i => (i,(1:ℝ)))) f m =
      ∑ m ∈ face (s ∪ a.toFinset) n, f m := by
  induction a generalizing s with
  | nil => simp
  | cons i a ih =>
    obtain ⟨hi,ha⟩ := List.nodup_cons.mp ha
    have hu : i ∉ s := hs i (by simp)
    have hv : ∀ j ∈ a, j ∉ insert i s := by
      intro j hj
      exact fun h => (mem_insert.mp h).elim (fun he => hi (he ▸ hj))
        (hs j (List.mem_cons_of_mem _ hj))
    rw [List.map_cons,applyList_cons,sum_D_one hu,ih ha hv,List.toFinset_cons,
      insert_union,union_insert]

/-- A right-closed rectangle recovers the value at its upper corner.
No boundary terms remain because negative indices have value zero. -/
theorem sum_Iic (a : List ι) (ha : a.Nodup) (hall : ∀ i, i ∈ a)
    (f : (ι → ℕ) → E) (n : ι → ℕ) :
    ∑ m ∈ Iic n, applyList (a.map (fun i => (i,(1:ℝ)))) f m = f n := by
  have he : a.toFinset = univ := by ext i; simp [hall]
  simpa only [face_empty,he,empty_union,face_univ,sum_singleton] using
    sum_face a ha (s := ∅) (fun _ _ => notMem_empty _) f n

end Algebra

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation
end
