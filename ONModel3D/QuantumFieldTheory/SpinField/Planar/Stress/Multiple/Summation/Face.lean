module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation.Definition
public import Mathlib.Data.Pi.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Filter.AtTopBot.Finset

/-! # Summing a backward shift over a finite rectangle -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation

open Finset

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] {s : Finset ι} {i : ι} {n m : ι → ℕ}

/-- The coordinates in s are fixed at their upper boundary. -/
def face (s : Finset ι) (n : ι → ℕ) : Finset (ι → ℕ) :=
  (Iic n).filter fun m => ∀ j ∈ s, m j = n j

theorem mem_face : m ∈ face s n ↔ m ≤ n ∧ ∀ j ∈ s, m j = n j := by
  rw [face,mem_filter,mem_Iic]

@[simp] theorem face_empty (n : ι → ℕ) : face ∅ n = Iic n := by
  ext m
  simp [mem_face]

@[simp] theorem face_univ (n : ι → ℕ) : face univ n = {n} := by
  ext m
  rw [mem_face,mem_singleton]
  exact ⟨fun h => funext fun j => h.2 j (mem_univ j),
    fun h => ⟨h.le,fun j _ => congrFun h j⟩⟩

theorem face_insert (s : Finset ι) (i : ι) (n : ι → ℕ) :
    face (insert i s) n = (face s n).filter fun m => m i = n i := by
  ext m
  simp only [mem_filter,mem_face,forall_mem_insert]
  exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩

theorem update_mem_face (hi : i ∉ s) (hm : m ∈ face s n) {k : ℕ} (hk : k ≤ n i) :
    Function.update m i k ∈ face s n := by
  obtain ⟨h₁,h₂⟩ := mem_face.mp hm
  refine mem_face.mpr ⟨?_,?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      rwa [Function.update_self]
    · rw [Function.update_of_ne hj]
      exact h₁ j
  · intro j hj
    rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
    exact h₂ j hj

theorem sum_lag [AddCommMonoid E] (hi : i ∉ s) (n : ι → ℕ) (f : (ι → ℕ) → E) :
    ∑ m ∈ face s n, lag i f m =
      ∑ m ∈ (face s n).filter (fun m => m i ≠ n i), f m := by
  simp only [lag,← Finset.sum_filter]
  refine Finset.sum_bij' (fun m _ => Function.update m i (m i - 1))
    (fun m _ => Function.update m i (m i + 1)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    obtain ⟨hm,hu⟩ := mem_filter.mp hm
    have h : m i ≤ n i := (mem_face.mp hm).1 i
    change 0 < m i at hu
    exact mem_filter.mpr ⟨update_mem_face hi hm (by omega),by rw [Function.update_self]; exact ne_of_lt (by omega)⟩
  · intro m hm
    obtain ⟨hm,hu⟩ := mem_filter.mp hm
    have h : m i ≤ n i := (mem_face.mp hm).1 i
    exact mem_filter.mpr ⟨update_mem_face hi hm (by omega),by rw [Function.update_self]; omega⟩
  · intro m hm
    have h := (mem_filter.mp hm).2
    simp [Nat.sub_add_cancel h]
  · intro m _
    simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation
end
