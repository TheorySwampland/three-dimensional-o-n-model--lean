module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Readout

/-! Match each occurrence in a word to its own center. Using finite
indices preserves the order of the occurrences, including when two
centers are the same. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open QFTInfra.Foundation

variable {δ : ℝ} {P X : List (Point 2)} {k l : ℕ}

theorem Close.length_eq (h : Close δ P X) : P.length = X.length :=
  List.Forall₂.length_eq h

theorem close_ofFn {p x : Fin k → Point 2} :
    Close δ (List.ofFn p) (List.ofFn x) ↔ ∀ i, dist (p i) (x i) < δ := by
  constructor
  · intro h i
    have hi := List.Forall₂.get h (i := i.val) (by simp) (by simp)
    rw [List.get_ofFn, List.get_ofFn] at hi
    exact hi
  · intro h
    refine List.forall₂_of_length_eq_of_get (by simp) fun i hp hx => ?_
    rw [List.get_ofFn, List.get_ofFn]
    exact h _

theorem Close.ofFn (h : Close δ P X) :
    ∃ p : Fin X.length → Point 2, P = List.ofFn p ∧ ∀ i, dist (p i) (X.get i) < δ := by
  have he : ∃ p : Fin X.length → Point 2, P = List.ofFn p := by
    rw [← h.length_eq]
    exact ⟨P.get, (List.ofFn_get P).symm⟩
  obtain ⟨p,rfl⟩ := he
  refine ⟨p,rfl,close_ofFn.mp ?_⟩
  rwa [List.ofFn_get]

theorem Close.tuple {x : Fin k → Point 2} (h : Close δ P (List.ofFn x)) :
    ∃ p : Fin k → Point 2, P = List.ofFn p ∧ ∀ i, dist (p i) (x i) < δ := by
  obtain ⟨p,hp⟩ : ∃ p : Fin k → Point 2, P = List.ofFn p := by
    rw [← h.length_eq.trans List.length_ofFn]
    exact ⟨P.get, (List.ofFn_get P).symm⟩
  rw [hp] at h
  exact ⟨p,hp,close_ofFn.mp h⟩

theorem nodup_ofFn_append {α : Type*} {p : Fin k → α} {q : Fin l → α} :
    (List.ofFn p ++ List.ofFn q).Nodup ↔ Function.Injective (Sum.elim p q) := by
  rw [List.nodup_append, List.nodup_ofFn, List.nodup_ofFn, Sum.elim_injective]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · exact fun h i j => h _ (List.mem_ofFn.mpr ⟨i,rfl⟩) _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  · intro h a ha b hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
    exact h i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
