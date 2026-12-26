module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface.Parallel.Word

/-! For replicated windows the two marked positions give n times m
identical terms. Reversing the neutral group exchanges the two left
windows and keeps the right windows fixed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open List (replicate)
open NonGaussian
open Replica.Free (Dose)

theorem Removal.mark_replicate {I : Type} (f : I → List I → ℝ) (n : ℕ) (x : I) :
    Removal.mark f (replicate n x) = (n : ℝ) * f x (replicate (n-1) x) := by
  have he (i : Fin (replicate n x).length) :
      (replicate n x).eraseIdx i.val = replicate (n-1) x := by
    have hi : i.val < n := by simpa only [List.length_replicate] using i.isLt
    rw [List.eraseIdx_replicate, ite_eq_left hi]
  simp only [Removal.mark, List.get_eq_getElem, List.getElem_replicate, he, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, List.length_replicate, nsmul_eq_mul]

namespace Descent

open Cloud (table table_perm table_group)
open Removal (mark_replicate)

variable {ν : State} {x h y g : Dose}

private theorem combined (ν : State) (z : UnitFn) (v : ℕ) (x h y g : Dose) (i j k l : ℕ) :
    (table ν z v (replicate j g ++ replicate i x) (replicate k y ++ replicate l h)).re =
      entry (sideTable ν z v x h y g) i j k l := by
  rw [entry_sideTable]
  exact congrArg Complex.re (table_perm ν z v List.perm_append_comm (List.Perm.refl _))

theorem loss_eq_error (ν : State) (z : UnitFn) (v : ℕ) (x h y g : Dose) (m n : ℕ) :
    Group.Word.loss (table ν z v) (replicate n g) (replicate n y) (replicate m x) (replicate m h) =
      error (sideTable ν z v x h y g) m n := by
  rw [Group.Word.loss, mark_replicate, mark_replicate, combined, error]
  simp only [mul_assoc]
  rfl

private theorem repeated_pos {w : Dose} (hw : 0 ≤ w) (n : ℕ) : Cloud.Pos (replicate n w) :=
  fun _ hi => (List.mem_replicate.mp hi).2.symm ▸ hw

theorem parallel (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (v : ℕ)
    (hx : 0 ≤ x) (hh : 0 ≤ h) (hy : 0 ≤ y) (hg : 0 ≤ g) :
    Parallel (sideTable ν z v x h y g) (sideTable ν z v h x y g) := by
  have hb (m n : ℕ) := table_group hν z v (repeated_pos hg n) (repeated_pos hy n)
    (repeated_pos hx m) (repeated_pos hh m) (by rw [List.length_replicate, List.length_replicate])
  have hp (m n : ℕ) :
      (table ν z v (replicate n g) (replicate n y)).re *
        (table ν z v (replicate m x) (replicate m h)).re =
      entry (sideTable ν z v x h y g) m 0 0 m * entry (sideTable ν z v x h y g) 0 n n 0 := by
    simp only [entry_sideTable, List.replicate_zero, List.nil_append, List.append_nil]
    exact mul_comm _ _
  constructor
  · intro m n
    have hu := (hb m n).upper
    rwa [combined, hp, loss_eq_error] at hu
  · intro m n
    have hl := (hb m n).lower
    rwa [combined, hp, loss_eq_error] at hl

end Descent
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
