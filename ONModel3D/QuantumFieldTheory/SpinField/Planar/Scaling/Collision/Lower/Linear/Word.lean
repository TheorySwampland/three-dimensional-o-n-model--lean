module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Tensor.One
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface.Lattice.Mirror
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface.Parallel.Word

/-! Free the first negative slot in either word of a reflected
pairing. The sums are finite and valid for signed windows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower

open NonGaussian
open Replica.Free (Dose)
open Cloud (one table sum sample atom)

variable (ν : State) (z : UnitFn) (n : ℕ)

private theorem sample_sum (P : List Dose) (u : Dose) (F : List Site → Site → ℝ) :
    sample P (fun p => sum u (F p)) = sum u (fun i => sample P (fun p => F p i)) := by
  simpa only [Cloud.sum_draw] using Cloud.sum_comm (Cloud.draw P) u F

theorem table_sum (P N : List Dose) (v : Dose) :
    (table ν z n P (v::N)).re = sum v (fun j => (table ν z n P (atom j::N)).re) := by
  simp only [Cloud.table_sample, sample, Cloud.sum_atom, sample_sum]

variable (i : Fin 3) (k : ℤ) (P N A B : List Dose)

theorem one_sum_left (u : Dose) :
    one ν z n i k P (u::N) A B = sum u (fun x => one ν z n i k P (atom x::N) A B) := by
  simp only [Cloud.one_sample, sample, Cloud.sum_atom, sample_sum]

theorem one_sum_right (v : Dose) :
    one ν z n i k P N A (v::B) = sum v (fun y => one ν z n i k P N A (atom y::B)) := by
  simp only [Cloud.one_sample, sample, Cloud.sum_atom, sample_sum]

theorem one_sum (u v : Dose) :
    one ν z n i k P (u::N) A (v::B) =
      sum u (fun x => sum v (fun y => one ν z n i k P (atom x::N) A (atom y::B))) := by
  rw [one_sum_left]
  exact congrArg (sum u) (funext fun _ => one_sum_right ..)

theorem one_comm {ν : State} (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
    (i : Fin 3) (k : ℤ) (P N A B : List Dose) :
    one ν z n i k P N A B = one ν z n i k A B P N := by
  rw [one, one, ← Cloud.table_mirror_re hν z n i k, Cloud.table_comm_re]
  simp [Function.comp_def]
  rw [Cloud.table_perm ν z n List.perm_append_comm List.perm_append_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower
