module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface.Parallel.Word

/-! Read the four multiplicities in the front table as a single
reflected pairing. Only the two blocks of positive legs change order. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent

open NonGaussian
open Replica.Free (Dose)

theorem entry_front {ν : State} (_hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
    (i : Fin 3) (k : ℤ) (x h : Dose) (a b c d : ℕ) :
    entry (front ν z n i k x h) a b c d =
      Cloud.one ν z n i k (List.replicate c x) (List.replicate b h)
        (List.replicate a x) (List.replicate d h) := by
  rw [front, entry_sideTable, Cloud.one, List.map_replicate, List.map_replicate]
  exact congrArg Complex.re (Cloud.table_perm ν z n List.perm_append_comm (List.Perm.refl _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent
