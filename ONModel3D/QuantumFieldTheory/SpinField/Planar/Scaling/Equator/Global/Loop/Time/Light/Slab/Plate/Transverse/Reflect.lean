module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Path.Glue
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Data.Fin.Rev
import Mathlib.Basic.Complex.BigOperators

/-! # Reflection of an open transfer path -/

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Adjoint reverses the path and conjugates its inserted weight. -/
theorem openPath_adjoint (K : Matrix I I ℂ) (hK : K.IsHermitian) (h : ℕ)
    (f : (Fin (h+1) → I) → ℂ) :
    (openPath K h f)ᴴ = openPath K h (fun x => star (f (x ∘ Fin.rev))) := by
  rw [openPath, Matrix.conjTranspose_sum, openPath]
  let e := (Fin.revPerm (n := h+1)).arrowCongr (Equiv.refl I)
  refine Fintype.sum_equiv e _ _ fun x => ?_
  have he : e x = x ∘ Fin.rev := by
    change x ∘ (Fin.revPerm (n := h+1)).symm = x ∘ Fin.rev
    rw [Fin.revPerm_symm]
    rfl
  have hp : star (∏ j : Fin h, K (x j.castSucc) (x j.succ)) =
      ∏ j : Fin h, K (x (Fin.rev j.castSucc)) (x (Fin.rev j.succ)) := by
    change (starRingEnd ℂ) (∏ j : Fin h, K (x j.castSucc) (x j.succ)) = _
    rw [map_prod]
    refine Fintype.prod_equiv Fin.revPerm _ _ fun j => ?_
    change star (K (x j.castSucc) (x j.succ)) =
      K (x (Fin.rev j.rev.castSucc)) (x (Fin.rev j.rev.succ))
    rw [Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev]
    exact hK.apply _ _
  simp only [Matrix.conjTranspose_single, he, Function.comp_apply, Fin.rev_zero, Fin.rev_last,
    star_mul, hp]
  congr 1
  rw [mul_comm]
  congr 1
  exact congrArg star (congrArg f (funext fun j => congrArg x (Fin.rev_rev j)).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end
