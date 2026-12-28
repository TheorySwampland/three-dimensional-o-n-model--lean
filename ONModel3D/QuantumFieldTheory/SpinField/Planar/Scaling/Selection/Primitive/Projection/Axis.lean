module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Projection.Monomial
public import Mathlib.Data.Fintype.BigOperators

/-! A distinguished base coordinate is t^e, the remaining coordinates
are t^M times the free parameters. The degree in each free parameter
can be read directly before recovering the distinguished degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Projection

open Finsupp (single single_ne_zero finsetSum_apply single_apply)

variable {β : Type} (e M : ℕ)

def axis : Option β → Option β →₀ ℕ
  | none => single none e
  | some i => single none M + single (some i) 1

theorem axis_nonzero (he : 0 < e) (i : Option β) : axis e M i ≠ 0 := by
  cases i with
  | none => exact single_ne_zero.mpr he.ne'
  | some i =>
    intro h
    have hh := DFunLike.congr_fun h (some i)
    simp [axis] at hh

variable [Fintype β]

theorem axis_side (d : Option β →₀ ℕ) (i : β) :
    exponent (axis e M) d (some i) = d (some i) := by
  classical
  rw [exponent,finsetSum_apply,Fintype.sum_option]
  simp [axis,single_apply]

theorem axis_main (d : Option β →₀ ℕ) :
    exponent (axis e M) d none = d none * e + ∑ i, d (some i) * M := by
  rw [exponent,finsetSum_apply,Fintype.sum_option]
  simp [axis]

theorem axis_injective (he : 0 < e) :
    Function.Injective (exponent (axis (β := β) e M)) := by
  intro d f h
  have hs (i : β) : d (some i) = f (some i) := by
    rw [← axis_side e M d,← axis_side e M f,h]
  ext i
  cases i with
  | some i => exact hs i
  | none =>
    have hh := DFunLike.congr_fun h none
    rw [axis_main,axis_main] at hh
    simp only [hs,add_left_inj] at hh
    exact mul_right_cancel₀ he.ne' hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Projection
end
