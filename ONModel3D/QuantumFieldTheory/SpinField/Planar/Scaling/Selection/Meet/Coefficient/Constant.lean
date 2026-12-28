module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient.Response

/-! Every positive-degree multilinear posterior row annihilates
the constant function. This holds on all tuples of directions,
including mixed ones, before passing to the diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient

open UniqueCFT.Report Finset
open scoped Classical

variable {Ω : Type} [Fintype Ω] {i j n : ℕ}

theorem tensor_value (h : j+i=n) (a : (Ω → ℝ) [×i]→L[ℝ] TestDual Ω)
    (b : (Ω → ℝ) [×j]→L[ℝ] ℝ) (v : Fin n → Ω → ℝ) (X : Ω → ℝ) :
    tensor h a b v X =
      b (fun k => v (Fin.cast h (Fin.castAdd i k))) *
        a (fun k => v (Fin.cast h (Fin.natAdd j k))) X := rfl

variable (q : Law Ω)

theorem tensor_zero (h : n+0=n) (v : Fin n → Ω → ℝ) :
    tensor h (row q 0) (normalizer q n) v 1 = raw q n v 1 := by
  rw [tensor_value,base,show q.mean 1 = 1 from q.mean_const _,mul_one]
  rfl

theorem row_constant (hn : 0 < n) (v : Fin n → Ω → ℝ) : row q n v 1 = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let z : Fin n := ⟨0,hn⟩
    rw [row,_root_.sub_apply,_root_.sub_apply,_root_.sum_apply,_root_.sum_apply,
      sum_eq_single_of_mem z (mem_univ _) ?_]
    · exact sub_eq_zero.mpr (tensor_zero q rfl v).symm
    intro i _ hi
    have hp : 0 < i.val := Nat.pos_of_ne_zero fun he => hi (Fin.ext he)
    rw [tensor_value,ih i.val i.isLt hp,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient
