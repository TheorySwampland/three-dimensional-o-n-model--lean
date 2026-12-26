module

public import ONModel3D.StatisticalMechanics.Cylinder.Definition.Symmetry
import Mathlib.Tactic

/-! Matrix coefficients of the tensor action, including the bilinear
orthogonality relations on real columns and rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Degree

open Finset

variable {N d : ℕ+} {J : Type} {R : Action N d}

theorem columns (g : GroupO N) (i j : Fin N) :
    ∑ k, (g.val k i : ℂ) * (g.val k j : ℂ) = if i = j then 1 else 0 := by
  have h := (Matrix.mem_orthogonalGroup_iff' _ _).mp g.property
  have he := congrArg (fun A => A i j) h
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] at he
  simpa only [Complex.ofReal_sum,Complex.ofReal_mul,apply_ite Complex.ofReal,
    Complex.ofReal_one,Complex.ofReal_zero] using congrArg Complex.ofReal he

theorem rows (g : GroupO N) (i j : Fin N) :
    ∑ k, (g.val i k : ℂ) * (g.val j k : ℂ) = if i = j then 1 else 0 := by
  have h := (Matrix.mem_orthogonalGroup_iff _ _).mp g.property
  have he := congrArg (fun A => A i j) h
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] at he
  simpa only [Complex.ofReal_sum,Complex.ofReal_mul,apply_ite Complex.ofReal,
    Complex.ofReal_one,Complex.ofReal_zero] using congrArg Complex.ofReal he

variable [Fintype J]

/-- Matrix entry for the simultaneous action on the tensor slots. -/
def entry (g : GroupO N) (i j : J → Fin N) : ℂ := ∏ a, (g.val (i a) (j a) : ℂ)

variable [DecidableEq J]

omit [DecidableEq J] in
theorem entry_one (i j : J → Fin N) : entry 1 i j = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp [entry]
  rw [ite_eq_right h]
  obtain ⟨a,ha⟩ := Function.ne_iff.mp h
  refine prod_eq_zero (mem_univ a) ?_
  change ((1 : Matrix (Fin N) (Fin N) ℝ) (i a) (j a) : ℂ) = 0
  rw [Matrix.one_apply,ite_eq_right ha,Complex.ofReal_zero]

theorem entry_mul (g h : GroupO N) (i j : J → Fin N) :
    entry (g*h) i j = ∑ k : J → Fin N, entry g i k * entry h k j := by
  have he : (g*h).val = g.val * h.val := rfl
  simp only [entry,he,Matrix.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul,
    Fintype.prod_sum,Finset.prod_mul_distrib]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Degree
end
