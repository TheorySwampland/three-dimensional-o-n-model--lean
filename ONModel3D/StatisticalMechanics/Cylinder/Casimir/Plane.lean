module

public import ONModel3D.StatisticalMechanics.Cylinder.Casimir.Coordinate
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! One-parameter rotations at unit angular speed and their
infinitesimal real generators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Casimir

open Finset
open scoped InnerProductSpace Matrix

variable {N d : ℕ+} {i j : Fin N} {R : Action N d} {c c' : ℝ}

open scoped Matrix.Norms.Elementwise

def rot (h : i ≠ j) (t : ℝ) : GroupO N := ⟨plane i j t, plane_mem h t⟩

theorem rot_val (h : i ≠ j) (t : ℝ) : (rot h t).val = plane i j t := rfl

theorem rot_zero (h : i ≠ j) : rot h 0 = 1 := Subtype.ext (plane_zero _ _)

theorem rot_add (h : i ≠ j) (s t : ℝ) : rot h (s+t) = rot h s * rot h t :=
  Subtype.ext (plane_add h s t)

theorem rot_neg (h : i ≠ j) (t : ℝ) : rot h (-t) = (rot h t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← rot_add, neg_add_cancel, rot_zero]

theorem rot_swap (h : i ≠ j) (t : ℝ) : rot h.symm t = rot h (-t) :=
  Subtype.ext (plane_swap _ _ _)

theorem continuous_plane (i j : Fin N) : Continuous (plane i j) := by
  refine continuous_matrix fun a b => ?_
  simp only [plane, Matrix.of_apply]
  split_ifs <;> first | exact continuous_const | exact Real.continuous_cos |
    exact Real.continuous_sin | exact Real.continuous_sin.neg

theorem continuous_rot (h : i ≠ j) : Continuous (rot h) :=
  (continuous_plane i j).subtype_mk (plane_mem h)

def gen (i j : Fin N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.single j i 1 - Matrix.single i j 1

theorem gen_self (i : Fin N) : gen i i = 0 := sub_self _

theorem gen_swap (i j : Fin N) : gen j i = -gen i j := (neg_sub _ _).symm

theorem gen_transpose (i j : Fin N) : (gen i j)ᵀ = -gen i j := by
  rw [← gen_swap, gen, gen, Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single]

theorem plane_entry_deriv (h : i ≠ j) (a b : Fin N) :
    HasDerivAt (fun t => plane i j t a b) (gen i j a b) 0 := by
  have hc : HasDerivAt Real.cos 0 0 := by simpa using Real.hasDerivAt_cos 0
  have hs : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  simp only [plane, Matrix.of_apply, gen, Matrix.sub_apply, Matrix.single_apply]
  by_cases hab : a = b
  · subst b
    have hi : ¬(j = a ∧ i = a) := fun e => h (e.2.trans e.1.symm)
    have hj : ¬(i = a ∧ j = a) := fun e => h (e.1.trans e.2.symm)
    simp only [ite_true, ite_eq_right hi, ite_eq_right hj, sub_zero]
    split <;> first | exact hc | exact hasDerivAt_const _ _
  simp only [ite_eq_right hab, eq_comm (a := j) (b := a), eq_comm (a := i) (b := b),
    eq_comm (a := i) (b := a), eq_comm (a := j) (b := b)]
  split_ifs <;> first | simpa using hs | simpa using hs.fun_neg | grind |
    simpa using (hasDerivAt_const (0:ℝ) (0:ℝ))

theorem plane_deriv (h : i ≠ j) : HasDerivAt (plane i j) (gen i j) 0 := by
  exact hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun b => plane_entry_deriv h a b

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Casimir
end
