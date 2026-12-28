module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Divergence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Rotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# A coupling eigenvector from a single rotation multiplet

The axial vector has eigenvalue one. For spin s above one half the
three columns below have eigenvalue s+1, and the sum of their diagonal
entries on x is s(2s-1)x. This avoids choosing tensor coordinates.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading

namespace Action

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
    {A : Action W} {B : Form W} {d p : ℝ} {x y : W}

variable {s : ℝ}

theorem Law.coupling_axis (h : A.Law) (x : W) (i : Fin 3) :
    A.coupling (fun j => A.T j x) i = A.T i x := by
  fin_cases i
  · simpa [coupling,Fin.sum_univ_succ,M,sub_eq_add_neg] using h.bracket 2 1 x
  · simpa [coupling,Fin.sum_univ_succ,M,sub_eq_add_neg,add_comm] using h.bracket 0 2 x
  · simpa [coupling,Fin.sum_univ_succ,M,sub_eq_add_neg] using h.bracket 1 0 x

theorem coupling_column (A : Action W) (x : W) (i k : Fin 3) :
    A.coupling (fun j => A.M j k x) i = (if i = k then A.casimir x else 0) +
      A.T k (A.T i x) := by
  fin_cases i <;> fin_cases k <;> simp [coupling,Fin.sum_univ_succ,casimir,M] <;> module

def column (A : Action W) (s : ℝ) (x : W) (k i : Fin 3) : W :=
  (if i = k then s^2 • x else 0) + s • A.M i k x + A.T i (A.T k x)

theorem Primary.column (hx : A.Primary d x) (h : A.Law) (s : ℝ) (k i : Fin 3) :
    A.Primary d (A.column s x k i) := by
  have he : A.Primary d (if i = k then s^2 • x else 0) := by
    split
    · exact hx.smul _
    · exact primary_zero _ _
  exact (he.add ((hx.rotation h i k).smul s)).add ((hx.axis h k).axis h i)

theorem Law.coupling_eigen (h : A.Law) (hs : A.casimir x = (s*(s+1)) • x)
    (k i : Fin 3) : A.coupling (A.column s x k) i = (s+1) • A.column s x k i := by
  have he : A.coupling (A.column s x k) i =
      s^2 • A.M i k x + s • A.coupling (fun j => A.M j k x) i +
      A.coupling (fun j => A.T j (A.T k x)) i := by
    simp only [coupling,column,map_add,map_smul,apply_ite (A.M i _),map_zero,Finset.sum_add_distrib,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.smul_sum]
  rw [he,h.coupling_axis,coupling_column,h.swap i k,hs,column]
  by_cases hik : i = k
  · rw [ite_eq_left hik,ite_eq_left hik]
    module
  rw [ite_eq_right hik,ite_eq_right hik]
  module

theorem column_diagonal (hs : A.casimir x = (s*(s+1)) • x) :
    ∑ i, A.column s x i i = (s*(2*s-1)) • x := by
  have hu : ∑ i, A.T i (A.T i x) = -((s*(s+1)) • x) := by
    rw [← hs,casimir,neg_neg]
  simp only [column,ite_true,M_diag,LinearMap.zero_apply,smul_zero,add_zero,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,hu]
  module

theorem column_nonzero (hs : A.casimir x = (s*(s+1)) • x)
    (hx : x ≠ 0) (hs' : 1/2 < s) :
    ∃ k : Fin 3, ∃ i, A.column s x k i ≠ 0 := by
  by_contra! hz
  have he := column_diagonal hs
  simp only [hz,Finset.sum_const_zero] at he
  exact smul_ne_zero (show s*(2*s-1) ≠ 0 from
    (mul_pos (by linarith : 0 < s) (by linarith : 0 < 2*s-1)).ne') hx he.symm


end Action

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading
end
