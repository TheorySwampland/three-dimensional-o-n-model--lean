module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Adjoint
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Rotating primaries and their Casimir

The infinitesimal action uses three real rotation axes, so the
commutation with the Casimir can be checked coordinate by coordinate.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading

namespace Action

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
    {A : Action W} {B : Form W} {d p : ℝ} {x y : W}

theorem Law.swap (h : A.Law) (i j : Fin 3) (x : W) :
    A.T j (A.T i x) = A.T i (A.T j x) + A.M i j x := by
  rw [sub_eq_iff_eq_add.mp (h.bracket i j x)]
  module

theorem Primary.add (hx : A.Primary d x) (hy : A.Primary d y) : A.Primary d (x+y) :=
  ⟨by rw [map_add,hx.eigen,hy.eigen,smul_add],fun i => by rw [map_add,hx.kill,hy.kill,zero_add]⟩

theorem Primary.smul (hx : A.Primary d x) (s : ℝ) : A.Primary d (s • x) :=
  ⟨by rw [map_smul,hx.eigen,smul_comm],fun i => by rw [map_smul,hx.kill,smul_zero]⟩

theorem Primary.neg (hx : A.Primary d x) : A.Primary d (-x) := by
  simpa using hx.smul (-1)

theorem primary_zero (A : Action W) (d : ℝ) : A.Primary d 0 := ⟨by simp,by simp⟩

theorem Primary.rotation (hx : A.Primary d x) (h : A.Law) (i j : Fin 3) :
    A.Primary d (A.M i j x) := by
  constructor
  · fin_cases i <;> fin_cases j <;> simp [M,h.dt,hx.eigen]
  · intro k
    have he := h.rotateK i j k x
    simpa only [hx.kill,map_zero,ite_self,add_zero,sub_zero,eq_comm] using he

theorem Primary.axis (hx : A.Primary d x) (h : A.Law) (i : Fin 3) :
    A.Primary d (A.T i x) := by
  fin_cases i
  · exact hx.rotation h 1 2
  · exact hx.rotation h 2 0
  · exact hx.rotation h 0 1

theorem Law.casimir_T (h : A.Law) (i : Fin 3) (x : W) :
    A.casimir (A.T i x) = A.T i (A.casimir x) := by
  have he (j : Fin 3) :
      A.T j (A.T j (A.T i x)) =
        A.T i (A.T j (A.T j x)) + (A.M i j (A.T j x) + A.T j (A.M i j x)) := by
    rw [h.swap i j x,map_add,h.swap i j (A.T j x),add_assoc]
  have hz : (∑ j, (A.M i j (A.T j x) + A.T j (A.M i j x))) = 0 := by
    fin_cases i <;> simp [Fin.sum_univ_succ,M]
  simp only [casimir,map_neg,map_sum,he,Finset.sum_add_distrib]
  rw [← Finset.sum_add_distrib (f := fun j => A.M i j (A.T j x)),hz,add_zero]


end Action

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading
end
