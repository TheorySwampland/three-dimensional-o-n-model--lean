module

public import ONModel3D.StatisticalMechanics.Cylinder.Casimir.Conjugate

/-! Orthogonality cancels mixed terms in the ordered sum of squared
generators. The argument does not commute any two generators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Casimir

open Finset
open scoped InnerProductSpace Matrix

variable {N d : ℕ+} {i j : Fin N} {R : Action N d} {c c' : ℝ}

theorem columns (g : GroupO N) (a b : Fin N) :
    ∑ i, g.val i a * g.val i b = if a = b then 1 else 0 := by
  have h := (Matrix.mem_orthogonalGroup_iff' _ _).mp g.property
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
    congrArg (fun A => A a b) h

theorem quadratic (g : GroupO N) (A B : Fin N → Module.End ℂ (Carrier d)) :
    (∑ i, (∑ a, g.val i a • A a) * (∑ b, g.val i b • B b)) =
      ∑ a, A a * B a := by
  simp only [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  simp only [← sum_smul, columns, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, ite_true]

theorem ordered {M : Type} [AddCommMonoid M] (F : Fin N → Fin N → M)
    (h₀ : ∀ i, F i i = 0) (hs : ∀ i j, F i j = F j i) :
    (∑ i, ∑ j, F i j) =
      (∑ i, ∑ j ∈ Ioi i, F i j) + ∑ i, ∑ j ∈ Ioi i, F i j := by
  have he (i j : Fin N) : F i j = (if i < j then F i j else 0) + (if j < i then F j i else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt]
    · subst j; simp [h₀]
    · simp [h, h.not_gt, hs i j]
  have ho (i : Fin N) : (univ.filter fun j => i < j) = Ioi i := by ext; simp
  calc
    _ = ∑ i, ∑ j, ((if i < j then F i j else 0) + (if j < i then F j i else 0)) :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => he i j
    _ = _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun i j => if j < i then F j i else 0)]
      simp only [← sum_filter, ho]

namespace Regular

variable (h : Regular R)

theorem quadratic_invariant (g : GroupO N) :
    (∑ i, ∑ j, (R g⁻¹ * h.generator i j * R g) * (R g⁻¹ * h.generator i j * R g)) =
      ∑ i, ∑ j, h.generator i j * h.generator i j := by
  simp only [transform]
  rw [sum_comm]
  simp only [quadratic]
  rw [sum_comm]
  simp only [quadratic]

theorem ordered_square :
    (∑ i, ∑ j, h.generator i j * h.generator i j) =
    (∑ i, ∑ j ∈ Ioi i, h.generator i j * h.generator i j) +
      ∑ i, ∑ j ∈ Ioi i, h.generator i j * h.generator i j := by
  refine ordered (fun i j => h.generator i j * h.generator i j) ?_ ?_
  · intro i; rw [generator_self, zero_mul]
  intro i j
  rw [generator_swap h i j, neg_mul_neg]

end Regular

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Casimir
end
