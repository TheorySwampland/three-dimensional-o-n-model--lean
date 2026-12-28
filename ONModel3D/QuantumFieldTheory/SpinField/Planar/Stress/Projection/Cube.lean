module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Definition.Template
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Cubic matrix-element projectors

A signed permutation `P` acts by precomposition on spin configurations.
The matrix of an observable in the new coordinates is thus the pullback
`Pᵀ T P`. Summing over the six permutations with the signs held fixed
suffices for both matrix elements.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped InnerProductSpace

/-- Signed permutations act on tensor entries by two coordinate signs. -/
theorem cubeMatrix_conjugate (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (A : Tensor)
    (i j : Fin 3) :
    (cubeMatrix π s * A * (cubeMatrix π s).transpose) i j =
      (direction (s i) : ℝ) * (direction (s j) : ℝ) * A (π i) (π j) := by
  simp [Matrix.mul_apply, cubeMatrix, ite_mul, mul_ite]
  ring

theorem contraction_diagonal_polarization (A : Tensor) :
    contraction (polarization .diagonal) A = A 0 0 - A 1 1 := by
  simp [contraction, polarization, Fin.sum_univ_three, sub_eq_add_neg]

theorem contraction_shear_polarization (A : Tensor) :
    contraction (polarization .shear) A = (A 0 1 + A 1 0) / 2 := by
  simp [contraction, polarization, Fin.sum_univ_three]
  ring

private def order : Fin 6 → Equiv.Perm (Fin 3) :=
  ![Equiv.refl _, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
    (Equiv.swap 0 1).trans (Equiv.swap 1 2), (Equiv.swap 1 2).trans (Equiv.swap 0 1)]

/-- Expand a sum over all permutations of the three coordinate axes. -/
theorem sum_perm_three (f : Equiv.Perm (Fin 3) → ℝ) :
    (∑ π, f π) =
      f (Equiv.refl _) + f (Equiv.swap 0 1) + f (Equiv.swap 0 2) + f (Equiv.swap 1 2) +
      f ((Equiv.swap 0 1).trans (Equiv.swap 1 2)) +
      f ((Equiv.swap 1 2).trans (Equiv.swap 0 1)) := by
  have hb : Function.Bijective order := by
    rw [Fintype.bijective_iff_injective_and_card, Fintype.card_perm, Fintype.card_fin,
      Fintype.card_fin]
    refine ⟨?_, rfl⟩
    have h : ∀ i j : Fin 6, order i 0 = order j 0 → order i 1 = order j 1 → i = j := by
      decide
    intro i j e
    exact h i j (by rw [e]) (by rw [e])
  rw [← Equiv.sum_comp (Equiv.ofBijective order hb) f, Fin.sum_univ_six]
  rfl

private theorem direction_sq (b : Bool) : (direction b : ℝ) ^ 2 = 1 := by
  cases b <;> norm_num [direction]

/-- The inverse index `π.symm i` is the location of the nonzero entry of
column `i` of `cubeMatrix π s`. -/
def CubicTensor (T : SpinConfiguration 2 → Tensor) : Prop :=
  ∀ (σ : SpinConfiguration 2) (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (i j : Fin 3),
    T (σ ∘ signedPermutation π (direction ∘ s)) i j =
      (direction (s (π.symm i)) : ℝ) * (direction (s (π.symm j)) : ℝ) *
        T σ (π.symm i) (π.symm j)

private theorem diagonal_sum {T : SpinConfiguration 2 → Tensor} (h : CubicTensor T)
    (σ : SpinConfiguration 2) (s : Fin 3 → Bool) :
    (∑ π : Equiv.Perm (Fin 3),
      contraction (polarization .diagonal)
        (cubeMatrix π s * polarization .diagonal * (cubeMatrix π s).transpose) *
      contraction (polarization .diagonal) (T (σ ∘ signedPermutation π (direction ∘ s)))) =
      6 * contraction (polarization .diagonal) (T σ) := by
  simp only [sum_perm_three, contraction_diagonal_polarization, cubeMatrix_conjugate, h σ,
    ← pow_two, direction_sq, one_mul]
  norm_num [polarization, Equiv.swap_apply_def]
  ring

private theorem shear_sum {T : SpinConfiguration 2 → Tensor} (h : CubicTensor T)
    (σ : SpinConfiguration 2) (s : Fin 3 → Bool) :
    (∑ π : Equiv.Perm (Fin 3),
      contraction (polarization .shear)
        (cubeMatrix π s * polarization .shear * (cubeMatrix π s).transpose) *
      contraction (polarization .shear) (T (σ ∘ signedPermutation π (direction ∘ s)))) =
      contraction (polarization .shear) (T σ) := by
  simp only [sum_perm_three, contraction_shear_polarization, cubeMatrix_conjugate, h σ]
  norm_num [polarization, Equiv.swap_apply_def]
  ring_nf
  simp only [direction_sq, one_mul, mul_one]

/-- The normalized cubic projector fixes the corresponding component of
every covariant tensor observable. -/
theorem CubicTensor.project {T : SpinConfiguration 2 → Tensor} (h : CubicTensor T) (c : Part) :
    Fixed.project c (fun σ => contraction (polarization c) (T σ)) =
      fun σ => contraction (polarization c) (T σ) := by
  funext σ
  unfold Fixed.project
  dsimp only
  rw [Finset.sum_comm]
  cases c
  · simp only [diagonal_sum h, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    simp only [contraction_diagonal_polarization]
    norm_num [polarization]
    ring
  · simp only [shear_sum h, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    simp only [contraction_shear_polarization]
    norm_num [polarization]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
