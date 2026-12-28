module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Cubic

/-!
# Mirror parity of projected observables

The diagonal probe is odd under both mirrors interchanging the first
two axes. The shear probe is odd under either of the two corresponding
coordinate reflections. Both are even under central inversion.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open QFTInfra.Lattice.MaximalCorrelation (signedPermutation axisReflection diagonalReflection)

variable {X : Observable} {c : Part}

private theorem projected (h : Admissible c X) (σ : SpinConfiguration 2) :
    X σ = projectCoefficient c * contraction (polarization c)
      (cubicAverage (polarization c) X σ) :=
  congrFun (h.2.2.2.2.symm.trans (project_eq_cubicAverage c X)) σ

/-- The two signed characters under the elementary coordinate flips. -/
theorem Admissible.sign_character (h : Admissible c X) (σ : SpinConfiguration 2)
    (s : Fin 3 → Bool) :
    X (σ ∘ signedPermutation (Equiv.refl _) (direction ∘ s)) =
      (match c with
       | .diagonal => (1 : ℝ)
       | .shear => (direction (s 0) : ℝ) * (direction (s 1) : ℝ)) * X σ := by
  rw [projected h, projected h σ]
  cases c
  · simp only [contraction_diagonal_polarization, cubicAverage_covariant _ X σ,
      Equiv.refl_symm, Equiv.refl_apply]
    cases s 0 <;> cases s 1 <;> simp [direction]
  · simp only [contraction_shear_polarization, cubicAverage_covariant _ X σ,
      Equiv.refl_symm, Equiv.refl_apply]
    ring

theorem Admissible.inversion (h : Admissible c X) (σ : SpinConfiguration 2) :
    X (fun x => σ (-x)) = X σ := by
  have he : signedPermutation (Equiv.refl _) (direction ∘ fun _ => false) = fun x => -x := by
    funext x i
    simp [signedPermutation, direction]
  have h' := h.sign_character σ (fun _ => false)
  rw [he] at h'
  cases c <;> simpa [direction, Function.comp_def] using h'

theorem Admissible.swap_diagonal (h : Admissible .diagonal X) (σ : SpinConfiguration 2)
    (s : Fin 3 → Bool) :
    X (σ ∘ signedPermutation (Equiv.swap 0 1) (direction ∘ s)) = -X σ := by
  rw [projected h, projected h σ]
  simp only [contraction_diagonal_polarization, cubicAverage_covariant _ X σ,
    Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
  cases s 0 <;> cases s 1 <;> simp [direction] <;> ring

theorem Admissible.diagonal_mirror (h : Admissible .diagonal X) (σ : SpinConfiguration 2)
    (e : ℤ) (he : e = 1 ∨ e = -1) :
    X (σ ∘ diagonalReflection 0 1 e 0) = -X σ := by
  let s : Fin 3 → Bool := ![decide (e = -1), decide (e = -1), true]
  have ht : diagonalReflection 0 1 e 0 = signedPermutation (Equiv.swap 0 1) (direction ∘ s) := by
    funext x i
    rcases he with rfl | rfl <;> fin_cases i <;>
      norm_num [diagonalReflection, signedPermutation, Equiv.swap_apply_def, s, direction]
  rw [ht, h.swap_diagonal]

private theorem axis_eq (i : Fin 3) :
    axisReflection i 0 =
      signedPermutation (Equiv.refl _) (direction ∘ fun j => decide (j ≠ i)) := by
  funext x j
  by_cases hj : j = i
  · subst j
    simp [axisReflection, signedPermutation, direction]
  · simp [axisReflection, signedPermutation, direction, hj]

theorem Admissible.shear_mirror (h : Admissible .shear X) (σ : SpinConfiguration 2)
    (i : Fin 3) (hi : i = 0 ∨ i = 1) :
    X (σ ∘ axisReflection i 0) = -X σ := by
  rw [axis_eq, h.sign_character]
  rcases hi with rfl | rfl <;> norm_num [direction]

theorem Admissible.diagonal_axis (h : Admissible .diagonal X) (σ : SpinConfiguration 2)
    (i : Fin 3) : X (σ ∘ axisReflection i 0) = X σ := by
  rw [axis_eq, h.sign_character, one_mul]

theorem Admissible.shear_axis_two (h : Admissible .shear X) (σ : SpinConfiguration 2) :
    X (σ ∘ axisReflection 2 0) = X σ := by
  rw [axis_eq, h.sign_character]
  norm_num [direction]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
