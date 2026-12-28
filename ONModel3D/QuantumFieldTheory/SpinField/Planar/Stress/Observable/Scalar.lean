module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Orthogonality
import Mathlib.Tactic.Ring

/-!
# Internal scalar probes and their cubic matrix elements

The domain consists of bounded Borel cylinder observables invariant under
the internal orthogonal group. No spatial symmetry is imposed on an input
probe. Each matrix-element projection selects a single spatial component.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction

/-- A local scalar observable before projection onto a spatial cubic type. -/
structure IsScalarProbe (X : Observable) : Prop where
  bounded : IsBoundedObservable X
  supported : ∃ r : ℕ, DependsOn X (box r : Set Site)
  orthogonal : ∀ O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2, ∀ σ τ : SpinConfiguration 2,
    (∀ x, (τ x).val = O (σ x).val) → X τ = X σ

variable {X Y : Observable} {c : Part}

theorem Admissible.scalar (h : Admissible c X) : IsScalarProbe X :=
  ⟨.of_admissible h, h.2.2.1, h.2.2.2.1⟩

theorem template_scalar (Δ B : ℝ) (z : Spacing → Spacing) (R : ℕ+) (A : Tensor) :
    IsScalarProbe (template Δ B z R A) :=
  ⟨template_bounded _ _ _ _ _, ⟨R.val, template_dependsOn _ _ _ _ _⟩,
    template_orthogonal _ _ _ _ _⟩

theorem IsScalarProbe.combination (hX : IsScalarProbe X) (hY : IsScalarProbe Y) (a b : ℝ) :
    IsScalarProbe (a • X + b • Y) := by
  obtain ⟨r, hr⟩ := hX.supported
  obtain ⟨R, hR⟩ := hY.supported
  refine ⟨(hX.bounded.smul a).add (hY.bounded.smul b),
    ⟨max r R, dependsOn_box_combination hr hR a b⟩, ?_⟩
  intro O σ τ h
  simp only [Pi.add_apply, Pi.smul_apply, hX.orthogonal O σ τ h, hY.orthogonal O σ τ h]

theorem IsScalarProbe.projectAlong (hX : IsScalarProbe X) (c : Part) (A : Tensor) :
    Admissible c (Fixed.projectAlong c A X) := by
  obtain ⟨_, hr⟩ := hX.supported
  exact admissible_projectAlong c A hX.bounded hr hX.orthogonal

theorem IsScalarProbe.project (hX : IsScalarProbe X) (c : Part) :
    Admissible c (Fixed.project c X) := by
  rw [← projectAlong_polarization]
  exact hX.projectAlong _ _

theorem projectAlong_combination (c : Part) (A : Tensor) (X Y : Observable) (a b : ℝ) :
    projectAlong c A (a • X + b • Y) = a • projectAlong c A X + b • projectAlong c A Y := by
  funext σ
  simp only [projectAlong_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, mul_left_comm _ a, mul_left_comm _ b, ← Finset.mul_sum]

theorem projectAlong_add_tensor (c : Part) (A B : Tensor) (X : Observable) :
    projectAlong c (A + B) X = projectAlong c A X + projectAlong c B X := by
  funext σ
  simp only [projectAlong_apply, Pi.add_apply, mul_add, add_mul, contraction,
    Matrix.add_apply, Finset.sum_add_distrib]

theorem projectAlong_smul_tensor (c : Part) (a : ℝ) (A : Tensor) (X : Observable) :
    projectAlong c (a • A) X = a • projectAlong c A X := by
  funext σ
  simp only [projectAlong_apply, Pi.smul_apply, smul_eq_mul, cubeMatrix_conjugate,
    contraction, Matrix.smul_apply, mul_left_comm _ a, ← Finset.mul_sum, mul_assoc a]

theorem projectAlong_transpose (c : Part) (A : Tensor) (X : Observable) :
    projectAlong c A.transpose X = projectAlong c A X := by
  funext σ
  rw [projectAlong_apply, projectAlong_apply]
  congr 1
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun s _ => ?_
  cases c
  · simp only [contraction_diagonal_polarization, cubeMatrix_conjugate, Matrix.transpose_apply]
  · simp only [contraction_shear_polarization, cubeMatrix_conjugate, Matrix.transpose_apply]
    ring

theorem projectAlong_tracelessComponent (c : Part) (A : Tensor) (X : Observable) :
    projectAlong c (tracelessComponent A c) X = projectAlong c A X := by
  funext σ
  rw [projectAlong_apply, projectAlong_apply]
  congr 1
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun s _ => ?_
  have hs (b : Bool) : (direction b : ℝ) * direction b = 1 := by
    cases b <;> norm_num [direction]
  cases c
  · simp only [contraction_diagonal_polarization, cubeMatrix_conjugate, hs, one_mul,
      tracelessComponent, component, Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.diag_apply,
      Matrix.smul_apply, Matrix.one_apply_eq]
    ring
  · have h01 : π 0 ≠ π 1 := π.injective.ne (by decide)
    simp [contraction_shear_polarization, cubeMatrix_conjugate, tracelessComponent,
      component, h01, h01.symm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
