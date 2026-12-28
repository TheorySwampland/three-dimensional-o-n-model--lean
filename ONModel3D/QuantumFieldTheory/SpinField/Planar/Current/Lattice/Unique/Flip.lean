module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Motion

/-!
# Reflection of one coordinate

The reflection is an orthogonal linear map. It keeps distances and
volumes, and it acts on test functions by reading them at the mirror point.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Scaling.Collision (HasProducts)
open Stress Stress.Shear.Net
open Stress.Shear.Net.Window (Atom Interior raw placed reflected radial contraction total)
open Stress.Shear.Positive (Magnetic)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology RealInnerProductSpace
open Matrix

variable {n : ℕ}


/-- The matrix of the reflection. -/
@[expose] def flipMatrix (j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun i => if i = j then -1 else 1

theorem flipMatrix_symm (j : Fin 3) : (flipMatrix j)ᵀ = flipMatrix j := Matrix.diagonal_transpose _

theorem flipMatrix_orthogonal (j : Fin 3) : (flipMatrix j)ᵀ * flipMatrix j = 1 := by
  rw [flipMatrix_symm, flipMatrix, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  by_cases h : i = j <;> simp [h]

theorem flipMatrix_mulVec (j : Fin 3) (x : Point 2) : flipMatrix j *ᵥ x = flip j x := by
  funext i
  rw [flipMatrix, Matrix.mulVec_diagonal]
  by_cases h : i = j
  · subst i
    simp [flip]
  · simp [flip, h]

theorem flip_flip (j : Fin 3) (x : Point 2) : flip j (flip j x) = x := by
  funext i
  by_cases h : i = j
  · subst i
    simp [flip]
  · simp [flip, h]

theorem flip_sub (j : Fin 3) (x y : Point 2) : flip j (x - y) = flip j x - flip j y := by
  rw [← flipMatrix_mulVec, Matrix.mulVec_sub, flipMatrix_mulVec, flipMatrix_mulVec]

theorem radius_flip (j : Fin 3) (x : Point 2) : radius (flip j x) = radius x := by
  rw [← flipMatrix_mulVec]
  exact Stress.Geometry.radius_mulVec (flipMatrix_orthogonal j) x

/-- The reflection as a measure preserving linear map. -/
@[expose] def flipEquiv (j : Fin 3) : Point 2 ≃L[ℝ] Point 2 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := flip j
      invFun := flip j
      left_inv := flip_flip j
      right_inv := flip_flip j
      map_add' := fun x y => by
        rw [← flipMatrix_mulVec, Matrix.mulVec_add, flipMatrix_mulVec, flipMatrix_mulVec]
      map_smul' := fun c x => by
        rw [← flipMatrix_mulVec, Matrix.mulVec_smul, flipMatrix_mulVec]
        rfl }

/-- A test function read at the mirror point. -/
@[expose] def flipTest (j : Fin 3) (f : RealTest) : RealTest :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (flipEquiv j) f

theorem flipTest_apply (j : Fin 3) (f : RealTest) (x : Point 2) : flipTest j f x = f (flip j x) := rfl

theorem flipTest_compact (j : Fin 3) {f : RealTest} (hf : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(flipTest j f) := hf.comp_homeomorph (flipEquiv j).toHomeomorph

theorem flipTest_support (j : Fin 3) (f : RealTest) :
    tsupport ⇑(flipTest j f) ⊆ flip j ⁻¹' tsupport ⇑f :=
  tsupport_comp_subset_preimage ⇑f (flipEquiv j).continuous

theorem flip_preserving (j : Fin 3) :
    MeasurePreserving (flip j) (volume : Measure (Point 2)) volume := by
  have h₀ := volume_preserving_pi (α' := fun _ : Fin 3 => ℝ) (β' := fun _ => ℝ)
    (f := fun i t => if i = j then -t else t) (fun i => by
      by_cases h : i = j
      · simp only [h, ite_true]
        exact Measure.measurePreserving_neg volume
      · simp only [h, ite_false]
        exact MeasurePreserving.id volume)
  have he : flip j = fun (x : Point 2) i => if i = j then -x i else x i := by
    funext x i
    by_cases h : i = j
    · subst i
      simp [flip]
    · simp [flip, h]
  rw [he]
  exact h₀

theorem integral_flip_point (j : Fin 3) (F : Point 2 → ℝ) : (∫ x, F (flip j x)) = ∫ x, F x := by
  let E : Point 2 ≃ᵐ Point 2 := (flipEquiv j).toHomeomorph.toMeasurableEquiv
  have h₂ : MeasurePreserving E volume volume := flip_preserving j
  exact h₂.integral_comp' F

theorem integral_flip (j : Fin 3) (F : Config 2 n → ℝ) :
    (∫ y : Config 2 n, F (flip j ∘ y)) = ∫ y, F y := by
  let E : Config 2 n ≃ᵐ Config 2 n :=
    MeasurableEquiv.piCongrRight fun _ => (flipEquiv j).toHomeomorph.toMeasurableEquiv
  have h₂ : MeasurePreserving E volume volume := volume_preserving_pi fun _ => flip_preserving j
  exact h₂.integral_comp' F

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique
end
