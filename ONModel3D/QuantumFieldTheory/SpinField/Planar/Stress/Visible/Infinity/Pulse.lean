module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Signs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Physical

/-! # Cubic covariance of a special conformal pulse -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Visitor
open Shell.Visitor (physical)
open QFTInfra.LatticeMaximalCorrelation (translate)

theorem pulse_flip (s : Signs) (a j : Fin 3) (x : Point 2) :
    pulse a j (flip s x) = sign s a * sign s j * pulse a j x := by
  simp only [pulse_apply, Visitor.cutoff, radialCut, WardFlux.specialField, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, flip_apply, flip_radius]
  by_cases h : j = a
  · subst j
    rw [sign_self,one_mul]
    rw [show 2 * (sign s a * x a) * (sign s a * x a) =
        2 * (sign s a * sign s a) * x a * x a by ring,sign_self,mul_one]
  simp only [axis,Pi.single_eq_of_ne h,mul_zero,sub_zero]
  ring

theorem derivative_flip (s : Signs) (a i j : Fin 3) (x : Point 2) :
    fderiv ℝ (pulse a j) (flip s x) (axis i) =
      sign s a * sign s i * sign s j * fderiv ℝ (pulse a j) x (axis i) := by
  have he : ⇑(pulse a j) ∘ flip s = (sign s a * sign s j) • ⇑(pulse a j) :=
    funext fun z => pulse_flip s a j z
  have hh := ((pulse a j).differentiableAt (x := flip s x)).hasFDerivAt.comp x
    (flip s).hasFDerivAt
  rw [he] at hh
  have hu := congrArg (fun f : Point 2 →L[ℝ] ℝ => f (axis i))
    (hh.unique (((pulse a j).differentiableAt (x := x)).hasFDerivAt.const_smul
      (sign s a * sign s j)))
  simp only [ContinuousLinearMap.comp_apply, flip_axis, map_smul,
    smul_apply, smul_eq_mul] at hu
  have ht := congrArg (sign s i * ·) hu
  rw [← mul_assoc,sign_self,one_mul] at ht
  rw [ht]
  ring

theorem strain_flip (s : Signs) (a : Fin 3) (x : Point 2) :
    cubeMatrix (Equiv.refl _) s * strain (pulse a) x *
        (cubeMatrix (Equiv.refl _) s).transpose = sign s a • strain (pulse a) (flip s x) := by
  ext i j
  rw [cubeMatrix_conjugate,Matrix.smul_apply,smul_eq_mul]
  change sign s i * sign s j * strain (pulse a) x i j = _
  simp only [strain, Matrix.of_apply, ← show ∀ i, axis (d := 2) i = Pi.single i 1 from fun _ => rfl,
    derivative_flip]
  linear_combination
    - (sign s i * sign s j * (fderiv ℝ (pulse a j) x (axis i) +
      fderiv ℝ (pulse a i) x (axis j)) / 2) * sign_self s a

theorem physical_flip (Δ B : ℝ) (z : Spacing → Spacing) (b : Spacing) (w : ℕ+)
    (s : Signs) (a : Fin 3) (x : Point 2) (σ : SpinConfiguration 2) :
    physical Δ B z b w (strain (pulse a) x) (σ ∘ lattice s) =
      sign s a * physical Δ B z b w (strain (pulse a) (flip s x)) σ := by
  have he (A : Tensor) (τ : SpinConfiguration 2) := congrFun
    (Shell.Visitor.physical_eq Δ B z b w A).symm τ
  apply mul_left_cancel₀ (Shell.Visitor.ratio_pos Δ z b w).ne'
  change ((Shell.Visitor.ratio Δ z b w) • physical Δ B z b w
    (strain (pulse a) x)) (σ ∘ lattice s) = _
  rw [he, Pi.smul_apply,smul_eq_mul,lattice, template_rotate _ _ _ _ _ (strain_symm _ _),
    strain_flip]
  have hh := he (sign s a • strain (pulse a) (flip s x)) σ
  simp only [physical_smul, Pi.smul_apply, smul_eq_mul] at hh
  exact hh.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity
end
