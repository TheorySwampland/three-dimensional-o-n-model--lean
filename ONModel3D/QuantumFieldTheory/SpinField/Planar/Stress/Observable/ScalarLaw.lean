module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Isotropy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Support

/-!
# Symmetry of a continuous density from symmetry of its integrals

Rotating the density can be tested against its difference from the
original density. Local full support upgrades the resulting equality
to every configuration, even with a fixed exterior filling.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open Construction (freeCube)

variable {n : ℕ} {X : Observable}

theorem rotate_config_dependsOn (hx : DependsOn X (box n : Set Site))
    (O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) :
    DependsOn (X ∘ rotateConfig O) (box n : Set Site) := by
  intro σ τ he
  apply hx
  intro i hi
  change rotatePoint O (σ i) = rotatePoint O (τ i)
  rw [he i hi]

theorem scalar_of_freeCube_response (hX : Continuous X) (hx : DependsOn X (box n : Set Site))
    (h : ∀ Y : Observable, IsBoundedObservable Y → DependsOn Y (box n : Set Site) →
      ∀ O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2,
      (∫ σ, X σ * Y (rotateConfig O σ) ∂(freeCube n).toMeasure) =
        ∫ σ, X σ * Y σ ∂(freeCube n).toMeasure) :
    IsScalarProbe X := by
  have hb : IsBoundedObservable X := .of_continuous hX
  refine ⟨hb, ⟨n, hx⟩, ?_⟩
  intro O σ τ hστ
  let Y := X ∘ rotateConfig O
  let Z := Y - X
  have hY : Continuous Y := hX.comp (rotateConfig O).continuous
  have hy : DependsOn Y (box n : Set Site) := rotate_config_dependsOn hx O
  have hZ : DependsOn Z (box n : Set Site) := fun _ _ e => congrArg₂ (· - ·) (hy e) (hx e)
  have hbY : IsBoundedObservable Y := .of_continuous hY
  have hbZ := hbY.sub hb
  have he : (∫ σ, Y σ * Z σ ∂(freeCube n).toMeasure) =
      ∫ σ, X σ * Z σ ∂(freeCube n).toMeasure := by
    have hd : DependsOn (fun σ => Y σ * Z σ) (box n : Set Site) :=
      fun _ _ e => congrArg₂ (· * ·) (hy e) (hZ e)
    have hr (σ : SpinConfiguration 2) : Y (rotateConfig O.symm σ) = X σ := by
      apply congrArg X
      funext i
      apply Subtype.ext
      exact O.apply_symm_apply _
    rw [← integral_freeCube_rotate (hbY.mul hbZ).1 hd O.symm]
    simp only [hr]
    exact h Z hbZ hZ O.symm
  have hz : (∫ σ, Z σ * Z σ ∂(freeCube n).toMeasure) = 0 := by
    have hh (σ) : Z σ * Z σ = Y σ * Z σ - X σ * Z σ := sub_mul _ _ _
    simp only [hh]
    rw [integral_sub ((hbY.mul hbZ).integrable _) ((hb.mul hbZ).integrable _), he, sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg (fun σ => mul_self_nonneg (Z σ))
    ((hbZ.mul hbZ).integrable _)).mp hz
  have eq : Y = X := freeCube_local_eq hY hX hy hx
    (hae.mono fun _ e => sub_eq_zero.mp (mul_self_eq_zero.mp e))
  rw [show τ = rotateConfig O σ from funext fun x => Subtype.ext (hστ x)]
  exact congrFun eq σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
