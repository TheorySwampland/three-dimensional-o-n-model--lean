module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Point
import Mathlib.Tactic.Positivity

/-! Integration of the smeared magnetic point against a signed
source, with a fixed bounded spin reading at the other end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

open Critical Stress.Fixed
open Equator.Quiet.Profile (amp amp_pos)

variable {F : Frame} {f : Point 2 → ℝ} {X : Observable}

theorem field_measurable (F : Frame) (hf : Measurable f) : Measurable (F.field f) := by
  have hm : Measurable (fun a : Point 2 × SpinConfiguration 2 => f a.1 * F.point a.1 a.2) :=
    (hf.comp measurable_fst).mul (point_measurable F)
  exact (hm.stronglyMeasurable.integral_prod_left' (μ := volume)).measurable

theorem point_integrable (hρ : 0 < F.ρ) (hi : Integrable f) (σ : SpinConfiguration 2) :
    Integrable (fun x => f x * F.point x σ) := by
  have hm : Measurable (fun x => F.point x σ) :=
    Measurable.of_uncurry_right (f := F.point) (y := σ) (point_measurable F)
  refine (hi.norm.mul_const (amp F.ν F.t)⁻¹).mono'
    (hi.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul, Real.norm_eq_abs (F.point _ _)]
  exact mul_le_mul_of_nonneg_left (point_le hρ x σ) (norm_nonneg _)

theorem field_le (hρ : 0 < F.ρ) (hi : Integrable f) (σ : SpinConfiguration 2) :
    |F.field f σ| ≤ (∫ x, |f x|) * (amp F.ν F.t)⁻¹ := by
  rw [← Real.norm_eq_abs, Frame.field, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.abs.mul_const _) ?_
  filter_upwards with x
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (point_le hρ x σ) (abs_nonneg _)

theorem field_bounded (hρ : 0 < F.ρ) (hf : Measurable f) (hi : Integrable f) :
    IsBoundedObservable (F.field f) := ⟨field_measurable F hf, _, field_le hρ hi⟩

theorem point_mixed (hρ : 0 < F.ρ) (hi : Integrable f) (hX : IsBoundedObservable X) :
    Integrable (Function.uncurry (fun x σ => f x * F.point x σ * X σ))
      (volume.prod F.ν.toMeasure) := by
  have hm := (hi.aestronglyMeasurable.comp_fst (ν := F.ν.toMeasure)).mul
    (point_measurable F).aestronglyMeasurable
  have h := hm.mul (hX.1.comp measurable_snd).aestronglyMeasurable
  have hb := (hi.norm.mul_const (amp F.ν F.t)⁻¹).mul_prod (hX.integrable F.ν).norm
  refine hb.mono' h ?_
  filter_upwards with a
  change ‖f a.1 * F.point a.1 a.2 * X a.2‖ ≤ _
  rw [norm_mul, norm_mul, Real.norm_eq_abs (F.point _ _)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (point_le hρ _ _) (norm_nonneg _)) (norm_nonneg _)

theorem field_mixed (hρ : 0 < F.ρ) (hi : Integrable f) (hX : IsBoundedObservable X) :
    (∫ σ, F.field f σ * X σ ∂F.ν.toMeasure) =
      ∫ x, f x * (∫ σ, F.point x σ * X σ ∂F.ν.toMeasure) := by
  have he := integral_integral_swap (point_mixed hρ hi hX)
  simp only [Frame.field, ← integral_const_mul, ← integral_mul_const,
    mul_assoc] at he ⊢
  exact he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion
end
