module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Schwarz
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Probe
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Test a linear angular response against its own magnetic average.
The resulting square cost only needs a second moment on the original
set of remote sites, even when the comparison law has deleted edges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Filter
open scoped Topology InnerProductSpace

open Critical MeasureTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Uniqueness.Rank.Radial.Angular
open Uniqueness.Rank.Radial.Angular.Lattice (Angle mean scalar)
open Uniqueness.Rank.Radial.Angular.Response (cost observable)

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {A : X → Angle}
    {S : Set Site} {ν : Bond.State} {E : Angle →L[ℝ] ℝ} {M : ℝ}

def pairer (ν : Bond.State) (Y : Bond.Observable) : Angle →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun a => pairing ν Y (observable a)
       map_add' := fun a b => by
         change (∫ σ, Y σ * (observable a σ + observable b σ) ∂ν.toMeasure) = _
         simp_rw [mul_add]
         exact integral_add (integrable_mul ν Y (observable a)) (integrable_mul ν Y (observable b))
       map_smul' := fun t a => by
         change (∫ σ, Y σ * (t * observable a σ) ∂ν.toMeasure) = t * _
         simp_rw [mul_left_comm (Y _) t]
         rw [integral_const_mul]
         rfl } : Angle →ₗ[ℝ] ℝ)
    ‖Y‖ fun a => by
      refine (show ‖pairing ν Y (observable a)‖ ≤ _ from ?_)
      have he (σ) : ‖Y σ * observable a σ‖ ≤ ‖Y‖ * ‖a‖ := by
        rw [norm_mul]
        exact mul_le_mul (Y.norm_coe_le_norm _) (a.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
      simpa only [pairing,probReal_univ,mul_one,one_mul] using! norm_integral_le_of_norm_le_const (μ := ν.toMeasure)
        (f := fun σ => Y σ * observable a σ) (C := ‖Y‖ * ‖a‖) (.of_forall he)

theorem pairer_apply (ν : Bond.State) (Y : Bond.Observable) (a : Angle) :
    pairer ν Y a = pairing ν Y (observable a) := rfl

namespace Schwarz

variable (E : Angle →L[ℝ] ℝ) (A : X → Angle)

def photo (μ : Measure X) := ∫ x, E (A x) • A x ∂μ

variable {A}

theorem integrable (ha : MemLp A 2 μ) :
    Integrable (fun x => E (A x) • A x) μ :=
  memLp_one_iff_integrable.mp ((E.comp_memLp' ha).smul ha)

theorem image (ha : MemLp A 2 μ) :
    E (photo E A μ) = cost μ (fun x => E (A x)) := by
  rw [photo,← E.integral_comp_comm (integrable E ha)]
  simp only [cost,map_smul,smul_eq_mul,sq]

theorem support (ha : MemLp A 2 μ)
    (hd : ∀ᵐ x ∂μ, DependsOn (observable (A x)) S) :
    DependsOn (observable (photo E A μ)) S := by
  intro σ τ h
  change photo E A μ (XY.points Site σ) = photo E A μ (XY.points Site τ)
  rw [photo,ContinuousMap.integral_apply (integrable E ha),
    ContinuousMap.integral_apply (integrable E ha)]
  refine integral_congr_ae (hd.mono fun x hx => ?_)
  exact congrArg (E (A x) * ·) (hx h)

variable [IsFiniteMeasure μ]

theorem second (ha : MemLp A 2 μ) (ν : Bond.State) :
    mean ν (photo E A μ * photo E A μ) =
      ∫ z, E (A z.1) * E (A z.2) * mean ν (A z.1 * A z.2) ∂μ.prod μ := by
  have hi := integrable E ha
  have he := integral_prod_bilin (ContinuousLinearMap.mul ℝ Angle) hi hi
  change (∫ z, (E (A z.1) • A z.1) * (E (A z.2) • A z.2) ∂μ.prod μ) =
    photo E A μ * photo E A μ at he
  rw [← he,← Lattice.scalar_apply,← (scalar ν).integral_comp_comm (hi.mul_prod hi)]
  simp only [smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul,Lattice.scalar_apply,mul_assoc]
  exact integral_congr_ae (.of_forall fun _ => mul_left_comm _ _ _)

end Schwarz

theorem schwarz [IsFiniteMeasure μ] (ha : MemLp A 2 μ)
    (hd : ∀ᵐ x ∂μ, DependsOn (observable (A x)) S)
    (hE : ∀ Z : Angle, DependsOn (observable Z) S → (E Z)^2 ≤ M^2 * mean ν (Z*Z)) :
    (cost μ (fun x => E (A x)))^2 ≤ M^2 *
      ∫ z, |E (A z.1)| * |E (A z.2)| * |mean ν (A z.1 * A z.2)| ∂μ.prod μ := by
  have h := hE _ (Schwarz.support E ha hd)
  rw [Schwarz.image E ha,Schwarz.second E ha] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  simp only [← abs_mul]
  exact (le_abs_self _).trans abs_integral_le_integral_abs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
