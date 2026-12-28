module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Identification
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonPolarization
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Positive tilts of a Wick field

A uniform bound for the ratio of the mixed tilt to the two separate
tilts excludes positive covariance. Equal, arbitrarily large positive
tilts suffice.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open Critical OrderedPhase MeasureTheory Filter QFTInfra.Foundation
open scoped Topology

open ProbabilityTheory

variable {N : ℕ+} {P : FieldLaw N}

/-- Only nonnegative strengths are tested. The constant is fixed before
either strength is chosen. -/
def TiltBound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ) : Prop :=
  ∃ D : ℝ, ∀ t : ℝ, 0 ≤ t →
    (∫ ω, Real.exp (t * X ω + t * Y ω) ∂μ) ≤
      D * (∫ ω, Real.exp (t * X ω) ∂μ) * ∫ ω, Real.exp (t * Y ω) ∂μ

namespace Newton

theorem exponential (h : Wick.Realized P) (u : SpinTest N) (t : ℝ) :
    (∫ ω, Real.exp (t * ω u) ∂P.toMeasure) =
      Real.exp ((∫ ω, ω u ^ 2 ∂P.toMeasure) * t ^ 2 / 2) := by
  have hx : AEMeasurable (fun ω : Field N => ω u) P.toMeasure :=
    (continuous_eval_const u).aemeasurable
  have hl := IsGaussian.eq_gaussianReal _ (h.isGaussian u)
  rw [integral_map hx measurable_id.aestronglyMeasurable,
    variance_map measurable_id.aemeasurable hx, Function.id_comp, variance_eq_integral hx] at hl
  simp only [id_eq, h.centered, sub_zero] at hl
  have hp : 0 ≤ ∫ ω, (ω u)^2 ∂P.toMeasure := integral_nonneg fun _ => sq_nonneg _
  have he := mgf_gaussianReal (HasLaw.mk hx hl) t
  rw [Real.coe_toNNReal _ hp] at he
  simpa only [mgf, zero_mul, zero_add] using he

theorem mixed_exponential (h : Wick.Realized P) (u v : SpinTest N) (t : ℝ) :
    (∫ ω, Real.exp (t * ω u + t * ω v) ∂P.toMeasure) =
      Real.exp ((∫ ω, ω u * ω v ∂P.toMeasure) * t ^ 2) *
        (∫ ω, Real.exp (t * ω u) ∂P.toMeasure) * ∫ ω, Real.exp (t * ω v) ∂P.toMeasure := by
  have he := exponential h (u + v) t
  rw [integral_field_add_sq h.data.integrable] at he
  simp only [map_add, mul_add] at he
  rw [he, exponential h, exponential h,
    ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem covariance_nonpos (h : Wick.Realized P) {u v : SpinTest N}
    (hb : TiltBound P.toMeasure (fun ω => ω u) (fun ω => ω v)) :
    (∫ ω, ω u * ω v ∂P.toMeasure) ≤ 0 := by
  by_contra! hp
  obtain ⟨D, hD⟩ := hb
  let a := ∫ ω, ω u * ω v ∂P.toMeasure
  let t := Real.sqrt (|D| / a)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have he : a * t ^ 2 = |D| := by
    dsimp only [t]
    rw [Real.sq_sqrt (div_nonneg (abs_nonneg _) hp.le), mul_div_cancel₀ _ hp.ne']
  have hm := hD t ht
  have hpos (w : SpinTest N) : 0 < ∫ ω, Real.exp (t * ω w) ∂P.toMeasure :=
    (Real.exp_pos _).trans_eq (exponential h w t).symm
  rw [mixed_exponential h, mul_le_mul_iff_left₀ (hpos v),
    mul_le_mul_iff_left₀ (hpos u), he] at hm
  linarith only [hm, le_abs_self D, Real.add_one_le_exp |D|]

end Newton

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
