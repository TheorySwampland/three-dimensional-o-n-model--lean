module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion.Fraction
public import Mathlib.MeasureTheory.Integral.Prod

/-! On a fixed report fibre the product measure uses its original
mass. Retain the excess on that very fibre, including the case of a
singular coupling of the inner and outer observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion

open Finset MeasureTheory Forest
open scoped Classical

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
open scoped ENNReal

variable {U V : Type*} [MeasurableSpace U] [MeasurableSpace V] {p : Measure (U × V)}
    [IsFiniteMeasure p] {f : U → ℝ} {g : V → ℝ} {κ : ℝ}

def separate (p : Measure (U × V)) := ENNReal.ofReal (p.real Set.univ)⁻¹ • p.fst.prod p.snd

instance : IsFiniteMeasure (separate p) := by
  constructor
  rw [separate,_root_.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem separate_value (hf : Measurable f) (hg : Measurable g) :
    (∫ z, f z.1 * g z.2 ∂separate p) =
      (p.real Set.univ)⁻¹ * (∫ z, f z.1 ∂p) * (∫ z, g z.2 ∂p) := by
  rw [separate,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr measureReal_nonneg),
    smul_eq_mul,integral_prod_mul,Measure.fst,Measure.snd,
    integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable,mul_assoc]

theorem fibre (hf : Measurable f) (hg : Measurable g) (hf₀ : ∀ x, 0 ≤ f x)
    (hg₀ : ∀ y, 0 ≤ g y) (h₁ : Integrable (fun z => f z.1) p)
    (h₂ : Integrable (fun z => g z.2) p)
    (h₃ : Integrable (fun z => f z.1 * g z.2) p)
    (hk : 0 < κ) (hl : κ ≤ p.real Set.univ) :
    (∫ z, f z.1*g z.2 ∂p) ≤
      κ⁻¹ * (∫ z, f z.1 ∂p) * (∫ z, g z.2 ∂p) +
        ∫ z, fraction p (separate p) z * (f z.1*g z.2) ∂p := by
  have hi : Integrable f p.fst :=
    (integrable_map_measure hf.aestronglyMeasurable measurable_fst.aemeasurable).mpr h₁
  have hj : Integrable g p.snd :=
    (integrable_map_measure hg.aestronglyMeasurable measurable_snd.aemeasurable).mpr h₂
  have ht : Integrable (fun z => f z.1*g z.2) (separate p) :=
    (hi.mul_prod hj).smul_measure ENNReal.ofReal_ne_top
  refine (compare h₃ ht (fun z => mul_nonneg (hf₀ _) (hg₀ _))).trans (add_le_add ?_ le_rfl)
  rw [value,separate_value hf hg]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (inv_anti₀ hk hl)
      (integral_nonneg fun _ => hf₀ _)) (integral_nonneg fun _ => hg₀ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion
end
