module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration.Hilbert
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Tactic.Linarith

/-! Test a local field against the entire square-integrable annular record.
The test may itself be the conditional expectation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Reference MeasureTheory Filter
open QFTInfra.Foundation (Point)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Strong.Magnetic (info info_le)
open Letter.Packet.Field.Annulus (band within beyond)
open Letter.Packet.Field.Plane.Vertex (affine)
open Chain.Scale.Report.Gain.Joining
open Meet.Marker (Second)
open Meet.Calibration (square_eq second_of_norm)
open scoped Topology Classical

variable {μ : FieldLaw 2} {δ C : ℝ}
    {x y : Point 2} {r : Spacing} {R : ℝ}
    {f g : Field 2 → ℝ}

def Dual (μ : FieldLaw 2) (y : Point 2) (R : ℝ) (f : Field 2 → ℝ) (C : ℝ) : Prop :=
  ∀ g : Field 2 → ℝ, Measurable[info (band y R)] g → ∀ hg : MemLp g 2 μ.toMeasure,
    |∫ ω, f ω * g ω ∂μ.toMeasure| ≤ C * ‖hg.toLp g‖

theorem shadow_measurable : Measurable[info (band y R)] (shadow μ f y R) :=
  stronglyMeasurable_condExp.measurable

theorem shadow_mem (hf : MemLp f 2 μ.toMeasure) :
    MemLp (shadow μ f y R) 2 μ.toMeasure :=
  hf.condExp (by norm_num)

theorem shadow_pair (hf : MemLp f 2 μ.toMeasure) (hg : MemLp g 2 μ.toMeasure)
    (hm : Measurable[info (band y R)] g) :
    (∫ ω, shadow μ f y R ω * g ω ∂μ.toMeasure) = ∫ ω, f ω * g ω ∂μ.toMeasure := by
  have he := condExp_mul_of_aestronglyMeasurable_right
    hm.stronglyMeasurable.aestronglyMeasurable (hf.integrable_mul hg)
      (hf.integrable (by norm_num))
  exact (integral_congr_ae he.symm).trans (integral_condExp (info_le _))

theorem Dual.second (h : Dual μ y R f C) (hf : MemLp f 2 μ.toMeasure) (hc : 0 ≤ C) :
    Second μ.toMeasure (shadow μ f y R) C := by
  let g := shadow μ f y R
  have hg : MemLp g 2 μ.toMeasure := shadow_mem hf
  apply second_of_norm hg
  by_cases hz : ‖hg.toLp g‖ = 0
  · exact hz.trans_le hc
  apply le_of_mul_le_mul_right _ ((norm_nonneg _).lt_of_ne (Ne.symm hz))
  rw [← sq,square_eq]
  simp only [sq]
  rw [show (∫ ω, g ω * g ω ∂μ.toMeasure) = _ from shadow_pair hf hg shadow_measurable]
  exact (le_abs_self _).trans (h g shadow_measurable hg)

theorem Dual.enlarge {B : ℝ} (h : Dual μ y R f C) (hb : C ≤ B) : Dual μ y R f B :=
  fun g hm hg => (h g hm hg).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

theorem Dual.of_second (h : Second μ.toMeasure (shadow μ f y R) C)
    (hf : MemLp f 2 μ.toMeasure) (hc : 0 ≤ C) : Dual μ y R f C := by
  intro g hm hg
  rw [← shadow_pair hf hg hm]
  exact Meet.Calibration.pairing h (second_of_norm hg le_rfl) hc (norm_nonneg _)

theorem Dual.smul (h : Dual μ y R f C) (a : ℝ) : Dual μ y R (a • f) (|a| * C) := by
  intro g hm hg
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]
  rw [integral_const_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (h g hm hg) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
