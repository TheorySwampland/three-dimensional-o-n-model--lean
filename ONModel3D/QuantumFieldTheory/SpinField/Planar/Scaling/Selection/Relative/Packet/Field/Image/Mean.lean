module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Report
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Jensen's inequality for a signed reading with a nonnegative
envelope. The total mass of the private word is kept outside the
moment so that summing over all words preserves the constant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Image

open MeasureTheory Filter
open scoped Topology ENNReal Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {w g : Ω → ℝ} {p : ℕ}

omit [IsFiniteMeasure μ] in
theorem weighted_integrable (hw : Measurable w) (hb : ∀ x, w x ∈ Set.Icc (0:ℝ) 1)
    (hg : Integrable g μ) : Integrable (fun x => w x * g x) μ :=
  hg.bdd_mul hw.aestronglyMeasurable (.of_forall fun x =>
    (Real.norm_of_nonneg (hb x).1).trans_le (hb x).2)

theorem weighted_power (hw : Measurable w) (hb : ∀ x, w x ∈ Set.Icc (0:ℝ) 1)
    (hg : Integrable g μ) (hn : ∀ x, 0 ≤ g x) (hi : Integrable (fun x => g x ^ p) μ)
    {c y : ℝ} (hc : 0 < c) (he : c = ∫ x, w x ∂μ)
    (hy : c * ‖y‖ ≤ ∫ x, w x * g x ∂μ) :
    c * ‖y‖^p ≤ ∫ x, w x * g x^p ∂μ := by
  let v := fun x => ENNReal.ofReal (w x)
  let ν := μ.withDensity v
  have hv : Measurable v := hw.ennreal_ofReal
  have hf : ∀ᵐ x ∂μ, v x < ⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have hval (x : Ω) : (v x).toReal = w x := ENNReal.toReal_ofReal (hb x).1
  have hmem {f : Ω → ℝ} (h : Integrable f μ) : Integrable f ν := by
    unfold ν
    rw [integrable_withDensity_iff_integrable_smul' hv hf]
    simpa only [hval,smul_eq_mul] using weighted_integrable hw hb h
  have hread (f : Ω → ℝ) : (∫ x, f x ∂ν) = ∫ x, w x * f x ∂μ := by
    simpa only [hval,smul_eq_mul] using
      integral_withDensity_eq_integral_toReal_smul (μ := μ) hv hf f
  have : IsFiniteMeasure ν :=
    (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp
      (hmem (integrable_const _))
  have hmass : ν.real Set.univ = c := by
    have hh := hread (fun _ => 1)
    simpa only [integral_const,smul_eq_mul,mul_one,← he] using hh
  have : NeZero ν := ⟨fun hz => hc.ne' (by rw [← hmass,hz]; simp)⟩
  have hj := (convexOn_pow (𝕜 := ℝ) p).map_average_le
    (continuous_pow p).continuousOn isClosed_Ici
    (.of_forall fun x => show g x ∈ Set.Ici (0:ℝ) from hn x) (hmem hg) (hmem hi)
  rw [average_eq,average_eq,hmass,smul_eq_mul,smul_eq_mul,hread,hread] at hj
  exact (le_inv_mul_iff₀ hc).mp ((pow_le_pow_left₀ (norm_nonneg _)
    ((le_inv_mul_iff₀ hc).mpr hy) p).trans hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Image
