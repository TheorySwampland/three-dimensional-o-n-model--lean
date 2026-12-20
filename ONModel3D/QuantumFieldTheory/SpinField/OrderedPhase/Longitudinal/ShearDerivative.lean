module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Variance
import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Variation
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.Ring

/-! The coincident-index second variation from os/vector/shear.md, lines 23–33.
The first two vanishing moments give the quadratic limit of the numerator.
The normalizing factor tends to one, including for noncentered tilts. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared (hasDerivAt_integral_compact)

variable {Ω : Type*} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω) {A B C F : Ω → ℝ}

private noncomputable def shearMoment (B F : Ω → ℝ) (s : ℝ) :=
  ∫ x, F x * Real.exp (s * B x) ∂μ.toMeasure

private theorem shearMoment_zero (B F : Ω → ℝ) :
    shearMoment μ B F 0 = ∫ x, F x ∂μ.toMeasure := by
  simp [shearMoment]

private theorem tilted_shearMoment (B F : Ω → ℝ) (s : ℝ) :
    (∫ x, F x ∂μ.toMeasure.tilted (fun x => s * B x)) =
      shearMoment μ B F s / shearMoment μ B (fun _ => 1) s := by
  simp only [integral_tilted, smul_eq_mul, div_mul_eq_mul_div, shearMoment, one_mul,
    mul_comm (Real.exp _), integral_div]

variable [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]

private theorem hasDerivAt_shearMoment (hB : Continuous B) (hF : Continuous F) (s : ℝ) :
    HasDerivAt (shearMoment μ B F) (shearMoment μ B (fun x => F x * B x) s) s := by
  refine hasDerivAt_integral_compact (μ := μ.toMeasure)
    (fun t x => F x * Real.exp (t * B x)) (fun t x => F x * B x * Real.exp (t * B x))
    (fun _ => hF.mul (continuous_const.mul hB).rexp)
    (((hF.mul hB).comp continuous_snd).mul
      (continuous_fst.mul (hB.comp continuous_snd)).rexp) ?_ s
  intro t x
  convert (((hasDerivAt_id' t).mul_const (B x)).exp.const_mul (F x)) using 1
  ring

private theorem tendsto_shearMoment_div (hB : Continuous B) (hF : Continuous F)
    (h₀ : (∫ x, F x ∂μ.toMeasure) = 0) :
    Tendsto (fun s => shearMoment μ B F s / s) (𝓝[>] 0)
      (𝓝 (∫ x, F x * B x ∂μ.toMeasure)) := by
  simpa only [zero_add, shearMoment_zero, h₀, sub_zero, smul_eq_mul, inv_mul_eq_div] using
    (hasDerivAt_shearMoment μ hB hF 0).tendsto_slope_zero_right

private theorem tendsto_shearMoment_div_sq (hB : Continuous B) (hF : Continuous F)
    (h₀ : (∫ x, F x ∂μ.toMeasure) = 0) (h₁ : (∫ x, F x * B x ∂μ.toMeasure) = 0) :
    Tendsto (fun s => shearMoment μ B F s / s^2) (𝓝[>] 0)
      (𝓝 ((∫ x, F x * B x^2 ∂μ.toMeasure) / 2)) := by
  have hd (s : ℝ) : HasDerivAt (fun t : ℝ => t^2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  refine HasDerivAt.lhopital_zero_nhdsGT (f' := shearMoment μ B (fun x => F x * B x))
    (g' := fun s => 2 * s) (Eventually.of_forall (hasDerivAt_shearMoment μ hB hF))
    (Eventually.of_forall hd) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (mul_pos zero_lt_two (show 0 < s from hs)).ne'
  · simpa only [shearMoment_zero, h₀] using
      (hasDerivAt_shearMoment μ hB hF 0).continuousAt.continuousWithinAt
        (s := Set.Ioi (0 : ℝ)) |>.tendsto
  · simpa using (hd 0).continuousAt.continuousWithinAt (s := Set.Ioi (0 : ℝ)) |>.tendsto
  · have ht := (tendsto_shearMoment_div μ hB (F := fun x => F x * B x) (hF.mul hB) h₁).div_const 2
    simp only [mul_assoc, ← sq] at ht
    refine ht.congr fun s => ?_
    rw [div_div, mul_comm]

theorem integral_shear_le (hA : Continuous A) (hB : Continuous B) (hC : Continuous C)
    (hYA : (∫ x, A x ∂μ.toMeasure) = 0)
    (h0 : (∫ x, A x^2 - C x^2 ∂μ.toMeasure) = 0)
    (h1 : (∫ x, (A x^2 - C x^2) * B x ∂μ.toMeasure) = 0)
    (hv : ∀ s : ℝ, variance A (μ.toMeasure.tilted (fun x => s * B x)) ≤
      ∫ x, C x^2 ∂μ.toMeasure.tilted (fun x => s * B x)) :
    (∫ x, (A x^2 - C x^2) * B x^2 ∂μ.toMeasure) ≤
      2 * (∫ x, A x * B x ∂μ.toMeasure)^2 := by
  let D (x : Ω) := A x^2 - C x^2
  have hD : Continuous D := (hA.pow 2).sub (hC.pow 2)
  have hZ : Tendsto (shearMoment μ B (fun _ => 1)) (𝓝[>] 0) (𝓝 1) := by
    have hd := hasDerivAt_shearMoment μ hB (F := fun _ => 1) continuous_const 0
    simpa only [shearMoment_zero, integral_const, probReal_univ, one_smul] using
      hd.continuousAt.continuousWithinAt (s := Set.Ioi (0 : ℝ)) |>.tendsto
  have hL := (tendsto_shearMoment_div_sq μ hB hD h0 h1).div hZ one_ne_zero
  have hR := ((tendsto_shearMoment_div μ hB hA hYA).div hZ one_ne_zero).pow 2
  have cmp : (∫ x, D x * B x^2 ∂μ.toMeasure) / 2 / 1 ≤
      ((∫ x, A x * B x ∂μ.toMeasure) / 1)^2 := by
    refine le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun s => ?_)
    let ρ := μ.toMeasure.tilted (fun x => s * B x)
    have : IsProbabilityMeasure ρ := isProbabilityMeasure_tilted
      ((continuous_const.mul hB).rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
    have hcomp : (∫ x, D x ∂ρ) ≤ (∫ x, A x ∂ρ)^2 := by
      have ha : Integrable (fun x => A x^2) ρ :=
        (hA.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hc : Integrable (fun x => C x^2) ρ :=
        (hC.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hh : variance A ρ ≤ ∫ x, C x^2 ∂ρ := hv s
      rw [variance_eq_sub (hA.memLp_of_hasCompactSupport (.of_compactSpace _))] at hh
      rw [show D = fun x => A x^2 - C x^2 from rfl, integral_sub ha hc]
      exact sub_le_comm.mp hh
    unfold ρ at hcomp
    rw [tilted_shearMoment, tilted_shearMoment] at hcomp
    simp only [Pi.div_apply]
    rw [div_right_comm, div_right_comm (shearMoment μ B A s), div_pow]
    exact div_le_div_of_nonneg_right hcomp (sq_nonneg _)
  simp only [div_one] at cmp
  exact (div_le_iff₀ zero_lt_two).mp cmp |>.trans_eq (mul_comm _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
