module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection.Positive
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A quadratic upper bound for one local test and one exterior
reading. Use reflection positivity on their difference and keep
the paired exterior expectation intact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset MeasureTheory StatisticalMechanics Filter Critical Scaling
open Recovery
open Recovery.Cell (Row atom read information)
open Recovery.Strong.Mesh (field)
open scoped Classical Topology ENNReal
local notation "Ω" => SpinConfiguration 2

open Reference
open Shield.Frontier (Bounded)
open scoped ComplexConjugate

variable {I : Type} {μ : FieldLaw 2} {u v : I → SpinTest 2}

theorem reflected (h : Reflection.FinitePositive μ u v)
    {f g : (I → ℝ) → ℝ} (hf : Bounded f) (hg : Bounded g) :
    0 ≤ ∫ ω, (f (Reflection.read v ω)/2-g (Reflection.read v ω)) *
      (f (Reflection.read u ω)/2-g (Reflection.read u ω)) ∂μ.toMeasure := by
  let t (x : I → ℝ) := f x/2-g x
  have hm : Measurable t := (hf.measurable.div_const _).sub hg.measurable
  have ht : MemLp (fun x => (t x:ℂ)) 2 (μ.toMeasure.map (Reflection.read u)) := by
    refine MemLp.of_bound hm.complex_ofReal.aestronglyMeasurable 2 (.of_forall fun x => ?_)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
    unfold t
    constructor <;> linarith only [hf.lower x,hf.upper x,hg.lower x,hg.upper x]
  have hp := (h.extend _ ht).2
  simp only [Complex.conj_ofReal,← Complex.ofReal_mul,integral_complex_ofReal,Complex.ofReal_re] at hp
  exact hp

theorem diagonal (h : Reflection.FinitePositive μ u v) {f : (I → ℝ) → ℝ}
    (hf : Bounded f) :
    (∫ ω, (f (Reflection.read v ω))^2 ∂μ.toMeasure) =
      ∫ ω, (f (Reflection.read u ω))^2 ∂μ.toMeasure := by
  have hm : Measurable (fun x => f x ^ 2) := hf.measurable.pow_const _
  rw [← integral_map (Reflection.measurable_read v).aemeasurable hm.aestronglyMeasurable,
    ← integral_map (Reflection.measurable_read u).aemeasurable hm.aestronglyMeasurable,h.marginal]

theorem dual {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {f g F G : Y → ℝ} (hf : Bounded f) (hg : Bounded g) (hF : Bounded F) (hG : Bounded G)
    (hm : (∫ x, F x ^ 2 ∂ν) = ∫ x, f x ^ 2 ∂ν)
    (hp : 0 ≤ ∫ x, (F x/2-g x)*(f x/2-G x) ∂ν) :
    (∫ x, 2*g x*f x - (f x)^2 ∂ν) ≤ 4 * ∫ x, G x * g x ∂ν := by
  have h₁ : Integrable (fun x => f x ^ 2) ν := by simpa only [sq] using (hf.mul hf).integrable ν
  have h₂ : Integrable (fun x => F x ^ 2) ν := by simpa only [sq] using (hF.mul hF).integrable ν
  have h₃ : Integrable (fun x => 2*g x*f x) ν := by
    simpa only [mul_assoc] using ((hg.mul hf).integrable ν).const_mul 2
  have h₄ := (hG.mul hg).integrable ν
  have h₅ : Integrable (fun x => (F x/2-g x)*(f x/2-G x)) ν := by
    refine Integrable.of_bound (((hF.measurable.div_const _).sub hg.measurable).mul
      ((hf.measurable.div_const _).sub hG.measurable)).aestronglyMeasurable 1 (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_mul]
    have hu {z w : Y → ℝ} (hz : Bounded z) (hw : Bounded w) : |z x/2 - w x| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith only [hz.lower x,hz.upper x,hw.lower x,hw.upper x]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hu hf hG)).trans (hu hF hg)
  have h₆ : Integrable (fun x => 2*g x*f x - f x ^ 2) ν := h₃.sub h₁
  have h₇ : Integrable (fun x => F x ^ 2 - f x ^ 2) ν := h₂.sub h₁
  have he : (∫ x, 4*((F x/2-g x)*(f x/2-G x)) + (2*g x*f x - (f x)^2) ∂ν) ≤
      ∫ x, 4*(G x*g x) + ((F x)^2 - (f x)^2)/2 ∂ν := by
    refine integral_mono ((h₅.const_mul _).add h₆)
      ((h₄.const_mul _).add (h₇.div_const _)) fun x => ?_
    dsimp only
    linarith only [sq_nonneg (f x-F x),mul_nonneg (hF.lower x) (hG.lower x)]
  rw [integral_add (h₅.const_mul _) h₆,integral_const_mul,
    integral_add (h₄.const_mul _) (h₇.div_const _),integral_const_mul,
    integral_div,integral_sub h₂ h₁,hm,sub_self,zero_div,add_zero] at he
  exact (le_add_of_nonneg_left (mul_nonneg (by norm_num) hp)).trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
