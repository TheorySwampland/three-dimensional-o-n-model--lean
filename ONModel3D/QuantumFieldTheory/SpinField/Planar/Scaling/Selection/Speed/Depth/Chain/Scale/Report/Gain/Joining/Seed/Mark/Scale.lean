module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark.Change
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Normalize the three observable terms at once. A single scalar
exchange then gives the full restoration identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark

open Finset MeasureTheory ProbabilityTheory
open Shield Shield.Frontier
open scoped Classical ProbabilityTheory
variable {T Ω : Type} [MeasurableSpace Ω] {L : Frontier.Layout T}
    {e : T} {μ ν : Measure Ω} {X : Survey T Ω} {q θ δ ε B : ℝ}
    {K P R : Kernel Ω Ω} [IsMarkovKernel K] [IsMarkovKernel P] [IsMarkovKernel R]
    {f g : Ω → ℝ} {ex : Exterior Ω}

def unit (X : Survey T Ω) (i : T) (x : Ω) := Frontier.inside X i x / 3

theorem normalized (hj : ∀ i, Bounded (X.hit i)) (ha : Bounded (X.first e))
    (hb : Bounded (X.second e)) : Bounded (unit X e) := by
  have hc := bounded_alarm hj (X.choices e)
  refine ⟨((ha.measurable.add hb.measurable).add hc.measurable).div_const _,fun x => ?_,fun x => ?_⟩
  · exact div_nonneg (add_nonneg (add_nonneg (ha.lower x) (hb.lower x)) (hc.lower x))
      (by norm_num)
  unfold unit Frontier.inside
  linarith only [ha.upper x,hb.upper x,hc.upper x]

theorem scaled [IsFiniteMeasure μ] (hf : Bounded (unit X e)) (hg : Bounded g)
    (h : (∫ x, (∫ y, unit X e y ∂K x)*g x ∂μ) = ∫ x, unit X e x * g x ∂μ) :
    Integrable (fun x => prediction X e K x * g x) μ ∧
      (∫ x, prediction X e K x * g x ∂μ) = ∫ x, Frontier.inside X e x * g x ∂μ := by
  have h₁ (x) : Frontier.inside X e x * g x = 3*(unit X e x * g x) := by
    rw [← mul_assoc,unit,mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)]
  have h₂ (x) : prediction X e K x * g x = 3*((∫ y, unit X e y ∂K x)*g x) := by
    rw [← mul_assoc,prediction,← integral_const_mul]
    simp only [unit,mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)]
  simp_rw [h₁,h₂]
  rw [integral_const_mul,integral_const_mul,h]
  exact ⟨(((hf.average K).mul hg).integrable _).const_mul _,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Mark
end
