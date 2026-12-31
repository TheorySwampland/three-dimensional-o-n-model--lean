module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion.Token
import Mathlib.Tactic.Positivity

/-! Joint first moments for annular mismatches give the terminal
second-moment allowance for every disjoint group of gap products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion

open Finset MeasureTheory Forest
open scoped Classical

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {α : Type*} {tag : ι → α} {X : ι → Ω → ℝ} {θ : ℝ}

theorem token_mem (hx : ∀ i, UnitTest (X i)) (hθ : 0 < θ) (s : Finset ι) :
    MemLp (token X θ s) 2 μ := by
  have hu := UnitTest.prod hx s
  refine MemLp.of_bound (hu.measurable.div_const _).aestronglyMeasurable (1/θ^s.card)
    (.of_forall fun ω => ?_)
  rw [token,Real.norm_of_nonneg (div_nonneg (hu.nonneg ω) (pow_nonneg hθ.le _))]
  exact div_le_div_of_nonneg_right (hu.upper ω) (pow_nonneg hθ.le _)

theorem token_bound (hx : ∀ i, UnitTest (X i)) (hθ : 0 < θ)
    (hm : Moment μ X (θ^2)) (s : Finset ι) :
    (∫ ω, token X θ s ω ^ 2 ∂μ) ≤ 1 := by
  have hu := UnitTest.prod hx s
  have h₁ := integral_mono (token_mem (μ := μ) hx hθ s).integrable_sq
    (hu.integrable.div_const ((θ^2)^s.card)) (fun ω => by
      rw [token,div_pow,← pow_mul,mul_comm s.card,pow_mul]
      exact div_le_div_of_nonneg_right (hu.square ω) (by positivity))
  rw [integral_div] at h₁
  exact h₁.trans (div_le_one_of_le₀ (hm s) (by positivity))

theorem second {r : Set α → (Ω → ℝ) → Prop}
    (hx : ∀ i, UnitTest (X i)) (hθ : 0 < θ) (hm : Moment μ X (θ^2))
    (h : ∀ {U Y}, r U Y → Uses tag X θ U Y) : Second μ r := by
  intro U Y hY
  obtain ⟨s,_,rfl⟩ := uses_pack h hY
  exact ⟨token_mem hx hθ s,token_bound hx hθ hm s⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion
end
