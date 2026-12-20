module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Flow
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Projection
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The variation of a centred spin reading along a local rotation.
The centring term is fixed by the original law. Under translation
invariance the average variation depends only on the magnetization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {μ : ProbabilityMeasure (SpinConfiguration N)}

def changeSource (B : Generator N) (a : Site →₀ ℝ) (f : Source N)
    (σ : SpinConfiguration N) : ℝ :=
  ∑ x ∈ f.support, a x * ⟪f x,B.op (σ x).val⟫_ℝ

theorem continuous_changeSource (B : Generator N) (a : Site →₀ ℝ) (f : Source N) :
    Continuous (changeSource B a f) :=
  continuous_finsetSum _ fun x _ => continuous_const.mul
    (continuous_const.inner (𝕜 := ℝ) (B.op.continuous.comp (continuous_spin N x)))

theorem hasDerivAt_centered (μ : ProbabilityMeasure (SpinConfiguration N)) (B : Generator N)
    (a : Site →₀ ℝ) (f : Source N) (t : ℝ) (σ : SpinConfiguration N) :
    HasDerivAt (fun r => centered μ f (flow B a r σ))
      (changeSource B a f (flow B a t σ)) t := by
  have h : HasDerivAt (fun r => ∑ x ∈ f.support, ⟪f x,(flow B a r σ x).val⟫_ℝ)
      (changeSource B a f (flow B a t σ)) t := by
    unfold changeSource
    refine HasDerivAt.fun_sum fun x _ => ?_
    simpa only [inner_smul_right,inner_zero_left,add_zero] using
      HasDerivAt.inner ℝ (hasDerivAt_const t (f x)) (hasDerivAt_flow B a t σ x)
  exact h.sub_const (∫ τ, couple f τ ∂μ.toMeasure)

theorem integral_changeSource (ht : IsTranslationInvariant μ) (B : Generator N)
    (a : Site →₀ ℝ) (f : Source N) :
    (∫ σ, changeSource B a f σ ∂μ.toMeasure) =
      ∑ x ∈ f.support, a x * ⟪f x,B.op (magnetization μ)⟫_ℝ := by
  have hmean (x : Site) : (∫ σ, (σ x).val ∂μ.toMeasure) = magnetization μ := by
    have he := integral_map (ht x).aemeasurable (continuous_spin N 0).aestronglyMeasurable
    rw [(ht x).map_eq] at he
    simpa only [add_zero,magnetization] using he.symm
  unfold changeSource
  rw [integral_finsetSum _ (fun x _ => ?_)]
  · apply Finset.sum_congr rfl
    intro x _
    let L := (innerSL ℝ (f x)).comp B.op
    rw [integral_const_mul]
    exact congrArg (fun y => a x * y)
      ((L.integral_comp_comm (integrable_spin μ x)).trans (congrArg L (hmean x)))
  · exact (continuous_const.mul (continuous_const.inner (𝕜 := ℝ)
      (B.op.continuous.comp (continuous_spin N x)))).integrable_of_hasCompactSupport
        (.of_compactSpace _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
