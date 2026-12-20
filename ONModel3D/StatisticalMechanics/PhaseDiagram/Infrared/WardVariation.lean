module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Flow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Lattice integration by parts for finitely supported rotations. Each
bond meeting the support is counted once. Skew-adjointness gives one
difference of rotation speeds in the score and its square in the response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem hasDerivAt_exchange (B : Generator N) (a : Site →₀ ℝ) (t : ℝ)
    (σ : SpinConfiguration N) :
    HasDerivAt (fun r => exchange N a (flow B a r σ)) (-score B a (flow B a t σ)) t := by
  have he (e : LatticeBond) :
      HasDerivAt (fun r => ⟪(flow B a r σ e.1).val,(flow B a r σ (target e)).val⟫_ℝ)
        (-(difference a e *
          ⟪(flow B a t σ e.1).val,B.op (flow B a t σ (target e)).val⟫_ℝ)) t := by
    refine (HasDerivAt.inner ℝ (hasDerivAt_flow B a t σ e.1)
      (hasDerivAt_flow B a t σ (target e))).congr_deriv ?_
    rw [real_inner_smul_right,real_inner_smul_left,B.skew,difference]
    ring
  simpa only [exchange,Pressure.energy_apply,bondValue_apply,score,Finset.sum_neg_distrib] using
    HasDerivAt.fun_sum (u := incidentBonds a.support) (fun e _ => he e)

theorem hasDerivAt_score (B : Generator N) (a : Site →₀ ℝ) (t : ℝ)
    (σ : SpinConfiguration N) :
    HasDerivAt (fun r => score B a (flow B a r σ)) (response B a (flow B a t σ)) t := by
  have hB (x : Site) : HasDerivAt (fun r => B.op (flow B a r σ x).val)
      (a x • B.op (B.op (flow B a t σ x).val)) t := by
    simpa only [Function.comp_def,map_smul] using
      B.op.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_flow B a t σ x)
  have he (e : LatticeBond) :
      HasDerivAt (fun r => difference a e *
          ⟪(flow B a r σ e.1).val,B.op (flow B a r σ (target e)).val⟫_ℝ)
        (difference a e ^ 2 *
          ⟪B.op (flow B a t σ e.1).val,B.op (flow B a t σ (target e)).val⟫_ℝ) t := by
    have h := HasDerivAt.inner ℝ (hasDerivAt_flow B a t σ e.1) (hB (target e))
    refine (h.const_mul (difference a e)).congr_deriv ?_
    rw [real_inner_smul_right,real_inner_smul_left,B.skew,difference]
    ring
  exact HasDerivAt.fun_sum (u := incidentBonds a.support) (fun e _ => he e)

theorem gibbs_variation (hg : IsGibbsState β μ) (B : Generator N) (a : Site →₀ ℝ)
    {F G : SpinConfiguration N → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hdF : ∀ t σ, HasDerivAt (fun r => F (flow B a r σ)) (G (flow B a t σ)) t) :
    (∫ σ, G σ ∂μ.toMeasure) = β * ∫ σ, F σ * score B a σ ∂μ.toMeasure := by
  refine integral_variation (continuous_flow B a) (flow_zero B a) hF hG
    (exchange N a).continuous (continuous_score B a) hdF (hasDerivAt_exchange B a) ?_
  intro t
  refine integral_twist hg a.support (fun x => B.rotation (t * a x)) ?_ F hF
  intro x hx
  rw [Finsupp.notMem_support_iff.mp hx,mul_zero,B.rotation_zero]

theorem integral_response (hg : IsGibbsState β μ) (B : Generator N) (a : Site →₀ ℝ) :
    (∫ σ, response B a σ ∂μ.toMeasure) = β * ∫ σ, score B a σ ^ 2 ∂μ.toMeasure := by
  simpa only [sq] using gibbs_variation hg B a (continuous_score B a)
    (continuous_response B a) (hasDerivAt_score B a)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
