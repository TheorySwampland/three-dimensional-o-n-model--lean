module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! A fixed positive continuous density preserves weak convergence of
probability measures on a compact space. The variance comparison thus
passes to the limit with both observables and the density held fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] {W V Z : Ω → ℝ}

def reweight (μ : ProbabilityMeasure Ω) (hW : Continuous W) (hw : ∀ x, 0 < W x) :
    ProbabilityMeasure Ω :=
  ⟨μ.toMeasure.tilted (fun x => Real.log (W x)), by
    apply isProbabilityMeasure_tilted
    simp only [Real.exp_log (hw _)]
    exact hW.integrable_of_hasCompactSupport (.of_compactSpace _)⟩

theorem integral_reweight (μ : ProbabilityMeasure Ω) (hW : Continuous W) (hw : ∀ x, 0 < W x)
    (F : Ω → ℝ) :
    (∫ x, F x ∂(reweight μ hW hw).toMeasure) =
      (∫ x, F x * W x ∂μ.toMeasure) / (∫ x, W x ∂μ.toMeasure) := by
  simp only [reweight, ProbabilityMeasure.coe_mk, integral_tilted,
    Real.exp_log (hw _), smul_eq_mul, ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_comm, mul_div_assoc]

theorem integral_weight_pos (μ : ProbabilityMeasure Ω) (hW : Continuous W) (hw : ∀ x, 0 < W x) :
    0 < ∫ x, W x ∂μ.toMeasure := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (hw x).le)
    (hW.integrable_of_hasCompactSupport (.of_compactSpace _)),
    Function.support_eq_univ (fun x => (hw x).ne'), measure_univ]
  exact one_pos

private theorem continuous_mean {F : Ω → ℝ} (hF : Continuous F) :
    Continuous (fun μ : ProbabilityMeasure Ω => ∫ x, F x ∂μ.toMeasure) :=
  ProbabilityMeasure.continuous_integral_continuousMap (⟨F,hF⟩ : C(Ω, ℝ))

theorem continuous_reweight (hW : Continuous W) (hw : ∀ x, 0 < W x) :
    Continuous (fun μ : ProbabilityMeasure Ω => reweight μ hW hw) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro F
  refine ((continuous_mean (F.continuous.mul hW)).div (continuous_mean hW)
    (fun μ => (integral_weight_pos μ hW hw).ne')).congr ?_
  exact fun μ => (integral_reweight μ hW hw F).symm

theorem continuous_variance (hV : Continuous V) :
    Continuous (fun μ : ProbabilityMeasure Ω => variance V μ.toMeasure) := by
  refine ((continuous_mean (F := fun x => (V x)^2) (hV.pow 2)).sub
    ((continuous_mean hV).pow 2)).congr fun μ => ?_
  exact (variance_eq_sub (hV.memLp_of_hasCompactSupport (.of_compactSpace _))).symm

theorem variance_le_reweight_limit (hW : Continuous W) (hw : ∀ x, 0 < W x)
    (hV : Continuous V) (hZ : Continuous Z) {ι : Type*} {l : Filter ι} [l.NeBot]
    {μs : ι → ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω} (hμ : Tendsto μs l (𝓝 μ))
    (he : ∀ᶠ n in l, variance V (reweight (μs n) hW hw).toMeasure ≤
      ∫ x, (Z x)^2 ∂(reweight (μs n) hW hw).toMeasure) :
    variance V (reweight μ hW hw).toMeasure ≤ ∫ x, (Z x)^2 ∂(reweight μ hW hw).toMeasure := by
  have ht := ((continuous_reweight hW hw).tendsto μ).comp hμ
  have hc := continuous_mean (F := fun x => (Z x)^2) (hZ.pow 2)
  exact le_of_tendsto_of_tendsto (((continuous_variance hV).tendsto _).comp ht)
    ((hc.tendsto _).comp ht) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
