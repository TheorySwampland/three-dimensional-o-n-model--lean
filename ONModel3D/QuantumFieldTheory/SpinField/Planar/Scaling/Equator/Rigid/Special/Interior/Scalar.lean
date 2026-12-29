module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Packet.Limit
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! A window packet need only have integrable Gram kernel. For each
test vector, choosing signs leaves the absolute Gram kernel and the
cutoff sets unchanged, and gives absolute scalar integrability. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior

open MeasureTheory Filter Stress.Shear.Net.Packet
open scoped Topology RealInnerProductSpace

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]
  {μ : Measure X} [SigmaFinite μ] {f : X → E}

private theorem scalar_limit (hf : StronglyMeasurable f)
    (hi : Integrable (gram f f) (μ.prod μ)) (z : E) :
    Tendsto (fun n => ∫ x in region μ f n, ⟪z,f x⟫ ∂μ)
      atTop (𝓝 ⟪z,value μ f⟫) := by
  refine ((tendsto_const_nhds (x := z)).inner (approx_limit hf hi)).congr fun n => ?_
  rw [approx,← integral_inner (cut_integrable hf _),
    ← integral_indicator (region_measurable hf _)]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [cut,Set.indicator]
    split <;> simp)

theorem scalar (hf : StronglyMeasurable f)
    (hi : Integrable (gram f f) (μ.prod μ)) (z : E) :
    Integrable (fun x => ⟪z,f x⟫) μ ∧ ⟪z,value μ f⟫ = ∫ x, ⟪z,f x⟫ ∂μ := by
  let g (x : X) := if 0 ≤ ⟪z,f x⟫ then f x else - f x
  have hm : MeasurableSet {x | 0 ≤ ⟪z,f x⟫} :=
    measurableSet_le measurable_const (stronglyMeasurable_const.inner hf).measurable
  have hg : StronglyMeasurable g := by
    have he : g = {x | 0 ≤ ⟪z,f x⟫}.piecewise f (-f) := by
      funext x
      simp [Set.piecewise,g]
    exact he ▸ hf.piecewise hm hf.neg
  have hj : Integrable (gram g g) (μ.prod μ) := by
    refine hi.mono (hg.aestronglyMeasurable.comp_fst.inner
      hg.aestronglyMeasurable.comp_snd) ?_
    exact Eventually.of_forall fun p => by
      simp only [gram,g]
      split_ifs <;> simp
  have he : (fun x => ⟪z,g x⟫) = fun x => ‖⟪z,f x⟫‖ := by
    funext x
    rw [Real.norm_eq_abs]
    dsimp only [g]
    split
    · exact (abs_of_nonneg ‹_›).symm
    · exact (inner_neg_right ..).trans (abs_of_neg (lt_of_not_ge ‹_›)).symm
  have hr : region μ g = region μ f := by
    ext n x
    simp only [region,Set.mem_inter_iff,Set.mem_ofPred_eq,g]
    split <;> simp
  have hc : AECover μ atTop (region μ f) := by
    refine ⟨Eventually.of_forall fun x => ?_,region_measurable hf⟩
    filter_upwards [eventually_mem_spanningSets μ x,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖f x‖] with n hn hn'
    exact ⟨hn,hn'⟩
  have ht := scalar_limit hg hj z
  rw [hr,he] at ht
  have hs : Integrable (fun x => ⟪z,f x⟫) μ := by
    refine hc.integrable_of_integral_norm_tendsto _ (fun n => ?_) ht
    exact ((integrable_indicator_iff (region_measurable hf n)).mp
      (cut_integrable hf n)).const_inner z
  exact ⟨hs,(hc.integral_eq_of_tendsto _ hs (scalar_limit hf hi z)).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior
