module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Derivative.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Derivative.Response
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Bound the signed entrance response by the integrated velocity at
each sampled window. A private channel reads exactly its iterated
input support, with no loss in the variation bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed

open Critical MeasureTheory Reference Recovery.Layer.Match Recovery.Letter
open UniqueCFT.Report (Law)
open scoped Classical

variable {I A : Type} [Fintype I] [Fintype A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {t C : ℝ}

theorem response_window_variation (hS : IsRawField S) (c : Spacing)
    (f : I → RealTest) (T : Tag.Vector I → Law A)
    (hT : ∀ a y, AnalyticAt ℝ (fun z => (T z).mass a) y) (hstable : Draw.Stable T C)
    (ht : 0 < probeNorm ν S p (Speed.spacing t)) (V : Finset Site) :
    (∑ x, |response ν S p c f T t V x|) ≤
      ∑ i : ↥V, C * (∫ σ, ‖windows f V (velocity ν S p c) t σ i‖ ∂ν.toMeasure) := by
  let u := windows f V (input ν S p c) t
  let v := windows f V (velocity ν S p c) t
  let F (a : ↥V → A) σ := fderiv ℝ (weight T V a) (u σ) (v σ)
  let M (i : ↥V) (σ : SpinConfiguration 2) := ‖v σ i‖
  have hs : Continuous (fun σ : SpinConfiguration 2 => (t,σ)) :=
    continuous_const.prodMk continuous_id
  have hu : Continuous u := by
    refine continuous_iff_continuousAt.mpr fun σ =>
      continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    exact (continuousAt_input hS c j.2 (shifted i.val (f j.1)) ht σ).comp hs.continuousAt
  have hv : Continuous v := by
    refine continuous_iff_continuousAt.mpr fun σ =>
      continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    exact (continuousAt_velocity hS c j.2 (shifted i.val (f j.1)) ht σ).comp hs.continuousAt
  have hF (a : ↥V → A) : Integrable (F a) ν.toMeasure := by
    have hd : Continuous (fderiv ℝ (weight T V a)) := by
      refine continuous_iff_continuousAt.mpr fun x => ?_
      have hx : ContDiffAt ℝ 1 (weight T V a) x := (analytic_weight T V a hT x).contDiffAt
      exact (hx.fderiv_right (m := 0) (by norm_num)).continuousAt
    exact ((hd.comp hu).clm_apply hv).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hM (i : ↥V) : Integrable (M i) ν.toMeasure :=
    ((continuous_apply i).comp hv).norm.integrable_of_hasCompactSupport (.of_compactSpace _)
  change (∑ a, |∫ σ, F a σ ∂ν.toMeasure|) ≤ ∑ i, C * (∫ σ, M i σ ∂ν.toMeasure)
  calc
    _ ≤ ∑ a, ∫ σ, |F a σ| ∂ν.toMeasure :=
      Finset.sum_le_sum fun _ _ => abs_integral_le_integral_abs
    _ = ∫ σ, ∑ a, |F a σ| ∂ν.toMeasure :=
      (integral_finsetSum _ fun a _ => (hF a).abs).symm
    _ ≤ ∫ σ, ∑ i, C*M i σ ∂ν.toMeasure :=
      integral_mono (integrable_finsetSum _ fun a _ => (hF a).abs)
        (integrable_finsetSum _ fun i _ => (hM i).const_mul C)
        (fun σ => weight_variation_sum hstable hT V (u σ) (v σ))
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => (hM i).const_mul C)]
      exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _

theorem response_variation (hS : IsRawField S) (c : Spacing)
    (f : I → RealTest) (T : Tag.Vector I → Law A)
    (hT : ∀ a y, AnalyticAt ℝ (fun z => (T z).mass a) y) (hstable : Draw.Stable T C)
    (ht : 0 < probeNorm ν S p (Speed.spacing t)) {b : ℕ} (K : Channel b A) (k : ℕ) (V : Finset Site) :
    let W := K.support^[k] V
    (∑ x, |(K.advance^[k] (response ν S p c f T t)) V x|) ≤
      ∑ i : ↥W, C * (∫ σ, ‖windows f W (velocity ν S p c) t σ i‖ ∂ν.toMeasure) :=
  (variation_iterate K _ k V).trans (response_window_variation hS c f T hT hstable ht _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed
end
