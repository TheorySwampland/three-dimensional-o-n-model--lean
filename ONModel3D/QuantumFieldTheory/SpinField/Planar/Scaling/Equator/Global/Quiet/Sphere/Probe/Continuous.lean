module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Cap
import Mathlib.Tactic.Ring

/-! Smooth caps move continuously in the same real L² space. Their
sphere average is a Bochner integral, bounded uniformly in the center. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical Filter MeasureTheory Set Real
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace

variable {μ : FieldLaw 2} {c Δ : ℝ} (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))

include hΔ

theorem patch_continuous (s : ℝ) : Continuous (patch hu s) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  have hc : ∀ᵐ x, Tendsto (fun b => localWeight Δ s b x) (𝓝 a) (𝓝 (localWeight Δ s a x)) :=
    .of_forall fun x => ((continuous_cap s x).tendsto a).const_mul _
  have ha := product_limit hΔ (below_local Δ s) (below_local Δ s) hc hc
  have hb := product_limit hΔ (below_local Δ s) (fun _ => below_local Δ s a)
    hc (p := localWeight Δ s a) (q := localWeight Δ s a) (.of_forall fun _ => tendsto_const_nhds)
  have ht := (ha.sub (hb.const_mul 2)).add_const (∫ x, product Δ (localWeight Δ s a)
    (localWeight Δ s a) x)
  have hz (x : ℝ) : x-2*x+x = 0 := by ring
  rw [hz] at ht
  have hd : Tendsto (fun b => dist (patch hu s b) (patch hu s a) ^ 2) (𝓝 a) (𝓝 0) := by
    refine ht.congr fun b => ?_
    rw [dist_eq_norm,norm_sub_sq_real,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
      (reads_patch hu hΔ s b).gram (reads_patch hu hΔ s b) hΔ,
      (reads_patch hu hΔ s b).gram (reads_patch hu hΔ s a) hΔ,
      (reads_patch hu hΔ s a).gram (reads_patch hu hΔ s a) hΔ]
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.sqrt_zero,Real.sqrt_sq dist_nonneg] using hd.sqrt

theorem patch_bound (s : ℝ) (a : Point 2) :
    ‖patch hu s a‖ ≤ Real.sqrt (∫ x, envelope Δ x) := by
  have h := reads_patch hu hΔ s a
  have hw := below_local Δ s a
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,h.gram h hΔ]
  apply Real.sqrt_le_sqrt
  refine integral_mono (hw.integrable hw hΔ) (envelope_integrable hΔ) (fun x => ?_)
  exact (le_abs_self _).trans (hw.bound hw hΔ.1 x)

theorem integrable_patch (s : ℝ) :
    Integrable (fun a => weight 3 a • patch hu s a) := by
  refine ((weight_integrable (by norm_num : (3:ℝ)/2 < 3)).mul_const (Real.sqrt (∫ x, envelope Δ x))).mono'
    ((smooth_weight 3).continuous.smul (patch_continuous hu hΔ s)).aestronglyMeasurable ?_
  filter_upwards with a
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (weight_pos _ _)]
  exact mul_le_mul_of_nonneg_left (patch_bound hu hΔ s a) (weight_pos _ _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
end
