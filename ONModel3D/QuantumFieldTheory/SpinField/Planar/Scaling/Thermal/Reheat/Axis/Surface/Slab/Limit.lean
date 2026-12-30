module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab.Pair

/-! Integrate the pinned covariance over arbitrary compact magnetic tests on a heated row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Collision (grid cell rounded rounded_dist measurable_grid measurable_rounded tendsto_rounded)
open Critical.Drop (axial)
open Length.Return (Active)
open Equator.Rigid.Special.Axis.Margin (pinPoint)
open Equator.Rigid.Special.Axis.Reading (event)
open scoped Topology ContDiff

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C : ℝ}
    {a z : ℕ → Spacing} {u : ℕ → Length.Band}

open Equator.Rigid.Special.Axis.Trace (sample)
open Equator.Rigid.Special.Axis.Margin (event_pinPoint slab_spatial_ae_ne slab_spatial_weight_three_halves
  continuous_pinPoint)

theorem sample_pair_limit (h : Reheat.Realization S u a z Q) (hS : IsRawField S)
    (hG : Growth η c C) (hη : 0 < η) (hc₀ : 0 < c) (hC : 0 < C)
    {f g : RealTest} (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) (b c : Bool) :
    Integrable (fun v : Point 2 × Point 2 => Equator.Magnetic.kernel Q 2 ![0,0]
      ![pinPoint b v.1,pinPoint c v.2] * f v.1 * g v.2) ∧
    Tendsto (fun j => ∫ σ, sample S (fun _ => z j) (a j) f b σ *
      sample S (fun _ => z j) (a j) g c σ ∂(XY.freeState (u j)).toMeasure) atTop
      (𝓝 (∫ v : Point 2 × Point 2, Equator.Magnetic.kernel Q 2 ![0,0]
        ![pinPoint b v.1,pinPoint c v.2] * f v.1 * g v.2)) := by
  let F (j : ℕ) (v : Point 2 × Point 2) :=
    grid (XY.freeState (u j)) (fun _ => z j) (a j) (pinPoint b v.1) (pinPoint c v.2) *
      f (rounded (a j) v.1) * g (rounded (a j) v.2)
  let W (v : Point 2 × Point 2) :=
    Equator.Magnetic.kernel Q 2 ![0,0] ![pinPoint b v.1,pinPoint c v.2] * f v.1 * g v.2
  let H (v : Point 2 × Point 2) := 2 * W v
  obtain ⟨K,D,hK,_,hB⟩ := envelope h hS hG hη hc₀ hC hf hg
  let B := K.indicator (fun v => D * (1 + ‖(event v.1).2 - (event v.2).2‖ ^ (-(3/2:ℝ))))
  have hi : Integrable B :=
    (integrable_indicator_iff hK.measurableSet).mpr
      (((integrableOn_const hK.measure_lt_top.ne).add
        (slab_spatial_weight_three_halves.integrableOn_isCompact hK)).const_mul D)
  have hm (j : ℕ) : Measurable (F j) := by
    have hgrid := (measurable_grid (XY.freeState (u j)) (fun _ => z j) (a j)).comp
      (((continuous_pinPoint b).measurable.comp measurable_fst).prodMk
        ((continuous_pinPoint c).measurable.comp measurable_snd))
    exact (hgrid.mul ((f.continuous.measurable.comp
      (measurable_rounded (a j))).comp measurable_fst)).mul
      ((g.continuous.measurable.comp (measurable_rounded (a j))).comp measurable_snd)
  have hp : ∀ᵐ v ∂volume, Tendsto (fun j => F j v) atTop (𝓝 (H v)) := by
    filter_upwards [slab_spatial_ae_ne] with v hv
    have hne : pinPoint b v.1 ≠ pinPoint c v.2 := by
      intro he
      apply hv
      simpa only [event_pinPoint] using congrArg (fun x => (event x).2) he
    have hr := NonGaussian.Ratio.tendsto_atBot_of_vanishing h.fine
    simpa only [H,W,F,mul_assoc,Function.comp_apply] using ((grid_limit h hS hne).mul
      ((f.continuous.tendsto _).comp ((tendsto_rounded v.1).comp hr))).mul
        ((g.continuous.tendsto _).comp ((tendsto_rounded v.2).comp hr))
  have hH : Integrable H := by
    refine hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (fun j => (hm j).aestronglyMeasurable) hp) ?_
    filter_upwards [slab_spatial_ae_ne,hp] with v hv hl
    exact le_of_tendsto hl.norm (hB.mono fun _ hj => hj b c v hv)
  have ht := tendsto_integral_filter_of_dominated_convergence B
    (.of_forall fun j => (hm j).aestronglyMeasurable)
    (hB.mono fun _ hj => slab_spatial_ae_ne.mono fun v hv => hj b c v hv) hi hp
  constructor
  · exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (two_ne_zero : (2:ℝ) ≠ 0)) W).mp hH
  have he : (∫ v, H v) = 2 * ∫ v, W v := integral_const_mul _ _
  rw [he] at ht
  have ht' := ht.div_const 2
  rw [mul_div_cancel_left₀ _ two_ne_zero] at ht'
  refine ht'.congr' ?_
  filter_upwards [Tendsto.eventually_le_const zero_lt_one h.fine] with j hj
  exact (div_eq_iff two_ne_zero).mpr
    ((sample_pair_grid (u j) hS (fun _ => z j) f g b c _ hj).symm.trans (mul_comm ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab
end
