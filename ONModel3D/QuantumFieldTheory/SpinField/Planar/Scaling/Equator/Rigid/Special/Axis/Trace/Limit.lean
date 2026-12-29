module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabPinSpatial
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! At fixed slab thickness, every pair of samples, with either or
both times projected to zero, has its continuum two-point limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Margin (pinPoint event_pinPoint slab_spatial_ae_ne slab_spatial_weight_three_halves)
open Reading (event)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {a : ℕ → Spacing}

theorem sample_pair_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 Q))
    {f g : RealTest} (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) (b c : Bool) :
    Tendsto (fun j => ∫ σ, sample S (probeUnit ν S p) (a j) f b σ *
      sample S (probeUnit ν S p) (a j) g c σ ∂ν.toMeasure) atTop
      (𝓝 (∫ u : Point 2 × Point 2, Magnetic.kernel Q 2 ![0,0]
        ![pinPoint b u.1,pinPoint c u.2] * f u.1 * g u.2)) := by
  let z := probeUnit ν S p
  let F (j : ℕ) (u : Point 2 × Point 2) :=
    grid ν z (a j) (pinPoint b u.1) (pinPoint c u.2) * f (rounded (a j) u.1) * g (rounded (a j) u.2)
  let H (u : Point 2 × Point 2) :=
    2 * Magnetic.kernel Q 2 ![0,0] ![pinPoint b u.1,pinPoint c u.2] * f u.1 * g u.2
  obtain ⟨K,C,hK,_,hB⟩ := envelope hν hS hp ha hl hf hg
  let B := K.indicator (fun v => C * (1 + ‖(event v.1).2 - (event v.2).2‖ ^ (-(3/2:ℝ))))
  have hi : Integrable B :=
    (integrable_indicator_iff hK.measurableSet).mpr
      (((integrableOn_const hK.measure_lt_top.ne).add
        (slab_spatial_weight_three_halves.integrableOn_isCompact hK)).const_mul C)
  have hm (j : ℕ) : Measurable (F j) := by
    have hgrid := (measurable_grid ν z (a j)).comp
      (((Margin.continuous_pinPoint b).measurable.comp measurable_fst).prodMk
        ((Margin.continuous_pinPoint c).measurable.comp measurable_snd))
    exact (hgrid.mul ((f.continuous.measurable.comp
      (measurable_rounded (a j))).comp measurable_fst)).mul
      ((g.continuous.measurable.comp (measurable_rounded (a j))).comp measurable_snd)
  have ht : Tendsto (fun j => ∫ u, F j u) atTop (𝓝 (∫ u, H u)) := by
    refine tendsto_integral_filter_of_dominated_convergence B
      (.of_forall fun j => (hm j).aestronglyMeasurable) ?_ hi ?_
    · exact hB.mono fun _ hj => slab_spatial_ae_ne.mono fun u hu => hj b c u hu
    · filter_upwards [slab_spatial_ae_ne] with u hu
      have hne : pinPoint b u.1 ≠ pinPoint c u.2 := by
        intro he
        apply hu
        simpa only [event_pinPoint] using congrArg (fun x => (event x).2) he
      have hr := NonGaussian.Ratio.tendsto_atBot_of_vanishing ha
      exact ((Magnetic.grid_limit hν hS hp ha hl hne).mul
        ((f.continuous.tendsto _).comp ((tendsto_rounded u.1).comp hr))).mul
          ((g.continuous.tendsto _).comp ((tendsto_rounded u.2).comp hr))
  have he : (∫ u, H u) = 2 * ∫ u : Point 2 × Point 2,
      Magnetic.kernel Q 2 ![0,0] ![pinPoint b u.1,pinPoint c u.2] * f u.1 * g u.2 := by
    rw [← integral_const_mul]
    simp only [H,mul_assoc]
  rw [he] at ht
  have ht' := ht.div_const 2
  rw [mul_div_cancel_left₀ _ two_ne_zero] at ht'
  refine ht'.congr' ?_
  filter_upwards [ha.eventually_le_const zero_lt_one] with j hj
  exact (div_eq_iff two_ne_zero).mpr
    ((sample_pair_grid hν hS z f g b c _ hj).symm.trans (mul_comm ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace
