module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Average.Order
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Translate a constant displacement of a graph to the radius weight.
Monotonicity of the disk reading gives continuity almost everywhere,
which suffices to differentiate under this integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Average

open Filter MeasureTheory Set
open scoped Topology

variable {a b c d s t h B C K L ε α β : ℝ} {η F G U V P : ℝ → ℝ}

variable {ρ : ℝ → C(Circle, ℝ) → ℝ} {f g u v : C(Circle, ℝ)}

theorem OrderedLayer.tendsto (l : OrderedLayer ρ B) (f : C(Circle, ℝ)) {r : ℝ}
    (hr : ContinuousAt (fun s => ρ s 0) r) :
    Tendsto (fun h : ℝ => ρ r (h • f)) (𝓝[>] 0) (𝓝 (ρ r 0)) := by
  have ht : Tendsto (fun h : ℝ => h * ‖f‖) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hi.mul_const ‖f‖
  have hm := ht.const_sub r
  have hp := ht.const_add r
  rw [sub_zero] at hm
  rw [add_zero] at hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hr.tendsto.comp hm)
    (hr.tendsto.comp hp) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh
    refine l.order fun z => ?_
    change r - h*‖f‖ + 0 ≤ r + h*f z
    have hn : |f z| ≤ ‖f‖ := f.norm_coe_le_norm z
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hn).1 (le_of_lt hh)]
  · filter_upwards [self_mem_nhdsWithin] with h hh
    refine l.order fun z => ?_
    change r + h*f z ≤ r + h*‖f‖ + 0
    have hn : |f z| ≤ ‖f‖ := f.norm_coe_le_norm z
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hn).2 (le_of_lt hh)]

private theorem translate (l : OrderedLayer ρ B) (w : Window η a b K)
    (f : C(Circle, ℝ)) (h c : ℝ) :
    variation ρ η h (f + ContinuousMap.const _ c) - variation ρ η h f =
      ∫ r, h⁻¹ * (η (r-h*c) - η r) * ρ r (h • f) := by
  have hi := (l.rising (h • f)).mono
  have hu : Continuous fun r => η (r-h*c) := w.continuous.comp (by fun_prop)
  have hc : HasCompactSupport fun r => η (r-h*c) :=
    w.compact.comp_homeomorph (Homeomorph.subRight (h*c))
  have he : avg η (fun r => ρ r (h • (f + ContinuousMap.const _ c))) =
      ∫ r, η (r-h*c) * ρ r (h • f) := by
    rw [← integral_add_right_eq_self (fun r => η (r-h*c) * ρ r (h • f)) (h*c)]
    refine integral_congr_ae (.of_forall fun r => ?_)
    dsimp only
    rw [add_sub_cancel_right,← l.shift r (h*c)]
    have ht : h • (f + ContinuousMap.const Circle c) =
        h • f + ContinuousMap.const Circle (h*c) := by
      ext z
      exact mul_add h (f z) c
    rw [ht]
  rw [l.variation_eq w,l.variation_eq w,← mul_sub,sub_sub_sub_cancel_right,he,
    avg,← integral_sub (integrable hu hc hi) (w.integrable hi),← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ => by ring)

private theorem translated_weight (hη : ContDiff ℝ 1 η) (r c : ℝ) :
    Tendsto (fun h : ℝ => h⁻¹ * (η (r-h*c) - η r)) (𝓝[>] 0) (𝓝 (-(c * deriv η r))) := by
  have hi : HasDerivAt (fun h : ℝ => r-h*c) (-c) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const c).const_sub r
  have ho := ((hη.differentiable one_ne_zero) r).hasDerivAt
  have hd : HasDerivAt (fun h : ℝ => η (r-h*c)) (-(c*deriv η r)) 0 := by
    refine (HasDerivAt.scomp_of_eq (0:ℝ) ho hi (by simp)).congr_deriv ?_
    rw [smul_eq_mul,neg_mul]
  simpa using hd.tendsto_slope_zero_right

theorem OrderedLayer.variation_shift (l : OrderedLayer ρ B) (w : Window η a b K)
    (hη : ContDiff ℝ 1 η) (f : C(Circle, ℝ)) (c : ℝ) :
    Tendsto (fun h => variation ρ η h (f + ContinuousMap.const _ c) - variation ρ η h f)
      (𝓝[>] (0:ℝ)) (𝓝 (c * -∫ r, deriv η r * ρ r 0)) := by
  obtain ⟨L,hL⟩ := hη.lipschitzWith_of_hasCompactSupport w.compact one_ne_zero
  have h₀ : 0 ≤ B := l.pos
  let g (h r : ℝ) := h⁻¹ * (η (r-h*c) - η r) * ρ r (h • f)
  have he : c * - (∫ r, deriv η r * ρ r 0) = ∫ r, -(c*deriv η r) * ρ r 0 := by
    rw [mul_neg,← integral_const_mul,← integral_neg]
    exact integral_congr_ae (.of_forall fun _ => by ring)
  rw [he]
  refine Tendsto.congr (fun h => (translate l w f h c).symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence (F := g)
    ((Icc (a-1) (b+1)).indicator fun _ => (L*|c|)*B) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun h => ?_
    have hi := (l.rising (h • f)).mono.measurable
    exact ((measurable_const.mul ((w.continuous.measurable.comp
      (measurable_id.sub_const (h*c))).sub w.continuous.measurable)).mul hi).aestronglyMeasurable
  · have ht : Tendsto (fun h : ℝ => |h*c|) (𝓝[>] 0) (𝓝 0) := by
      have hi : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (hi.mul_const c).abs
    filter_upwards [self_mem_nhdsWithin,ht.eventually_lt_const one_pos] with h hh ht
    have hh' : 0 < h := hh
    refine .of_forall fun r => ?_
    by_cases hr : r ∈ Icc (a-1) (b+1)
    · have hd := hL.dist_le_mul (r-h*c) r
      rw [Real.dist_eq,Real.dist_eq,sub_sub_cancel_left,abs_neg,abs_mul,abs_of_pos hh'] at hd
      have h₁ : h⁻¹ * |η (r-h*c)-η r| ≤ L*|c| := by
        rw [inv_mul_le_iff₀ hh']
        exact hd.trans_eq (by ring)
      rw [indicator_of_mem hr]
      simp only [g,Real.norm_eq_abs,abs_mul,abs_inv,abs_of_pos hh',abs_of_nonneg (l.nonneg r _)]
      exact mul_le_mul h₁ (l.bound _ _) (l.nonneg r _) (by positivity)
    · have h₁ : η r = 0 := image_eq_zero_of_notMem_tsupport fun he => hr (by
        obtain ⟨h₁,h₂⟩ := w.support he
        exact ⟨by linarith,by linarith⟩)
      have h₂ : η (r-h*c) = 0 := image_eq_zero_of_notMem_tsupport fun he => hr (by
        obtain ⟨h₁,h₂⟩ := w.support he
        obtain ⟨hl,hu⟩ := abs_lt.mp ht
        exact ⟨by linarith,by linarith⟩)
      simp [g,h₁,h₂,indicator_of_notMem hr]
  · exact (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  · have ha : ∀ᵐ r : ℝ, ContinuousAt (fun s => ρ s 0) r :=
      ae_iff.mpr ((l.rising 0).mono.countable_not_continuousAt.measure_zero volume)
    filter_upwards [ha] with r hr
    exact (translated_weight hη r c).mul (l.tendsto f hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Average
