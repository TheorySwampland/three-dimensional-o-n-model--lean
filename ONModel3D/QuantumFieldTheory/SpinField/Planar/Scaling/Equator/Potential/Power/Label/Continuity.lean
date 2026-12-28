module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Label.Table
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! Continuity of the true sector average in the aperture. An
individual angular reading is allowed to have jumps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

variable {M U : ℝ → ℝ → ℝ → ℝ} {B b : ℝ}

theorem Sector.continuousAt (h : Sector M U B) (hb : b ∈ Ioo 0 B) (x y : ℝ) :
    ContinuousAt (fun u => M u x y) b := by
  have hc := intervalIntegral.continuousOn_primitive_interval' (h.integrable x y) left_mem_uIcc
  rw [uIcc_of_le h.positive.le] at hc
  have hd := (hc.continuousAt (Icc_mem_nhds hb.1 hb.2)).div continuousAt_id hb.1.ne'
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hb.1 hb.2] with u hu
  change M u x y = (∫ v in (0 : ℝ)..u, U v x y) / u
  rw [← h.mean u ⟨hu.1, hu.2.le⟩, mul_div_cancel_left₀ _ hu.1.ne']

namespace Power

variable {Ω : Type*} [MeasurableSpace Ω] {R : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x y : Ω → ℝ}

theorem Label.continuousAt (h : Label M B μ x y R) (hs : Sector M U B)
    (t : ℝ) (hb : b ∈ Ioo 0 B) : ContinuousAt (raw M μ x y t) b := by
  let H u r := M u (t + x r) (t + y r)
  have hl : b / 2 ∈ Ioc 0 B := ⟨half_pos hb.1, (half_lt_self hb.1).le.trans hb.2.le⟩
  have hh : B ∈ Ioc 0 B := ⟨hs.positive, le_rfl⟩
  have hi : Integrable (fun r => |H (b/2) r| + |H B r|) μ :=
    (h.section_integrable t hl).abs.add (h.section_integrable t hh).abs
  refine tendsto_integral_filter_of_dominated_convergence _ (F := H)
    (.of_forall fun u => (h.section_measurable t u).aestronglyMeasurable) ?_ hi ?_
  · filter_upwards [Ioo_mem_nhds (half_lt_self hb.1) hb.2] with u hu
    refine .of_forall fun r => ?_
    have hu' : u ∈ Ioc 0 B := ⟨hl.1.trans hu.1, hu.2.le⟩
    have h₁ : H (b/2) r ≤ H u r := hs.order _ _ hl hu' hu.1.le
    have h₂ : H u r ≤ H B r := hs.order _ _ hu' hh hu.2.le
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [h₁, neg_le_abs (H (b/2) r), abs_nonneg (H B r)],
      by linarith only [h₂, le_abs_self (H B r), abs_nonneg (H (b/2) r)]⟩
  · exact .of_forall fun r => hs.continuousAt hb (t + x r) (t + y r)

theorem Label.monotone (h : Label M B μ x y R) (hs : Sector M U B) (t : ℝ) :
    MonotoneOn (raw M μ x y t) (Ioc 0 B) := by
  intro u hu v hv huv
  exact integral_mono (h.section_integrable t hu) (h.section_integrable t hv)
    (fun _ => hs.order _ _ hu hv huv)

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
