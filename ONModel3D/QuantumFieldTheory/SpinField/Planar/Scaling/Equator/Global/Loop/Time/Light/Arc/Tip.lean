module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Arc.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Arc.Distance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The two semicircle modes at the origin -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Arc

open Filter MeasureTheory Set Complex
open scoped Real Topology

def weight (f : ℂ → ℂ) (r : ℝ) :=
  ∫ θ in (0:ℝ)..π, f (circleMap 0 r θ) * (circleMap 0 1 θ * I)

theorem edge_eq_weight (f : ℂ → ℂ) (r : ℝ) :
    edge f r = (r:ℂ)*weight f r := by
  rw [edge,weight,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [circleMap_zero,ofReal_one,one_mul]
  ring

private theorem mode_limit {F : ℂ → ℂ} (h : ContinuousOn F {z | 0 ≤ z.im})
    (g : ℝ → ℂ) (hg : Continuous g) (hb : ∀ θ, ‖g θ‖ ≤ 1) :
    Tendsto (fun r => ∫ θ in (0:ℝ)..π, F (circleMap 0 r θ) * g θ) (𝓝[>] 0)
      (𝓝 (∫ θ in (0:ℝ)..π, F 0 * g θ)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hp := Real.pi_pos
  have hc := h 0 (show 0 ≤ (0:ℂ).im from le_rfl)
  obtain ⟨δ,hd,hδ⟩ := Metric.continuousWithinAt_iff.mp hc (ε/(2*π)) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hd] with r hr
  have hm : ContinuousOn (fun θ => F (circleMap 0 r θ)) (Icc 0 π) :=
    h.comp (continuous_circleMap _ _).continuousOn (fun _ ht => arc_im hr.1 ht)
  have hi : IntervalIntegrable (fun θ => F (circleMap 0 r θ)*g θ) volume 0 π :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le).mpr
    (((hm.mul hg.continuousOn).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
  have hj : IntervalIntegrable (fun θ => F 0*g θ) volume 0 π :=
    ((continuous_const (y := F 0)).mul hg).intervalIntegrable (μ := volume) (0:ℝ) π
  rw [dist_eq_norm,← intervalIntegral.integral_sub hi hj]
  have hu : (ε/(2*π))*|π-0| < ε := by
    rw [sub_zero,abs_of_pos hp]
    linarith only [he,div_mul_cancel₀ ε (by positivity : (2:ℝ)*π ≠ 0)]
  refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const ?_) hu
  intro θ hθ
  rw [uIoc_of_le hp.le] at hθ
  have hd' : dist (circleMap 0 r θ) 0 < δ := by
    rw [dist_zero_right,norm_circleMap_zero,abs_of_pos hr.1]
    exact hr.2
  rw [← sub_mul,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hb _)).trans
    (by rw [← dist_eq_norm]; exact (hδ (arc_im hr.1 (Ioc_subset_Icc_self hθ)) hd').le)

theorem mass_limit {F : ℂ → ℂ} (h : ContinuousOn F {z | 0 ≤ z.im}) :
    Tendsto (mass F) (𝓝[>] 0) (𝓝 ((π:ℂ)*F 0)) := by
  unfold mass
  simpa only [mul_one,intervalIntegral.integral_const,sub_zero,Complex.real_smul] using
    mode_limit h (fun _ => 1) continuous_const (fun _ => norm_one.le)

theorem weight_limit {F : ℂ → ℂ} (h : ContinuousOn F {z | 0 ≤ z.im}) :
    Tendsto (weight F) (𝓝[>] 0) (𝓝 (-2*F 0)) := by
  have he : (∫ θ in (0:ℝ)..π, circleMap 0 1 θ * I) = -2 := by
    have hu := edge_eq (f := fun _ => 1) (differentiable_const _) 1
    simp [edge] at hu
    rw [intervalIntegral.integral_mul_const,hu]
    ring
  have ht := mode_limit h (fun θ => circleMap 0 1 θ * I)
    ((continuous_circleMap _ _).mul continuous_const) (fun _ => by simp [norm_circleMap_zero])
  rw [intervalIntegral.integral_const_mul,he,mul_comm] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Arc
end
