module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Slope
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap.Anchor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap.Shell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap.Patch.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap.Patch
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap

/-! A positive dose chosen before the return converts the local
two-cluster deficit to a strict bound for the mean of the short leg.
The rest of the shell only needs the non-strict edge inequality. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Collision Filter QFTInfra.Foundation
open Pole (tip tip_norm)
open Collision.Gap (Setting penalty penalty_nonneg small_dose)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {q : Cycle}

namespace Gap

theorem strict_at {Γ : Ring.Gauge} (h : SelectedAt ν S z μ Γ q) :
    q.slopeAt ν z Γ < 2 := by
  obtain ⟨θ,b,htip,h2,hθ⟩ := anchor_at h
  obtain ⟨α,δ,hα,hthin,hδ,hpatch⟩ := patch_control_at h htip h2 hθ
  obtain ⟨C,hC,hcover⟩ := patch_scale_at h hα hthin
  have hC₀ : 0 < C := by linarith only [hC]
  obtain ⟨M,hM⟩ := Ring.exists_capacity_at h.control C hC₀
  let Q := 256 * (penalty M * Γ.rate 1) * C^2 + 512
  have hQ : 0 < Q := by
    have := penalty_nonneg M
    have := Γ.pos zero_lt_one
    unfold Q
    positivity
  obtain ⟨t,ht,hm,hp⟩ := small_dose (by linarith only [h2] : 0 < (2-b)/32) hM.1 hQ
  let κ := (t * ((2-b)/32) - Q*t^2) / (512*C)
  have hκ : 0 < κ := div_pos hp (by positivity)
  refine shell_strict_at h htip hκ (lt_min hδ (by norm_num : (0:ℝ) < 1/8)) ?_
  filter_upwards [hpatch, hcover, q.radial_pos,
    q.radial_zero.eventually_le_const (by norm_num : (0:ℝ) < 1/32)] with r hR hc hr hsmall v hv
  have hs := patch_size_at htip hr (min_le_right _ _) hv
  have hv₀ := (half_pos hr).trans_le hs.1
  have hv' := norm_pos_iff.mp hv₀
  have he : Setting tip v ‖v‖ α :=
    ⟨tip_norm,rfl,hv₀,hs.2.trans (by change r ≤ 1/32 at hsmall; linarith only [hsmall]),
      hα,hthin⟩
  have hpatch' := hR v (hv.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hr.le))
  have hg := Ring.Control.kernel_pos Γ hv'.symm
  obtain ⟨ha,hb⟩ := hc v hs.1 hs.2
  have hx := price_at he h.toSampleAt hC ha hM ht hm h2 hg
    (by linarith only [hg]) le_rfl hb hpatch'
  have hh : κ * Γ.kernel 0 v ≤ field q.main ν z v tip := by
    unfold κ Q
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    apply (mul_le_mul_iff_left₀ hg).mp
    linarith only [hx]
  rw [field, h.toSampleAt.joint_pair hv'.symm, h.toSampleAt.joint_pair Pole.tip_ne_zero.symm,
    h.toSampleAt.tip, mul_one] at hh
  rw [Leg.legAt,div_le_iff₀ hg]
  linarith only [hh]

theorem strict (h : Selected ν S z μ Δ q) : q.slope ν z Δ < 2 := by
  rw [← Layers.slope_power]
  exact strict_at h.general

end Gap

theorem Layers.slope_bound_at {Γ : Ring.Gauge} (h : SelectedAt ν S z μ Γ q) :
    0 ≤ q.slopeAt ν z Γ ∧ q.slopeAt ν z Γ < 2 :=
  ⟨Layers.slope_nonneg_at h,Gap.strict_at h⟩

theorem Layers.slope_bound (h : Selected ν S z μ Δ q) : 0 ≤ q.slope ν z Δ ∧ q.slope ν z Δ < 2 :=
  ⟨Layers.slope_nonneg h,Gap.strict h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
