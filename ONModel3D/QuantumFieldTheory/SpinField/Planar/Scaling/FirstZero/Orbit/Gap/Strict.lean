module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Slope
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap.Anchor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap.Shell
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap.Patch
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap

/-! A positive dose chosen before the return converts the local
two-cluster deficit to a strict bound for the mean of the short leg.
The rest of the shell only needs the non-strict edge inequality. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Collision Filter QFTInfra.Foundation
open Pole (tip tip_norm)
open Collision.Gap (Setting penalty penalty_nonneg small_dose)
open Collision.Ring (factor factor_pos)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {q : Cycle}

namespace Gap

theorem strict (h : Selected ν S z μ Δ q) : q.slope ν z Δ < 2 := by
  obtain ⟨θ,b,htip,h2,hθ⟩ := anchor h
  obtain ⟨M,hM⟩ := Ring.exists_capacity h.toRegular 256 (by norm_num)
  obtain ⟨α,δ,hα,hthin,hδ,hpatch⟩ := patch_control h htip h2 hθ
  let Q := 256 * penalty M * (α⁻¹^2)^2 + 512
  have hQ : 0 < Q := by
    have := penalty_nonneg M
    unfold Q
    positivity
  obtain ⟨t,ht,hm,hp⟩ := small_dose (by linarith only [h2] : 0 < (2-b)/32) hM.1 hQ
  let κ := (t * ((2-b)/32) - Q*t^2) / (512 * α⁻¹^2)
  have hκ : 0 < κ := div_pos hp (by positivity)
  refine shell_strict h htip hκ (lt_min hδ (by norm_num : (0:ℝ) < 1/8)) ?_
  filter_upwards [hpatch, q.radial_pos,
    q.radial_zero.eventually_le_const (by norm_num : (0:ℝ) < 1/32)] with r hR hr hsmall v hv
  have hs := patch_size htip hr (min_le_right _ _) hv
  have hv' := norm_pos_iff.mp hs.1
  have he : Setting tip v ‖v‖ α :=
    ⟨tip_norm,rfl,hs.1,hs.2.trans (by change r ≤ 1/32 at hsmall; linarith only [hsmall]),
      hα,hthin⟩
  have hpatch' := hR v (hv.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hr.le))
  have hx := price he h.toSample hM ht hm h2 hpatch'
  have hh : κ * factor Δ ‖v‖ ≤ field q.main ν z v tip := by
    unfold κ Q
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    apply (mul_le_mul_iff_left₀ (factor_pos Δ hs.1)).mp
    linarith only [hx]
  rw [field, joint_pair h.toSample hv'.symm, joint_pair h.toSample Pole.tip_ne_zero.symm,
    (Pole.unit_tip Δ).kernel, mul_one] at hh
  rw [Leg.leg,div_le_iff₀ (powerKernel_pos Δ hv'.symm)]
  linarith only [hh,mul_le_mul_of_nonneg_left (he.power_v h.lower h.upper).2 hκ.le]

end Gap

theorem Layers.slope_bound (h : Selected ν S z μ Δ q) : 0 ≤ q.slope ν z Δ ∧ q.slope ν z Δ < 2 :=
  ⟨Layers.slope_nonneg h,Gap.strict h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
