module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Reference.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Defect.Strict

/-! Strict deficit of the one-sided four-point reading. We perturb one
shell close to the near negative leg. Its linear response detects the
strict two-cluster deficit, while the two mixed terms are absorbed by
the original deficit. No local square bound for the overlap is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open QFTInfra.Foundation
open Collision.Ring (factor factor_pos)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

namespace Gap

private theorem small_dose {A M Q : ℝ} (ha : 0 < A) (hm : 0 < M) (hq : 0 < Q) :
    ∃ t : ℝ, 0 < t ∧ M*t ≤ 1/8 ∧ 0 < t*A - Q*t^2 := by
  let t := min ((1/8) / M) (A / (2*Q))
  have ht : 0 < t := by unfold t; positivity
  have hq' : t * (2*Q) ≤ A := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨t, ht, ?_, ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hm).mp (min_le_left ..)
  · linarith only [mul_le_mul_of_nonneg_left hq' ht.le, mul_pos ht ha]

theorem strict (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {y v : Point 2}, ‖y‖ = 1 → 0 < ‖v‖ → ‖v‖ ≤ 1/16 →
      κ * factor Δ ‖v‖ ≤ field ν z v y := by
  obtain ⟨b,hb,h2⟩ := h.strict_collisionLaw hu
  obtain ⟨M,hM⟩ := Ring.exists_capacity h.toRegular 256 (by norm_num)
  obtain ⟨α,hα,hthin,hpatch⟩ := patch_estimate h hb
    (by linarith only [h2] : 0 < (2-b 2)/96)
  let Q := 256 * penalty M * (α⁻¹^2)^2 + 512
  have hQ : 0 < Q := by
    have := penalty_nonneg M
    unfold Q
    positivity
  obtain ⟨t,ht,hm,hp⟩ := small_dose (by linarith only [h2] : 0 < (2-b 2)/32) hM.1 hQ
  refine ⟨(t * ((2-b 2)/32) - Q*t^2) / (512 * α⁻¹^2), div_pos hp (by positivity), ?_⟩
  intro y v hy hv hs
  have he : Setting y v ‖v‖ α := ⟨hy,rfl,hv,hs,hα,hthin⟩
  have hx := he.price h hg hu hM ht hm h2 (fun _ hw => hpatch he hw)
  have hf := factor_pos Δ hv
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ hf).mp
  unfold Q
  linarith only [hx]

end Gap

theorem Pole.leg_bound (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) :
    ∃ A : ℝ, 0 ≤ A ∧ A < 2 ∧ ∀ {y v : Point 2}, Unit Δ y → 0 < ‖v‖ → ‖v‖ ≤ 1/16 →
      0 ≤ leg ν z Δ y v ∧ leg ν z Δ y v ≤ A := by
  obtain ⟨κ,hκ,hb⟩ := Gap.strict h hg hu
  refine ⟨max 0 (2-κ),le_max_left ..,max_lt (by norm_num) (by linarith),?_⟩
  intro y v hy hv hs
  have hv' := norm_pos_iff.mp hv
  have hh := hb hy.norm hv hs
  rw [Gap.field, Cloud.joint_pair h hg hu hv'.symm,Cloud.joint_pair h hg hu hy.ne_zero.symm,
    hy.kernel, mul_one] at hh
  have hkn : powerKernel Δ 0 v ≤ factor Δ ‖v‖ := by
    have he : Gap.Setting y v ‖v‖ (1/8) := ⟨hy.norm,rfl,hv,hs,by norm_num,le_rfl⟩
    exact (he.power_v h.lower h.upper).2
  have hp : 0 < powerKernel Δ 0 v :=
    Ring.factor_pos Δ (radius_pos (sub_ne_zero.mpr hv'.symm))
  unfold leg
  refine ⟨div_nonneg (Cloud.joint_nonneg h.toRegular hg ?_) hp.le,
    le_trans ((div_le_iff₀ hp).mpr ?_) (le_max_right ..)⟩
  · simp [List.Disjoint,Ne.symm hv',hy.ne_zero.symm]
  linarith only [hh,mul_le_mul_of_nonneg_left hkn hκ.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
