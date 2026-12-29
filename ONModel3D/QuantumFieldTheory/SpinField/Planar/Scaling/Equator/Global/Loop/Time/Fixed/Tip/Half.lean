module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Reflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! At the middle cut the full projection and reflection determine
the sine moment on the incident half. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed

open MeasureTheory Real Filter Set
open scoped Topology

open Radial (bend split)

variable {p : ℝ → ℝ} {a r c σ : ℝ}

theorem reflect_half (ha : 0 ≤ a) (hp : IntegrableOn p (Icc 0 (2*a)))
    (hm : ∀ x ∈ Icc 0 (2*a), p (2*a-x) = p x) :
    (∫ θ in (0:ℝ)..2*a, sin θ * p θ) =
      2 * (∫ θ in (0:ℝ)..a, sin θ * p θ) + (2*cos a)*bend p a := by
  have hab : a ≤ 2*a := by linarith only [ha]
  have hi : IntegrableOn (fun θ => sin θ * p θ) (Icc 0 (2*a)) :=
    hp.continuousOn_mul continuous_sin.continuousOn isCompact_Icc
  have hl := (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
    (hi.mono_set (Icc_subset_Icc_right hab))
  have hr := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (hi.mono_set (Icc_subset_Icc_left ha))
  have hb : IntervalIntegrable (fun θ => sin (a-θ)*p θ) volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
      ((hp.mono_set (Icc_subset_Icc_right hab)).continuousOn_mul (by fun_prop) isCompact_Icc)
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := a)
    (fun θ => sin θ * p θ) (2*a)
  rw [show 2*a-a = a by ring,sub_zero] at he
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr,← he,two_mul (∫ θ in (0:ℝ)..a, sin θ * p θ),
    add_assoc,add_right_inj,bend,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hl (hb.const_mul _)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ha]
  intro x hx
  dsimp only
  rw [hm x ⟨hx.1,hx.2.trans hab⟩,show 2*a-x = a+(a-x) by ring, sin_add]
  conv_rhs =>
    lhs
    lhs
    rw [show x = a-(a-x) by ring,sin_sub]
  ring

theorem half_projection (ha : 0 ≤ a) (hp : IntegrableOn p (Icc 0 (2*a)))
    (hm : ∀ x ∈ Icc 0 (2*a), p (2*a-x) = p x)
    (hf : r * (∫ θ in (0:ℝ)..2*a, sin θ * p θ) + sin (2*a)*c = σ*(1-cos (2*a))) :
    r * (∫ θ in (0:ℝ)..a, sin θ * p θ) + cos a * split p r c σ a = σ*(1-cos a) := by
  rw [reflect_half ha hp hm, sin_two_mul, cos_two_mul] at hf
  unfold split
  linear_combination hf/2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
