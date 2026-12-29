module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The pressure of a single rounded corner projected on the tangent
at a moving cut. Reflection and one total-force identity give equal
readings from the two ends of the arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial

open Real MeasureTheory Set

variable {p : ℝ → ℝ} {L a r c σ : ℝ}

/-- Projection of the circular pressure to the cut direction. -/
def bend (p : ℝ → ℝ) (a : ℝ) := ∫ θ in (0:ℝ)..a, sin (a-θ) * p θ

/-- Add the ray at the incident end and subtract the flat reference. -/
def split (p : ℝ → ℝ) (r c σ a : ℝ) :=
  r * bend p a + sin a * c - σ * (1 - cos a)

theorem bend_reflect (hl : 0 ≤ L)
    (hm : ∀ x ∈ Icc 0 L, p (L-x) = p x) :
    bend p L = ∫ θ in (0:ℝ)..L, sin θ * p θ := by
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := L)
    (fun θ => sin θ * p θ) L
  rw [sub_zero,sub_self] at he
  rw [bend,← he]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hl]
  intro x hx
  dsimp only
  rw [hm x hx]

theorem bend_difference (hp : IntegrableOn p (Icc 0 L))
    (hm : ∀ x ∈ Icc 0 L, p (L-x) = p x) (ha : a ∈ Icc 0 L) :
    bend p a - bend p (L-a) = ∫ θ in (0:ℝ)..L, sin (a-θ) * p θ := by
  have hi : IntegrableOn (fun θ => sin (a-θ) * p θ) (Icc 0 L) :=
    hp.continuousOn_mul (by fun_prop) isCompact_Icc
  have hj := (intervalIntegrable_iff_integrableOn_Icc_of_le ha.1).mpr
    (hi.mono_set (Icc_subset_Icc_right ha.2))
  have hk := (intervalIntegrable_iff_integrableOn_Icc_of_le ha.2).mpr
    (hi.mono_set (Icc_subset_Icc_left ha.1))
  rw [← intervalIntegral.integral_add_adjacent_intervals hj hk]
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := L-a)
    (fun θ => sin (a-θ) * p θ) L
  rw [sub_sub_cancel,sub_zero] at he
  rw [← he,bend,bend,sub_eq_add_neg,← intervalIntegral.integral_neg]
  apply congrArg (fun z : ℝ => bend p a + z)
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (sub_nonneg.mpr ha.2)]
  intro x hx
  have ht : x ∈ Icc 0 L := ⟨hx.1,hx.2.trans (sub_le_self _ ha.1)⟩
  dsimp only
  rw [hm x ht,show a - (L-x) = -(L-a-x) by ring,sin_neg]
  ring

theorem bend_project (hp : IntegrableOn p (Icc 0 L))
    (hm : ∀ x ∈ Icc 0 L, p (L-x) = p x) (ha : a ∈ Icc 0 L) :
    sin L * (bend p a - bend p (L-a)) =
      (sin a - sin (L-a)) * ∫ θ in (0:ℝ)..L, sin θ * p θ := by
  have hl := ha.1.trans ha.2
  have hi {f : ℝ → ℝ} (h : Continuous f) :
      IntervalIntegrable (fun θ => f θ * p θ) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hl).mpr
      (hp.continuousOn_mul h.continuousOn isCompact_Icc)
  rw [bend_difference hp hm ha,sub_mul,← bend_reflect hl hm]
  conv_rhs => rhs; rw [bend_reflect hl hm]
  rw [bend,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
      ((hi (f := fun θ => sin (L-θ)) (by fun_prop)).const_mul _)
      ((hi continuous_sin).const_mul _)]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [sin_sub,sin_sub,sin_sub]
  ring

theorem split_reflect (hl : 0 < L) (hπ : L < π)
    (hp : IntegrableOn p (Icc 0 L)) (hm : ∀ x ∈ Icc 0 L, p (L-x) = p x)
    (hf : r * (∫ θ in (0:ℝ)..L, sin θ * p θ) + sin L * c = σ * (1 - cos L))
    (ha : a ∈ Icc 0 L) :
    split p r c σ a = split p r c σ (L-a) := by
  have ht : (sin a - sin (L-a)) * (1 - cos L) = sin L * (cos (L-a) - cos a) := by
    rw [sin_sub,cos_sub]
    linear_combination -sin a * sin_sq_add_cos_sq L
  apply mul_left_cancel₀ (sin_pos_of_pos_of_lt_pi hl hπ).ne'
  unfold split
  linear_combination r * bend_project hp hm ha + (sin a - sin (L-a)) * hf + σ * ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial
end
