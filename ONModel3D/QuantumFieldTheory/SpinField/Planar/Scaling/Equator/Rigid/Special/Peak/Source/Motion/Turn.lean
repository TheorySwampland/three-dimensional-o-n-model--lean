module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Round
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two charts make the source bounded at the missing pole.
The product of the conformal multipliers is one when a reflection
interchanges the two insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

open scoped ContDiff
open Equator.Quiet.Sphere renaming factor → turnFactor, factor_pos → ratio_pos

variable {a z : Point 2} {f g : Point 2 → ℝ}

theorem base_turn {x : Point 2} (hx : x ≠ a) :
    base (turn a x) = base x + log (turnFactor a x) := by
  have ht : 1 + quadratic (turn a x) = (1 + quadratic x) * turnFactor a x := by
    apply (mul_inv_eq_iff_eq_mul₀ (ratio_pos hx).ne').mp
    simpa [Equator.Quiet.Sphere.weight, Stress.Geometry.interaction_radius, quadratic, Real.rpow_neg (ratio_pos hx).le] using
      weight_turn (-1) hx
  have hq := quadratic_nonneg x
  rw [base, ht, log_mul (by positivity) (ratio_pos hx).ne', base]

private theorem paired_range (hf : Continuous f) (hg : Continuous g)
    (he : ∀ q ≠ a, f (turn a q) = g q) : ∃ B, ∀ q, |g q| ≤ B := by
  obtain ⟨A, hA⟩ := (isCompact_closedBall a 1).exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_closedBall a (4 + radius a^2)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max A B, fun q => ?_⟩
  rw [← Real.norm_eq_abs]
  rcases le_total (dist q a) 1 with hq | hq
  · exact (hA q hq).trans (le_max_left ..)
  have hu := dist_pos.mp (zero_lt_one.trans_le hq)
  have hr : 1 ≤ radius (q-a) := hq.trans (by rw [dist_eq_norm]; exact Collision.norm_le_radius _)
  rw [← he q hu]
  refine (hB _ ?_).trans (le_max_right ..)
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine (Collision.norm_le_radius _).trans ?_
  rw [Stress.Geometry.interaction_radius, turn_affine, add_sub_cancel_right, Stress.Geometry.radius_smul (ratio_pos hu).le, turnFactor]
  have hp := zero_lt_one.trans_le hr
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), pow_two (radius (q-a))]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hp.le hr) (by positivity)

theorem roundLog_round (d : ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hp : ∀ q, 0 < f q) (hq : ∀ q, 0 < g q)
    (he : ∀ q ≠ a, f (turn a q) = g q) : Round (roundLog d g) := by
  have h : roundLog d g - base = fun x => -(log (g x) / d) := by
    funext x
    rw [Pi.sub_apply, roundLog]
    ring
  rw [Round, h]
  have h₁ := ((hf.log (fun q => (hp q).ne')).div_const d).neg
  have h₂ := ((hg.log (fun q => (hq q).ne')).div_const d).neg
  exact ⟨h₂, paired_range h₁.continuous h₂.continuous fun q hqa => by rw [he q hqa]⟩

theorem turn_exchange {P : LengthPair} (d : ℝ)
    (hs : ∀ L x y, P L x y = P L y x)
    (ht : ∀ p, Carries P (turn p) (turnFactor p))
    (hz : z ≠ 0) (ha : a ≠ 0) (h : turn a 0 = z)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hp : ∀ q, 0 < f q) (hq : ∀ q, 0 < g q)
    (he : ∀ q ≠ a, f (turn a q) = g q) :
    unitField P d z f = unitField P d z g := by
  have hv : z ≠ a := h ▸ turn_ne ha.symm
  have hu : turn a z = 0 := by rw [← h, turn_twice]
  have hk : turnFactor a z = (turnFactor a 0)⁻¹ := by rw [← h, factor_turn ha.symm]
  have hl (q : Point 2) (hq' : 0 < turnFactor a q) :
      roundLog d f (turn a q) = roundLog d g q + log (turnFactor a q) := by
    have hqa : q ≠ a := by
      intro heq
      simp [turnFactor, heq, radius] at hq'
    rw [roundLog, base_turn hqa, he q hqa, roundLog]
    ring
  have hh := ht a _ _ (roundLog_round d hf hg hp hq he) hl 0 z hz.symm
    (ratio_pos ha.symm) (ratio_pos hv)
  rw [h, hu, hs _ z 0, hk, inv_inv, inv_pow, inv_mul_cancel₀
    (pow_ne_zero 3 (ratio_pos ha.symm).ne'), one_mul] at hh
  exact hh


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion
end
