module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Source
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Decay of the third absolute moment in dimension three

An inverse power below four leaves a positive exponent after two
derivatives, three powers of distance and the volume of a ball.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

namespace Multipole

open MeasureTheory Metric

variable {g : Space → ℝ} {r C b : ℝ}

/-- A direct volume estimate for a source in the ball of radius 2r. -/
theorem moment_bound (hr : 0 < r) (hC : 0 ≤ C)
    (ho : ∀ x, 2*r < ‖x‖ → g x = 0)
    (hg : ∀ x, |g x| ≤ C*r^(-b)/r^2) :
    |moment g| ≤ (64*C*volume.real (ball (0:Space) 1))*r^(4-b) := by
  let M := C*r^(-b)/r^2
  have hM : 0 ≤ M := by unfold M; positivity
  have h₁ : ∫ x in closedBall (0:Space) (2*r), |g x| * ‖x‖^3 = moment g :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [ho x (lt_of_not_ge fun h => hx (mem_closedBall_zero_iff.mpr h)),abs_zero,zero_mul]
  rw [← h₁,← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := M*(2*r)^3)
    measure_closedBall_lt_top fun x hx => ?_).trans_eq ?_
  · rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (by positivity))]
    exact mul_le_mul (hg x)
      (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hx) _)
      (by positivity) hM
  rw [Measure.addHaar_real_closedBall _ _ (by positivity),finrank_euclideanSpace_fin,
    sub_eq_add_neg,Real.rpow_add hr,Real.rpow_ofNat]
  unfold M
  field_simp
  ring

theorem moment_decay {u : ℝ → Space → ℝ} (hb : b < 4) (hC : 0 ≤ C)
    (ho : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x, 2*r < ‖x‖ → u r x = 0)
    (hg : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x, |u r x| ≤ C*r^(-b)/r^2) :
    Tendsto (fun r => moment (u r)) (𝓝[>] 0) (𝓝 0) := by
  have hp := sub_pos.mpr hb
  have ht := (Real.continuousAt_rpow_const 0 _ (Or.inr hp.le)).tendsto.const_mul
    (64*C*volume.real (ball (0:Space) 1))
  simp only [Real.zero_rpow hp.ne',mul_zero] at ht
  refine squeeze_zero_norm' ?_ (ht.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin,ho,hg] with r hr hor hgr
  rw [Real.norm_eq_abs]
  exact moment_bound hr hC hor hgr

end Multipole

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
