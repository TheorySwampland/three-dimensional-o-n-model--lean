module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Curve
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The calibrated contraction has sufficient reserve for a fourfold decrease per layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


open Filter Metric
open Acceleration.Bundle (Sheet get get_norm)
open Acceleration.Scalar (Common Hull)
open Acceleration (rate)
variable {I E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M j : ℕ} {b C D γ L s r ρ : ℝ} {d : Acceleration.Data E F}
    {seed : I → ℝ → F → E} {step : ℝ → E → E}
    (p : Acceleration.Scalar.Common M C b D γ L s r d seed step)
    (i : I) (mask₀ : ℕ → Bool)

theorem quarter (h : Acceleration.Budget M C b D γ) : rate b D γ ≤ 1/4 := by
  have hb : 1 ≤ Acceleration.boost b D := Real.one_le_rpow h.large.le (by
    linarith only [h.low,Nat.cast_nonneg (α := ℝ) M])
  have hc : 2 ≤ Acceleration.cost C := by
    have hp := h.nonneg
    unfold Acceleration.cost
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right hp)
  have hd := (mul_le_mul_of_nonneg_right hc h.slack_pos.le).trans h.room
  exact (mul_le_of_le_one_left h.slack_pos.le (inv_le_one_of_one_le₀ hb)).trans
    (by linarith only [hd])

theorem curve_bound (j : ℕ) (hρ : ρ < s) (t : ℂ) (ht : ‖t‖ = ρ) :
    ‖curveAt p i mask₀ j t‖ ≤ Acceleration.Scalar.Common.size C L*ρ*(1/4)^j := by
  have hs : t ∈ ball (0:ℂ) s := by simpa using ht.trans_lt hρ
  have hb := (p.curve.path.patch.trial t hs).scale
  have hu := Acceleration.Scalar.extend_norm (get (fun _ : I => E) i)
  have he := (Acceleration.Scalar.extend _).le_of_opNorm_le (hu.trans (get_norm i))
    (p.curve.path.B mask₀ t j)
  rw [one_mul] at he
  refine he.trans ((p.curve.path.B_le hs mask₀ j).trans ?_)
  rw [← mul_assoc,← mul_assoc,ht]
  have hp := p.cost
  have hr : 0 ≤ ρ := ht ▸ norm_nonneg t
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.rate_pos.le (quarter hb) _)
    (mul_nonneg hp.le hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
