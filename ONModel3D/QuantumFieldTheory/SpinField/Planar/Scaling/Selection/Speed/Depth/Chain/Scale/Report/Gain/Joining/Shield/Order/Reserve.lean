module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order.Slot
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Retain an exponential margin for the level and size of every occupied slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order

open Filter Metric Acceleration
open Acceleration.Bundle (Activity get get_norm)
open Acceleration.Scalar (Hull embed)
open Translation.Reversal (curveAt feeAt)
open scoped Classical Topology

variable {I E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M j : ℕ} {b C D γ L s r ρ : ℝ} {d : Acceleration.Data E F}
    {seed : I → ℝ → F → E} {step : ℝ → E → E}

theorem eighth (h : Acceleration.Budget M C b D γ) : rate b D γ ≤ 1/8 := by
  have hb : 1 ≤ Acceleration.boost b D := Real.one_le_rpow h.large.le (by
    linarith only [h.low,Nat.cast_nonneg (α := ℝ) M])
  have hc : 4 ≤ Acceleration.cost C := by
    have hh := le_mul_of_one_le_left (show 0 ≤ 1+2*C by
      linarith only [h.one]) h.one
    unfold Acceleration.cost
    linarith only [hh,h.one]
  have hd := (mul_le_mul_of_nonneg_right hc h.slack_pos.le).trans h.room
  exact (mul_le_of_le_one_left h.slack_pos.le (inv_le_one_of_one_le₀ hb)).trans
    (by linarith only [hd])

theorem curve_margin (p : Scalar.Common M C b D γ L s r d seed step)
    (i : I) (mask₀ : ℕ → Bool) (j : ℕ) (hρ : ρ < s) (t : ℂ) (ht : ‖t‖ = ρ) :
    ‖curveAt p i mask₀ j t‖ ≤ Scalar.Common.size C L*(1/2)^j*ρ*(1/4)^j := by
  have hs : t ∈ ball (0:ℂ) s := by simpa using ht.trans_lt hρ
  have hb := (p.curve.path.patch.trial t hs).scale
  have hu := Scalar.extend_norm (get (fun _ : I => E) i)
  have he := (Scalar.extend _).le_of_opNorm_le (hu.trans (get_norm i))
    (p.curve.path.B mask₀ t j)
  rw [one_mul] at he
  refine he.trans ((p.curve.path.B_le hs mask₀ j).trans ?_)
  rw [← mul_assoc,← mul_assoc,ht]
  have hr : 0 ≤ ρ := ht ▸ norm_nonneg t
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.rate_pos.le (eighth hb) j)
    (mul_nonneg p.cost.le hr)).trans_eq ?_
  rw [show (1/8:ℝ) = 1/2*(1/4) by norm_num,mul_pow]
  ring

theorem extra {X : Finset Site} {t : ℂ} (hx : X.Nonempty) (hL : 0 < L) (hD : 0 < D) :
    ‖Translation.Packet.weight (feeAt (16*L) (2*D) (j+1)) t X‖ =
      (2:ℝ)^(j + X.card) * ‖Translation.Packet.weight (feeAt (8*(L*(1/2)^j)) D (j+1)) t X‖ := by
  rw [Translation.Packet.weight,Translation.Packet.weight,norm_mul,norm_mul,feeAt,feeAt,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity),abs_of_pos (by positivity),
    pow_add (2:ℝ) j X.card,show (2:ℝ)^X.card = 2*2^(X.card-1) by
      rw [← pow_succ',Nat.sub_add_cancel (Finset.card_pos.mpr hx)],mul_pow]
  have he : (2:ℝ)^j*(1/2)^j = 1 := by rw [← mul_pow]; norm_num
  conv_lhs =>
    rw [← one_mul (16*L*(1/4)^(j+1) * _ * _)]
    lhs
    rw [← he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order
end
