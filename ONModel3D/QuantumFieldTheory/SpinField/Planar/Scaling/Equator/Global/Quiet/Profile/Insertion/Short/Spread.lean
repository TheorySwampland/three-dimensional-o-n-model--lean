module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Short.Factor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover a common positive power for the signal and the
exponentially small conservation error. The normalization rate may
depend on the chosen visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Short

open Real
open Equator.Window.Ramp.Budget.Plan.Scale (State)

variable {ν : State} {T : Rate ν} {a r x u v d σ : ℝ}

def residual (T : Rate ν) (a r x d : ℝ) := a*d^(-(r+T.β)) + exp (-(x/8))

theorem Radii.signal (h : Radii T u d σ) (hr : r ≤ σ/2) :
    u^(-r)*d^(-T.β)*(u/d)^σ ≤ d^(-(r+T.β))*(u/d)^(σ/2) := by
  have hd := h.last
  have hp := div_pos h.pos hd
  have he : (u/d)^(-r) * d^(-r) = u^(-r) := by
    rw [div_rpow h.pos.le hd.le,div_mul_cancel₀ _ (rpow_pos_of_pos hd _).ne']
  have ht : (u/d)^(σ-r) ≤ (u/d)^(σ/2) :=
    rpow_le_rpow_of_exponent_ge hp ((div_le_one hd).mpr h.room) (by linarith only [hr])
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [show -(r+T.β) = -r + -T.β by ring,rpow_add hd,sub_eq_add_neg σ r,rpow_add hp,← he]
  ring

theorem Radii.spread (h : Radii T u d σ) (ha : 0 ≤ a) (hr : r ≤ σ/2)
    (hx : exp (-(x/8)) ≤ u) (hv : u ≤ v) :
    power T a r x u d σ ≤ residual T a r x d * (v/d)^(σ/2) := by
  have hu := h.pos
  have hd := h.last
  have hp := half_pos h.rate
  have hm : exp (-(x/8)) ≤ (u/d)^(σ/2) := by
    have he : (u/d)^(1:ℝ) ≤ (u/d)^(σ/2) := rpow_le_rpow_of_exponent_ge
      (div_pos hu hd) ((div_le_one hd).mpr h.room) (by linarith only [h.small])
    rw [rpow_one] at he
    exact hx.trans ((le_div_self hu.le hd h.stop).trans he)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rpow_le_rpow (div_nonneg hu.le hd.le)
    (div_le_div_of_nonneg_right hv hd.le) hp.le) (by unfold residual; positivity))
  rw [power,residual,add_mul]
  refine add_le_add ?_ ?_
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (h.signal hr) ha
  rw [show exp (-(x/4)) = exp (-(x/8))*exp (-(x/8)) by rw [← exp_add]; congr 1; ring]
  exact mul_le_mul_of_nonneg_left hm (exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Short
end
