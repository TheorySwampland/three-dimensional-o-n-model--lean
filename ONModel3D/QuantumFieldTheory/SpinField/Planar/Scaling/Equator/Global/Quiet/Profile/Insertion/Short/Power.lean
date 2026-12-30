module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Band.Shorten
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Radius powers for shortening a scalar insertion. The displacement
error uses a smoothing width no greater than the square of the hole
radius, leaving a quarter power before the local rate is selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Short

open Real Set
open Equator.Window.Ramp.Budget.Plan.Scale (State)

structure Radii {ν : State} (T : Rate ν) (u d σ : ℝ) : Prop where
  pos : 0 < u
  room : u ≤ d
  stop : d ≤ 1
  rate : 0 < σ
  gain : σ ≤ T.E.α

variable {ν : State} {T : Rate ν} {u d σ p a r x ρ : ℝ}

def power (T : Rate ν) (a r x u d σ : ℝ) :=
  a*u^(-r)*d^(-T.β)*(u/d)^σ + exp (-(x/4))

theorem Radii.last (h : Radii T u d σ) : 0 < d := h.pos.trans_le h.room

theorem Radii.small (h : Radii T u d σ) : σ ≤ 1/8 := h.gain.trans T.E.test.small

theorem Radii.ratio_le (h : Radii T u d σ) : (u/d)^σ ≤ 1 :=
  rpow_le_one (div_nonneg h.pos.le h.last.le) ((div_le_one h.last).mpr h.room) h.rate.le

theorem Radii.lower (h : Radii T u d σ) : 1 ≤ d^(-T.β) := by
  have hp : 0 < T.β := lt_trans (by norm_num) T.power.1
  rw [rpow_neg h.last.le,one_le_inv₀ (rpow_pos_of_pos h.last _)]
  exact rpow_le_one h.last.le h.stop hp.le

theorem Radii.factor (h : Radii T u d σ) (hp : σ ≤ p) : u^p ≤ (u/d)^σ :=
  (rpow_le_rpow_of_exponent_ge h.pos (h.room.trans h.stop) hp).trans
    (rpow_le_rpow h.pos.le (le_div_self h.pos.le h.last h.stop) h.rate.le)

theorem Radii.base (h : Radii T u d σ) (ha : 0 ≤ a) :
    a*u^(-r)*(u/d)^σ ≤ power T a r x u d σ := by
  have hu := h.pos
  have hd := h.last
  exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h.lower)
    (by positivity)).trans (le_add_of_nonneg_right (exp_pos _).le)

theorem Radii.shift (h : Radii T u d σ) (hs : ρ ≤ u^2) :
    (T.margin*u)^(3/2:ℝ) + ρ/(T.margin*u)*(T.margin*u)^(-(3/4:ℝ)) ≤
      (T.margin^(3/2:ℝ)+1)*(u/d)^σ := by
  have hu := h.pos
  have ht : 0 < T.margin := by linarith only [T.margin_ge]
  have hl : u ≤ T.margin*u := by linarith only [T.margin_mul hu.le,hu]
  rw [mul_rpow ht.le hu.le,add_mul,one_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left
    (h.factor (by linarith only [h.small])) (by positivity)) ?_
  have hb : ρ/(T.margin*u) ≤ u := (div_le_iff₀ (mul_pos ht hu)).mpr
    (hs.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left hl hu.le))
  calc
    _ ≤ u*u^(-(3/4:ℝ)) := mul_le_mul hb
      (rpow_le_rpow_of_nonpos hu hl (by norm_num)) (by positivity) hu.le
    _ = u^(1/4:ℝ) := by
      conv_lhs => lhs; rw [← rpow_one u]
      rw [← rpow_add hu]
      norm_num
    _ ≤ _ := h.factor (by linarith only [h.small])

theorem Radii.noise (h : Radii T u d σ) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    exp (-x)*(u/d)^σ ≤ power T a r x u d σ := by
  have hu := h.pos
  have hd := h.last
  exact ((mul_le_of_le_one_right (exp_pos _).le h.ratio_le).trans
    (exp_le_exp.mpr (by linarith only [hx] : -x ≤ -(x/4)))).trans
      (le_add_of_nonneg_left (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Short
end
