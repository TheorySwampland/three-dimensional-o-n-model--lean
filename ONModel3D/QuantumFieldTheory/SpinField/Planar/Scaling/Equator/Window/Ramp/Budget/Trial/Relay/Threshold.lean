module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Response
import Mathlib.Tactic.Linarith

/-! A single numerical threshold for the offset trial, the uniform
bound on the linear model and the two comparison probabilities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open Filter
open NonGaussian.Threshold (axial)
open Plan.Scale

variable {ν : State} {α C K N h x : ℝ} {r : ℕ}

/-- The same threshold used to promote the response probabilities also
pays for the small amplitude in the clipped coefficient. -/
def TrialThreshold (α C K N h : ℝ) :=
  ResponseThreshold α h ((K / (128 * C)⁻¹) ^ 2) 4 N

theorem eventually_trial (ha : 0 < α) (hh : 0 < h) (C K : ℝ) :
    ∀ᶠ N : ℝ in atTop, TrialThreshold α C K N h :=
  eventually_threshold ha hh _ _

theorem trial_ratio (t : Level ν α C N h r x) :
    leg ν (wallRadius r N α h x) / leg ν (trialRadius r N α h x) ≤
      N ^ (-sigma α h / 4) := by
  have hy := t.start.trans t.order.1.le
  have hb := (t.increment hy t.order.2.1.le).magnetic
  have he : Q ν r N (x + sigma α h) - Q ν r N (x + h - sigma α h) ≤
      (-sigma α h / 4) * (2 : ℝ) := by
    linarith only [hb, t.reserve, t.narrow,
      mul_nonneg t.growth.pos.le (sub_nonneg.mpr t.order.2.1.le)]
  apply le_of_sq_le_sq _ (Real.rpow_nonneg t.pos.le _)
  rw [div_pow, leg_sq t.growth.free, leg_sq t.growth.free, wallRadius, trialRadius,
    ← Q_power t.growth.free t.large, ← Real.rpow_mul_natCast t.pos.le, Nat.cast_two]
  exact Real.rpow_le_rpow_of_exponent_le t.large.le he

theorem TrialThreshold.cutoff (u : TrialThreshold α C K N h)
    (t : Level ν α C N h r x) (hK : 1 ≤ K) :
    2097152 * K * C ^ 2 * omega α h N ≤ 1 := by
  have ht := u.trial
  rw [div_inv_eq_mul] at ht
  rw [omega, neg_div, Real.rpow_neg t.pos.le, ← div_eq_mul_inv, div_le_one
    (Real.rpow_pos_of_pos t.pos _)]
  apply le_trans _ ht
  have hp := mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ K * C ^ 2)
  linarith only [hp, show 0 ≤ K ^ 2 * C ^ 2 by positivity]

theorem TrialThreshold.bound (u : TrialThreshold α C K N h)
    (t : Level ν α C N h r x) (hK : 1 ≤ K) :
    K * leg ν (wallRadius r N α h x) / leg ν (trialRadius r N α h x) ≤ (1 : ℝ) / 4 := by
  rw [mul_div_assoc]
  have hk := zero_le_one.trans hK
  refine (mul_le_mul_of_nonneg_left (trial_ratio t) hk).trans ?_
  have hw := u.cutoff t hK
  have hf := mul_le_mul_of_nonneg_left (one_le_pow₀ t.growth.constant (n := 2))
    (show 0 ≤ K * omega α h N from mul_nonneg hk (omega_pos t.pos α h).le)
  change K * omega α h N ≤ _
  linarith only [hw, hf]

/-- The cutoff for the squared error after removing old observations.
Its exponent leaves room to obtain the good input set by a moment bound. -/
def limit (ν : State) (α N h : ℝ) (r : ℕ) (x : ℝ) :=
  keep α h (Q ν r N) (D ν r N) N x * N ^ (-(epsilon α * h) / 4)

theorem limit_pos (t : Level ν α C N h r x) : 0 < limit ν α N h r x :=
  mul_pos (keep_pos t.pos ..) (Real.rpow_pos_of_pos t.pos _)

theorem variation_le (t : Level ν α C N h r x) :
    N ^ (-(margin α / 8)) ≤ limit ν α N h r x := by
  have hu := mul_pos (epsilon_pos t.growth.pos) t.width
  exact t.variation.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le t.large.le (by linarith only [hu]))
    (keep_pos t.pos ..).le)

theorem TrialThreshold.restore (u : TrialThreshold α C K N h)
    (t : Level ν α C N h r x) {B c : ℝ}
    (hb : (B / c) ^ 2 ≤ (K / (128 * C)⁻¹) ^ 2 * N ^ (-sigma α h / 4)) :
    let V := N ^ (-(margin α / 8))
    let E := limit ν α N h r x
    128 * (B / c) ^ 2 ≤ 1 - keep α h (Q ν r N) (D ν r N) N x ∧
    100 * (2 * (V + E)) + 128 * (B / c) ^ 2 * (Real.sqrt (2 * (V + E))) ^ 2 ≤
      keep α h (Q ν r N) (D ν r N) N x := by
  intro V E
  have hv : V ≤ E := variation_le t
  have h₀ : 0 ≤ V := Real.rpow_nonneg t.pos.le _
  have he : 2 * (V + E) ≤ 4 * keep α h (Q ν r N) (D ν r N) N x * N ^ (-(epsilon α * h) / 4) := by
    rw [mul_assoc]
    change _ ≤ 4 * E
    linarith only [hv]
  exact t.promote u hb he (by
    rw [Real.sq_sqrt (by linarith only [hv, h₀])]
    exact he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
