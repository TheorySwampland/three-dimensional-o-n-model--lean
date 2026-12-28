module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Rate
import Mathlib.Tactic.Linarith

/-! The intermediate collar uses one fixed expansion, chosen before
the level and rounded only once. The threshold already present in
the coefficient comparison makes room for the entire auxiliary box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar

open MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (axial axial_pos betaChi_pos)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Plan.Scale

variable {ν μ η : State} {o : Site} {α C K N h x A B H : ℝ} {l d q r p : ℕ}

def expansion (C K : ℝ) := ⌈4 * C * K ^ 2⌉₊

theorem expansion_le (C K : ℝ) : 4 * C * K ^ 2 ≤ expansion C K := Nat.le_ceil _

theorem expansion_pos (hc : 1 ≤ C) (hk : 1 ≤ K) : 1 ≤ expansion C K := by
  apply Nat.one_le_cast (α := ℝ) |>.mp
  exact le_trans (one_le_mul_of_one_le_of_one_le
    (by linarith only [hc] : 1 ≤ 4 * C) (one_le_pow₀ hk)) (expansion_le C K)

theorem size (t : Level ν α C N h r x) (u : TrialThreshold α C (4 * C * K) N h)
    (hk : 1 ≤ K) :
    128 * ((expansion C K : ℝ) + 1) ≤ N ^ sigma α h := by
  have hc := t.growth.constant
  have h₁ : 1 ≤ C * K ^ 2 := one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hk)
  have h₂ := mul_le_mul_of_nonneg_right (one_le_pow₀ hc (n := 3)) (zero_le_one.trans h₁)
  have h₃ : (expansion C K : ℝ) < 4 * C * K ^ 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h₄ := u.trial
  rw [div_inv_eq_mul] at h₄
  refine le_trans (le_trans ?_ h₄) (Real.rpow_le_rpow_of_exponent_le t.large.le
    (by linarith only [t.reserve]))
  linarith only [h₁, h₂, h₃]

theorem fit (t : Level ν α C N h r x)
    (hq : ((q : ℝ) + 1) ≤ N ^ sigma α h) :
    q * trialRadius r N α h x + 1 ≤ wallRadius r N α h x := by
  have hx := t.start.trans t.order.1.le
  have hl : 1 ≤ trialRadius r N α h x := radius_pos t.inner t.large.le hx
  refine le_trans (b := (q + 1) * trialRadius r N α h x)
    (by rw [add_mul, one_mul]; exact Nat.add_le_add_left hl _) ?_
  apply Nat.le_floor
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm]
  refine (mul_le_mul (radius_bound t.inner t.large.le hx).2 hq
    (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg t.pos.le _))).trans ?_
  rw [mul_assoc, ← Real.rpow_add t.pos]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le t.large.le
    (by linarith only [t.narrow, t.reserve])) (Nat.cast_nonneg _)

theorem fit_expansion (t : Level ν α C N h r x) (u : TrialThreshold α C (4 * C * K) N h)
    (hk : 1 ≤ K) :
    expansion C K * trialRadius r N α h x + 1 ≤ wallRadius r N α h x :=
  fit t ((le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 128)).trans
    (size t u hk))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar
end
