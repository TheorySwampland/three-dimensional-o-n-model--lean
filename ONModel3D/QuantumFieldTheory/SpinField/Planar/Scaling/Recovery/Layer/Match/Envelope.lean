module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Rate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Normalize the fine readings at the coarse magnetic scale.
A quadratic upper power on the axis ratio suffices for the near
pairs. Far pairs additionally gain a strict power from the second
charge. All parameters here are finite radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match

open Scaling.Equator.Window.Ramp.Budget.Trial.Relay
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open NonGaussian.Threshold (axial axial_pos)

def scale (ν : State) (l b : ℕ) (M : ℝ) := M * (axial ν l / axial ν (b*l))

def nearCost (M C P K : ℝ) := M*C^2*(12*P*C^2 + 2*K^2)

def farCost (M C P : ℝ) := 6*P*M*C^4

def saving (α : ℝ) (b t : ℕ) := ((b:ℝ)/t)^2 / ((t:ℝ)^α)^2

variable {ν : State} {α C M P K : ℝ} {l b u : ℕ} (a : Growth ν α C)
include a

theorem scale_nonneg (hM : 0 ≤ M) : 0 ≤ scale ν l b M :=
  mul_nonneg hM (div_pos (axial_pos a.free _) (axial_pos a.free _)).le

theorem scale_bound (hM : 0 ≤ M) (hl : 1 ≤ l) (hb : 1 ≤ b) :
    scale ν l b M ≤ M * C^2 * (b:ℝ)^2 := by
  have hl' : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have h := axial_ratio a hl (show l ≤ b*l from Nat.le_mul_of_pos_left _ hb)
  rw [Nat.cast_mul,mul_div_cancel_right₀ _ hl'.ne'] at h
  exact (mul_le_mul_of_nonneg_left h hM).trans_eq (mul_assoc ..).symm

theorem scaled_axis (hM : 0 ≤ M) (hl : 1 ≤ l) (hu : 1 ≤ u) (hb : u ≤ b) :
    axial ν (u*l) / axial ν l * scale ν l b M ≤ M*C^2*((b:ℝ)/u)^2 := by
  have hl' : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have h := axial_ratio a (Nat.mul_pos hu hl) (Nat.mul_le_mul_right l hb)
  rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ hl'.ne'] at h
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h hM).trans_eq (mul_assoc ..).symm)
  have ha := axial_pos a.free l
  unfold scale
  field_simp
  exact le_rfl

theorem scaled_cost (hM : 0 ≤ M) (hl : 1 ≤ l) (hu : 1 ≤ u) (hb : u ≤ b) :
    cost ν l (u*l) * scale ν l b M ≤ M*C^4*saving α b u := by
  have hl' : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have ha := cost_gain a hl (show l ≤ u*l from Nat.le_mul_of_pos_left _ hu)
  rw [Nat.cast_mul,mul_div_cancel_right₀ _ hl'.ne'] at ha
  refine (mul_le_mul_of_nonneg_right ha (scale_nonneg a hM)).trans ?_
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (scaled_axis a hM hl hu hb) (sq_nonneg _)).trans_eq
    (by rw [div_pow,saving]; ring)

theorem far_bound (hM : 0 ≤ M) (hP : 0 ≤ P) (hl : 1 ≤ l) (hu : 1 ≤ u) (hb : u ≤ b) :
    6 * (P * cost ν l (u*l)) * scale ν l b M ≤ farCost M C P * saving α b u := by
  rw [← mul_assoc,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (scaled_cost a hM hl hu hb) (by positivity : 0 ≤ 6*P)).trans_eq ?_
  unfold farCost
  ring

theorem near_bound (hM : 0 ≤ M) (hP : 0 ≤ P) (hl : 1 ≤ l) (hu : 1 ≤ u) (hb : u ≤ b) :
    12 * (P * cost ν l (u*l)) * scale ν l b M +
      2 * (scale ν l b M * (K * leg ν (u*l) / leg ν l)^2) ≤
      nearCost M C P K * ((b:ℝ)/u)^2 := by
  have hh := scaled_cost a hM hl hu hb
  have hp : 1 ≤ ((u:ℝ)^α)^2 :=
    one_le_pow₀ (Real.one_le_rpow (by exact_mod_cast hu) a.pos.le)
  have h : cost ν l (u*l) * scale ν l b M ≤ M*C^4*((b:ℝ)/u)^2 :=
    hh.trans (mul_le_mul_of_nonneg_left (div_le_self (sq_nonneg _) hp) (by positivity))
  have h' := scaled_axis a hM hl hu hb
  rw [div_pow,mul_pow,leg_sq a.free,leg_sq a.free]
  unfold nearCost
  rw [mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left h hP,mul_le_mul_of_nonneg_left h' (sq_nonneg K)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match
end
