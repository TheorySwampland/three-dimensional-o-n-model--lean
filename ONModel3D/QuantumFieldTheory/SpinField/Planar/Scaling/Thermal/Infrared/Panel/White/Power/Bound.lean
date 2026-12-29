module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Cell.Containment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Probe.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bounds uniform over the active levels, in the lattice units of
the grid. The moment estimate only requires eight outer radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Equator.Window.Ramp.Budget Equator.Window.Ramp.Budget.Plan.Scale
open NonGaussian.Threshold (axial)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {i : ℕ}

def θ := omega t.α (Plan.Scale.step t.J) N

theorem theta_pos : 0 < t.θ := omega_pos t.size.base _ _

theorem start (i : ℕ) : 1 ≤ radius t.r N (t.height i) ∧
    radius t.r N (t.height i) ≤ t.length i :=
  ⟨radius_pos t.resolution.inner t.size.one (t.height_nonneg i),
    radius_mono _ t.size.one (le_add_of_nonneg_right t.resolution.reserve.le)⟩

theorem finish (hi : i < t.f) : t.height i + Plan.Scale.step t.J ≤ 1 :=
  (t.stop.active hi).2.trans t.stop.unit

theorem outer_bound (hi : i < t.f) : 8 * t.outerRadius i ≤ R := by
  have hh : 0 ≤ t.height i + Plan.Scale.step t.J - t.σ := by
    unfold σ
    linarith only [t.height_nonneg i, t.resolution.reserve, t.resolution.narrow]
  have h := (radius_bound t.resolution.inner t.size.one hh).2
  have hN : 8 ≤ N^t.σ := by
    have he : 8 ≤ 16464 * (t.J:ℝ) := by
      have hu : 1 ≤ (t.J:ℝ) := by exact_mod_cast t.stop.positive.trans_le t.stop.index
      linarith only [hu]
    exact he.trans (t.clearance.trans (Real.rpow_le_rpow_of_exponent_le t.size.one
      (by unfold σ; linarith only [t.resolution.reserve])))
  have hh' := Real.rpow_le_rpow_of_exponent_le t.size.one (t.finish hi)
  rw [Real.rpow_one] at hh'
  have hs := mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg (α := ℝ) (t.outerRadius i))
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_ofNat,t.size.exact_radius]
  refine hs.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans ?_)
  rw [mul_left_comm,← Real.rpow_add t.size.base,show t.σ + (t.height i + Plan.Scale.step t.J - t.σ) = t.height i + Plan.Scale.step t.J by ring]
  exact mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg _)

theorem separated {T : ℕ} (ht : (T:ℝ) ≤ N^t.σ) (i : ℕ) :
    T*t.length i ≤ t.outerRadius i := by
  have h : t.height i + t.σ + t.σ ≤ t.height i + Plan.Scale.step t.J - t.σ := by
    unfold σ
    linarith only [t.resolution.reserve,t.resolution.narrow]
  have hn := Real.rpow_le_rpow_of_exponent_le t.size.one h
  rw [Real.rpow_add t.size.base] at hn
  have hl : (t.length i:ℝ) ≤ t.r * N^(t.height i + t.σ) :=
    (radius_bound t.resolution.inner t.size.one
      (add_nonneg (t.height_nonneg i) t.resolution.reserve.le)).2
  apply Nat.le_floor
  rw [Nat.cast_mul,mul_comm]
  refine (mul_le_mul hl ht (Nat.cast_nonneg _) (by have := t.size.base; positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)

theorem half (hi : i < t.f) : t.continuation i ∈ Set.Ioc (0:ℝ) (1/2) := by
  refine ⟨keep_pos t.size.base ..,
    (t.stop.keep_bound t.size.one (t.height_nonneg i) (t.finish hi)).2.trans ?_⟩
  rw [Real.rpow_neg t.size.base.le,← one_div]
  exact one_div_le_one_div_of_le zero_lt_two
    (t.resolution.two.trans (Real.rpow_le_rpow_of_exponent_le t.size.one
      (by linarith only [t.resolution.narrow,t.resolution.reserve])))

theorem signal_le {A : ℝ} (hi : i < t.f) (h : A^2 * t.θ ≤ 1) :
    A * leg ν (t.length i) ≤ t.θ * leg ν (radius t.r N (t.height i)) := by
  let s := radius t.r N (t.height i)
  have h₀ := Probe.leg_pos t.resolution.growth.free s
  have ht := t.theta_pos
  have he : axial ν (t.length i) / axial ν s / t.θ^2 ≤ t.θ :=
    t.resolution.leg_bound (t.height_nonneg i) (t.finish hi)
  rw [← Probe.leg_sq t.resolution.growth.free,← Probe.leg_sq t.resolution.growth.free,
    div_le_iff₀ (sq_pos_of_pos ht),div_le_iff₀ (sq_pos_of_pos h₀)] at he
  apply le_of_sq_le_sq _ (mul_pos ht h₀).le
  rw [mul_pow,mul_pow]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg A)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) h) (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end
