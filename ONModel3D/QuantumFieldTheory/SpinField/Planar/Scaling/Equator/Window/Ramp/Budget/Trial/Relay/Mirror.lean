module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Mirror.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! From the finite covariance comparison to the full-state sum
of mirror norms, uniformly in the number of test functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Mirror

open MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Qualification (amplitude)
open Stress.Fixed
open Plan.Scale (State Growth)
open Smoothing.Spacing (Family Mirrors)

variable {ν : State} {α C B : ℝ} {k r d h : ℕ} {x : Site} {ι : Type} [Fintype ι]
    {X Y : ι → Observable}
open NonGaussian.Qualification (amplitude_pos)
open Shell (mirror)

theorem half (a : Growth ν α C) (hh : 2 ≤ h) :
    amplitude ν (h / 2) ≤ (9 * C) * amplitude ν h := by
  have hk : 1 ≤ h / 2 := by omega
  have hr : 0 < ((h / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr hk
  have hs : h / 2 ≤ h := Nat.div_le_self _ _
  have hlo := (one_le_div hr).mpr (Nat.cast_le.mpr hs)
  have hhi : (h : ℝ) / (↑(h / 2 : ℕ) : ℝ) ≤ 3 := by
    rw [div_le_iff₀ hr]
    exact_mod_cast (show h ≤ 3 * (h / 2) by omega)
  rw [← div_le_iff₀ (amplitude_pos a.free h)]
  refine (a.harmonic _ h hk hs).trans ?_
  have he := Real.rpow_le_rpow_of_exponent_le hlo
    (show 3 / 2 - α ≤ (2 : ℝ) by linarith only [a.pos])
  rw [Real.rpow_two] at he
  exact (mul_le_mul_of_nonneg_left
    (he.trans (pow_le_pow_left₀ (zero_le_one.trans hlo) hhi 2))
    a.constant_pos.le).trans_eq (by ring)

theorem mirrors (a : Growth ν α C)
    (hf : ∃ k : ℕ, ∃ B : ℝ, 1 ≤ k ∧ 1 ≤ B ∧ Finite ν k B) :
    ∃ k : ℕ, ∃ B : ℝ, 1 ≤ k ∧ 1 ≤ B ∧ Mirrors ν k B := by
  obtain ⟨k,B,hk,hB,hu⟩ := hf
  have hC : 1 ≤ 9 * C := by linarith only [a.constant]
  refine ⟨2 * k, B * (9 * C), by omega, one_le_mul_of_one_le_of_one_le hB hC, ?_⟩
  intro r h hr hh ι _ X hX
  have hh' : 2 ≤ h :=
    (Nat.le_mul_of_pos_right 2 hk).trans ((Nat.le_mul_of_pos_right _ hr).trans hh)
  refine (hu.reflected a.free hr hh hX).trans ?_
  rw [mul_assoc B, ← mul_div_assoc (9 * C)]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (half a hh')
    (amplitude_pos a.free r).le) (zero_le_one.trans hB)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Mirror
end
