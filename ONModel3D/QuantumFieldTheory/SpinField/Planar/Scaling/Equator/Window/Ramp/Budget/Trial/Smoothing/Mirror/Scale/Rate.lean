module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Scale.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The first harmonic permits rotation once the ratio of radii is large.
The second harmonic then controls the cost of rotation at each end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Scale

open MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian.Threshold (axial axial_pos betaChi_pos)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Plan.Scale (State Growth leg leg_pos leg_sq)
open Relay (tau harmonic_tau FirstRate SecondRate)

variable {ν : State} {α C K H : ℝ} {j R d : ℕ} {x : Site}

private theorem ratio (a : Growth ν α C)
    (hj : C * (2*K)^2 ≤ (j:ℝ)) (hr : 1 ≤ R) (hl : R ≤ d) (hd : j*R ≤ d) :
    2*K * leg ν d ≤ leg ν R := by
  have hu : 0 < (R:ℝ) := Nat.cast_pos.mpr hr
  have he := Real.rpow_le_rpow_of_exponent_le ((one_le_div hu).mpr (Nat.cast_le.mpr hl))
    (show (1:ℝ) ≤ 1+α by linarith only [a.pos])
  rw [Real.rpow_one] at he
  have hh : (j:ℝ) ≤ (d:ℝ)/R := by
    rw [le_div_iff₀ hu]
    exact_mod_cast hd
  have ht := (le_of_mul_le_mul_left
    (hj.trans (hh.trans (he.trans (a.magnetic R d hr hl)))) a.constant_pos)
  apply le_of_sq_le_sq _ (leg_pos a.free R).le
  rw [mul_pow,leg_sq a.free,leg_sq a.free]
  exact (le_div_iff₀ (axial_pos a.free d)).mp ht

theorem small (a : Growth ν α C)
    (hj : C * (2*K)^2 ≤ (j:ℝ)) (hr : 1 ≤ R) (hl : R ≤ d) (hd : j*R ≤ d)
    (h : FirstRate ν x R d K) : tau (move x (box R)) (move x (box d)) 1 ≤ 1/8 := by
  have hp : K * leg ν d / leg ν R ≤ 1/2 := by
    rw [div_le_iff₀ (leg_pos a.free R)]
    linarith only [ratio a hj hr hl hd]
  linarith only [LE.le.trans h hp]

theorem second (ν : State) (hl : R ≤ d)
    (h : tau (move x (box R)) (move x (box d)) 1 ≤ 1/8) :
    0 ≤ tau (move x (box R)) (move x (box d)) 2 ∧
    tau (move x (box R)) (move x (box d)) 2 ≤ 1/64 := by
  have hs := Relay.cube_inside x hl
  rw [← harmonic_tau ν hs] at h
  rw [← harmonic_tau ν hs]
  exact ⟨Relay.Angle.harmonic_nonneg betaChi_pos.le ν hs 2,
    (Relay.Angle.second_le betaChi_pos.le ν hs).trans
      ((pow_le_pow_left₀ (Relay.Angle.harmonic_nonneg betaChi_pos.le ν hs 1) h 2).trans
        (by norm_num))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Scale
end
