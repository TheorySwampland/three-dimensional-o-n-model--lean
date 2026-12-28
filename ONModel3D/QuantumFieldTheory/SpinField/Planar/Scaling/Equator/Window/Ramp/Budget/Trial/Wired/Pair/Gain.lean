module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Probe
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # The second harmonic relative to the square of the first

A probe in the full reference state supplies the lower bound for
the first harmonic, with the same center at all pairs of radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair

open MeasureTheory Finset StatisticalMechanics
open StatisticalMechanics.PhaseDiagram Filter
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos axial axial_pos)
open NonGaussian.Qualification (amplitude amplitude_pos)
open NonGaussian.Bridge (freeGraph response)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot root fixed)
open Thermal.Length.Weak (left mem_left sample)
open Thermal.Length.Arrival (four)
open Thermal.Exclusion.Wall.Response.Vector (outside outside_iff)
open Plan.Scale

open Relay (harmonic tau harmonic_tau cube_inside)
open NonGaussian.Threshold (axial_antitone)

variable {ν : State} {α C H : ℝ} {s d : ℕ}

theorem first_lower (h : Growth ν α C) (o : Site) (hs : 1 ≤ s) (hd : s ≤ d) :
    leg ν d / leg ν s ≤ 16384 * C^2 * tau (move o (box s)) (move o (box d)) 1 := by
  rw [← harmonic_tau ν (cube_inside o hd)]
  rcases le_or_gt (harmonic betaChi ν (move o (box d)) (move o (box s)) 1) (1/8) with ht|ht
  · exact Relay.first_lower h hs hd (Relay.FreeReference.full h.free _) ht
  have hc : 1 ≤ C^2 := one_le_pow₀ h.constant
  have h₀ : leg ν d ≤ leg ν s := Real.sqrt_le_sqrt (axial_antitone h.free hd)
  apply ((div_le_one (leg_pos h.free _)).mpr h₀).trans
  exact le_trans (by norm_num : (1:ℝ) ≤ 16384 * 1 * (1/8))
    (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num)) ht.le
      (by norm_num) (by positivity))

theorem first_pos (h : Growth ν α C) (o : Site) (hs : 1 ≤ s) (hd : s ≤ d) :
    0 < tau (move o (box s)) (move o (box d)) 1 :=
  pos_of_mul_pos_right ((div_pos (leg_pos h.free _) (leg_pos h.free _)).trans_le
    (first_lower h o hs hd)) (by positivity)

theorem charge_gain (h : Growth ν α C) (hs : 1 ≤ s) (hd : s ≤ d) :
    ((d:ℝ)/s)^α * (amplitude ν d / amplitude ν s) ≤
    C * (leg ν d / leg ν s)^2 := by
  have h₁ := axial_pos h.free s
  have h₂ := axial_pos h.free d
  have h₃ := amplitude_pos h.free s
  have h₄ := amplitude_pos h.free d
  have hg := h.gain s d hs hd
  rw [relative_ratio] at hg
  rw [div_pow,leg_sq h.free,leg_sq h.free]
  field_simp at hg ⊢
  linarith only [hg]

theorem gain_of_rate (h : Growth ν α C) (hH : 0 < H) (o : Site)
    (hs : 1 ≤ s) (hd : s ≤ d) (hr : Relay.SecondRate ν o s d H) :
    ((d:ℝ)/s)^α * tau (move o (box s)) (move o (box d)) 2 ≤
      H * C * (16384 * C^2)^2 * (tau (move o (box s)) (move o (box d)) 1)^2 := by
  have hc := h.constant_pos
  have h₁ := div_pos (leg_pos h.free d) (leg_pos h.free s)
  have h₂ := pow_le_pow_left₀ h₁.le (first_lower h o hs hd) 2
  unfold Relay.SecondRate at hr
  have hp := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ ((d:ℝ)/s)^α)
  rw [mul_left_comm _ H] at hp
  refine hp.trans ((mul_le_mul_of_nonneg_left ((charge_gain h hs hd).trans
    (mul_le_mul_of_nonneg_left h₂ hc.le)) hH.le).trans_eq ?_)
  rw [mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair
end
