module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.ErrorMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Compare both even-moment prices to the ratio of the two charges
at the same temperature. The square of the radius ratio fits by the
two row inequalities with their exponent margins discarded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Kernel

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Window.Ramp.Budget Equator.Window.Ramp.Budget.Trial
open Plan.Scale (State leg)
open NonGaussian.Threshold (axial)
open NonGaussian.Qualification (amplitude)
open Relay (cost factor)
open Wired (leg_pos leg_sq)


variable {l d : ℕ} {β : Length.Band} {α C : ℝ}

theorem cost_pos (β : Length.Band) (l d : ℕ) :
    0 < cost (XY.freeState β) l d := by
  have h := Length.Return.Active.band β
  exact mul_pos (pow_pos (div_pos (h.amplitude_pos _) (h.amplitude_pos _)) _)
    (div_pos (h.axial_pos _) (h.axial_pos _))

theorem cost_scale (h : Power.Row (XY.freeState β) α C d) (hl : 1 ≤ l) (hd : l ≤ d) :
    ((l:ℝ)/d)^2 ≤ C^3 * cost (XY.freeState β) l d := by
  let ν := XY.freeState β
  have hC := zero_lt_one.trans_le h.constant
  have hl' : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (hl.trans hd)
  have h₁ : 1 ≤ (d:ℝ)/l := (one_le_div hl').mpr (Nat.cast_le.mpr hd)
  have h₂ : (d:ℝ)/l ≤ C * (axial ν l / axial ν d) := by
    refine le_trans ?_ (h.magnetic l d hl hd le_rfl)
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le h₁ (show (1:ℝ) ≤ 1+α from le_add_of_nonneg_right h.pos.le)
  have h₃ : amplitude ν l / amplitude ν d ≤ C * ((d:ℝ)/l) ^ (3/2:ℝ) :=
    (h.harmonic l d hl hd le_rfl).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h₁ (sub_le_self _ h.pos.le)) hC.le)
  have h₄ := div_pos (h.free.amplitude_pos l) (h.free.amplitude_pos d)
  have hu := pow_le_pow_left₀ h₄.le h₃ 2
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity : 0 ≤ (d:ℝ)/l),
    show (3:ℝ)/2 * ((2:ℕ):ℝ) = (3:ℕ) by norm_num,Real.rpow_natCast] at hu
  let r := (amplitude ν d / amplitude ν l)^2
  have he : 1 ≤ C^2 * ((d:ℝ)/l)^3 * r := by
    have he := mul_le_mul_of_nonneg_right hu
      (show 0 ≤ r from sq_nonneg _)
    refine le_trans (le_of_eq ?_) he
    simp only [r,← mul_pow]
    rw [div_mul_div_cancel₀ (h.free.amplitude_pos d).ne',div_self (h.free.amplitude_pos l).ne',
      one_pow]
  calc
    _ ≤ (C^2 * ((d:ℝ)/l)^3 * r) * ((l:ℝ)/d)^2 :=
      le_mul_of_one_le_left (sq_nonneg _) he
    _ = C^2 * r * ((d:ℝ)/l) := by field_simp
    _ ≤ C^2 * r * (C * (axial ν l / axial ν d)) :=
      mul_le_mul_of_nonneg_left h₂ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = _ := by unfold cost r ν; ring

variable {t w B H K : ℝ}

theorem cross_cost (β : Length.Band)
    (ht : 0 < t) (hk : 0 ≤ K) (hb : 0 ≤ B)
    (hl : leg (XY.freeState β) d / leg (XY.freeState β) l ≤ H * t)
    (hu : w ≤ K * (amplitude (XY.freeState β) d / amplitude (XY.freeState β) l)) :
    w / t ^ 2 * (B * (amplitude (XY.freeState β) d / amplitude (XY.freeState β) l)) ≤
      K * H ^ 2 * B * cost (XY.freeState β) l d := by
  have hv := leg_pos β l
  have hd := leg_pos β d
  have hp := div_pos ((Length.Return.Active.band β).amplitude_pos d) ((Length.Return.Active.band β).amplitude_pos l)
  have he : 1 / t ≤ H * leg (XY.freeState β) l / leg (XY.freeState β) d := by
    rw [div_le_div_iff₀ ht hd]
    rw [div_le_iff₀ hv] at hl
    linarith only [hl]
  let r := amplitude (XY.freeState β) d / amplitude (XY.freeState β) l
  calc
    _ = w * (B * r) * (1 / t) ^ 2 := by unfold r; ring
    _ ≤ K * r * (B * r) * (H * leg (XY.freeState β) l / leg (XY.freeState β) d) ^ 2 := by
      have hr : 0 < r := hp
      exact mul_le_mul (mul_le_mul_of_nonneg_right hu (by positivity))
        (pow_le_pow_left₀ (by positivity) he 2) (sq_nonneg _) (by positivity)
    _ = _ := by
      rw [div_pow, mul_pow, leg_sq β, leg_sq β]
      unfold cost r
      ring

theorem high_cost (β : Length.Band)
    (hd : l ≤ d) (hw : 0 ≤ w)
    (hu : w ≤ K * (amplitude (XY.freeState β) d / amplitude (XY.freeState β) l)) :
    w ^ 2 ≤ K ^ 2 * cost (XY.freeState β) l d := by
  refine (pow_le_pow_left₀ hw hu 2).trans ?_
  rw [mul_pow, cost, ← mul_assoc]
  exact le_mul_of_one_le_right (by positivity)
    ((one_le_div ((Length.Return.Active.band β).axial_pos d)).mpr ((Length.Return.Active.band β).regular.axial_antitone hd))

theorem total_cost (β : Length.Band)
    (hd : l ≤ d) (ht : 0 < t) (hw : 0 ≤ w) (hk : 0 ≤ K) (hb : 0 ≤ B)
    (hl : leg (XY.freeState β) d / leg (XY.freeState β) l ≤ H * t)
    (hu : w ≤ K * (amplitude (XY.freeState β) d / amplitude (XY.freeState β) l)) (A : ℝ) :
    3 * 24 * (A * cost (XY.freeState β) l d) + 3 * (48 * (w / t ^ 2)) * (B * (amplitude (XY.freeState β) d / amplitude (XY.freeState β) l)) +
      3 * (480 * w ^ 2) ≤ factor A B H K * cost (XY.freeState β) l d := by
  unfold factor
  linarith only [cross_cost β ht hk hb hl hu, high_cost β hd hw hu]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Kernel
end
