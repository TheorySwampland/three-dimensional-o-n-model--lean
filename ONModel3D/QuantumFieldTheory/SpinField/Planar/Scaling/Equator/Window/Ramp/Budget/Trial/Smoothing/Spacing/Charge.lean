module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing.Moment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The factor at each radius pays for the loss of at most two
powers when transporting its second-charge amplitude to the
outer radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Stress.Fixed
open Stress.Fixed.Shell (mirror mirror_nonneg)
open Plan.Scale (State Growth)
open Finset

variable {ν : State} {r s b n k h l : ℕ} {B C α : ℝ} {u : Site}
    {ι : Type} [Fintype ι] {X : ι → Observable}

theorem quadratic (a : Growth ν α C) (hr : 1 ≤ r) (hn : r ≤ n) :
    (r:ℝ)^2 * amplitude ν r ≤ C * (n:ℝ)^2 * amplitude ν n := by
  have hc := a.constant_pos
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have he := (one_le_div hp).mpr (Nat.cast_le.mpr hn)
  have hl := a.harmonic r n hr hn
  have hm := (hl.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le he (by linarith only [a.pos] :
      3/2-α ≤ (2:ℝ))) hc.le))
  rw [Real.rpow_two,div_le_iff₀ (amplitude_pos a.free n)] at hm
  exact (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans_eq (by field_simp)

theorem transport (a : Growth ν α C) (hr : 1 ≤ r) (hn : r ≤ n) :
    (r:ℝ)^3 ≤ C * (n:ℝ)^3 * (amplitude ν n / amplitude ν r) := by
  rw [← mul_div_assoc,le_div_iff₀ (amplitude_pos a.free _)]
  have h := amplitude_pos a.free r
  have hc := a.constant_pos
  have hq := quadratic a hr hn
  rw [show (r:ℝ)^3 * amplitude ν r = r * (r^2 * amplitude ν r) by ring]
  exact (mul_le_mul (Nat.cast_le.mpr hn) hq (by positivity)
    (Nat.cast_nonneg _)).trans_eq (by ring)

theorem Mirrors.total (hm : Mirrors ν k B) (a : Growth ν α C) (hr : 1 ≤ r)
    (hb : 0 ≤ B) (hn : k*r ≤ n) (hx : Family ν r X) :
    (∑ j, moment ν r k n (X j)) ≤
      B * C * (n:ℝ)^3 * (amplitude ν n / amplitude ν r) := by
  unfold moment
  rw [sum_comm]
  let L := B * (C * (n:ℝ)^2 * amplitude ν n) / amplitude ν r
  refine le_trans (sum_le_sum (g := fun _ => L) fun i hi => ?_) ?_
  · have hl : i+1 ≤ n := mem_range.mp hi
    let m := max (k*r) (i+1)
    have hu : i+1 ≤ m := le_max_right _ _
    have hq := (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _) (Nat.cast_le.mpr hu) 2)
    have ha := mul_le_mul_of_nonneg_right hq (amplitude_pos a.free m).le
    rw [Nat.cast_succ] at ha
    have hf := ha.trans (quadratic a ((Nat.succ_pos i).trans_le hu) (max_le hn hl))
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (hm r m hr (le_max_left ..) X hx)
      (sq_nonneg _)).trans ?_
    unfold L
    exact le_trans (le_of_eq (by
      rw [← mul_div_assoc,← mul_div_assoc,mul_left_comm])) (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hf hb) (amplitude_pos a.free _).le)
  rw [sum_const,card_range,nsmul_eq_mul]
  unfold L
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing
end
