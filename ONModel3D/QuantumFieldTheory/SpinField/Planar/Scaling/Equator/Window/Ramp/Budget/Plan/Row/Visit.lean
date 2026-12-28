module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row.Past
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.White
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The trial uses its own larger interior box for the mean estimate.
Every earlier magnetic window has a different occurrence number. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row

open Finset Scale
open NonGaussian.Threshold (axial axial_pos)
open Trial.Magnetic (Tag)

variable {ν : State} {R : ℕ} {N : ℝ} {t : Grid ν R N}
    {W : Finset Site} (q : t.Visit W)

theorem fresh : q.trial ∉ q.interior := by
  intro h
  obtain ⟨a,ha,_,he⟩ := t.mem_record.mp (q.recorded h)
  exact (mem_filter.mp ha).2.1 (t.tag_index he).1

theorem long : 1 ≤ t.length q.i / 16 := by
  have h := q.trial_long
  have h₀ := radius_pos t.resolution.inner t.size.one (Grid.Past.height_nonneg t q.i)
  omega

theorem axial_trial :
    axial ν (t.length q.i / 16) ≤ t.C^2 * 32^2 * axial ν (t.length q.i) := by
  have hs := long q
  have hh := Nat.div_le_self (t.length q.i) 16
  have hl : (0:ℝ) < (t.length q.i / 16 : ℕ) := Nat.cast_pos.mpr hs
  have hu : (t.length q.i:ℝ) / (t.length q.i / 16 : ℕ) ≤ 32 :=
    (div_le_iff₀ hl).mpr (by exact_mod_cast (show t.length q.i ≤ 32*(t.length q.i/16) by omega))
  have hone := (one_le_div hl).mpr (Nat.cast_le.mpr hh)
  rw [← div_le_iff₀ (axial_pos t.resolution.growth.free _)]
  refine (t.resolution.growth.magnetic_upper hs hh).trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le hone
      (by linarith only [t.stop.pos] : 3/2-2*t.α ≤ 2)).trans ?_) (sq_nonneg _))
  rw [Real.rpow_two]
  exact pow_le_pow_left₀ (zero_le_one.trans hone) hu 2

theorem strength (t : Grid ν R N) (i : ℕ) :
    t.strength i ^ 2 * axial ν (t.length i) = N^(-(sigma t.α (step t.J)/2)) := by
  rw [Grid.strength,trialWeight,div_pow,leg_sq t.resolution.growth.free]
  change _ / axial ν (t.length i) * _ = _
  rw [div_mul_cancel₀ _ (axial_pos t.resolution.growth.free _).ne',Scale.omega,
    ← Real.rpow_mul_natCast t.size.base.le]
  push_cast
  ring_nf

theorem trial_mean (E : ℝ) :
    selected ν E (t.reopen q.i) (t.length q.i / 16) q.trial q.trial ^ 2 ≤
      E^2 * t.C * (t.C^2 * 32^2) * N^(-(sigma t.α (step t.J)/2)) := by
  have hc := t.resolution.growth.constant_pos
  rw [selected,ite_eq_left rfl]
  refine (mean_square t.resolution.growth E (long q) q.trial).trans ?_
  rw [← strength t q.i]
  change E^2 * t.C * (t.strength q.i ^ 2 * _) ≤ _
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (axial_trial q)
    (sq_nonneg _)) (by positivity : 0 ≤ E^2*t.C)).trans_eq (by ring)

theorem old_mean (E : ℝ) :
    (∑ j ∈ q.interior, selected ν E (t.reopen q.i) (t.length q.i / 16) q.trial j ^ 2) ≤
      E^2 * t.C * ∑ a ∈ t.past q.ω q.z q.i q.b, t.strength (q.z a).val ^ 2 *
        axial ν (t.reopen q.i) := by
  have hc := t.resolution.growth.constant_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weight q.recorded _)
    (by positivity : 0 ≤ E^2*t.C))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [selected,ite_eq_right (show j ≠ q.trial from fun he => fresh q (he ▸ hj))]
  exact mean_square t.resolution.growth E (t.reopen_pos q.space _) j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row
