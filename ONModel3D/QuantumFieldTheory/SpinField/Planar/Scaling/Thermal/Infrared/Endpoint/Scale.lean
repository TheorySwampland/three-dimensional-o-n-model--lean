module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint.Axis
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The rounded radius and the thermal magnetic prefactor have matching powers at each fixed level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint

open Critical Filter MeasureTheory NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction
open scoped Topology
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open Critical.Drop (axial)
open Stress (position)
open Visible.Endpoint (centers steps steps_upper steps_limit steps_pos outerWidth)

variable {S : LatticeFamily} {P : FieldLaw 2} {b : ℕ → Length.Band}
    {a z : ℕ → Spacing} {p : ℕ → ℕ+} {Δ t : ℝ}

theorem width_top (ha : Vanishing a)
    (hp : Tendsto (fun i => (a i).val * (p i).val) atTop (𝓝 1)) : Tendsto p atTop atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  have h := (show Tendsto (fun i => (a i).val) atTop (𝓝 0) from ha).mul_const (k.val : ℝ)
  rw [zero_mul] at h
  filter_upwards [h.eventually_lt_const (half_pos zero_lt_one),
    hp.eventually_const_lt (half_lt_self zero_lt_one)] with i hi hi'
  exact Nat.cast_le.mp (le_of_mul_le_mul_left (hi.trans hi').le (a i).property)

theorem width_limit (ha : Vanishing a)
    (hp : Tendsto (fun i => (a i).val * (p i).val) atTop (𝓝 1))
    (ht : 0 < t) (n : ℕ) :
    Tendsto (fun i => (a i).val * (steps t (outerWidth (p i) n) : ℝ)) atTop
      (𝓝 ((256 : ℝ) ^ n * t)) := by
  have hq := (Visible.Endpoint.grows n).comp (width_top ha hp)
  have hw : Tendsto (fun i => (a i).val * ((outerWidth (p i) n).val : ℝ)) atTop
      (𝓝 ((256 : ℝ) ^ n)) := by
    have hv := hp.const_mul ((256 : ℝ) ^ n)
    rw [mul_one] at hv
    refine hv.congr fun i => ?_
    change _ = (a i).val * ((256 ^ n * (p i).val : ℕ) : ℝ)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  refine (hw.mul ((steps_limit ht).comp hq)).congr fun i => ?_
  let q := outerWidth (p i) n
  change (a i).val * (q.val : ℝ) * ((q.val : ℝ)⁻¹ * (steps t q : ℝ)) = _
  have hpos : 0 < (q.val : ℝ) := Nat.cast_pos.mpr q.pos
  rw [← mul_assoc, mul_inv_cancel_right₀ hpos.ne']

private theorem cancel_power {x : ℝ} (hx : 0 < x) (ht : 0 < t) (Δ : ℝ) :
    (x ^ Δ) ^ 2 * (x * t) ^ (-2 * Δ) = t ^ (-2 * Δ) := by
  rw [Real.mul_rpow hx.le ht.le, ← mul_assoc, ← Real.rpow_mul_natCast hx.le,
    ← Real.rpow_add hx]
  rw [show Δ * ((2 : ℕ) : ℝ) + -2 * Δ = 0 by push_cast; ring, Real.rpow_zero, one_mul]

theorem unit_axis (hS : IsRawField S) (h : Reheat.Realization S b a z P)
    (hs : Scales P Δ) (hp : Tendsto (fun i => (a i).val * (p i).val) atTop (𝓝 1))
    (ht : 0 < t) (n : ℕ) :
    Tendsto (fun i => (unit (z i) Δ n).val ^ 2 *
      axial (XY.freeState (b i)) (steps t (outerWidth (p i) n)))
      atTop (𝓝 (2 * t ^ (-2 * Δ))) := by
  have hx : 0 < (256 : ℝ) ^ n := by positivity
  have ha := axial_limit hS h hs (mul_pos hx ht) (width_limit h.fine hp ht n)
  have hb := (ha.const_mul ((((256 : ℝ) ^ n) ^ Δ) ^ 2)).const_mul 2
  rw [cancel_power hx ht] at hb
  refine hb.congr fun i => ?_
  rw [unit_val, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
  ring

theorem cutoff (h : Reheat.Realization S b a z P)
    (hp : Tendsto (fun i => (a i).val * (p i).val) atTop (𝓝 1))
    (ht : 0 < t) (n : ℕ) :
    ∀ᶠ i in atTop, (steps t (outerWidth (p i) n) : ℝ) * m (b i) ≤ 1 := by
  have hz := (width_limit h.fine hp ht n).mul h.mass
  rw [mul_zero] at hz
  filter_upwards [hz.eventually_le_const zero_lt_one] with i hi
  refine le_trans (le_of_eq ?_) hi
  have ha : 0 < (a i).val := (a i).property
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint
end
