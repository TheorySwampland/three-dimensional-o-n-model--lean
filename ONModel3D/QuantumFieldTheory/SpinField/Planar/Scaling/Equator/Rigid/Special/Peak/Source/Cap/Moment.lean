module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Geometry
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Inverse moments below dimension three are integrable with
respect to the full spherical area, including the opposite pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

open Equator.Quiet.Sphere renaming weight → density, weight_pos → density_pos, weight_le → density_le

theorem measurable_pole (p : Point 2) : Measurable (chord p) :=
  Measurable.of_uncurry_left (f := chord) (x := p) measurable_chord

private theorem power_identity (k : ℝ) (q : Point 2) :
    density 3 q * (chord 0 q) ^ (-k) =
      density (3 - k) q * (radius q) ^ (-(2 * k)) := by
  have hr : 0 ≤ radius q := Real.sqrt_nonneg _
  have hd := add_pos_of_pos_of_nonneg one_pos (quadratic_nonneg q)
  have hs : (radius q ^ 2) ^ (-k) = radius q ^ (-(2 * k)) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hr, mul_neg]
  rw [chord_origin, Real.div_rpow (sq_nonneg _) hd.le, hs,
    div_eq_mul_inv (radius q ^ (-(2 * k)))]
  change (1 + quadratic q) ^ (-(3 : ℝ)) * (radius q ^ (-(2 * k)) *
    ((1 + quadratic q) ^ (-k))⁻¹) = (1 + quadratic q) ^ (-(3 - k)) * _
  rw [← Real.rpow_neg hd.le, neg_neg, mul_comm (radius q ^ (-(2 * k))), ← mul_assoc,
    ← Real.rpow_add hd, show -(3 : ℝ) + k = -(3 - k) by ring]

theorem power_integrable {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) (3 / 2)) :
    Integrable (fun q => (chord 0 q) ^ (-k)) area := by
  have hh : 0 < 3 - 2 * k := by linarith only [hk.2]
  have hi := (integrable_majorant hh).const_mul 4
  have hn : 3 / 2 < 3 - k := by linarith only [hk.2]
  have hd : 0 ≤ 3 - k := by linarith only [hn]
  rw [integrable_area]
  refine (hi.add (weight_integrable hn)).mono'
    (((smooth_weight 3).continuous.measurable.mul
      ((measurable_pole 0).pow_const (-k))).aestronglyMeasurable) ?_
  filter_upwards [Measure.ae_ne volume (0 : Point 2)] with q hq
  have hr := Stress.Geometry.radius_pos hq
  have hw := density_pos (3 - k) q
  simp only [Pi.add_apply, power_identity, Real.norm_eq_abs,
    abs_of_pos (mul_pos hw (Real.rpow_pos_of_pos hr (-(2 * k))))]
  by_cases hl : radius q ≤ 1
  · apply le_add_of_le_of_nonneg _ hw.le
    refine (mul_le_of_le_one_left (by positivity) (density_le hd _)).trans_eq ?_
    rw [majorant, contactWeight, ite_eq_left hl, quadratic, ← mul_assoc, mul_div_cancel₀ _
      (by norm_num : (4 : ℝ) ≠ 0), ← Real.rpow_two, ← Real.rpow_add hr]
    ring_nf
  · have ha : 0 ≤ majorant (3 - 2 * k) q := by
      rw [majorant, quadratic, contactWeight, ite_eq_right hl]
      positivity
    have he : -(2 * k) ≤ 0 := by linarith only [hk.1]
    apply le_add_of_nonneg_of_le (mul_nonneg (by norm_num) ha)
    exact mul_le_of_le_one_right hw.le (Real.rpow_le_one_of_one_le_of_nonpos
      (le_of_not_ge hl) he)

def oppositeCost (d : ℝ) := (1 - d / 4)⁻¹

def contactCost (d : ℝ) := d ^ (-(11 / 8) : ℝ)

def poleCost (d : ℝ) := 1 + oppositeCost d + (d / 4)⁻¹

theorem opposite_integrable :
    Integrable (fun q => oppositeCost (chord 0 q)) area := by
  rw [integrable_area]
  refine (weight_integrable (by norm_num : (3 / 2 : ℝ) < 2)).congr ?_
  filter_upwards with q
  have hd := add_pos_of_pos_of_nonneg one_pos (quadratic_nonneg q)
  rw [oppositeCost, opposite_origin, inv_inv]
  change (1 + quadratic q) ^ (-(2 : ℝ)) = (1 + quadratic q) ^ (-(3 : ℝ)) * (1 + quadratic q)
  rw [← Real.rpow_add_one hd.ne']
  norm_num

theorem contact_integrable :
    Integrable (fun q => contactCost (chord 0 q)) area :=
  power_integrable (k := 11 / 8) (by constructor <;> norm_num)

theorem pole_integrable :
    Integrable (fun q => poleCost (chord 0 q)) area := by
  have hi := power_integrable (k := 1) (by constructor <;> norm_num)
  refine ((integrable_const (1 : ℝ)).add opposite_integrable).add ?_
  apply (hi.const_mul 4).congr
  filter_upwards with q
  rw [Real.rpow_neg_one, inv_div, div_eq_mul_inv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap
end
