module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact.Away

/-! Physical size of the removed pair region, keeping both integer
roundings. Every retained tuple has strictly positive separation and
the modified weight equals one outside twice the smoothing radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact

open Critical Filter
open Speed (spacing error)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open scoped Topology

variable {ξ τ : ℝ}

theorem physical_width (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hτ : 0 < τ) :
    ∀ᶠ t in atTop, error ξ t ^ τ / 4 < (spacing t).val * width ξ τ t ∧
      (spacing t).val * width ξ τ t ≤ error ξ t ^ τ := by
  filter_upwards [width_bounds hξ hξ₁ hτ, eventually_ge_atTop (0 : ℝ)] with t hw ht
  let R := meshRadius (spacing t)
  let e := error ξ t ^ τ
  have he : 0 < e := Real.rpow_pos_of_pos (Speed.error_pos ξ t) _
  have hR : 0 < (R : ℝ) := Nat.cast_pos.mpr (meshRadius_pos _)
  have hr : 1 ≤ (R : ℝ) * e := (Nat.one_le_floor_iff _).mp hw.1
  have hl := (inv_le_iff_one_le_mul₀ hR).mp (inv_meshRadius_le (spacing t))
  have hu := meshRadius_mul_le_one (a := spacing t)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht) : (spacing t).val ≤ 1)
  change e / 4 < (spacing t).val * ⌊(R : ℝ) * e⌋₊ ∧ (spacing t).val * ⌊(R : ℝ) * e⌋₊ ≤ e
  constructor
  · linarith only [mul_lt_mul_of_pos_left (Nat.div_two_lt_floor hr) (spacing t).property,
      mul_le_mul_of_nonneg_left hl he.le]
  · refine (mul_le_mul_of_nonneg_left (Nat.floor_le (zero_le_one.trans hr))
      (spacing t).property.le).trans ?_
    rw [← mul_assoc, mul_comm (spacing t).val]
    exact mul_le_of_le_one_left he.le hu

theorem physical_region (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hτ : 0 < τ) :
    ∀ᶠ t in atTop, ∀ x : Fin 2 → Site,
      let d := dist (latticePoint (spacing t).val (x 1)) (latticePoint (spacing t).val (x 0))
      (retained (width ξ τ t) x ≠ 0 → error ξ t ^ τ / 4 < d) ∧
      (2 * error ξ t ^ τ < d → retained (width ξ τ t) x = 1) := by
  filter_upwards [physical_width hξ hξ₁ hτ, width_bounds hξ hξ₁ hτ] with t ht hm x
  dsimp only
  rw [dist_sample_site]
  constructor
  · exact fun h => ht.1.trans
      (mul_lt_mul_of_pos_left (separated hm.1 h) (spacing t).property)
  intro h
  have hx : x 1 - x 0 ∉ box (2 * width ξ τ t) := by
    intro hx
    have hu := mem_box_norm.mp hx
    rw [← dist_eq_norm, Nat.cast_mul, Nat.cast_ofNat] at hu
    linarith only [h, ht.2, mul_le_mul_of_nonneg_left hu (spacing t).property.le]
  rw [retained, cut_zero hm.1 hx, sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact
