module

public import ONModel3D.StatisticalMechanics.Susceptibility.Moment.Definition
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Third.Sum
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Third.Remote

/-! A polynomial version of the weighted Cauchy estimate in response/scale.md (5).
After counting lattice sites of each radius, the majorant telescopes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Width

open Finset
open PhaseDiagram.Decay.Radial (rad)
open PhaseDiagram.Decay.Far (box_radial rad_eq_radius)

variable {q r t : ℝ}

def envelope (q r : ℝ) : ℝ :=
  2 * q ^ 3 / ((1 + r) ^ 2 * (q + r) * (q + r + 1))

theorem envelope_nonneg (hq : 0 < q) (hr : 0 ≤ r) : 0 ≤ envelope q r := by
  unfold envelope
  positivity

theorem envelope_sum (hq : 0 < q) (M : ℕ) :
    (∑ x ∈ box M, envelope q (rad x)) ≤ 52 * q ^ 2 := by
  simp only [rad_eq_radius]
  let f (a : ℕ) := 1 / (q + (a : ℝ))
  have ht (a : ℕ) : (1 + (a : ℝ)) ^ 2 * envelope q a = 2 * q ^ 3 * (f a - f (a+1)) := by
    unfold f envelope
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc q]
    field_simp
    ring
  refine (box_radial (g := fun a => envelope q a)
    (fun a => envelope_nonneg hq (Nat.cast_nonneg a)) M).trans ?_
  simp only [ht, ← mul_sum, sum_range_sub']
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sub_le_self (f 0) (by unfold f; positivity)) (by positivity)) (by positivity))
    (le_of_eq ?_)
  simp only [f, Nat.cast_zero, add_zero]
  field_simp
  ring

theorem envelope_lower (hq : 1 ≤ q) (hr : 1 ≤ r) :
    1 ≤ 4 * envelope q r * (2 * (r ^ 2 / q + r ^ 4 / q ^ 3)) := by
  have hq0 := zero_lt_one.trans_le hq
  have hr0 := zero_lt_one.trans_le hr
  have h1 : (1 + r) ^ 2 ≤ 4 * r ^ 2 := by
    exact (pow_le_pow_left₀ (by positivity) (show 1 + r ≤ 2 * r by linarith) 2).trans_eq (by ring)
  have h2 : (q + r) * (q + r + 1) ≤ 4 * (q ^ 2 + r ^ 2) := by
    nlinarith only [sq_nonneg (q - r), mul_nonneg (sub_nonneg.mpr hq) hq0.le,
      mul_nonneg (sub_nonneg.mpr hr) hr0.le]
  have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
  unfold envelope
  field_simp
  linarith only [h3]

theorem point (hq : 1 ≤ q) (r : ℕ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Real.sqrt t ≤ envelope q r + 2 * (((r : ℝ) ^ 2 * t) / q + ((r : ℝ) ^ 4 * t) / q ^ 3) := by
  have hq0 := zero_lt_one.trans_le hq
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine (Real.sqrt_le_one.mpr ht').trans ?_
    norm_num [envelope]
    field_simp
    nlinarith
  have h1 := mul_le_mul_of_nonneg_right (envelope_lower hq (Nat.one_le_cast.mpr hr)) ht
  have h2 : 0 ≤ envelope q r := envelope_nonneg hq0 (Nat.cast_nonneg r)
  have h3 := sq_nonneg (envelope q r - 2 * ((r : ℝ) ^ 2 / q + (r : ℝ) ^ 4 / q ^ 3) * t)
  rw [Real.sqrt_le_left (by positivity), ← div_mul_eq_mul_div, ← div_mul_eq_mul_div]
  linarith only [h1, h3]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Width
end
