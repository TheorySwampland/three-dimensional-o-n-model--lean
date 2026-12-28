module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Site
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! Summing a local insertion over relative lattice offsets. For a
divergence the radial factor has size r, for a boundary stress term it
has size one. The common coefficient is retained without a size bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate

open Critical
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

/-- Offsets are expressed in integer sites. The outer radius and the
upper bound on the test weight are in physical units. -/
structure Shell (a : Spacing) where
  r : ℝ
  radius : a.val ≤ r
  offsets : Finset Site
  inside : offsets ⊆ box ⌊r / a.val⌋₊
  length : ℝ
  pos : 0 < length
  w : Site → ℝ
  bound : ∀ z ∈ offsets, |w z| ≤ length
  b : Site → ℝ

namespace Shell

variable {a : Spacing} (s : Shell a)

theorem positive : 0 < s.r := lt_of_lt_of_le a.property s.radius

theorem volume : a.val ^ 3 * s.offsets.card ≤ 27 * s.r ^ 3 := by
  have ha : 0 < a.val := a.property
  have hc := Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card s.inside)
  refine (mul_le_mul_of_nonneg_left hc (pow_pos ha 3).le).trans ?_
  rw [box_card]
  push_cast
  rw [← mul_pow, show 27 * s.r ^ 3 = (3 * s.r) ^ 3 by ring]
  refine pow_le_pow_left₀ (by positivity) ?_ 3
  have hf := (le_div_iff₀' ha).mp (Nat.floor_le (div_nonneg s.positive.le ha.le))
  linarith only [hf, s.radius]

def integrate (X : Site → ℝ) : ℝ :=
  a.val ^ 3 * ∑ z ∈ s.offsets, s.w z * X z

def common : ℝ := s.integrate (fun z => s.b z / (s.r ^ 3 * s.length))

theorem point_bound {X : Site → ℝ} {M D : ℝ} {z : Site} (hz : z ∈ s.offsets)
    (h : |s.r ^ 3 * s.length * X z - s.b z * M| ≤ D) :
    |s.w z * X z - s.w z * (s.b z / (s.r ^ 3 * s.length)) * M| ≤ D / s.r ^ 3 := by
  have hr := s.positive
  have hp := s.pos
  rw [show s.w z * X z - s.w z * (s.b z / (s.r ^ 3 * s.length)) * M =
    s.w z * (s.r ^ 3 * s.length * X z - s.b z * M) / (s.r ^ 3 * s.length) by
      field_simp, abs_div, abs_of_pos (show 0 < s.r ^ 3 * s.length by positivity), abs_mul]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul (s.bound z hz) h (abs_nonneg _) hp.le) (by positivity)).trans_eq (by field_simp)

theorem integrate_bound {X : Site → ℝ} {M D : ℝ} (hD : 0 ≤ D)
    (h : ∀ z ∈ s.offsets, |s.r ^ 3 * s.length * X z - s.b z * M| ≤ D) :
    |s.integrate X - s.common * M| ≤ 27 * D := by
  have hr := s.positive
  have ha : 0 < a.val := a.property
  rw [common, integrate, integrate, mul_assoc, ← mul_sub, abs_mul, abs_of_pos (pow_pos ha 3),
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun z hz => s.point_bound hz (h z hz))) (pow_pos ha 3).le).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right s.volume (div_nonneg hD (pow_pos hr _).le)).trans_eq
    (by field_simp)

end Shell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate
end
