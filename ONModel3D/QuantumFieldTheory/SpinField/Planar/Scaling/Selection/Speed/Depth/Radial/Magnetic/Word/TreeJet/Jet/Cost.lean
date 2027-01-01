module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Jet.Ratio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A real change of mass is charged only at the outer density. Two second moments and a deterministic variation bound suffice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {k n p j : ℕ} {r δ R M K α : ℝ} {v w x y : Direction}

variable {a b : ℝ}

theorem scaled (k : ℕ) (r a : ℝ) (x : Direction) :
    testNorm k r (C a*x) ≤ |a| * testNorm k r x := by
  simpa only [testNorm,radius_C,realNorm_eq] using map_mul_le_mul (testNorm k r) (C a) x

theorem row_cost (hδ : 0 ≤ δ) (hd : δ ≤ 1/2) (h : coeff 0 w = 1)
    (ha : 0 ≤ a) :
    testNorm k r (C a*x-C b*y*ratio k r δ v w) ≤
      2*a*testNorm k r (x*w-y*v) +
      2*a*(testNorm k r x * testNorm k r (w-clip k r δ w)) +
      2*a*(testNorm k r y * testNorm k r (v-clip k r δ v)) +
      3*|a-b| * testNorm k r y := by
  let Q := ratio k r δ v w
  rw [show C a*x-C b*y*Q = C a*(x-y*Q) + C (a-b)*(y*Q) by rw [map_sub]; ring]
  refine (map_add_le_add _ _ _).trans (add_le_add ?_ ?_)
  · refine (scaled ..).trans ?_
    rw [abs_of_nonneg ha]
    exact (mul_le_mul_of_nonneg_left (ratio_equation hδ hd h) ha).trans_eq (by ring)
  exact ((scaled ..).trans (mul_le_mul_of_nonneg_left
    ((map_mul_le_mul _ _ _).trans (mul_le_mul_of_nonneg_left
      (ratio_bound hδ hd h) (apply_nonneg _ _))) (abs_nonneg _))).trans_eq (by ring)

theorem weighted_square (hR : 0 < R) (x y : ℝ) :
    2*(x*y) ≤ R⁻¹*x^2 + R*y^2 := by
  apply (mul_le_mul_iff_right₀ hR).mp
  rw [mul_add,← mul_assoc R R⁻¹,mul_inv_cancel₀ hR.ne']
  linarith only [sq_nonneg (x-R*y)]

theorem mass_square (hR : 0 < R) (ha : 0 ≤ a) (hb : 0 ≤ b) (x : ℝ) :
    |a-b| * x ≤ R*|a-b| + R⁻¹*((a+b)*x^2) := by
  have hi := weighted_square hR x 1
  have h₁ : |a-b| ≤ a+b := abs_sub _ _ |>.trans_eq
    (by rw [abs_of_nonneg ha,abs_of_nonneg hb])
  have h₂ : x ≤ R + R⁻¹*x^2 := by
    linarith only [hi,hR,mul_nonneg (inv_pos.mpr hR).le (sq_nonneg x)]
  exact (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)).trans
    (by linarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg (inv_pos.mpr hR).le (sq_nonneg x))])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
