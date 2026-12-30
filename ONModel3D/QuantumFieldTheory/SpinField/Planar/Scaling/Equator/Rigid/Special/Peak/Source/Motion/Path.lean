module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Factor
import Mathlib.Tactic.FieldSimp
public import UniqueCFT.Geometry.Generator
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The special motion fixes the origin and maintains the
spherical chord of the two insertions in the moving length units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

variable {q z : Point 2} {u : ℝ}

theorem self_dot (q : Point 2) : q ⬝ᵥ q = 4 * quadratic q := by
  rw [quadratic_dot, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]

theorem denominator_special (q z : Point 2) (u : ℝ) :
    denominator q z u = UniqueCFT.specialDenom ((-(u / 4)) • q) z := by
  rw [denominator, UniqueCFT.specialDenom, UniqueCFT.sqLength_smul,
    UniqueCFT.sqLength, UniqueCFT.sqLength, self_dot q, self_dot z, smul_dotProduct, smul_eq_mul]
  ring

theorem path_special (q z : Point 2) (u : ℝ) :
    path q z u = UniqueCFT.specialMap ((-(u / 4)) • q) z := by
  rw [path, denominator_special, UniqueCFT.specialMap, UniqueCFT.sqLength, self_dot,
    smul_smul, show 4 * quadratic z * -(u / 4) = -(u * quadratic z) by ring,
    neg_smul (u * quadratic z) q, sub_neg_eq_add]

theorem denominator_self (q : Point 2) (u : ℝ) :
    denominator q q u = (1 + u * quadratic q) ^ 2 := by
  rw [denominator, self_dot]
  ring

theorem path_self (q : Point 2) (u : ℝ) :
    path q q u = (1 + u * quadratic q)⁻¹ • q := by
  rw [path, denominator_self, show q + (u * quadratic q) • q =
    (1 + u * quadratic q) • q by rw [add_smul, one_smul], smul_smul]
  by_cases h : 1 + u * quadratic q = 0
  · simp [h]
  · congr 1
    field_simp

theorem path_origin (q : Point 2) (u : ℝ) : path q 0 u = 0 := by
  simp [path, quadratic, radius]

theorem quadratic_path (q z : Point 2) (u : ℝ) :
    quadratic (path q z u) = quadratic z / denominator q z u := by
  have h : quadratic (z + (u * quadratic z) • q) = quadratic z * denominator q z u := by
    rw [quadratic_add, dotProduct_smul, smul_eq_mul, quadratic_smul,
      dotProduct_comm z q, denominator]
    ring
  rw [path, quadratic_smul, h]
  by_cases he : denominator q z u = 0
  · simp [he]
  field_simp

theorem path_dot (q z : Point 2) (u : ℝ) :
    q ⬝ᵥ path q z u / 2 = rate q z u / denominator q z u := by
  rw [path, dotProduct_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, self_dot, rate]
  ring

theorem denominator_reverse (h : 0 < denominator q z u) :
    denominator q (path q z u) (-u) = (denominator q z u)⁻¹ := by
  rw [denominator_special] at h
  rw [denominator_special, path_special, denominator_special q z u, neg_div, neg_neg]
  simpa only [neg_smul, neg_neg] using UniqueCFT.specialDenom_neg_specialMap h

theorem path_reverse (h : 0 < denominator q z u) :
    path q (path q z u) (-u) = z := by
  rw [denominator_special] at h
  rw [path_special, path_special, neg_div, neg_neg]
  simpa only [neg_smul, neg_neg] using UniqueCFT.specialMap_neg_specialMap h

def movingLength (q : Point 2) (u : ℝ) (w : Point 2) :=
  (1 + quadratic ((1 + quadratic (u • q)) • w - u • q)) / (1 + quadratic (u • q))

theorem movingLength_eq (q w : Point 2) (u : ℝ) :
    movingLength q u w = denominator q w (-u) + quadratic w := by
  have h := quadratic_nonneg (u • q)
  rw [movingLength, quadratic_sub, quadratic_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, dotProduct_comm w q, denominator]
  field_simp
  rw [quadratic_smul]
  ring

theorem movingLength_path (h : 0 < denominator q z u) :
    movingLength q u (path q z u) = (1 + quadratic z) / denominator q z u := by
  rw [movingLength_eq, denominator_reverse h, quadratic_path, add_div, one_div]

theorem moving_chord (h : 0 < denominator q z u) :
    radius (path q z u) ^ 2 / movingLength q u (path q z u) = chord 0 z := by
  rw [movingLength_path h, chord_origin,
    show radius (path q z u) ^ 2 = 4 * quadratic (path q z u) by
      rw [quadratic, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)],
    quadratic_path, ← mul_div_assoc, div_div_div_cancel_right₀ h.ne', quadratic,
    mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion
end
