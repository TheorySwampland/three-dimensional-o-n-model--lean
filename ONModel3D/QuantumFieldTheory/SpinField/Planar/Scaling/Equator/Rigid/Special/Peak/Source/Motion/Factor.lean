module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Geometry
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The special conformal denominator along the motion, in
unit spherical coordinates. Its possible zero is exactly the
antipode. A quadratic estimate controls its derivative there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

open Stress.Geometry (radius_sq)

def denominator (q z : Point 2) (u : ℝ) :=
  1 + u * (q ⬝ᵥ z) / 2 + u ^ 2 * quadratic q * quadratic z

def rate (q z : Point 2) (u : ℝ) := (q ⬝ᵥ z) / 2 + 2 * u * quadratic q * quadratic z

def path (q z : Point 2) (u : ℝ) :=
  (denominator q z u)⁻¹ • (z + (u * quadratic z) • q)

theorem quadratic_dot (v : Point 2) : quadratic v = (v ⬝ᵥ v) / 4 := by
  rw [quadratic, radius_sq]

theorem quadratic_smul (t : ℝ) (v : Point 2) : quadratic (t • v) = t ^ 2 * quadratic v := by
  rw [quadratic_dot, quadratic_dot, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem quadratic_add (z q : Point 2) :
    quadratic (z + q) = quadratic z + (z ⬝ᵥ q) / 2 + quadratic q := by
  simp only [quadratic_dot, add_dotProduct, dotProduct_add, dotProduct_comm q z]
  ring

theorem quadratic_sub (z q : Point 2) :
    quadratic (z - q) = quadratic z - (z ⬝ᵥ q) / 2 + quadratic q := by
  simp only [quadratic_dot, sub_dotProduct, dotProduct_sub, dotProduct_comm q z]
  ring

theorem square_pair (q z : Point 2) : (q ⬝ᵥ z) ^ 2 ≤ 16 * quadratic q * quadratic z := by
  rw [quadratic_dot, quadratic_dot, show 16 * ((q ⬝ᵥ q) / 4) * ((z ⬝ᵥ z) / 4) =
    (q ⬝ᵥ q) * (z ⬝ᵥ z) by ring]
  simpa only [dotProduct, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ q z

theorem denominator_eq (q z : Point 2) (u : ℝ) :
    denominator q z u = (1 + quadratic (u • q)) * (1 + quadratic z) *
      (1 - chord (u • q) z / 4) := by
  have h₁ := quadratic_nonneg (u • q)
  have h₂ := quadratic_nonneg z
  have he : chord (u • q) z =
      4 * quadratic (u • q - z) / ((1 + quadratic (u • q)) * (1 + quadratic z)) := by
    rw [chord, quadratic, quadratic, quadratic, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
  rw [he, denominator]
  field_simp
  rw [quadratic_sub, quadratic_smul, smul_dotProduct, smul_eq_mul]
  ring

theorem denominator_nonneg (q z : Point 2) (u : ℝ) : 0 ≤ denominator q z u := by
  rw [denominator_eq]
  have h₁ := quadratic_nonneg (u • q)
  have h₂ := quadratic_nonneg z
  exact mul_nonneg (by positivity) (by linarith only [(chord_mem (u • q) z).2])

theorem denominator_pos {q z : Point 2} {u : ℝ} (h : chord (u • q) z < 4) :
    0 < denominator q z u := by
  rw [denominator_eq]
  have h₁ := quadratic_nonneg (u • q)
  have h₂ := quadratic_nonneg z
  exact mul_pos (by positivity) (by linarith only [h])

theorem rate_sq (q z : Point 2) (u : ℝ) :
    rate q z u ^ 2 ≤ 4 * quadratic q * quadratic z * denominator q z u := by
  unfold rate denominator
  linarith only [square_pair q z]

theorem denominator_deriv (q z : Point 2) (u : ℝ) :
    HasDerivAt (denominator q z) (rate q z u) u := by
  have h := ((hasDerivAt_id' u).mul_const (q ⬝ᵥ z)).div_const 2
  have h' := (((hasDerivAt_id' u).pow 2).mul_const (quadratic q)).mul_const (quadratic z)
  convert (h.const_add 1).add h' using 1
  · rfl
  · simp [rate]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion
end
